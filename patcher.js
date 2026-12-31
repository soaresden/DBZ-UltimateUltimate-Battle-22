// Applique patch.js a un disque PS1 (.bin ou .chd), entierement dans le navigateur.
//   const r = await Patcher.applique(source, avance)   source : { nom, taille, lit(position, taille) }
//   r : { genre: 'chd' | 'bin', morceaux: [Uint8Array | { de, a }] }   a recoller dans l'ordre
(function (racine) {
'use strict';
const { edc, ecc, gonfle, SECTEUR } = racine.Secteurs, U = 2048;
const refus = (titre, aide) => { const e = new Error(titre); e.aide = aide; e.connu = true; throw e; };
const CRC = new Uint32Array(256); for (let i = 0; i < 256; i++) { let c = i; for (let k = 0; k < 8; k++) c = c & 1 ? c >>> 1 ^ 0xEDB88320 : c >>> 1; CRC[i] = c; }
const crc32 = b => { let c = -1; for (let i = 0; i < b.length; i++) c = c >>> 8 ^ CRC[(c ^ b[i]) & 255]; return ~c >>> 0; };

function ouvrePatch(P) {
  const brut = Uint8Array.from(atob(P.corps), c => c.charCodeAt(0)), corps = gonfle(brut, P.taille);
  let p = 0; const nombre = b => { let v = 0, m = 1, x; do { x = b.o[b.p++]; v += (x & 127) * m; m *= 128; } while (x & 128); return v; };
  const tout = { o: corps, p }, part = () => { const n = nombre(tout), o = corps.subarray(tout.p, tout.p + n); tout.p += n; return { o, p: 0 }; };
  const [L, O, N] = [part(), part(), part()], lus = new Map();
  for (let s = 0; L.p < L.o.length;) { s += nombre(L); const o = L.o, q = L.p; L.p += 4; lus.set(s, (o[q] | o[q + 1] << 8 | o[q + 2] << 16 | o[q + 3] << 24) >>> 0); }
  return { lus, *secteurs(lit) {                       // lit(position dans les donnees utiles) -> octet
    for (let s = 0; O.p < O.o.length;) {
      s += nombre(O); const sous = O.o.slice(O.p, O.p + 4), d = new Uint8Array(U); O.p += 4;
      for (let i = 0; i < U;) { const x = nombre(O), n = Math.floor(x / 2); if (x % 2) { const y = nombre(O), e = y % 2 ? -(y + 1) / 2 : y / 2; let q = s * U + i + e; for (let k = 0; k < n; k++) d[i++] = lit(q++); } else { d.set(N.o.subarray(N.p, N.p + n), i); N.p += n; i += n; } }
      yield { s, sous, d };
    } } };
}

async function applique(fichier, avance = () => {}) {
  const source = { ...fichier, lit: async (p, n) => { const b = p + n <= fichier.taille ? await fichier.lit(p, n) : []; if (b.length !== n) refus('Ce fichier est incomplet.', 'Il a sans doute été mal copié : reprends l’original.'); return b; } };
  const P = racine.PATCH, debut = await source.lit(0, 16), texte = String.fromCharCode(...debut.subarray(0, 8)), nom = (source.nom || '').toLowerCase();
  if (texte.startsWith('PK') || texte.startsWith('7z') || texte.startsWith('Rar!')) refus('Ce fichier est une archive.', 'Décompresse-la d’abord, puis dépose le .bin ou le .chd qui est dedans.');
  if (nom.endsWith('.cue')) refus('Le .cue ne contient pas le jeu.', 'Dépose le gros fichier .bin qui va avec.');
  let chd = null, lit;
  if (texte === 'MComprHD') { chd = await racine.Chd.ouvre(source); lit = s => chd.secteur(s); if (chd.logique < P.secteurs * 2448) refus('Ce disque n’est pas le bon.', AIDE); }
  else {
    if (debut[0] || debut[1] !== 255 || debut[11]) refus('Ce fichier n’est pas une image de disque PS1 complète.', 'Il faut un .bin de 2352 octets par secteur, ou un .chd.');
    if (source.taille < P.secteurs * SECTEUR) refus('Ce disque n’est pas le bon.', AIDE);
    lit = s => source.lit(s * SECTEUR, SECTEUR);
  }
  const patch = ouvrePatch(P), utile = new Map(); let i = 0, faux = 0;
  for (const [s, attendu] of patch.lus) {
    const b = await lit(s); utile.set(s, b); if (crc32(b.subarray(16, 2072)) !== attendu) faux++;
    avance(.05 + .7 * ++i / patch.lus.size, 'Vérification du disque');
  }
  if (faux) {
    let bons = 0; for (const [s, attendu] of P.temoins) if (crc32((await lit(s)).subarray(16, 2072)) === attendu) bons++;
    refus(bons === P.temoins.length ? 'Ce disque a déjà été modifié.' : 'Ce disque n’est pas la version française du jeu.', AIDE);
  }
  const neufs = new Map(); i = 0;
  for (const { s, sous, d } of patch.secteurs(q => utile.get(Math.floor(q / U))[24 + q % U])) {
    const b = utile.get(s).slice(); b.set(sous, 16); b.set(sous, 20); b.set(d, 24); edc(b); ecc(b); neufs.set(s, b);
    if (++i % 64 === 0) { avance(.75 + .15 * i / P.changes, 'Application du patch'); await 0; }
  }
  const tout = new Uint8Array(neufs.size * SECTEUR); i = 0; for (const b of neufs.values()) tout.set(b, SECTEUR * i++);
  if (racine.crypto && crypto.subtle) { const h = [...new Uint8Array(await crypto.subtle.digest('SHA-1', tout))].map(x => x.toString(16).padStart(2, '0')).join(''); if (h !== P.controle) throw new Error('Le résultat n’est pas celui attendu.'); }
  avance(.92, 'Assemblage du nouveau disque');
  let morceaux;
  if (chd) {
    const avant = [...chd.tete.subarray(64, 84)].map(x => x.toString(16).padStart(2, '0')).join(''), hexa = h => Uint8Array.from(h.match(/../g), x => parseInt(x, 16));
    morceaux = await chd.retouche(neufs, avant === P.chd.avant ? hexa(P.chd.apres) : null);
  } else {
    morceaux = []; let p = 0;
    for (const [s, b] of neufs) { if (s * SECTEUR > p) morceaux.push({ de: p, a: s * SECTEUR }); morceaux.push(b); p = (s + 1) * SECTEUR; }
    if (p < source.taille) morceaux.push({ de: p, a: source.taille });
  }
  avance(1, 'Terminé'); return { genre: chd ? 'chd' : 'bin', morceaux };
}
const AIDE = 'Il faut la version française d’Ultimate Battle 22 (SLES-00291), d’origine, sans autre patch.';
racine.Patcher = { applique };
})(typeof window === 'undefined' ? globalThis : window);
