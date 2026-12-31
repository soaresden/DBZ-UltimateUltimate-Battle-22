// Applique patch_fr.js ou patch_en.js, selon le disque, a un disque PS1 (.bin ou .chd), entierement dans le navigateur.
//   const r = await Patcher.applique(source, avance)   source : { nom, taille, lit(position, taille) }
//   r : { langue: 'fr' | 'en', genre: 'chd' | 'bin', morceaux: [Uint8Array | { de, a }] }   a recoller dans l'ordre
(function (racine) {
'use strict';
const { edc, ecc, gonfle, SECTEUR } = racine.Secteurs, U = 2048;
const page = racine.document, ICI = page && page.currentScript.src.replace(/[^/]*$/, ''), LANGUES = ['fr', 'en'];
const EN = {
  'Ce fichier est incomplet.': 'This file is incomplete.', 'Il a sans doute été mal copié : reprends l’original.': 'It was probably copied badly: go back to the original.',
  'Ce fichier est une archive.': 'This file is an archive.', 'Décompresse-la d’abord, puis dépose le .bin ou le .chd qui est dedans.': 'Unzip it first, then drop the .bin or .chd inside.',
  'Le .cue ne contient pas le jeu.': 'The .cue does not hold the game.', 'Dépose le gros fichier .bin qui va avec.': 'Drop the big .bin file that goes with it.',
  'Ce fichier n’est pas une image de disque PS1 complète.': 'This file is not a full PS1 disc image.', 'Il faut un .bin de 2352 octets par secteur, ou un .chd.': 'It takes a .bin with 2352 bytes per sector, or a .chd.',
  'Ce disque n’est pas le bon.': 'This is not the right disc.', 'Ce disque a déjà été modifié.': 'This disc has already been modified.', 'Le résultat n’est pas celui attendu.': 'The result is not what it should be.',
  'Il faut Ultimate Battle 22 d’origine, sans autre patch : le disque français (SLES-00291) ou l’américain (SLUS-01550).': 'It takes an original, unpatched Ultimate Battle 22: the US disc (SLUS-01550) or the French one (SLES-00291).',
  'Le patch n’a pas pu être chargé.': 'The patch could not be loaded.', 'Vérifie ta connexion, puis réessaie.': 'Check your connection, then try again.',
  'CHD abîmé.': 'This CHD is damaged.', 'CHD abîmé (deflate)': 'This CHD is damaged (deflate).', 'CHD abîmé (LZMA)': 'This CHD is damaged (LZMA).', 'CHD abîmé (FLAC)': 'This CHD is damaged (FLAC).', 'CHD abîmé (table)': 'This CHD is damaged (map).',
  'CHD trop ancien : reconvertis-le avec un chdman récent.': 'This CHD is too old: convert it again with a recent chdman.', 'CHD non compressé : utilise plutôt un .bin.': 'This CHD is not compressed: use a .bin instead.',
  'Reconnaissance du disque': 'Looking at the disc', 'Vérification du disque': 'Checking the disc', 'Application du patch': 'Applying the patch', 'Assemblage du nouveau disque': 'Putting the new disc together', 'Terminé': 'Done' };
const dit = m => page && page.documentElement.lang === 'en' && EN[m] || m;
const refus = (titre, aide) => { const e = new Error(dit(titre)); e.aide = dit(aide); e.connu = true; throw e; };
const AIDE = 'Il faut Ultimate Battle 22 d’origine, sans autre patch : le disque français (SLES-00291) ou l’américain (SLUS-01550).';
const charge = l => (racine.PATCHS || {})[l] || page && new Promise((ok, non) => { const s = page.createElement('script'); s.src = ICI + `patch_${l}.js`; s.onload = ok; s.onerror = () => { s.remove(); non(); }; page.head.append(s); });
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

async function applique(fichier, etape = () => {}) {
  const avance = (a, m) => etape(a, dit(m));
  const source = { ...fichier, lit: async (p, n) => { const b = p + n <= fichier.taille ? await fichier.lit(p, n) : []; if (b.length !== n) refus('Ce fichier est incomplet.', 'Il a sans doute été mal copié : reprends l’original.'); return b; } };
  const debut = await source.lit(0, 16), texte = String.fromCharCode(...debut.subarray(0, 8)), nom = (source.nom || '').toLowerCase();
  if (texte.startsWith('PK') || texte.startsWith('7z') || texte.startsWith('Rar!')) refus('Ce fichier est une archive.', 'Décompresse-la d’abord, puis dépose le .bin ou le .chd qui est dedans.');
  if (nom.endsWith('.cue')) refus('Le .cue ne contient pas le jeu.', 'Dépose le gros fichier .bin qui va avec.');
  let chd = null, lit;
  if (texte === 'MComprHD') { chd = await racine.Chd.ouvre(source); lit = s => chd.secteur(s); }
  else {
    if (debut[0] || debut[1] !== 255 || debut[11]) refus('Ce fichier n’est pas une image de disque PS1 complète.', 'Il faut un .bin de 2352 octets par secteur, ou un .chd.');
    lit = s => source.lit(s * SECTEUR, SECTEUR);
  }
  // quel disque ? quelques secteurs que le patch ne touche pas le disent, meme s'il a deja ete modifie
  avance(.03, 'Reconnaissance du disque');
  try { await Promise.all(LANGUES.map(charge)); } catch { refus('Le patch n’a pas pu être chargé.', 'Vérifie ta connexion, puis réessaie.'); }
  let langue; const place = chd ? chd.logique / 2448 : source.taille / SECTEUR;
  for (const l of LANGUES) { const p = racine.PATCHS[l]; let bons = 0; if (place >= p.secteurs) for (const [s, attendu] of p.temoins) if (crc32((await lit(s)).subarray(16, 2072)) === attendu) bons++; if (bons === p.temoins.length) langue = l; }
  if (!langue) refus('Ce disque n’est pas le bon.', AIDE);
  const P = racine.PATCHS[langue], patch = ouvrePatch(P), utile = new Map(); let i = 0, faux = 0;
  for (const [s, attendu] of patch.lus) {
    const b = await lit(s); utile.set(s, b); if (crc32(b.subarray(16, 2072)) !== attendu) faux++;
    avance(.05 + .7 * ++i / patch.lus.size, 'Vérification du disque');
  }
  if (faux) refus('Ce disque a déjà été modifié.', AIDE);
  const neufs = new Map(); i = 0;
  for (const { s, sous, d } of patch.secteurs(q => utile.get(Math.floor(q / U))[24 + q % U])) {
    const b = utile.get(s).slice(); b.set(sous, 16); b.set(sous, 20); b.set(d, 24); edc(b); ecc(b); neufs.set(s, b);
    if (++i % 64 === 0) { avance(.75 + .15 * i / P.changes, 'Application du patch'); await 0; }
  }
  const tout = new Uint8Array(neufs.size * SECTEUR); i = 0; for (const b of neufs.values()) tout.set(b, SECTEUR * i++);
  if (racine.crypto && crypto.subtle) { const h = [...new Uint8Array(await crypto.subtle.digest('SHA-1', tout))].map(x => x.toString(16).padStart(2, '0')).join(''); if (h !== P.controle) throw new Error(dit('Le résultat n’est pas celui attendu.')); }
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
  avance(1, 'Terminé'); return { langue, genre: chd ? 'chd' : 'bin', morceaux };
}
racine.Patcher = { applique, dit };
})(typeof window === 'undefined' ? globalThis : window);
