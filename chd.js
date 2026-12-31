// Lecture et retouche d'un CHD v5 (disque PS1) dans le navigateur, sans rien recompresser.
//   const chd = await Chd.ouvre(source)          source : { taille, lit(position, taille) -> Promise<Uint8Array> }
//   await chd.secteur(lba)                       2352 octets
//   await chd.retouche(Map lba -> 2352 octets)   morceaux du nouveau CHD : [{ de, a } a copier | Uint8Array]
// Compressions lues : cdlz (LZMA), cdzl (deflate), cdfl (FLAC) et sans compression.
(function (racine) {
'use strict';
const SECTEUR = 2352, UNITE = 2448, erreur = m => { throw new Error(m); };

// ---------- codes de controle d'un secteur ----------
const F = new Uint8Array(256), B = new Uint8Array(256), EDC = new Uint32Array(256);
for (let i = 0; i < 256; i++) {
  const j = (i << 1) ^ (i & 0x80 ? 0x11D : 0); F[i] = j; B[(i ^ j) & 255] = i;
  let e = i; for (let k = 0; k < 8; k++) e = (e >>> 1) ^ (e & 1 ? 0xD8018001 : 0); EDC[i] = e;
}
function parite(s, but, majeur, mineur, mult, inc, sansTete) {
  const taille = majeur * mineur;
  for (let m = 0; m < majeur; m++) {
    let i = (m >> 1) * mult + (m & 1), a = 0, b = 0;
    for (let n = 0; n < mineur; n++) { const t = sansTete && i < 4 ? 0 : s[12 + i]; i += inc; if (i >= taille) i -= taille; a = F[a ^ t]; b ^= t; }
    a = B[F[a] ^ b]; s[but + m] = a; s[but + m + majeur] = a ^ b;
  }
}
function ecc(s) { const z = s[15] === 2; parite(s, 2076, 86, 24, 2, 86, z); parite(s, 2248, 52, 43, 86, 88, z); }
function edc(s) {                                 // mode 2 forme 1
  let e = 0; for (let i = 16; i < 2072; i++) e = (e >>> 8) ^ EDC[(e ^ s[i]) & 255];
  e >>>= 0; s[2072] = e; s[2073] = e >>> 8; s[2074] = e >>> 16; s[2075] = e >>> 24;
}
function crc16(b) { let c = 0xFFFF; for (const x of b) { c ^= x << 8; for (let k = 0; k < 8; k++) c = c & 0x8000 ? (c << 1 ^ 0x1021) & 0xFFFF : c << 1 & 0xFFFF; } return c; }

// ---------- deflate ----------
const LB = [3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258], LX = [0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0],
      DB = [1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577], DX = [0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
function table(l) {
  const n = new Uint16Array(16), o = new Uint16Array(16), s = new Uint16Array(l.length);
  for (const x of l) n[x]++; n[0] = 0; for (let i = 1; i < 16; i++) o[i] = o[i - 1] + n[i - 1];
  l.forEach((x, i) => { if (x) s[o[x]++] = i; }); return { n, s };
}
const FIXE = [table(Array.from({ length: 288 }, (_, i) => i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8)), table(Array(30).fill(5))];
function gonfle(src, taille) {
  const o = new Uint8Array(taille); let p = 0, acc = 0, nb = 0, q = 0;
  const bits = n => { while (nb < n) { acc |= (src[p++] | 0) << nb; nb += 8; } const v = acc & (1 << n) - 1; acc >>>= n; nb -= n; return v; };
  const symbole = t => { let c = 0, f = 0, i = 0; for (let l = 1; l < 16; l++) { c |= bits(1); const n = t.n[l]; if (c - n < f) return t.s[i + c - f]; i += n; f = f + n << 1; c <<= 1; } erreur('CHD abîmé (deflate)'); };
  for (let fin = 0; !fin;) {
    fin = bits(1); const type = bits(2);
    if (type === 0) { acc = nb = 0; const n = src[p] | src[p + 1] << 8; p += 4; o.set(src.subarray(p, p + n), q); p += n; q += n; continue; }
    if (type === 3) erreur('CHD abîmé (deflate)');
    let [L, D] = FIXE;
    if (type === 2) {
      const nl = bits(5) + 257, nd = bits(5) + 1, nc = bits(4) + 4, c = Array(19).fill(0), l = [];
      for (let i = 0; i < nc; i++) c[[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15][i]] = bits(3);
      const C = table(c);
      while (l.length < nl + nd) { const s = symbole(C); if (s < 16) l.push(s); else { const v = s === 16 ? l[l.length - 1] : 0; for (let r = s === 16 ? 3 + bits(2) : s === 17 ? 3 + bits(3) : 11 + bits(7); r--;) l.push(v); } }
      L = table(l.slice(0, nl)); D = table(l.slice(nl, nl + nd));
    }
    for (;;) {
      let s = symbole(L); if (s < 256) { o[q++] = s; continue; } if (s === 256) break;
      s -= 257; let n = LB[s] + bits(LX[s]); const d = symbole(D), r = DB[d] + bits(DX[d]); if (r > q) erreur('CHD abîmé (deflate)'); while (n--) { o[q] = o[q - r]; q++; }
    }
  }
  if (q !== taille) erreur('CHD abîmé (deflate)');
  return o;
}

// ---------- LZMA (lc 3, lp 0, pb 2, sans en-tete) ----------
function lzma(src, taille) {
  const o = new Uint8Array(taille), P = (n) => new Uint16Array(n).fill(1024);
  let r = -1 >>> 0, c = 0, p = 1, q = 0; for (let i = 0; i < 4; i++) c = (c << 8 | src[p++]) >>> 0;
  const bit = (t, i) => {
    const b = (r >>> 11) * t[i]; let v;
    if (c < b) { r = b; t[i] += 2048 - t[i] >> 5; v = 0; } else { r = r - b >>> 0; c = c - b >>> 0; t[i] -= t[i] >> 5; v = 1; }
    if (r < 0x1000000) { r = r << 8 >>> 0; c = (c << 8 | src[p++]) >>> 0; } return v;
  };
  const arbre = (t, base, n) => { let m = 1; for (let i = 0; i < n; i++) m = m << 1 | bit(t, base + m); return m - (1 << n); };
  const renverse = (t, base, n) => { let m = 1, s = 0; for (let i = 0; i < n; i++) { const b = bit(t, base + m); m = m << 1 | b; s |= b << i; } return s; };
  const direct = n => { let v = 0; while (n--) { r >>>= 1; const b = c >= r ? 1 : 0; if (b) c = c - r >>> 0; v = v << 1 | b; if (r < 0x1000000) { r = r << 8 >>> 0; c = (c << 8 | src[p++]) >>> 0; } } return v; };
  const lit = P(0x300 << 3), match = P(192), rep = P(12), r0 = P(12), r1 = P(12), r2 = P(12), r0l = P(192), slot = P(256), spec = P(128), align = P(16);
  const long = () => ({ c: P(2), b: P(128), m: P(128), h: P(256) }), LM = long(), LR = long();
  const longueur = (L, s) => !bit(L.c, 0) ? arbre(L.b, s << 3, 3) : !bit(L.c, 1) ? 8 + arbre(L.m, s << 3, 3) : 16 + arbre(L.h, 0, 8);
  let e = 0, a = 0, b = 0, d = 0, f = 0;
  while (q < taille) {
    const s = q & 3;
    if (!bit(match, e * 16 + s)) {
      const base = 0x300 * ((q ? o[q - 1] : 0) >> 5); let m = 1;
      if (e >= 7) { let x = o[q - a - 1]; do { const y = x >> 7 & 1; x <<= 1; const z = bit(lit, base + (1 + y << 8) + m); m = m << 1 | z; if (y !== z) break; } while (m < 256); }
      while (m < 256) m = m << 1 | bit(lit, base + m);
      o[q++] = m; e = e < 4 ? 0 : e < 10 ? e - 3 : e - 6; continue;
    }
    let n;
    if (bit(rep, e)) {
      if (!bit(r0, e)) { if (!bit(r0l, e * 16 + s)) { e = e < 7 ? 9 : 11; o[q] = o[q - a - 1]; q++; continue; } }
      else { let x; if (!bit(r1, e)) x = b; else { if (!bit(r2, e)) x = d; else { x = f; f = d; } d = b; } b = a; a = x; }
      n = longueur(LR, s); e = e < 7 ? 8 : 11;
    } else {
      f = d; d = b; b = a; n = longueur(LM, s); e = e < 7 ? 7 : 10;
      const t = arbre(slot, Math.min(n, 3) << 6, 6);
      if (t < 4) a = t; else { const k = (t >> 1) - 1; a = (2 | t & 1) << k; a += t < 14 ? renverse(spec, a - t, k) : (direct(k - 4) << 4 >>> 0) + renverse(align, 0, 4); }
    }
    n += 2; if (a >= q) erreur('CHD abîmé (LZMA)'); if (n > taille - q) n = taille - q;
    while (n--) { o[q] = o[q - a - 1]; q++; }
  }
  return o;
}

// ---------- FLAC (16 bits, stereo) : renvoie aussi le nombre d'octets lus ----------
function flac(src, taille) {
  const o = new Uint8Array(taille); let p = 0, q = 0;                   // p : position en bits
  const bits = n => { let v = 0; while (n) { const k = Math.min(n, 8 - (p & 7)); v = v * (1 << k) + ((src[p >> 3] | 0) >> 8 - (p & 7) - k & (1 << k) - 1); p += k; n -= k; } return v; };
  const signe = n => { const v = bits(n); return v >= 2 ** (n - 1) ? v - 2 ** n : v; };
  const unaire = () => { let n = 0; while (!bits(1)) { if (++n > 1e6) erreur('CHD abîmé (FLAC)'); } return n; };
  while (q < taille) {
    if (bits(14) !== 0x3FFE) erreur('CHD abîmé (FLAC)'); bits(2);
    const bs = bits(4), sr = bits(4), ch = bits(4); bits(4);
    let x = bits(8); if (x >= 0xC0) for (let k = 0x40; x & k; k >>= 1) bits(8);
    const n = bs === 1 ? 192 : bs < 6 ? 576 << bs - 2 : bs === 6 ? bits(8) + 1 : bs === 7 ? bits(16) + 1 : 256 << bs - 8;
    if (sr === 12) bits(8); else if (sr > 12) bits(16); bits(8);
    const C = [];
    for (let c = 0; c < 2; c++) {
      let bps = 16 + ((ch === 8 && c === 1) || (ch === 9 && c === 0) || (ch === 10 && c === 1) ? 1 : 0); bits(1);
      const type = bits(6), perdus = bits(1) ? unaire() + 1 : 0, s = new Float64Array(n); bps -= perdus;
      if (type === 0) s.fill(signe(bps)); else if (type === 1) for (let i = 0; i < n; i++) s[i] = signe(bps);
      else {
        const lpc = type >= 32, ordre = lpc ? type - 31 : type - 8; let co = [[], [1], [2, -1], [3, -3, 1], [4, -6, 4, -1]][ordre] || [], dec = 0;
        for (let i = 0; i < ordre; i++) s[i] = signe(bps);
        if (lpc) { const pr = bits(4) + 1; dec = signe(5); co = []; for (let i = 0; i < ordre; i++) co.push(signe(pr)); }
        const rice = bits(2) ? 5 : 4, po = bits(4); let i = ordre;
        for (let k = 0; k < 1 << po; k++) {
          const g = bits(rice), m = (n >> po) - (k ? 0 : ordre);
          if (g === (1 << rice) - 1) { const w = bits(5); for (let j = 0; j < m; j++) s[i++] = w ? signe(w) : 0; }
          else for (let j = 0; j < m; j++) { const v = unaire() * 2 ** g + bits(g); s[i++] = v % 2 ? -(v + 1) / 2 : v / 2; }
        }
        for (i = ordre; i < n; i++) { let v = 0; for (let j = 0; j < ordre; j++) v += co[j] * s[i - 1 - j]; s[i] += dec ? Math.floor(v / 2 ** dec) : v; }
      }
      if (perdus) for (let i = 0; i < n; i++) s[i] *= 2 ** perdus;
      C.push(s);
    }
    p = p + 7 & ~7; bits(16);
    for (let i = 0; i < n && q < taille; i++) {
      let g = C[0][i], d = C[1][i];
      if (ch === 8) d = g - d; else if (ch === 9) g += d; else if (ch === 10) { const m = g * 2 + (d & 1); g = (m + d) / 2; d = (m - d) / 2; }
      o[q++] = g >> 8; o[q++] = g; o[q++] = d >> 8; o[q++] = d;          // grand-boutiste, comme sur le CHD
    }
  }
  return [o, p >> 3];
}

// ---------- bits de la table ----------
class Lecteur {
  constructor(b) { this.b = b; this.p = 0; }
  lit(n) { let v = 0; while (n--) { v = v * 2 + ((this.b[this.p >> 3] | 0) >> 7 - (this.p & 7) & 1); this.p++; } return v; }
}
class Ecrivain {
  constructor() { this.o = []; this.a = 0; this.n = 0; }
  met(v, n) { while (n--) { this.a = this.a << 1 | Math.floor(v / 2 ** n) % 2; if (++this.n === 8) { this.o.push(this.a); this.a = this.n = 0; } } }
  fin() { while (this.n) this.met(0, 1); return Uint8Array.from(this.o); }
}
function arbreTable(L) {                          // 16 codes de 8 bits au plus -> fonction de lecture
  const l = []; while (l.length < 16) { let n = L.lit(4); if (n !== 1) { l.push(n); continue; } n = L.lit(4); if (n === 1) { l.push(1); continue; } for (let r = L.lit(4) + 3; r--;) l.push(n); }
  const h = new Array(34).fill(0); for (const x of l) h[x]++;
  let d = 0; for (let k = 32; k > 0; k--) { const s = d + h[k] >> 1; h[k] = d; d = s; }
  const code = new Map(); l.forEach((n, i) => { if (n) code.set(n * 256 + h[n]++, i); });
  return () => { let v = 0; for (let n = 1; n <= 8; n++) { v = v << 1 | L.lit(1); const s = code.get(n * 256 + v); if (s !== undefined) return s; } erreur('CHD abîmé (table)'); };
}

const vue = b => new DataView(b.buffer, b.byteOffset, b.byteLength), u48 = (v, p) => v.getUint16(p) * 2 ** 32 + v.getUint32(p + 2);
class Chd {
  static async ouvre(source) {
    const c = new Chd(); c.s = source; const t = await source.lit(0, 124), v = vue(t);
    if (String.fromCharCode(...t.subarray(0, 8)) !== 'MComprHD') erreur("Ce fichier n'est pas un CHD.");
    if (v.getUint32(12) !== 5) erreur('CHD trop ancien : reconvertis-le avec un chdman récent.');
    c.tete = t; c.codecs = [0, 1, 2, 3].map(i => String.fromCharCode(...t.subarray(16 + 4 * i, 20 + 4 * i)).replace(/\0/g, ''));
    c.logique = Number(v.getBigUint64(32)); const carte = Number(v.getBigUint64(40)); c.meta = Number(v.getBigUint64(48)); c.bloc = v.getUint32(56);
    if (v.getUint32(60) !== UNITE || c.bloc % UNITE) erreur("Ce CHD n'est pas celui d'un disque.");
    if (!c.codecs[0]) erreur('CHD non compressé : utilise plutôt un .bin.');
    if (t.subarray(104, 124).some(x => x)) erreur("Ce CHD dépend d'un autre CHD.");
    c.parBloc = c.bloc / UNITE; c.n = Math.ceil(c.logique / c.bloc); c.carte = carte; await c._table(); c.garde = new Map(); return c;
  }
  async _table() {
    const t = await this.s.lit(this.carte, 16), v = vue(t), taille = v.getUint32(0), premier = u48(v, 4); this.finCarte = this.carte + 16 + taille;
    const nl = t[12], ns = t[13], np = t[14], L = new Lecteur(await this.s.lit(this.carte + 16, taille)), un = arbreTable(L), type = new Uint8Array(this.n);
    for (let i = 0, der = 0, rep = 0; i < this.n; i++) {
      if (rep) { type[i] = der; rep--; continue; } const x = un();
      if (x === 7) { type[i] = der; rep = 2 + un(); } else if (x === 8) { type[i] = der; rep = 18 + un() * 16; rep += un(); } else type[i] = der = x;
    }
    this.type = type; this.ou = new Float64Array(this.n); this.long = new Uint32Array(this.n); this.crc = new Uint16Array(this.n);
    for (let i = 0, p = premier, soi = 0; i < this.n; i++) {
      let x = type[i]; this.ou[i] = p;
      if (x < 4) { p += this.long[i] = L.lit(nl); this.crc[i] = L.lit(16); }
      else if (x === 4) { p += this.long[i] = this.bloc; this.crc[i] = L.lit(16); }
      else if (x === 5) this.ou[i] = soi = L.lit(ns);
      else if (x === 9 || x === 10) { if (x === 10) soi++; type[i] = 5; this.ou[i] = soi; }
      else erreur("Ce CHD dépend d'un autre CHD.");
    }
  }
  async blocBrut(i) {                             // les octets d'un bloc : secteurs de 2352 + 96
    while (this.type[i] === 5) i = this.ou[i];
    if (this.garde.has(i)) return this.garde.get(i);
    const b = await this.s.lit(this.ou[i], this.long[i]), o = this.type[i] === 4 ? b.slice() : this._defait(this.codecs[this.type[i]], b);
    if (crc16(o) !== this.crc[i]) erreur('Ce CHD est abîmé (morceau ' + i + ').');
    if (this.garde.size > 63) this.garde.delete(this.garde.keys().next().value); this.garde.set(i, o); return o;
  }
  _defait(codec, b) {
    const n = this.parBloc, o = new Uint8Array(this.bloc); let base, reste, ne = 0;
    if (codec === 'cdfl') { const [x, lu] = flac(b, n * SECTEUR); base = x; reste = b.subarray(lu); }
    else if (codec === 'cdlz' || codec === 'cdzl') {
      ne = n + 7 >> 3; const k = this.bloc < 65536 ? 2 : 3; let l = 0; for (let i = 0; i < k; i++) l = l << 8 | b[ne + i];
      const x = b.subarray(ne + k, ne + k + l); base = codec === 'cdlz' ? lzma(x, n * SECTEUR) : gonfle(x, n * SECTEUR); reste = b.subarray(ne + k + l);
    } else erreur('Compression « ' + codec + ' » non gérée : convertis ce CHD en .bin avec chdman.');
    const sub = gonfle(reste, n * 96);
    for (let i = 0; i < n; i++) {
      const s = o.subarray(i * UNITE, i * UNITE + SECTEUR); s.set(base.subarray(i * SECTEUR, (i + 1) * SECTEUR)); o.set(sub.subarray(i * 96, (i + 1) * 96), i * UNITE + SECTEUR);
      if (ne && b[i >> 3] >> (i & 7) & 1) { s.set([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0]); ecc(s); }
    }
    return o;
  }
  async secteur(lba) { const b = await this.blocBrut(Math.floor(lba / this.parBloc)), p = lba % this.parBloc * UNITE; return b.slice(p, p + SECTEUR); }
  // Nouveau CHD : l'ancien, puis les blocs changes tels quels, puis la nouvelle table. Rien n'est recompresse.
  async retouche(secteurs, sha1Donnees) {
    const neufs = new Map();
    for (const [lba, s] of secteurs) { const i = Math.floor(lba / this.parBloc); if (!neufs.has(i)) neufs.set(i, (await this.blocBrut(i)).slice()); neufs.get(i).set(s, lba % this.parBloc * UNITE); }
    for (let i = 0; i < this.n; i++) if (this.type[i] === 5 && !neufs.has(i) && neufs.has(this.ou[i])) neufs.set(i, (await this.blocBrut(i)).slice());
    // la table suppose des blocs a la suite : on reecrit donc les morceaux dans l'ordre
    const E = new Ecrivain(), corps = [], max = Math.max(this.bloc, ...[...this.long].reduce((a, x) => [Math.max(a[0], x)], [0])), nl = Math.ceil(Math.log2(max + 1)), ns = Math.ceil(Math.log2(this.n + 1));
    for (let i = 0; i < 16; i++) E.met(4, 4);     // seize codes de 4 bits
    for (let i = 0; i < this.n; i++) E.met(neufs.has(i) ? 4 : this.type[i], 4);
    const debut = await this._debut(), brut = []; let p = debut;
    const copie = (de, a) => { const d = corps[corps.length - 1]; if (d && d.a === de) d.a = a; else corps.push({ de, a }); };
    for (let i = 0; i < this.n; i++) {
      const t = neufs.has(i) ? 4 : this.type[i], ligne = new Uint8Array(12), v = vue(ligne); ligne[0] = t;
      if (t === 5) { E.met(this.ou[i], ns); v.setUint16(4, Math.floor(this.ou[i] / 2 ** 32)); v.setUint32(6, this.ou[i]); brut.push(ligne); continue; }
      const n = neufs.get(i), l = n ? this.bloc : this.long[i], crc = n ? crc16(n) : this.crc[i];
      if (t < 4) E.met(l, nl); E.met(crc, 16); if (n) corps.push(n); else copie(this.ou[i], this.ou[i] + l);
      v.setUint8(1, l >> 16); v.setUint16(2, l & 65535); v.setUint16(4, Math.floor(p / 2 ** 32)); v.setUint32(6, p % 2 ** 32); v.setUint16(10, crc); brut.push(ligne); p += l;
    }
    const table = E.fin(), tc = new Uint8Array(16 + table.length), tv = vue(tc), tout = new Uint8Array(12 * this.n); brut.forEach((l, i) => tout.set(l, 12 * i));
    tv.setUint32(0, table.length); tv.setUint16(4, Math.floor(debut / 2 ** 32)); tv.setUint32(6, debut); tv.setUint16(10, crc16(tout)); tc[12] = nl; tc[13] = ns; tc[14] = 0; tc.set(table, 16);
    const { octets, empreintes } = await this._meta(debut), tete = this.tete.slice(), hv = vue(tete);
    hv.setBigUint64(40, BigInt(p)); if (this.meta) hv.setBigUint64(48, BigInt(124));
    if (sha1Donnees) {                            // empreintes du nouveau disque, pour que chdman puisse le verifier
      tete.set(sha1Donnees, 64); const m = new Uint8Array(20 + 24 * empreintes.length); m.set(sha1Donnees); empreintes.sort((a, b) => { for (let i = 0; i < 24; i++) if (a[i] !== b[i]) return a[i] - b[i]; return 0; }).forEach((e, i) => m.set(e, 20 + 24 * i));
      tete.set(new Uint8Array(await crypto.subtle.digest('SHA-1', m)), 84);
    }
    return [tete, octets, ...corps, tc];
  }
  async _metas() {
    const L = []; for (let p = this.meta; p;) { const t = await this.s.lit(p, 16), v = vue(t), l = v.getUint32(4) & 0xFFFFFF; L.push({ t, d: await this.s.lit(p + 16, l) }); p = Number(v.getBigUint64(8)); if (L.length > 200) erreur('CHD abîmé.'); }
    return L;
  }
  async _debut() { return 124 + (await this._metas()).reduce((a, m) => a + 16 + m.d.length, 0); }
  async _meta() {                                 // les fiches (pistes) sont reecrites juste apres l'en-tete
    const L = await this._metas(), o = new Uint8Array(L.reduce((a, m) => a + 16 + m.d.length, 0)), empreintes = []; let p = 0;
    for (const [i, m] of L.entries()) {
      const t = m.t.slice(), suite = p + 16 + m.d.length; vue(t).setBigUint64(8, BigInt(i < L.length - 1 ? 124 + suite : 0)); o.set(t, p); o.set(m.d, p + 16); p = suite;
      if (t[4] & 1) { const e = new Uint8Array(24); e.set(t.subarray(0, 4)); e.set(new Uint8Array(await crypto.subtle.digest('SHA-1', m.d)), 4); empreintes.push(e); }
    }
    return { octets: o, empreintes };
  }
}
racine.Chd = Chd; racine.Secteurs = { edc, ecc, gonfle, SECTEUR };
})(typeof window === 'undefined' ? globalThis : window);
