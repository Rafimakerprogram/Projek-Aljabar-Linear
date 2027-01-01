// ===== 1. ARITMETIKA PECAHAN EKSAK (BigInt) =====
const bigAbs = a => (a < 0n ? -a : a);
function bigGcd(a, b) {
  a = bigAbs(a); b = bigAbs(b);
  while (b !== 0n) { const t = a % b; a = b; b = t; }
  return a === 0n ? 1n : a;
}

class Fraction {
  constructor(num, den = 1n) {
    num = BigInt(num); den = BigInt(den);
    if (den === 0n) throw new Error('Pembagi tidak boleh nol.');
    if (den < 0n) { num = -num; den = -den; }
    if (num === 0n) { this.n = 0n; this.d = 1n; }
    else { const g = bigGcd(num, den); this.n = num / g; this.d = den / g; }
  }
  static parse(str) {
    const s = String(str).trim().replace(',', '.').replace(/\s+/g, '');
    if (!s) return new Fraction(0n, 1n);
    if (s.includes('/')) {
      const p = s.split('/');
      if (p.length !== 2 || !p[0] || !p[1]) throw new Error(`Pecahan tidak valid: "${str}"`);
      return Fraction.parseDec(p[0]).div(Fraction.parseDec(p[1]));
    }
    return Fraction.parseDec(s);
  }
  static parseDec(s) {
    if (!/^[+-]?(\d+(\.\d*)?|\.\d+)$/.test(s)) throw new Error(`Input bukan angka: "${s}"`);
    if (!s.includes('.')) return new Fraction(BigInt(s), 1n);
    const neg = s.startsWith('-'), [i, d] = s.replace(/^[+-]/, '').split('.');
    const num = BigInt((i || '0') + d);
    return new Fraction(neg ? -num : num, 10n ** BigInt(d.length));
  }
  isZero() { return this.n === 0n; }
  isOne() { return this.n === 1n && this.d === 1n; }
  isNeg() { return this.n < 0n; }
  clone() { return new Fraction(this.n, this.d); }
  neg() { return new Fraction(-this.n, this.d); }
  abs() { return new Fraction(bigAbs(this.n), this.d); }
  inv() { if (this.isZero()) throw new Error('Tidak bisa membalik 0.'); return new Fraction(this.d, this.n); }
  add(o) { return new Fraction(this.n * o.d + o.n * this.d, this.d * o.d); }
  mul(o) { return new Fraction(this.n * o.n, this.d * o.d); }
  div(o) { if (o.isZero()) throw new Error('Pembagian dengan nol.'); return new Fraction(this.n * o.d, this.d * o.n); }
  toNumber() { return Number(this.n) / Number(this.d); }
  toString(mode = 'fraction') {
    if (this.d === 1n) return this.n.toString();
    if (mode === 'decimal') {
      const v = this.toNumber();
      return Number.isInteger(v) ? String(v) : String(parseFloat(v.toFixed(3)));
    }
    return `${this.n}/${this.d}`;
  }
  toLatex() {
    if (this.d === 1n) return this.n.toString();
    return this.n < 0n ? `-\\frac{${-this.n}}{${this.d}}` : `\\frac{${this.n}}{${this.d}}`;
  }
}

// ===== 2. STATE & HELPER =====
const PRESETS = {
  unique: { rows: 3, cols: 4, augmented: true, values: [['1','1','2','9'],['2','4','-3','1'],['3','6','-5','0']] },
  infinite: { rows: 3, cols: 4, augmented: true, values: [['1','2','-1','3'],['2','4','1','9'],['3','6','0','12']] },
  nosolution: { rows: 3, cols: 4, augmented: true, values: [['1','-1','2','4'],['2','-2','4','8'],['1','-1','2','7']] },
  fraction: { rows: 3, cols: 3, augmented: false, values: [['2','1','-1'],['-3','-1','2'],['-2','1','2']] }
};

const state = {
  rows: 3, cols: 4, augmented: true, format: 'fraction', activeTab: 'auto',
  stepView: 'all', currentSlide: 0,
  rawValues: PRESETS.unique.values.map(r => [...r]),
  steps: [], finalMatrix: [], pivotCols: [], detResult: null, invResult: null,
  manualMatrix: [], manualHistory: []
};

const SUB = ['₀','₁','₂','₃','₄','₅','₆','₇','₈','₉'];
const subNum = n => String(n).split('').map(d => SUB[Number(d)]).join('');
const rowLabel = i => `B${subNum(i + 1)}`;
const varLabel = i => `x${subNum(i + 1)}`;
const cloneMatrix = M => M.map(r => r.map(v => v.clone()));
const escapeHtml = s => String(s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/"/g,'&quot;');
const fmtScalar = (f, m) => { const s = f.toString(m); return (f.isNeg() || s.includes('/')) ? `(${s})` : s; };
const fmtAdd = (t, s, k, m) => `${rowLabel(t)} ${k.isNeg() ? '−' : '+'} ${k.abs().isOne() ? '' : fmtScalar(k.abs(), m) + '·'}${rowLabel(s)} → ${rowLabel(t)}`;

// ===== 3. ALGORITMA OBE: MEBT, DETERMINAN, INVERS =====
function computeGaussJordan(M, isAug) {
  const m = M.length, n = M[0].length, A = cloneMatrix(M), steps = [], pivots = [];
  steps.push({ index: 0, phase: 'awal', notation: 'Matriks Awal', description: 'Kondisi awal sebelum OBE.', matrix: cloneMatrix(A), changedRows: [], pivotCell: null });
  const coeffCols = isAug ? Math.max(0, n - 1) : n;
  let pRow = 0;

  for (let col = 0; col < coeffCols && pRow < m; col++) {
    let found = -1;
    for (let r = pRow; r < m; r++) if (!A[r][col].isZero()) { found = r; break; }
    if (found === -1) continue;
    if (found !== pRow) {
      [A[pRow], A[found]] = [A[found], A[pRow]];
      steps.push({ index: steps.length, phase: 'maju', notation: `${rowLabel(pRow)} ↔ ${rowLabel(found)}`, description: `Tukar baris ${pRow + 1} dan ${found + 1}.`, matrix: cloneMatrix(A), changedRows: [pRow, found], pivotCell: { r: pRow, c: col } });
    }
    if (!A[pRow][col].isOne()) {
      const f = A[pRow][col].inv();
      for (let j = 0; j < n; j++) A[pRow][j] = A[pRow][j].mul(f);
      steps.push({ index: steps.length, phase: 'maju', notation: `${fmtScalar(f, state.format)}·${rowLabel(pRow)} → ${rowLabel(pRow)}`, description: `Bentuk 1 utama di (${pRow + 1},${col + 1}).`, matrix: cloneMatrix(A), changedRows: [pRow], pivotCell: { r: pRow, c: col } });
    }
    pivots.push({ r: pRow, c: col });
    for (let r = pRow + 1; r < m; r++) {
      if (A[r][col].isZero()) continue;
      const mult = A[r][col].neg();
      for (let j = 0; j < n; j++) A[r][j] = A[r][j].add(mult.mul(A[pRow][j]));
      steps.push({ index: steps.length, phase: 'maju', notation: fmtAdd(r, pRow, mult, state.format), description: `Nolkan elemen (${r + 1},${col + 1}).`, matrix: cloneMatrix(A), changedRows: [r], pivotCell: { r: pRow, c: col } });
    }
    pRow++;
  }

  for (let p = pivots.length - 1; p >= 0; p--) {
    const { r: pr, c: pc } = pivots[p];
    for (let r = pr - 1; r >= 0; r--) {
      if (A[r][pc].isZero()) continue;
      const mult = A[r][pc].neg();
      for (let j = 0; j < n; j++) A[r][j] = A[r][j].add(mult.mul(A[pr][j]));
      steps.push({ index: steps.length, phase: 'mundur', notation: fmtAdd(r, pr, mult, state.format), description: `Eliminasi mundur baris ${r + 1}, kolom ${pc + 1}.`, matrix: cloneMatrix(A), changedRows: [r], pivotCell: { r: pr, c: pc } });
    }
  }
  return { steps, finalMatrix: A, pivots };
}

function computeDeterminantOBE(M, isAug) {
  const m = M.length, n = M[0].length, isCoeff = isAug && n >= 2, cols = isCoeff ? n - 1 : n;
  if (m !== cols || m === 0) return { valid: false, rows: m, cols, isCoeff };
  const k = m, U = M.map(r => r.slice(0, k).map(v => v.clone())), steps = [];
  let swaps = 0, zeroPivot = false;
  steps.push({ index: 0, notation: isCoeff ? 'Matriks Koefisien A' : 'Matriks Awal A', badge: 'Mulai', badgeCls: 'bg-slate-200 text-slate-700', description: `Reduksi OBE matriks ${k}×${k} ke segitiga atas.`, matrix: cloneMatrix(U), changedRows: [], pivotCell: null });

  for (let col = 0; col < k; col++) {
    let found = -1;
    for (let r = col; r < k; r++) if (!U[r][col].isZero()) { found = r; break; }
    if (found === -1) {
      zeroPivot = true;
      steps.push({ index: steps.length, notation: `u${subNum(col+1)},${subNum(col+1)} = 0`, badge: 'det(A) = 0', badgeCls: 'bg-rose-100 text-rose-800', description: `Diagonal kolom ${col + 1} bernilai 0 sehingga det(A) = 0.`, matrix: cloneMatrix(U), changedRows: [col], pivotCell: { r: col, c: col } });
      break;
    }
    if (found !== col) {
      [U[col], U[found]] = [U[found], U[col]]; swaps++;
      steps.push({ index: steps.length, notation: `${rowLabel(col)} ↔ ${rowLabel(found)}`, badge: 'Tanda × (−1)', badgeCls: 'bg-amber-100 text-amber-800', description: `Tukar baris ${col + 1} & ${found + 1} membalik tanda determinan.`, matrix: cloneMatrix(U), changedRows: [col, found], pivotCell: { r: col, c: col } });
    }
    const pv = U[col][col].clone();
    for (let r = col + 1; r < k; r++) {
      if (U[r][col].isZero()) continue;
      const mult = U[r][col].neg().div(pv);
      for (let j = col; j < k; j++) U[r][j] = U[r][j].add(mult.mul(U[col][j]));
      steps.push({ index: steps.length, notation: fmtAdd(r, col, mult, state.format), badge: 'Tetap (× 1)', badgeCls: 'bg-emerald-100 text-emerald-800', description: `Nolkan elemen bawah diagonal (${r + 1},${col + 1}).`, matrix: cloneMatrix(U), changedRows: [r], pivotCell: { r: col, c: col } });
    }
  }
  const diagonal = Array.from({ length: k }, (_, i) => U[i][i].clone());
  let det = zeroPivot ? new Fraction(0n) : diagonal.reduce((acc, d) => acc.mul(d), new Fraction(swaps % 2 ? -1n : 1n));
  return { valid: true, size: k, isCoeff, upperMatrix: U, diagonal, swaps, det, steps };
}

function computeInverseOBE(M, isAug) {
  const m = M.length, n = M[0].length, isCoeff = isAug && n >= 2, cols = isCoeff ? n - 1 : n;
  if (m !== cols || m === 0) return { valid: false, reason: 'nonsquare', rows: m, cols, isCoeff };
  const k = m;
  const Aug = Array.from({ length: k }, (_, r) => [
    ...M[r].slice(0, k).map(v => v.clone()),
    ...Array.from({ length: k }, (_, c) => new Fraction(r === c ? 1n : 0n))
  ]);
  const steps = [{ index: 0, notation: '[A | I]', description: `Membentuk matriks gandeng [A | I] berukuran ${k}×${2 * k}.`, matrix: cloneMatrix(Aug), changedRows: [], pivotCell: null }];

  for (let col = 0; col < k; col++) {
    let found = -1;
    for (let r = col; r < k; r++) if (!Aug[r][col].isZero()) { found = r; break; }
    if (found === -1) return { valid: false, reason: 'singular', size: k, isCoeff };
    if (found !== col) {
      [Aug[col], Aug[found]] = [Aug[found], Aug[col]];
      steps.push({ index: steps.length, notation: `${rowLabel(col)} ↔ ${rowLabel(found)}`, description: `Tukar baris ${col + 1} dan ${found + 1}.`, matrix: cloneMatrix(Aug), changedRows: [col, found], pivotCell: { r: col, c: col } });
    }
    if (!Aug[col][col].isOne()) {
      const f = Aug[col][col].inv();
      for (let j = 0; j < 2 * k; j++) Aug[col][j] = Aug[col][j].mul(f);
      steps.push({ index: steps.length, notation: `${fmtScalar(f, state.format)}·${rowLabel(col)} → ${rowLabel(col)}`, description: `Bentuk 1 utama di (${col + 1},${col + 1}).`, matrix: cloneMatrix(Aug), changedRows: [col], pivotCell: { r: col, c: col } });
    }
    for (let r = col + 1; r < k; r++) {
      if (Aug[r][col].isZero()) continue;
      const mult = Aug[r][col].neg();
      for (let j = 0; j < 2 * k; j++) Aug[r][j] = Aug[r][j].add(mult.mul(Aug[col][j]));
      steps.push({ index: steps.length, notation: fmtAdd(r, col, mult, state.format), description: `Nolkan elemen bawah pivot (${r + 1},${col + 1}).`, matrix: cloneMatrix(Aug), changedRows: [r], pivotCell: { r: col, c: col } });
    }
  }
  for (let col = k - 1; col >= 0; col--) {
    for (let r = col - 1; r >= 0; r--) {
      if (Aug[r][col].isZero()) continue;
      const mult = Aug[r][col].neg();
      for (let j = 0; j < 2 * k; j++) Aug[r][j] = Aug[r][j].add(mult.mul(Aug[col][j]));
      steps.push({ index: steps.length, notation: fmtAdd(r, col, mult, state.format), description: `Eliminasi mundur baris ${r + 1}, kolom ${col + 1}.`, matrix: cloneMatrix(Aug), changedRows: [r], pivotCell: { r: col, c: col } });
    }
  }
  return { valid: true, size: k, isCoeff, inverseMatrix: Aug.map(r => r.slice(k).map(v => v.clone())), steps };
}

// ===== 4. ANALISIS MEBT & SPL =====
function analyzeRref(M, isAug) {
  const m = M.length, n = M[0].length, lim = isAug ? Math.max(0, n - 1) : n;
  let zeroSeen = false, zeroBottom = true, leadOne = true, stair = true, cleanCol = true, lastC = -1;
  const pivots = [];
  for (let r = 0; r < m; r++) {
    let lc = -1;
    for (let c = 0; c < lim; c++) if (!M[r][c].isZero()) { lc = c; break; }
    if (lc === -1) { if (!(isAug && !M[r][n - 1].isZero())) zeroSeen = true; else if (zeroSeen) zeroBottom = false; }
    else {
      if (zeroSeen) zeroBottom = false;
      if (!M[r][lc].isOne()) leadOne = false;
      if (lc <= lastC) stair = false;
      lastC = lc; pivots.push({ r, c: lc });
    }
  }
  for (const { r: pr, c: pc } of pivots) for (let r = 0; r < m; r++) if (r !== pr && !M[r][pc].isZero()) cleanCol = false;
  const isREF = zeroBottom && leadOne && stair;
  return {
    isREF, isRREF: isREF && cleanCol, pivots,
    checks: [
      { ok: zeroBottom, label: 'Baris nol (jika ada) berada di bagian paling bawah.' },
      { ok: leadOne, label: 'Elemen tak nol pertama setiap baris bernilai 1 (1 utama).' },
      { ok: stair, label: 'Posisi 1 utama baris bawah selalu lebih ke kanan.' },
      { ok: cleanCol, label: 'Kolom yang memuat 1 utama bernilai 0 di posisi lainnya.' }
    ]
  };
}

function analyzeSpl(M, pivots, isAug) {
  const m = M.length, n = M[0].length;
  if (!isAug || n < 2) return { badge: 'Bentuk MEBT', cls: 'bg-emerald-100 text-emerald-800', summary: `Matriks direduksi ke MEBT dengan rank = ${pivots.length}.`, lines: [] };
  const nv = n - 1;
  for (let r = 0; r < m; r++) {
    if (M[r].slice(0, nv).every(v => v.isZero()) && !M[r][nv].isZero()) {
      return { badge: 'Tidak Ada Solusi', cls: 'bg-rose-100 text-rose-800', summary: `Sistem tidak konsisten (kontradiksi di baris ${r + 1}).`, lines: [`Baris ${r + 1}: 0 = ${M[r][nv].toString(state.format)}`] };
    }
  }
  const pSet = new Set(pivots.map(p => p.c)), free = [];
  for (let c = 0; c < nv; c++) if (!pSet.has(c)) free.push(c);
  if (!free.length) {
    return { badge: 'Solusi Tunggal', cls: 'bg-emerald-100 text-emerald-800', summary: `Sistem memiliki solusi tunggal (${nv} variabel pivot).`, lines: pivots.map(({ r, c }) => `${varLabel(c)} = ${M[r][nv].toString(state.format)}`) };
  }
  const pName = {}; free.forEach((c, i) => pName[c] = free.length === 1 ? 't' : `t${subNum(i + 1)}`);
  const lines = [];
  for (let c = 0; c < nv; c++) {
    if (free.includes(c)) lines.push(`${varLabel(c)} = ${pName[c]}  (variabel bebas, ${pName[c]} ∈ ℝ)`);
    else {
      const p = pivots.find(x => x.c === c), rhs = M[p.r][nv];
      let expr = rhs.isZero() ? '' : rhs.toString(state.format);
      for (const fc of free) {
        const cf = M[p.r][fc].neg(); if (cf.isZero()) continue;
        const mag = cf.abs().isOne() ? pName[fc] : `${cf.abs().toString(state.format)}${pName[fc]}`;
        expr = !expr ? (cf.isNeg() ? `−${mag}` : mag) : `${expr} ${cf.isNeg() ? '−' : '+'} ${mag}`;
      }
      lines.push(`${varLabel(c)} = ${expr || '0'}`);
    }
  }
  return { badge: 'Solusi Tak Hingga', cls: 'bg-amber-100 text-amber-800', summary: `Sistem konsisten dengan ${free.length} variabel bebas:`, lines };
}

// ===== 5. RENDER UI =====
function renderInputGrid() {
  document.getElementById('rows-display').textContent = state.rows;
  document.getElementById('cols-display').textContent = state.cols;
  document.getElementById('toggle-augmented').checked = state.augmented;
  while (state.rawValues.length < state.rows) state.rawValues.push(Array(state.cols).fill('0'));
  state.rawValues = state.rawValues.slice(0, state.rows).map(r => { const c = r.slice(0, state.cols); while (c.length < state.cols) c.push('0'); return c; });

  let html = '';
  if (state.augmented && state.cols >= 2) {
    html += `<div class="flex justify-center mb-1.5 pl-9 pr-3"><div class="grid gap-2" style="grid-template-columns:repeat(${state.cols},minmax(52px,66px))">`;
    for (let c = 0; c < state.cols; c++) html += `<div class="text-center text-[11px] font-semibold font-mono-math ${c === state.cols - 1 ? 'text-indigo-600 pl-2' : 'text-slate-400'}">${c === state.cols - 1 ? 'b' : varLabel(c)}</div>`;
    html += `</div></div>`;
  }
  html += `<div class="flex items-center gap-2"><div class="flex flex-col gap-2 py-2">`;
  for (let r = 0; r < state.rows; r++) html += `<div class="h-10 flex items-center justify-end pr-1 text-xs font-mono-math text-slate-400">${rowLabel(r)}</div>`;
  html += `</div><div class="matrix-bracket"><div class="grid gap-2" style="grid-template-columns:repeat(${state.cols},minmax(52px,66px))">`;
  for (let r = 0; r < state.rows; r++) for (let c = 0; c < state.cols; c++) {
    const aug = state.augmented && state.cols >= 2 && c === state.cols - 1;
    html += `<div class="${aug ? 'aug-divider' : ''}"><input type="text" data-r="${r}" data-c="${c}" value="${escapeHtml(state.rawValues[r][c])}" class="cell-input w-full h-10 text-center text-sm font-mono-math rounded-lg border ${aug ? 'border-indigo-200 bg-indigo-50/40 text-indigo-900' : 'border-slate-200 bg-slate-50'}" /></div>`;
  }
  html += `</div></div></div>`;
  const wrap = document.getElementById('input-matrix-wrapper');
  wrap.innerHTML = html;
  wrap.querySelectorAll('input.cell-input').forEach(inp => {
    inp.addEventListener('input', e => { state.rawValues[+e.target.dataset.r][+e.target.dataset.c] = e.target.value; });
    inp.addEventListener('keydown', e => { if (e.key === 'Enter') { e.preventDefault(); runCalculation(true); } });
  });
}

function renderMatrixHtml(M, opt = {}) {
  const { changedRows = [], pivotCell = null, allPivots = [], highlightDiag = false, augmented = state.augmented, splitCol = null } = opt;
  const m = M.length, n = M[0].length, ch = new Set(changedRows), pv = new Set(allPivots.map(p => `${p.r},${p.c}`));
  let html = `<div class="inline-flex items-center gap-2"><div class="flex flex-col gap-1.5 py-2">`;
  for (let r = 0; r < m; r++) html += `<div class="h-8 flex items-center justify-end pr-1 text-[11px] font-mono-math ${ch.has(r) ? 'text-amber-600 font-bold' : 'text-slate-400'}">${rowLabel(r)}</div>`;
  html += `</div><div class="matrix-bracket"><div class="flex flex-col gap-1.5">`;
  for (let r = 0; r < m; r++) {
    html += `<div class="flex items-center gap-1.5 px-1.5 py-0.5 rounded-lg ${ch.has(r) ? 'bg-amber-50 ring-1 ring-amber-200' : ''}">`;
    for (let c = 0; c < n; c++) {
      const aug = splitCol !== null ? c === splitCol : (augmented && n >= 2 && c === n - 1);
      let cls = M[r][c].isZero() ? 'text-slate-400' : 'text-slate-800 font-medium';
      if (highlightDiag && r === c) cls = 'bg-violet-100 text-violet-800 font-bold ring-1 ring-violet-400';
      else if ((pivotCell && pivotCell.r === r && pivotCell.c === c) || pv.has(`${r},${c}`)) cls = 'bg-emerald-100 text-emerald-800 font-bold ring-1 ring-emerald-400';
      html += `<div class="${aug ? 'aug-divider' : ''}"><div class="min-w-[44px] px-2 h-8 flex items-center justify-center rounded-md text-xs sm:text-sm font-mono-math ${cls}">${escapeHtml(M[r][c].toString(state.format))}</div></div>`;
    }
    html += `</div>`;
  }
  return html + `</div></div></div>`;
}

function renderAuto() {
  const m = state.finalMatrix.length, n = state.finalMatrix[0].length, ops = Math.max(0, state.steps.length - 1);
  document.getElementById('kpi-rank').textContent = `${m}×${n} | Rank ${state.pivotCols.length}`;
  document.getElementById('kpi-steps').textContent = `${ops} Langkah`;
  document.getElementById('kpi-pivots').textContent = state.pivotCols.length ? state.pivotCols.map(p => `K${p.c + 1}`).join(', ') : 'Tidak ada';
  const sol = analyzeSpl(state.finalMatrix, state.pivotCols, state.augmented);
  document.getElementById('kpi-status').textContent = sol.badge;
  const dq = document.getElementById('kpi-det-quick'), dqs = document.getElementById('kpi-det-quick-sub');
  if (state.detResult && state.detResult.valid) {
    dq.textContent = state.detResult.det.toString(state.format);
    dqs.textContent = state.detResult.det.isZero() ? 'Singular' : `Non-singular (${state.detResult.size}×${state.detResult.size})`;
  } else { dq.textContent = 'N/A'; dqs.textContent = 'Khusus persegi'; }

  document.getElementById('final-mebt-matrix').innerHTML = renderMatrixHtml(state.finalMatrix, { allPivots: state.pivotCols });
  document.getElementById('solution-box').innerHTML = `
    <div class="flex items-center justify-between"><h3 class="text-xs font-semibold uppercase text-slate-500">Interpretasi</h3><span class="px-2.5 py-0.5 rounded-full text-xs font-semibold ${sol.cls}">${sol.badge}</span></div>
    <p class="text-xs sm:text-sm text-slate-700">${escapeHtml(sol.summary)}</p>
    ${sol.lines.length ? `<div class="p-3 rounded-lg bg-slate-50 border border-slate-200 font-mono-math text-xs sm:text-sm space-y-1">${sol.lines.map(l => `<div>${escapeHtml(l)}</div>`).join('')}</div>` : ''}`;
  document.getElementById('rref-checklist-auto').innerHTML = analyzeRref(state.finalMatrix, state.augmented).checks.map(c => `<li class="flex gap-2"><span class="${c.ok ? 'text-emerald-600' : 'text-rose-500'}">${c.ok ? '✓' : '✗'}</span><span>${c.label}</span></li>`).join('');
  renderSteps();
}

function renderSteps() {
  const box = document.getElementById('steps-container'), bar = document.getElementById('slide-controls');
  const card = s => {
    const last = s.index === state.steps.length - 1;
    return `<article class="rounded-xl border ${last ? 'border-emerald-300 bg-emerald-50/20' : 'border-slate-200 bg-white'} p-4 space-y-2.5">
      <div class="flex flex-wrap justify-between gap-2">
        <span class="px-2 py-0.5 rounded-md bg-slate-900 text-white text-xs font-mono-math">Langkah ${s.index}</span>
        <span class="px-3 py-1 rounded-lg bg-slate-100 border border-slate-200 font-mono-math text-xs sm:text-sm font-semibold text-indigo-800">${escapeHtml(s.notation)}</span>
      </div>
      <p class="text-xs sm:text-sm text-slate-600">${escapeHtml(s.description)}</p>
      <div class="overflow-x-auto">${renderMatrixHtml(s.matrix, { changedRows: s.changedRows, pivotCell: s.pivotCell, allPivots: last ? state.pivotCols : [] })}</div>
    </article>`;
  };
  if (state.stepView === 'all') { bar.classList.add('hidden'); box.innerHTML = state.steps.map(card).join(''); }
  else {
    bar.classList.remove('hidden');
    state.currentSlide = Math.max(0, Math.min(state.currentSlide, state.steps.length - 1));
    box.innerHTML = card(state.steps[state.currentSlide]);
    document.getElementById('slide-counter').textContent = `Langkah ${state.currentSlide} / ${state.steps.length - 1}`;
    document.getElementById('btn-step-first').disabled = document.getElementById('btn-step-prev').disabled = state.currentSlide === 0;
    document.getElementById('btn-step-next').disabled = document.getElementById('btn-step-last').disabled = state.currentSlide === state.steps.length - 1;
  }
}

function renderDet() {
  const res = state.detResult, ns = document.getElementById('det-nonsquare-card'), vc = document.getElementById('det-valid-content');
  if (!res || !res.valid) {
    ns.classList.remove('hidden'); vc.classList.add('hidden');
    document.getElementById('det-nonsquare-msg').textContent = `Matriks berukuran ${res ? `${res.rows}×${res.cols}` : `${state.rows}×${state.cols}`} (tidak persegi).`;
    return;
  }
  ns.classList.add('hidden'); vc.classList.remove('hidden');
  const dStr = res.det.toString(state.format), sing = res.det.isZero();
  document.getElementById('det-kpi-value').textContent = dStr;
  document.getElementById('det-kpi-singular').textContent = sing ? 'Singular' : 'Non-Singular';
  document.getElementById('det-kpi-swaps').textContent = `${res.swaps} kali`;
  document.getElementById('det-kpi-steps').textContent = `${Math.max(0, res.steps.length - 1)} Langkah`;
  document.getElementById('det-upper-matrix').innerHTML = renderMatrixHtml(res.upperMatrix, { highlightDiag: true, augmented: false });
  const terms = res.diagonal.map(d => fmtScalar(d, state.format)).join(' × ');
  document.getElementById('det-formula-box').innerHTML = `<div class="p-3 rounded-lg bg-violet-50 border border-violet-200 font-mono-math text-xs sm:text-sm">det(A) = ${res.swaps ? `(−1)^${res.swaps} × ` : ''}${terms} = <strong class="text-violet-700">${escapeHtml(dStr)}</strong></div>`;
  document.getElementById('det-steps-container').innerHTML = res.steps.map((s, i) => `
    <article class="rounded-xl border ${i === res.steps.length - 1 ? 'border-violet-300 bg-violet-50/20' : 'border-slate-200 bg-white'} p-4 space-y-2.5">
      <div class="flex flex-wrap justify-between gap-2">
        <div class="flex items-center gap-2"><span class="px-2 py-0.5 rounded-md bg-slate-900 text-white text-xs font-mono-math">Langkah ${s.index}</span><span class="px-2 py-0.5 rounded-md text-[11px] font-semibold ${s.badgeCls}">${s.badge}</span></div>
        <span class="px-3 py-1 rounded-lg bg-slate-100 border border-slate-200 font-mono-math text-xs font-semibold text-indigo-800">${escapeHtml(s.notation)}</span>
      </div>
      <p class="text-xs sm:text-sm text-slate-600">${escapeHtml(s.description)}</p>
      <div class="overflow-x-auto">${renderMatrixHtml(s.matrix, { changedRows: s.changedRows, pivotCell: s.pivotCell, highlightDiag: i === res.steps.length - 1, augmented: false })}</div>
    </article>`).join('');
}

function renderInv() {
  const res = state.invResult, ec = document.getElementById('inv-error-card'), vc = document.getElementById('inv-valid-content'), sq = document.getElementById('btn-inv-make-square');
  if (!res || !res.valid) {
    ec.classList.remove('hidden'); vc.classList.add('hidden');
    if (res && res.reason === 'singular') {
      document.getElementById('inv-error-title').textContent = 'Matriks Singular (Tidak Memiliki Invers)';
      document.getElementById('inv-error-msg').textContent = `Matriks ${res.size}×${res.size} memiliki det(A) = 0 sehingga tidak dapat dibalik.`;
      sq.classList.add('hidden');
    } else {
      document.getElementById('inv-error-title').textContent = 'Matriks Harus Berbentuk Persegi';
      document.getElementById('inv-error-msg').textContent = 'Invers hanya terdefinisi untuk matriks persegi (m = n).';
      sq.classList.remove('hidden');
    }
    return;
  }
  ec.classList.add('hidden'); vc.classList.remove('hidden');
  document.getElementById('inv-caption').textContent = `Matriks Invers A⁻¹ (${res.size}×${res.size})`;
  document.getElementById('inv-result-matrix').innerHTML = renderMatrixHtml(res.inverseMatrix, { augmented: false });
  document.getElementById('inv-steps-container').innerHTML = res.steps.map((s, i) => `
    <article class="rounded-xl border ${i === res.steps.length - 1 ? 'border-sky-300 bg-sky-50/20' : 'border-slate-200 bg-white'} p-4 space-y-2.5">
      <div class="flex flex-wrap justify-between gap-2">
        <span class="px-2 py-0.5 rounded-md bg-slate-900 text-white text-xs font-mono-math">Langkah ${s.index}</span>
        <span class="px-3 py-1 rounded-lg bg-slate-100 border border-slate-200 font-mono-math text-xs font-semibold text-indigo-800">${escapeHtml(s.notation)}</span>
      </div>
      <p class="text-xs sm:text-sm text-slate-600">${escapeHtml(s.description)}</p>
      <div class="overflow-x-auto">${renderMatrixHtml(s.matrix, { changedRows: s.changedRows, pivotCell: s.pivotCell, splitCol: res.size })}</div>
    </article>`).join('');
}

// ===== 6. LATIHAN OBE MANUAL =====
function syncManual() {
  const p = parseInput(); if (!p) return;
  state.manualMatrix = cloneMatrix(p); state.manualHistory = [];
  ['op-swap-r1','op-swap-r2','op-scale-r','op-add-target','op-add-source'].forEach(id => {
    const sel = document.getElementById(id); sel.innerHTML = '';
    for (let r = 0; r < state.manualMatrix.length; r++) sel.innerHTML += `<option value="${r}">Baris ${r + 1} (${rowLabel(r)})</option>`;
    if ((id === 'op-swap-r2' || id === 'op-add-target') && state.manualMatrix.length > 1) sel.value = '1';
  });
  renderManual();
}

function renderManual() {
  if (!state.manualMatrix.length) return;
  const cr = analyzeRref(state.manualMatrix, state.augmented);
  document.getElementById('manual-matrix-display').innerHTML = renderMatrixHtml(state.manualMatrix, { allPivots: cr.isRREF ? cr.pivots : [] });
  const b = document.getElementById('manual-status-badge');
  b.textContent = cr.isRREF ? '★ Sudah MEBT!' : cr.isREF ? '✓ Sudah MEB' : 'Belum MEB';
  b.className = `mb-3 px-2.5 py-0.5 rounded-full text-[11px] font-semibold ${cr.isRREF ? 'bg-emerald-100 text-emerald-800' : cr.isREF ? 'bg-sky-100 text-sky-800' : 'bg-slate-200 text-slate-700'}`;
  document.getElementById('manual-rref-checklist').innerHTML = cr.checks.map(c => `<li class="flex gap-2 ${c.ok ? 'text-emerald-700' : 'text-slate-500'}"><span>${c.ok ? '✓' : '○'}</span><span>${c.label}</span></li>`).join('');
  document.getElementById('manual-undo').disabled = !state.manualHistory.length;
  document.getElementById('manual-history-count').textContent = `${state.manualHistory.length} langkah`;
  document.getElementById('manual-history-list').innerHTML = state.manualHistory.length
    ? state.manualHistory.map((h, i) => `<div class="flex justify-between px-2.5 py-1.5 rounded-lg bg-white border border-slate-200"><span class="font-mono-math text-slate-400">#${i + 1}</span><span class="font-mono-math font-semibold text-indigo-700">${escapeHtml(h.notation)}</span></div>`).join('')
    : '<p class="text-slate-400 italic">Belum ada operasi.</p>';
}

// ===== 7. CONTROLLER & EVENTS =====
function parseInput() {
  const err = document.getElementById('input-error-banner'); err.classList.add('hidden');
  try { return Array.from({ length: state.rows }, (_, r) => Array.from({ length: state.cols }, (_, c) => Fraction.parse(state.rawValues[r][c]))); }
  catch (e) { err.textContent = e.message; err.classList.remove('hidden'); return null; }
}

function runCalculation(resetSlide = false) {
  const p = parseInput(); if (!p) return;
  const gj = computeGaussJordan(p, state.augmented);
  state.steps = gj.steps; state.finalMatrix = gj.finalMatrix; state.pivotCols = gj.pivots;
  state.detResult = computeDeterminantOBE(p, state.augmented);
  state.invResult = computeInverseOBE(p, state.augmented);
  if (resetSlide) state.currentSlide = 0;
  renderAuto(); renderDet(); renderInv();
  if (!state.manualHistory.length || state.manualMatrix.length !== state.rows || state.manualMatrix[0].length !== state.cols) syncManual();
}

function toast(msg) {
  const el = document.createElement('div');
  el.className = 'toast-enter px-4 py-2.5 rounded-xl bg-slate-900 text-white text-xs sm:text-sm shadow-lg';
  el.textContent = msg;
  document.getElementById('toast-container').appendChild(el);
  setTimeout(() => el.remove(), 2400);
}

function copyLatex(txt, msg) {
  const ok = () => toast(msg);
  if (navigator.clipboard) navigator.clipboard.writeText(txt).then(ok).catch(() => {});
  else { const ta = document.createElement('textarea'); ta.value = txt; document.body.appendChild(ta); ta.select(); document.execCommand('copy'); ta.remove(); ok(); }
}

function bindEvents() {
  const tabs = { auto: 'panel-auto', det: 'panel-det', inv: 'panel-inv', manual: 'panel-manual' };
  const act = 'tab-btn px-2.5 sm:px-3 py-1.5 text-xs sm:text-sm font-medium rounded-lg transition bg-white text-indigo-700 shadow-sm flex items-center gap-1.5';
  const inact = 'tab-btn px-2.5 sm:px-3 py-1.5 text-xs sm:text-sm font-medium rounded-lg transition text-slate-600 hover:text-slate-900 flex items-center gap-1.5';
  Object.keys(tabs).forEach(k => document.getElementById(`tab-${k}`).addEventListener('click', () => {
    state.activeTab = k;
    Object.keys(tabs).forEach(t => {
      document.getElementById(`tab-${t}`).className = t === k ? act : inact;
      document.getElementById(tabs[t]).classList.toggle('hidden', t !== k);
    });
  }));

  const adj = (prop, delta) => () => { const v = state[prop] + delta; if (v >= 1 && v <= 8) { state[prop] = v; renderInputGrid(); runCalculation(true); } };
  document.getElementById('btn-rows-dec').addEventListener('click', adj('rows', -1));
  document.getElementById('btn-rows-inc').addEventListener('click', adj('rows', 1));
  document.getElementById('btn-cols-dec').addEventListener('click', adj('cols', -1));
  document.getElementById('btn-cols-inc').addEventListener('click', adj('cols', 1));

  document.getElementById('toggle-augmented').addEventListener('change', e => { state.augmented = e.target.checked; renderInputGrid(); runCalculation(); renderManual(); });
  document.getElementById('fmt-fraction').addEventListener('click', () => { state.format = 'fraction'; document.getElementById('fmt-fraction').className = 'px-2.5 py-1 text-xs font-medium rounded-md bg-white text-indigo-700 shadow-sm'; document.getElementById('fmt-decimal').className = 'px-2.5 py-1 text-xs font-medium rounded-md text-slate-600'; runCalculation(); renderManual(); });
  document.getElementById('fmt-decimal').addEventListener('click', () => { state.format = 'decimal'; document.getElementById('fmt-decimal').className = 'px-2.5 py-1 text-xs font-medium rounded-md bg-white text-indigo-700 shadow-sm'; document.getElementById('fmt-fraction').className = 'px-2.5 py-1 text-xs font-medium rounded-md text-slate-600'; runCalculation(); renderManual(); });

  document.querySelectorAll('.preset-btn').forEach(b => b.addEventListener('click', () => {
    const p = PRESETS[b.dataset.preset];
    Object.assign(state, { rows: p.rows, cols: p.cols, augmented: p.augmented, rawValues: p.values.map(r => [...r]), manualHistory: [] });
    renderInputGrid(); runCalculation(true); syncManual();
  }));
  document.getElementById('btn-random').addEventListener('click', () => { state.rawValues = Array.from({ length: state.rows }, () => Array.from({ length: state.cols }, () => String(Math.floor(Math.random() * 11) - 4))); state.manualHistory = []; renderInputGrid(); runCalculation(true); syncManual(); });
  document.getElementById('btn-clear').addEventListener('click', () => { state.rawValues = Array.from({ length: state.rows }, () => Array(state.cols).fill('0')); state.manualHistory = []; renderInputGrid(); runCalculation(true); syncManual(); });
  document.getElementById('btn-calculate').addEventListener('click', () => { state.manualHistory = []; runCalculation(true); syncManual(); toast('Berhasil dihitung!'); });

  const makeSquare = () => { state.cols = state.augmented ? Math.min(8, state.rows + 1) : state.rows; if (state.augmented && state.cols - 1 !== state.rows) state.rows = state.cols - 1; state.manualHistory = []; renderInputGrid(); runCalculation(true); syncManual(); };
  document.getElementById('btn-make-square').addEventListener('click', makeSquare);
  document.getElementById('btn-inv-make-square').addEventListener('click', makeSquare);

  document.getElementById('btn-copy-latex').addEventListener('click', () => copyLatex(`\\begin{bmatrix}\n  ${state.finalMatrix.map(r => r.map(v => v.toLatex()).join(' & ')).join(' \\\\\n  ')}\n\\end{bmatrix}`, 'LaTeX MEBT disalin!'));
  document.getElementById('btn-copy-det-latex').addEventListener('click', () => { const r = state.detResult; if (r?.valid) copyLatex(`\\det(A) = ${r.det.toLatex()}`, 'LaTeX Determinan disalin!'); });
  document.getElementById('btn-copy-inv-latex').addEventListener('click', () => { const r = state.invResult; if (r?.valid) copyLatex(`A^{-1} = \\begin{bmatrix}\n  ${r.inverseMatrix.map(row => row.map(v => v.toLatex()).join(' & ')).join(' \\\\\n  ')}\n\\end{bmatrix}`, 'LaTeX Invers disalin!'); });

  document.getElementById('view-all-steps').addEventListener('click', () => { state.stepView = 'all'; renderSteps(); });
  document.getElementById('view-slide-steps').addEventListener('click', () => { state.stepView = 'slide'; renderSteps(); });
  document.getElementById('btn-step-first').addEventListener('click', () => { state.currentSlide = 0; renderSteps(); });
  document.getElementById('btn-step-prev').addEventListener('click', () => { if (state.currentSlide > 0) { state.currentSlide--; renderSteps(); } });
  document.getElementById('btn-step-next').addEventListener('click', () => { if (state.currentSlide < state.steps.length - 1) { state.currentSlide++; renderSteps(); } });
  document.getElementById('btn-step-last').addEventListener('click', () => { state.currentSlide = state.steps.length - 1; renderSteps(); });

  const mErr = m => { const b = document.getElementById('manual-error-box'); b.textContent = m || ''; b.classList.toggle('hidden', !m); };
  document.getElementById('btn-op-swap').addEventListener('click', () => {
    mErr(''); const r1 = +document.getElementById('op-swap-r1').value, r2 = +document.getElementById('op-swap-r2').value;
    if (r1 === r2) return mErr('Pilih dua baris berbeda.');
    state.manualHistory.push({ prev: cloneMatrix(state.manualMatrix), notation: `${rowLabel(r1)} ↔ ${rowLabel(r2)}` });
    [state.manualMatrix[r1], state.manualMatrix[r2]] = [state.manualMatrix[r2], state.manualMatrix[r1]]; renderManual();
  });
  document.getElementById('btn-op-scale').addEventListener('click', () => {
    mErr(''); const r = +document.getElementById('op-scale-r').value;
    try {
      const k = Fraction.parse(document.getElementById('op-scale-k').value);
      if (k.isZero()) return mErr('Skalar k tidak boleh 0.');
      state.manualHistory.push({ prev: cloneMatrix(state.manualMatrix), notation: `${fmtScalar(k, state.format)}·${rowLabel(r)} → ${rowLabel(r)}` });
      state.manualMatrix[r] = state.manualMatrix[r].map(v => v.mul(k)); renderManual();
    } catch (e) { mErr(e.message); }
  });
  document.getElementById('btn-op-add').addEventListener('click', () => {
    mErr(''); const t = +document.getElementById('op-add-target').value, s = +document.getElementById('op-add-source').value;
    if (t === s) return mErr('Baris target dan sumber harus berbeda.');
    try {
      const k = Fraction.parse(document.getElementById('op-add-k').value);
      if (k.isZero()) return mErr('Skalar k tidak boleh 0.');
      state.manualHistory.push({ prev: cloneMatrix(state.manualMatrix), notation: fmtAdd(t, s, k, state.format) });
      for (let c = 0; c < state.manualMatrix[0].length; c++) state.manualMatrix[t][c] = state.manualMatrix[t][c].add(k.mul(state.manualMatrix[s][c]));
      renderManual();
    } catch (e) { mErr(e.message); }
  });
  document.getElementById('manual-undo').addEventListener('click', () => { mErr(''); const l = state.manualHistory.pop(); if (l) { state.manualMatrix = l.prev; renderManual(); } });
  document.getElementById('manual-reset').addEventListener('click', () => { mErr(''); syncManual(); });
  document.getElementById('manual-auto-finish').addEventListener('click', () => {
    mErr(''); const res = computeGaussJordan(state.manualMatrix, state.augmented);
    for (let i = 1; i < res.steps.length; i++) state.manualHistory.push({ prev: cloneMatrix(res.steps[i - 1].matrix), notation: res.steps[i].notation });
    state.manualMatrix = res.finalMatrix; renderManual();
  });
}

window.addEventListener('DOMContentLoaded', () => {
  if (window.lucide?.createIcons) window.lucide.createIcons();
  bindEvents(); renderInputGrid(); runCalculation(true); syncManual();
});