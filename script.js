// =========================================================================
// 1. EXACT RATIONAL ARITHMETIC (BigInt Fraction)
// =========================================================================
function bigAbs(a) { return a < 0n ? -a : a; }
function bigGcd(a, b) {
  a = bigAbs(a);
  b = bigAbs(b);
  while (b !== 0n) {
    const t = a % b;
    a = b;
    b = t;
  }
  return a === 0n ? 1n : a;
}

class Fraction {
  constructor(num, den = 1n) {
    if (typeof num === 'number') num = BigInt(num);
    if (typeof den === 'number') den = BigInt(den);
    if (den === 0n) throw new Error('Pembagi tidak boleh nol.');
    if (den < 0n) {
      num = -num;
      den = -den;
    }
    if (num === 0n) {
      this.n = 0n;
      this.d = 1n;
    } else {
      const g = bigGcd(num, den);
      this.n = num / g;
      this.d = den / g;
    }
  }

  static parse(str) {
    const cleaned = String(str).trim().replace(',', '.').replace(/\s+/g, '');
    if (!cleaned) return new Fraction(0n, 1n);

    // Fraction format: a/b
    if (cleaned.includes('/')) {
      const parts = cleaned.split('/');
      if (parts.length !== 2 || !parts[0] || !parts[1]) {
        throw new Error(`Format pecahan tidak valid: "${str}"`);
      }
      const a = Fraction.parseDecimalOrInt(parts[0]);
      const b = Fraction.parseDecimalOrInt(parts[1]);
      if (b.isZero()) throw new Error('Penyebut tidak boleh nol.');
      return a.div(b);
    }
    return Fraction.parseDecimalOrInt(cleaned);
  }

  static parseDecimalOrInt(s) {
    if (!/^[+-]?(\d+(\.\d*)?|\.\d+)$/.test(s)) {
      throw new Error(`Input bukan angka valid: "${s}"`);
    }
    if (!s.includes('.')) {
      return new Fraction(BigInt(s), 1n);
    }
    const neg = s.startsWith('-');
    const unsigned = s.replace(/^[+-]/, '');
    const [intPart, decPart] = unsigned.split('.');
    const scale = 10n ** BigInt(decPart.length);
    const num = BigInt((intPart || '0') + decPart);
    return new Fraction(neg ? -num : num, scale);
  }

  isZero() { return this.n === 0n; }
  isOne() { return this.n === 1n && this.d === 1n; }
  isNegOne() { return this.n === -1n && this.d === 1n; }
  isNeg() { return this.n < 0n; }
  clone() { return new Fraction(this.n, this.d); }
  neg() { return new Fraction(-this.n, this.d); }
  abs() { return new Fraction(bigAbs(this.n), this.d); }
  inv() {
    if (this.isZero()) throw new Error('Tidak dapat membalik nilai nol.');
    return new Fraction(this.d, this.n);
  }
  add(o) { return new Fraction(this.n * o.d + o.n * this.d, this.d * o.d); }
  sub(o) { return new Fraction(this.n * o.d - o.n * this.d, this.d * o.d); }
  mul(o) { return new Fraction(this.n * o.n, this.d * o.d); }
  div(o) {
    if (o.isZero()) throw new Error('Pembagian dengan nol.');
    return new Fraction(this.n * o.d, this.d * o.n);
  }
  equals(o) { return this.n === o.n && this.d === o.d; }

  toNumber() {
    return Number(this.n) / Number(this.d);
  }

  toString(mode = 'fraction') {
    if (this.d === 1n) return this.n.toString();
    if (mode === 'decimal') {
      const val = this.toNumber();
      return Number.isInteger(val) ? val.toString() : parseFloat(val.toFixed(3)).toString();
    }
    return `${this.n}/${this.d}`;
  }

  toLatex() {
    if (this.d === 1n) return this.n.toString();
    if (this.n < 0n) return `-\\frac{${(-this.n).toString()}}{${this.d.toString()}}`;
    return `\\frac{${this.n.toString()}}{${this.d.toString()}}`;
  }
}

// =========================================================================
// 2. PRESETS & APPLICATION STATE
// =========================================================================
const PRESETS = {
  unique: {
    rows: 3, cols: 4, augmented: true,
    values: [
      ['1', '1', '2', '9'],
      ['2', '4', '-3', '1'],
      ['3', '6', '-5', '0']
    ]
  },
  infinite: {
    rows: 3, cols: 4, augmented: true,
    values: [
      ['1', '2', '-1', '3'],
      ['2', '4', '1', '9'],
      ['3', '6', '0', '12']
    ]
  },
  nosolution: {
    rows: 3, cols: 4, augmented: true,
    values: [
      ['1', '-1', '2', '4'],
      ['2', '-2', '4', '8'],
      ['1', '-1', '2', '7']
    ]
  },
  fraction: {
    rows: 3, cols: 3, augmented: false,
    values: [
      ['2', '1', '-1'],
      ['-3', '-1', '2'],
      ['-2', '1', '2']
    ]
  }
};

const state = {
  rows: 3,
  cols: 4,
  augmented: true,
  format: 'fraction', // 'fraction' | 'decimal'
  activeTab: 'auto',  // 'auto' | 'manual'
  stepView: 'all',    // 'all' | 'slide'
  currentSlide: 0,
  rawValues: PRESETS.unique.values.map(r => [...r]),
  steps: [],
  finalMatrix: [],
  pivotCols: [],
  // Determinant state
  detResult: null,
  // Manual mode state
  manualMatrix: [],
  manualHistory: []
};

const SUBSCRIPTS = ['₀','₁','₂','₃','₄','₅','₆','₇','₈','₉'];
function rowLabel(idx) {
  const n = idx + 1;
  return `B${String(n).split('').map(d => SUBSCRIPTS[Number(d)]).join('')}`;
}
function varLabel(idx) {
  const n = idx + 1;
  return `x${String(n).split('').map(d => SUBSCRIPTS[Number(d)]).join('')}`;
}

function cloneMatrix(M) {
  return M.map(row => row.map(v => v.clone()));
}

// =========================================================================
// 3. GAUSS-JORDAN (OBE -> MEBT) ALGORITHM
// =========================================================================
function computeGaussJordan(initialMatrix, isAugmented) {
  const m = initialMatrix.length;
  const n = initialMatrix[0].length;
  const A = cloneMatrix(initialMatrix);
  const steps = [];
  const pivots = []; // array of { r, c }

  steps.push({
    index: 0,
    phase: 'awal',
    opType: 'init',
    notation: 'Matriks Awal',
    description: 'Kondisi awal matriks sebelum dilakukan Operasi Baris Elementer (OBE).',
    matrix: cloneMatrix(A),
    changedRows: [],
    pivotCell: null,
    isRefBoundary: false
  });

  const coeffCols = isAugmented ? Math.max(0, n - 1) : n;
  let pivotRow = 0;

  // PHASE 1: Forward Elimination -> MEB (Row Echelon Form)
  for (let col = 0; col < coeffCols && pivotRow < m; col++) {
    // Find first non-zero entry at or below pivotRow
    let found = -1;
    for (let r = pivotRow; r < m; r++) {
      if (!A[r][col].isZero()) {
        found = r;
        break;
      }
    }
    if (found === -1) continue;

    // 1) Swap rows if needed
    if (found !== pivotRow) {
      const tmp = A[pivotRow];
      A[pivotRow] = A[found];
      A[found] = tmp;
      steps.push({
        index: steps.length,
        phase: 'maju',
        opType: 'swap',
        notation: `${rowLabel(pivotRow)} ↔ ${rowLabel(found)}`,
        description: `Menukar baris ${pivotRow + 1} dengan baris ${found + 1} agar posisi pivot pada kolom ${col + 1} tidak bernilai nol.`,
        matrix: cloneMatrix(A),
        changedRows: [pivotRow, found],
        pivotCell: { r: pivotRow, c: col },
        isRefBoundary: false
      });
    }

    // 2) Scale pivot row to make leading entry = 1
    const pivotVal = A[pivotRow][col].clone();
    if (!pivotVal.isOne()) {
      const factor = pivotVal.inv();
      for (let j = 0; j < n; j++) {
        A[pivotRow][j] = A[pivotRow][j].mul(factor);
      }
      const factorStr = formatScalar(factor, state.format);
      steps.push({
        index: steps.length,
        phase: 'maju',
        opType: 'scale',
        notation: `${factorStr} · ${rowLabel(pivotRow)} → ${rowLabel(pivotRow)}`,
        description: `Mengalikan baris ${pivotRow + 1} dengan ${factorStr} untuk membentuk 1 utama (pivot) pada posisi (${pivotRow + 1}, ${col + 1}).`,
        matrix: cloneMatrix(A),
        changedRows: [pivotRow],
        pivotCell: { r: pivotRow, c: col },
        isRefBoundary: false
      });
    }

    pivots.push({ r: pivotRow, c: col });

    // 3) Eliminate entries below pivot
    for (let r = pivotRow + 1; r < m; r++) {
      const val = A[r][col].clone();
      if (val.isZero()) continue;
      const mult = val.neg();
      for (let j = 0; j < n; j++) {
        A[r][j] = A[r][j].add(mult.mul(A[pivotRow][j]));
      }
      steps.push({
        index: steps.length,
        phase: 'maju',
        opType: 'add',
        notation: formatAddNotation(r, pivotRow, mult, state.format),
        description: `Menolkan elemen pada baris ${r + 1}, kolom ${col + 1} menggunakan pivot baris ${pivotRow + 1}.`,
        matrix: cloneMatrix(A),
        changedRows: [r],
        pivotCell: { r: pivotRow, c: col },
        isRefBoundary: false
      });
    }

    pivotRow++;
  }

  // Mark the boundary where MEB (REF) is reached
  if (steps.length > 0) {
    steps[steps.length - 1].isRefBoundary = true;
  }

  // PHASE 2: Backward Elimination -> MEBT (Reduced Row Echelon Form)
  for (let p = pivots.length - 1; p >= 0; p--) {
    const { r: pRow, c: pCol } = pivots[p];
    for (let r = pRow - 1; r >= 0; r--) {
      const val = A[r][pCol].clone();
      if (val.isZero()) continue;
      const mult = val.neg();
      for (let j = 0; j < n; j++) {
        A[r][j] = A[r][j].add(mult.mul(A[pRow][j]));
      }
      steps.push({
        index: steps.length,
        phase: 'mundur',
        opType: 'add',
        notation: formatAddNotation(r, pRow, mult, state.format),
        description: `Eliminasi mundur: menolkan elemen di atas pivot (${pRow + 1}, ${pCol + 1}) pada baris ${r + 1}.`,
        matrix: cloneMatrix(A),
        changedRows: [r],
        pivotCell: { r: pRow, c: pCol },
        isRefBoundary: false
      });
    }
  }

  return {
    steps,
    finalMatrix: A,
    pivots
  };
}

function formatScalar(frac, mode) {
  const s = frac.toString(mode);
  return frac.isNeg() || s.includes('/') ? `(${s})` : s;
}

function formatAddNotation(targetIdx, sourceIdx, mult, mode) {
  const sign = mult.isNeg() ? '−' : '+';
  const absM = mult.abs();
  const coeff = absM.isOne() ? '' : `${formatScalar(absM, mode)}·`;
  return `${rowLabel(targetIdx)} ${sign} ${coeff}${rowLabel(sourceIdx)} → ${rowLabel(targetIdx)}`;
}

// =========================================================================
// 3B. DETERMINANT VIA OBE (REDUCTION TO UPPER TRIANGULAR MATRIX)
// =========================================================================
function computeDeterminantOBE(initialMatrix, isAugmented) {
  const m = initialMatrix.length;
  const n = initialMatrix[0].length;
  const targetCols = isAugmented && n >= 2 ? n - 1 : n;
  const isCoeffMatrix = isAugmented && n >= 2;

  if (m !== targetCols || m === 0) {
    return {
      valid: false,
      rows: m,
      cols: targetCols,
      isCoeffMatrix
    };
  }

  const k = m;
  const U = initialMatrix.map(row => row.slice(0, k).map(v => v.clone()));
  const steps = [];
  let swapCount = 0;
  let zeroPivotFound = false;

  steps.push({
    index: 0,
    opType: 'init',
    notation: isCoeffMatrix ? 'Matriks Koefisien A' : 'Matriks Awal A',
    effectBadge: 'Mulai',
    effectClass: 'bg-slate-200 text-slate-700',
    description: isCoeffMatrix
      ? `Mengambil submatriks koefisien A berukuran ${k}×${k} (tanpa kolom konstanta b) untuk dihitung determinannya.`
      : `Matriks persegi awal A berukuran ${k}×${k} sebelum dilakukan reduksi OBE ke bentuk segitiga atas.`,
    matrix: cloneMatrix(U),
    changedRows: [],
    pivotCell: null
  });

  for (let col = 0; col < k; col++) {
    let found = -1;
    for (let r = col; r < k; r++) {
      if (!U[r][col].isZero()) {
        found = r;
        break;
      }
    }

    if (found === -1) {
      zeroPivotFound = true;
      steps.push({
        index: steps.length,
        opType: 'zero',
        notation: `u${SUBSCRIPTS[col + 1] || (col + 1)},${SUBSCRIPTS[col + 1] || (col + 1)} = 0`,
        effectBadge: 'det(A) = 0',
        effectClass: 'bg-rose-100 text-rose-800',
        description: `Seluruh elemen pada kolom ${col + 1} mulai baris ${col + 1} ke bawah bernilai 0, sehingga diagonal utama memuat nol dan determinan langsung bernilai 0.`,
        matrix: cloneMatrix(U),
        changedRows: [col],
        pivotCell: { r: col, c: col }
      });
      break;
    }

    if (found !== col) {
      const tmp = U[col];
      U[col] = U[found];
      U[found] = tmp;
      swapCount++;
      steps.push({
        index: steps.length,
        opType: 'swap',
        notation: `${rowLabel(col)} ↔ ${rowLabel(found)}`,
        effectBadge: 'Tanda × (−1)',
        effectClass: 'bg-amber-100 text-amber-800',
        description: `Menukar baris ${col + 1} dengan baris ${found + 1} agar elemen pivot (${col + 1}, ${col + 1}) tidak bernilai nol. Pertukaran baris membalik tanda determinan.`,
        matrix: cloneMatrix(U),
        changedRows: [col, found],
        pivotCell: { r: col, c: col }
      });
    }

    const pivotVal = U[col][col].clone();
    for (let r = col + 1; r < k; r++) {
      const val = U[r][col].clone();
      if (val.isZero()) continue;
      const mult = val.neg().div(pivotVal);
      for (let j = col; j < k; j++) {
        U[r][j] = U[r][j].add(mult.mul(U[col][j]));
      }
      steps.push({
        index: steps.length,
        opType: 'add',
        notation: formatAddNotation(r, col, mult, state.format),
        effectBadge: 'Nilai Tetap (× 1)',
        effectClass: 'bg-emerald-100 text-emerald-800',
        description: `Menolkan elemen di bawah diagonal pada baris ${r + 1}, kolom ${col + 1}. Penjumlahan kelipatan baris tidak mengubah nilai determinan.`,
        matrix: cloneMatrix(U),
        changedRows: [r],
        pivotCell: { r: col, c: col }
      });
    }
  }

  const diagonal = [];
  let det = new Fraction(swapCount % 2 === 0 ? 1n : -1n, 1n);
  for (let i = 0; i < k; i++) {
    const d = U[i][i].clone();
    diagonal.push(d);
    det = det.mul(d);
  }
  if (zeroPivotFound) {
    det = new Fraction(0n, 1n);
  }

  return {
    valid: true,
    size: k,
    isCoeffMatrix,
    upperMatrix: U,
    diagonal,
    swapCount,
    det,
    steps
  };
}

// =========================================================================
// 4. RREF CRITERIA CHECKER & SPL SOLUTION ANALYZER
// =========================================================================
function analyzeRrefCriteria(M, isAugmented) {
  const m = M.length;
  const n = M[0].length;
  const checkCols = isAugmented ? Math.max(0, n - 1) : n;

  let zeroRowSeen = false;
  let zeroRowsAtBottom = true;
  let allLeadingOnes = true;
  let staircaseOrder = true;
  let pivotColsClean = true;

  let lastPivotCol = -1;
  const pivotPositions = [];

  for (let r = 0; r < m; r++) {
    let leadCol = -1;
    for (let c = 0; c < checkCols; c++) {
      if (!M[r][c].isZero()) {
        leadCol = c;
        break;
      }
    }
    if (leadCol === -1) {
      // If augmented, check if whole row is zero for "baris nol"
      const rhsNonZero = isAugmented && !M[r][n - 1].isZero();
      if (!rhsNonZero) {
        zeroRowSeen = true;
      } else {
        // Inconsistent row [0 ... 0 | b], treat non-zero row after zero row
        if (zeroRowSeen) zeroRowsAtBottom = false;
      }
    } else {
      if (zeroRowSeen) zeroRowsAtBottom = false;
      if (!M[r][leadCol].isOne()) allLeadingOnes = false;
      if (leadCol <= lastPivotCol) staircaseOrder = false;
      lastPivotCol = leadCol;
      pivotPositions.push({ r, c: leadCol });
    }
  }

  for (const { r: pRow, c: pCol } of pivotPositions) {
    for (let r = 0; r < m; r++) {
      if (r !== pRow && !M[r][pCol].isZero()) {
        pivotColsClean = false;
        break;
      }
    }
  }

  const isREF = zeroRowsAtBottom && allLeadingOnes && staircaseOrder;
  const isRREF = isREF && pivotColsClean;

  return {
    isREF,
    isRREF,
    pivotPositions,
    checks: [
      { ok: zeroRowsAtBottom, label: 'Semua baris nol (jika ada) berada di bagian paling bawah.' },
      { ok: allLeadingOnes, label: 'Elemen tak nol pertama pada setiap baris tak nol bernilai 1 (1 utama).' },
      { ok: staircaseOrder, label: 'Posisi 1 utama pada baris bawah selalu lebih ke kanan dari baris di atasnya.' },
      { ok: pivotColsClean, label: 'Setiap kolom yang memuat 1 utama memiliki nilai 0 di seluruh posisi lainnya.' }
    ]
  };
}

function analyzeSplSolution(finalMatrix, pivots, isAugmented) {
  const m = finalMatrix.length;
  const n = finalMatrix[0].length;
  if (!isAugmented || n < 2) {
    return {
      type: 'matrix',
      badge: 'Bentuk MEBT',
      badgeClass: 'bg-emerald-100 text-emerald-800',
      summary: `Matriks telah direduksi ke bentuk Eselon Baris Tereduksi (MEBT) dengan rank = ${pivots.length}.`,
      lines: []
    };
  }

  const numVars = n - 1;
  // Check inconsistency: row [0, ..., 0 | c] with c != 0
  for (let r = 0; r < m; r++) {
    let allZeroCoeff = true;
    for (let c = 0; c < numVars; c++) {
      if (!finalMatrix[r][c].isZero()) {
        allZeroCoeff = false;
        break;
      }
    }
    if (allZeroCoeff && !finalMatrix[r][numVars].isZero()) {
      return {
        type: 'none',
        badge: 'Tidak Ada Solusi',
        badgeClass: 'bg-rose-100 text-rose-800',
        summary: `Sistem persamaan tidak konsisten. Pada baris ${r + 1} terdapat kontradiksi 0 = ${finalMatrix[r][numVars].toString(state.format)}.`,
        lines: [`Baris ${r + 1}: 0 = ${finalMatrix[r][numVars].toString(state.format)} (Kontradiksi)`]
      };
    }
  }

  const pivotColSet = new Set(pivots.map(p => p.c));
  const freeCols = [];
  for (let c = 0; c < numVars; c++) {
    if (!pivotColSet.has(c)) freeCols.push(c);
  }

  if (freeCols.length === 0) {
    const lines = pivots.map(({ r, c }) => {
      return `${varLabel(c)} = ${finalMatrix[r][numVars].toString(state.format)}`;
    });
    return {
      type: 'unique',
      badge: 'Solusi Tunggal',
      badgeClass: 'bg-emerald-100 text-emerald-800',
      summary: `Sistem memiliki tepat satu solusi unik karena setiap variabel (${numVars} variabel) merupakan variabel pivot.`,
      lines
    };
  }

  // Infinite solutions: express pivot vars in terms of parameters t1, t2, ...
  const paramNames = {};
  freeCols.forEach((c, idx) => {
    paramNames[c] = freeCols.length === 1 ? 't' : `t${SUBSCRIPTS[idx + 1] || (idx + 1)}`;
  });

  const lines = [];
  for (let c = 0; c < numVars; c++) {
    if (freeCols.includes(c)) {
      lines.push(`${varLabel(c)} = ${paramNames[c]}  (variabel bebas, ${paramNames[c]} ∈ ℝ)`);
    } else {
      const pObj = pivots.find(p => p.c === c);
      const rhs = finalMatrix[pObj.r][numVars];
      let expr = '';
      if (!rhs.isZero()) {
        expr = rhs.toString(state.format);
      }
      for (const fc of freeCols) {
        const coeff = finalMatrix[pObj.r][fc].neg();
        if (coeff.isZero()) continue;
        const pName = paramNames[fc];
        const absC = coeff.abs();
        const mag = absC.isOne() ? pName : `${absC.toString(state.format)}${pName}`;
        if (!expr) {
          expr = coeff.isNeg() ? `−${mag}` : mag;
        } else {
          expr += coeff.isNeg() ? ` − ${mag}` : ` + ${mag}`;
        }
      }
      if (!expr) expr = '0';
      lines.push(`${varLabel(c)} = ${expr}`);
    }
  }

  return {
    type: 'infinite',
    badge: 'Solusi Tak Hingga',
    badgeClass: 'bg-amber-100 text-amber-800',
    summary: `Sistem konsisten dengan ${freeCols.length} variabel bebas (${freeCols.map(varLabel).join(', ')}). Solusi dinyatakan dalam bentuk parametrik:`,
    lines
  };
}

// =========================================================================
// 5. RENDERING HELPERS
// =========================================================================
function renderInputGrid() {
  const wrapper = document.getElementById('input-matrix-wrapper');
  document.getElementById('rows-display').textContent = state.rows;
  document.getElementById('cols-display').textContent = state.cols;
  document.getElementById('toggle-augmented').checked = state.augmented;

  // Ensure rawValues dimensions match
  while (state.rawValues.length < state.rows) {
    state.rawValues.push(Array(state.cols).fill('0'));
  }
  state.rawValues = state.rawValues.slice(0, state.rows).map(row => {
    const copy = row.slice(0, state.cols);
    while (copy.length < state.cols) copy.push('0');
    return copy;
  });

  let html = '';
  // Optional column headers for augmented SPL mode
  if (state.augmented && state.cols >= 2) {
    html += `<div class="flex justify-center mb-1.5 pl-9 pr-3"><div class="grid gap-2" style="grid-template-columns: repeat(${state.cols}, minmax(54px, 68px));">`;
    for (let c = 0; c < state.cols; c++) {
      const isB = c === state.cols - 1;
      html += `<div class="text-center text-[11px] font-semibold font-mono-math ${isB ? 'text-indigo-600 pl-2' : 'text-slate-400'}">${isB ? 'b' : varLabel(c)}</div>`;
    }
    html += `</div></div>`;
  }

  html += `<div class="flex items-center gap-2">`;
  // Row labels B1, B2...
  html += `<div class="flex flex-col gap-2 py-2">`;
  for (let r = 0; r < state.rows; r++) {
    html += `<div class="h-10 flex items-center justify-end pr-1 text-xs font-semibold font-mono-math text-slate-400">${rowLabel(r)}</div>`;
  }
  html += `</div>`;

  // Bracketed grid
  html += `<div class="matrix-bracket"><div class="grid gap-2" style="grid-template-columns: repeat(${state.cols}, minmax(54px, 68px));">`;
  for (let r = 0; r < state.rows; r++) {
    for (let c = 0; c < state.cols; c++) {
      const isAugCol = state.augmented && state.cols >= 2 && c === state.cols - 1;
      const val = state.rawValues[r][c];
      html += `
        <div class="${isAugCol ? 'aug-divider' : ''}">
          <input type="text"
            data-r="${r}" data-c="${c}"
            value="${escapeHtml(val)}"
            aria-label="Baris ${r + 1} Kolom ${c + 1}"
            class="cell-input w-full h-10 text-center text-sm font-mono-math font-medium rounded-lg border ${isAugCol ? 'border-indigo-200 bg-indigo-50/40 text-indigo-900' : 'border-slate-200 bg-slate-50 text-slate-800'}"
          />
        </div>`;
    }
  }
  html += `</div></div></div>`;

  wrapper.innerHTML = html;

  // Attach listeners to inputs
  wrapper.querySelectorAll('input.cell-input').forEach(inp => {
    inp.addEventListener('input', (e) => {
      const r = Number(e.target.dataset.r);
      const c = Number(e.target.dataset.c);
      state.rawValues[r][c] = e.target.value;
    });
    inp.addEventListener('keydown', (e) => {
      if (e.key === 'Enter') {
        e.preventDefault();
        runCalculation(true);
      }
    });
  });
}

function renderStaticMatrixHtml(M, options = {}) {
  const { changedRows = [], pivotCell = null, allPivots = [], highlightDiagonal = false, augmented = state.augmented } = options;
  const m = M.length;
  const n = M[0].length;
  const changedSet = new Set(changedRows);
  const pivotSet = new Set(allPivots.map(p => `${p.r},${p.c}`));

  let html = `<div class="inline-flex items-center gap-2">`;
  // Row labels
  html += `<div class="flex flex-col gap-1.5 py-2">`;
  for (let r = 0; r < m; r++) {
    const isChanged = changedSet.has(r);
    html += `<div class="h-8 flex items-center justify-end pr-1 text-[11px] font-mono-math font-semibold ${isChanged ? 'text-amber-600' : 'text-slate-400'}">${rowLabel(r)}</div>`;
  }
  html += `</div>`;

  html += `<div class="matrix-bracket"><div class="flex flex-col gap-1.5">`;
  for (let r = 0; r < m; r++) {
    const isChanged = changedSet.has(r);
    html += `<div class="flex items-center gap-1.5 px-1.5 py-0.5 rounded-lg ${isChanged ? 'bg-amber-50 ring-1 ring-amber-200' : ''}">`;
    for (let c = 0; c < n; c++) {
      const isAugCol = augmented && n >= 2 && c === n - 1;
      const isActivePivot = pivotCell && pivotCell.r === r && pivotCell.c === c;
      const isFinalPivot = pivotSet.has(`${r},${c}`);
      const text = M[r][c].toString(state.format);
      const isZero = M[r][c].isZero();

      let cellStyle = isZero ? 'text-slate-400' : 'text-slate-800 font-medium';
      if (highlightDiagonal && r === c) {
        cellStyle = 'bg-violet-100 text-violet-800 font-bold ring-1 ring-violet-400';
      } else if (isActivePivot || isFinalPivot) {
        cellStyle = 'bg-emerald-100 text-emerald-800 font-bold ring-1 ring-emerald-400';
      }

      html += `<div class="${isAugCol ? 'aug-divider' : ''}">
        <div class="min-w-[44px] px-2 h-8 flex items-center justify-center rounded-md text-xs sm:text-sm font-mono-math ${cellStyle}">
          ${escapeHtml(text)}
        </div>
      </div>`;
    }
    html += `</div>`;
  }
  html += `</div></div></div>`;
  return html;
}

function renderAutoResults() {
  const m = state.finalMatrix.length;
  const n = state.finalMatrix[0].length;
  const totalOps = Math.max(0, state.steps.length - 1);
  const forwardCount = state.steps.filter(s => s.phase === 'maju').length;
  const backwardCount = state.steps.filter(s => s.phase === 'mundur').length;

  // KPIs
  document.getElementById('kpi-rank').textContent = `${m}×${n} | Rank ${state.pivotCols.length}`;
  document.getElementById('kpi-rank-sub').textContent = `${state.pivotCols.length} baris tak nol (1 utama)`;
  document.getElementById('kpi-steps').textContent = `${totalOps} Langkah`;
  document.getElementById('kpi-steps-sub').textContent = `${forwardCount} maju · ${backwardCount} mundur`;
  document.getElementById('kpi-pivots').textContent = state.pivotCols.length
    ? state.pivotCols.map(p => `K${p.c + 1}`).join(', ')
    : 'Tidak ada';

  const sol = analyzeSplSolution(state.finalMatrix, state.pivotCols, state.augmented);
  document.getElementById('kpi-status').textContent = sol.badge;
  document.getElementById('kpi-status-sub').textContent = state.augmented ? 'Analisis Sistem Persamaan Linear' : 'Reduksi Matriks Umum';

  // Final Matrix
  document.getElementById('final-mebt-matrix').innerHTML = renderStaticMatrixHtml(state.finalMatrix, {
    allPivots: state.pivotCols
  });

  // Solution Box
  const solBox = document.getElementById('solution-box');
  let solHtml = `
    <div class="flex items-center justify-between gap-2">
      <h3 class="text-xs font-semibold uppercase tracking-wider text-slate-500">Interpretasi Hasil</h3>
      <span class="px-2.5 py-0.5 rounded-full text-xs font-semibold ${sol.badgeClass}">${sol.badge}</span>
    </div>
    <p class="text-xs sm:text-sm text-slate-700 leading-relaxed">${escapeHtml(sol.summary)}</p>
  `;
  if (sol.lines.length > 0) {
    solHtml += `<div class="mt-2 p-3 rounded-lg bg-slate-50 border border-slate-200/80 space-y-1 font-mono-math text-xs sm:text-sm text-slate-900">`;
    for (const line of sol.lines) {
      solHtml += `<div>${escapeHtml(line)}</div>`;
    }
    solHtml += `</div>`;
  }
  solBox.innerHTML = solHtml;

  // Checklist
  const criteria = analyzeRrefCriteria(state.finalMatrix, state.augmented);
  document.getElementById('rref-checklist-auto').innerHTML = criteria.checks.map(c => `
    <li class="flex items-start gap-2">
      <span class="mt-0.5 shrink-0 ${c.ok ? 'text-emerald-600' : 'text-rose-500'}">${c.ok ? '✓' : '✗'}</span>
      <span>${escapeHtml(c.label)}</span>
    </li>
  `).join('');

  // Quick Determinant KPI in MEBT tab
  const detQuickEl = document.getElementById('kpi-det-quick');
  const detQuickSubEl = document.getElementById('kpi-det-quick-sub');
  if (state.detResult && state.detResult.valid) {
    detQuickEl.textContent = state.detResult.det.toString(state.format);
    detQuickSubEl.textContent = state.detResult.det.isZero()
      ? 'Singular (tak ada invers)'
      : `Non-singular (${state.detResult.size}×${state.detResult.size})`;
  } else {
    detQuickEl.textContent = 'N/A';
    detQuickSubEl.textContent = 'Khusus matriks persegi';
  }

  renderStepsList();
}

function renderDeterminantResults() {
  const res = state.detResult;
  const nonSqCard = document.getElementById('det-nonsquare-card');
  const validContent = document.getElementById('det-valid-content');

  if (!res || !res.valid) {
    nonSqCard.classList.remove('hidden');
    validContent.classList.add('hidden');
    const msg = document.getElementById('det-nonsquare-msg');
    if (res && res.isCoeffMatrix) {
      msg.textContent = `Matriks koefisien A saat ini berukuran ${res.rows}×${res.cols} (tidak persegi). Sesuaikan jumlah baris dan kolom agar matriks koefisien A berbentuk persegi.`;
    } else {
      msg.textContent = `Matriks saat ini berukuran ${state.rows}×${state.cols} (tidak persegi). Determinan hanya terdefinisi untuk matriks persegi (m = n).`;
    }
    return;
  }

  nonSqCard.classList.add('hidden');
  validContent.classList.remove('hidden');

  const detStr = res.det.toString(state.format);
  const isSingular = res.det.isZero();
  const signFactor = res.swapCount % 2 === 0 ? '+1' : '−1';

  document.getElementById('det-kpi-value').textContent = detStr;
  document.getElementById('det-kpi-sub').textContent = res.isCoeffMatrix
    ? `det(A) matriks koefisien ${res.size}×${res.size}`
    : `det(A) matriks ${res.size}×${res.size}`;

  const singEl = document.getElementById('det-kpi-singular');
  singEl.textContent = isSingular ? 'Singular' : 'Non-Singular';
  singEl.className = `mt-1 text-base sm:text-lg font-bold ${isSingular ? 'text-rose-600' : 'text-emerald-600'}`;
  document.getElementById('det-kpi-singular-sub').textContent = isSingular
    ? 'det(A) = 0, tidak memiliki invers'
    : 'det(A) ≠ 0, memiliki invers (invertibel)';

  document.getElementById('det-kpi-swaps').textContent = `${res.swapCount} kali`;
  document.getElementById('det-kpi-swaps-sub').textContent = `Faktor tanda: (−1)^${res.swapCount} = ${signFactor}`;
  document.getElementById('det-kpi-steps').textContent = `${Math.max(0, res.steps.length - 1)} Langkah`;

  document.getElementById('det-matrix-caption').textContent = res.isCoeffMatrix
    ? `Matriks Segitiga Atas U (dari Koefisien A ${res.size}×${res.size})`
    : `Matriks Segitiga Atas U (${res.size}×${res.size})`;

  document.getElementById('det-upper-matrix').innerHTML = renderStaticMatrixHtml(res.upperMatrix, {
    highlightDiagonal: true,
    augmented: false
  });

  // Formula box
  const diagTerms = res.diagonal.map(d => {
    const s = d.toString(state.format);
    return (d.isNeg() || s.includes('/')) ? `(${s})` : s;
  }).join(' × ');
  const signPrefix = res.swapCount > 0 ? `(−1)^${res.swapCount} × ` : '';
  const altDecimal = (state.format === 'fraction' && res.det.d !== 1n)
    ? `<div class="text-xs text-slate-500">Bentuk desimal: <span class="font-mono-math font-semibold text-slate-700">≈ ${parseFloat(res.det.toNumber().toFixed(4))}</span></div>`
    : '';

  document.getElementById('det-formula-box').innerHTML = `
    <div class="flex items-center justify-between gap-2">
      <h3 class="text-xs font-semibold uppercase tracking-wider text-slate-500">Perhitungan Eksak</h3>
      <span class="px-2.5 py-0.5 rounded-full text-xs font-semibold ${isSingular ? 'bg-rose-100 text-rose-800' : 'bg-emerald-100 text-emerald-800'}">
        ${isSingular ? 'Singular (det = 0)' : 'Invertibel (det ≠ 0)'}
      </span>
    </div>
    <div class="p-3 rounded-lg bg-violet-50/70 border border-violet-200 font-mono-math text-xs sm:text-sm text-violet-950 break-words">
      det(A) = ${signPrefix}${diagTerms} = <span class="font-bold text-violet-700">${escapeHtml(detStr)}</span>
    </div>
    ${altDecimal}
  `;

  // Steps list
  const stepsBox = document.getElementById('det-steps-container');
  stepsBox.innerHTML = res.steps.map((step, idx) => {
    const isLast = idx === res.steps.length - 1;
    return `
      <article class="step-card rounded-xl border ${isLast ? 'border-violet-300 bg-violet-50/20' : 'border-slate-200 bg-white'} p-4 space-y-3">
        <div class="flex flex-wrap items-center justify-between gap-2">
          <div class="flex flex-wrap items-center gap-2">
            <span class="inline-flex items-center justify-center px-2 py-0.5 rounded-md bg-slate-900 text-white text-xs font-mono-math font-semibold">
              Langkah ${step.index}
            </span>
            <span class="px-2 py-0.5 rounded-md text-[11px] font-semibold ${step.effectClass}">
              ${escapeHtml(step.effectBadge)}
            </span>
            ${isLast ? '<span class="px-2 py-0.5 rounded-md bg-violet-600 text-white text-[11px] font-semibold">★ Segitiga Atas Akhir</span>' : ''}
          </div>
          <div class="px-3 py-1 rounded-lg bg-slate-100 border border-slate-200 font-mono-math text-xs sm:text-sm font-semibold text-indigo-800">
            ${escapeHtml(step.notation)}
          </div>
        </div>
        <p class="text-xs sm:text-sm text-slate-600">${escapeHtml(step.description)}</p>
        <div class="pt-1 overflow-x-auto flex justify-center sm:justify-start">
          ${renderStaticMatrixHtml(step.matrix, {
            changedRows: step.changedRows,
            pivotCell: step.pivotCell,
            highlightDiagonal: isLast,
            augmented: false
          })}
        </div>
      </article>
    `;
  }).join('');
}

function renderStepCard(step) {
  let phaseBadge = '';
  if (step.phase === 'awal') {
    phaseBadge = `<span class="px-2 py-0.5 rounded-md bg-slate-200 text-slate-700 text-[11px] font-semibold">AWAL</span>`;
  } else if (step.phase === 'maju') {
    phaseBadge = `<span class="px-2 py-0.5 rounded-md bg-indigo-100 text-indigo-700 text-[11px] font-semibold">ELIMINASI MAJU</span>`;
  } else {
    phaseBadge = `<span class="px-2 py-0.5 rounded-md bg-emerald-100 text-emerald-700 text-[11px] font-semibold">ELIMINASI MUNDUR</span>`;
  }

  const refBadge = step.isRefBoundary && step.index > 0
    ? `<span class="px-2 py-0.5 rounded-md bg-sky-100 text-sky-800 text-[11px] font-semibold border border-sky-200">✓ Bentuk MEB Tercapai</span>`
    : '';

  const isLast = step.index === state.steps.length - 1;
  const finalBadge = isLast
    ? `<span class="px-2 py-0.5 rounded-md bg-emerald-600 text-white text-[11px] font-semibold">★ Bentuk MEBT Akhir</span>`
    : '';

  return `
    <article class="step-card rounded-xl border ${isLast ? 'border-emerald-300 bg-emerald-50/20' : 'border-slate-200 bg-white'} p-4 space-y-3">
      <div class="flex flex-wrap items-center justify-between gap-2">
        <div class="flex flex-wrap items-center gap-2">
          <span class="inline-flex items-center justify-center px-2 py-0.5 rounded-md bg-slate-900 text-white text-xs font-mono-math font-semibold">
            Langkah ${step.index}
          </span>
          ${phaseBadge}
          ${refBadge}
          ${finalBadge}
        </div>
        <div class="px-3 py-1 rounded-lg bg-slate-100 border border-slate-200 font-mono-math text-xs sm:text-sm font-semibold text-indigo-800">
          ${escapeHtml(step.notation)}
        </div>
      </div>
      <p class="text-xs sm:text-sm text-slate-600">${escapeHtml(step.description)}</p>
      <div class="pt-1 overflow-x-auto flex justify-center sm:justify-start">
        ${renderStaticMatrixHtml(step.matrix, {
          changedRows: step.changedRows,
          pivotCell: step.pivotCell,
          allPivots: isLast ? state.pivotCols : []
        })}
      </div>
    </article>
  `;
}

function renderStepsList() {
  const container = document.getElementById('steps-container');
  const slideBar = document.getElementById('slide-controls');

  if (state.steps.length === 0) {
    container.innerHTML = `<p class="text-sm text-slate-500 text-center py-6">Belum ada langkah untuk ditampilkan.</p>`;
    slideBar.classList.add('hidden');
    return;
  }

  if (state.stepView === 'all') {
    slideBar.classList.add('hidden');
    container.innerHTML = state.steps.map(renderStepCard).join('');
  } else {
    slideBar.classList.remove('hidden');
    state.currentSlide = Math.max(0, Math.min(state.currentSlide, state.steps.length - 1));
    const step = state.steps[state.currentSlide];
    container.innerHTML = renderStepCard(step);
    document.getElementById('slide-counter').textContent = `Langkah ${state.currentSlide} / ${state.steps.length - 1}`;
    document.getElementById('btn-step-first').disabled = state.currentSlide === 0;
    document.getElementById('btn-step-prev').disabled = state.currentSlide === 0;
    document.getElementById('btn-step-next').disabled = state.currentSlide === state.steps.length - 1;
    document.getElementById('btn-step-last').disabled = state.currentSlide === state.steps.length - 1;
  }
}

// =========================================================================
// 6. MANUAL OBE PRACTICE MODE
// =========================================================================
function syncManualFromInput() {
  const parsed = parseInputMatrix();
  if (!parsed) return;
  state.manualMatrix = cloneMatrix(parsed);
  state.manualHistory = [];
  populateManualRowSelects();
  renderManualPanel();
}

function populateManualRowSelects() {
  const m = state.manualMatrix.length;
  const ids = ['op-swap-r1', 'op-swap-r2', 'op-scale-r', 'op-add-target', 'op-add-source'];
  ids.forEach((id, idx) => {
    const sel = document.getElementById(id);
    const prev = sel.value;
    sel.innerHTML = '';
    for (let r = 0; r < m; r++) {
      const opt = document.createElement('option');
      opt.value = String(r);
      opt.textContent = `Baris ${r + 1} (${rowLabel(r)})`;
      sel.appendChild(opt);
    }
    if (prev !== '' && Number(prev) < m) {
      sel.value = prev;
    } else if (id === 'op-swap-r2' || id === 'op-add-target') {
      sel.value = String(Math.min(1, m - 1));
    }
  });
}

function renderManualPanel() {
  if (!state.manualMatrix.length) return;
  const criteria = analyzeRrefCriteria(state.manualMatrix, state.augmented);

  document.getElementById('manual-matrix-display').innerHTML = renderStaticMatrixHtml(state.manualMatrix, {
    allPivots: criteria.isRREF ? criteria.pivotPositions : []
  });

  const badge = document.getElementById('manual-status-badge');
  if (criteria.isRREF) {
    badge.textContent = '★ Sudah MEBT (Selesai!)';
    badge.className = 'px-2.5 py-0.5 rounded-full text-[11px] font-semibold bg-emerald-100 text-emerald-800';
  } else if (criteria.isREF) {
    badge.textContent = '✓ Sudah MEB (Lanjut ke MEBT)';
    badge.className = 'px-2.5 py-0.5 rounded-full text-[11px] font-semibold bg-sky-100 text-sky-800';
  } else {
    badge.textContent = 'Belum MEB / MEBT';
    badge.className = 'px-2.5 py-0.5 rounded-full text-[11px] font-semibold bg-slate-200 text-slate-700';
  }

  document.getElementById('manual-rref-checklist').innerHTML = criteria.checks.map(c => `
    <li class="flex items-start gap-2 ${c.ok ? 'text-emerald-700' : 'text-slate-500'}">
      <span class="font-bold mt-0.5">${c.ok ? '✓' : '○'}</span>
      <span>${escapeHtml(c.label)}</span>
    </li>
  `).join('');

  document.getElementById('manual-undo').disabled = state.manualHistory.length === 0;
  document.getElementById('manual-history-count').textContent = `${state.manualHistory.length} langkah`;

  const histList = document.getElementById('manual-history-list');
  if (state.manualHistory.length === 0) {
    histList.innerHTML = `<p class="text-slate-400 italic">Belum ada operasi baris yang diterapkan.</p>`;
  } else {
    histList.innerHTML = state.manualHistory.map((h, i) => `
      <div class="flex items-center justify-between px-2.5 py-1.5 rounded-lg bg-white border border-slate-200">
        <span class="text-slate-400 font-mono-math">#${i + 1}</span>
        <span class="font-mono-math font-semibold text-indigo-700">${escapeHtml(h.notation)}</span>
      </div>
    `).join('');
  }
}

function showManualError(msg) {
  const box = document.getElementById('manual-error-box');
  if (!msg) {
    box.classList.add('hidden');
    box.textContent = '';
  } else {
    box.textContent = msg;
    box.classList.remove('hidden');
  }
}

// =========================================================================
// 7. CORE CONTROLLER & ACTIONS
// =========================================================================
function parseInputMatrix() {
  const errBanner = document.getElementById('input-error-banner');
  errBanner.classList.add('hidden');
  try {
    const M = [];
    for (let r = 0; r < state.rows; r++) {
      const row = [];
      for (let c = 0; c < state.cols; c++) {
        row.push(Fraction.parse(state.rawValues[r][c]));
      }
      M.push(row);
    }
    return M;
  } catch (err) {
    errBanner.textContent = err.message;
    errBanner.classList.remove('hidden');
    return null;
  }
}

function runCalculation(resetSlide = false) {
  const parsed = parseInputMatrix();
  if (!parsed) return;
  const res = computeGaussJordan(parsed, state.augmented);
  state.steps = res.steps;
  state.finalMatrix = res.finalMatrix;
  state.pivotCols = res.pivots;
  state.detResult = computeDeterminantOBE(parsed, state.augmented);
  if (resetSlide) state.currentSlide = 0;

  renderAutoResults();
  renderDeterminantResults();

  // Keep manual matrix synced if manual has no history yet or dimensions changed
  if (
    state.manualHistory.length === 0 ||
    state.manualMatrix.length !== state.rows ||
    (state.manualMatrix[0] && state.manualMatrix[0].length !== state.cols)
  ) {
    state.manualMatrix = cloneMatrix(parsed);
    state.manualHistory = [];
    populateManualRowSelects();
    renderManualPanel();
  }
}

function generateLatexString() {
  const M = state.finalMatrix;
  if (!M.length) return '';
  const n = M[0].length;
  let colSpec = '';
  if (state.augmented && n >= 2) {
    colSpec = 'c'.repeat(n - 1) + '|c';
  }
  const rowsStr = M.map(row => row.map(v => v.toLatex()).join(' & ')).join(' \\\\\n  ');
  if (colSpec) {
    return `\\left[\\begin{array}{${colSpec}}\n  ${rowsStr}\n\\end{array}\\right]`;
  }
  return `\\begin{bmatrix}\n  ${rowsStr}\n\\end{bmatrix}`;
}

function generateDetLatexString() {
  const res = state.detResult;
  if (!res || !res.valid) return '';
  const rowsStr = res.upperMatrix.map(row => row.map(v => v.toLatex()).join(' & ')).join(' \\\\\n  ');
  const signPrefix = res.swapCount > 0 ? `(-1)^{${res.swapCount}} \\cdot ` : '';
  return `\\det(A) = ${signPrefix}\\begin{vmatrix}\n  ${rowsStr}\n\\end{vmatrix} = ${res.det.toLatex()}`;
}

function showToast(message) {
  const container = document.getElementById('toast-container');
  const el = document.createElement('div');
  el.className = 'toast-enter px-4 py-2.5 rounded-xl bg-slate-900 text-white text-xs sm:text-sm font-medium shadow-lg';
  el.textContent = message;
  container.appendChild(el);
  setTimeout(() => el.remove(), 2600);
}

function escapeHtml(str) {
  return String(str)
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;');
}

function copyText(text, successMsg = 'Kode LaTeX MEBT berhasil disalin!') {
  if (navigator.clipboard && navigator.clipboard.writeText) {
    navigator.clipboard.writeText(text).then(() => {
      showToast(successMsg);
    }).catch(() => fallbackCopy(text, successMsg));
  } else {
    fallbackCopy(text, successMsg);
  }
}

function fallbackCopy(text, successMsg = 'Kode LaTeX MEBT berhasil disalin!') {
  const ta = document.createElement('textarea');
  ta.value = text;
  ta.style.position = 'fixed';
  ta.style.opacity = '0';
  document.body.appendChild(ta);
  ta.select();
  try {
    document.execCommand('copy');
    showToast(successMsg);
  } catch (e) {
    showToast('Gagal menyalin otomatis.');
  }
  ta.remove();
}

// =========================================================================
// 8. EVENT LISTENERS & INITIALIZATION
// =========================================================================
function bindEvents() {
  // Main Tabs
  const tabAuto = document.getElementById('tab-auto');
  const tabDet = document.getElementById('tab-det');
  const tabManual = document.getElementById('tab-manual');
  const panelAuto = document.getElementById('panel-auto');
  const panelDet = document.getElementById('panel-det');
  const panelManual = document.getElementById('panel-manual');

  const activeCls = 'px-2.5 sm:px-3 py-1.5 text-xs sm:text-sm font-medium rounded-lg transition bg-white text-indigo-700 shadow-sm flex items-center gap-1.5';
  const inactiveCls = 'px-2.5 sm:px-3 py-1.5 text-xs sm:text-sm font-medium rounded-lg transition text-slate-600 hover:text-slate-900 flex items-center gap-1.5';

  function setActiveTab(name) {
    state.activeTab = name;
    tabAuto.className = name === 'auto' ? activeCls : inactiveCls;
    tabDet.className = name === 'det' ? activeCls : inactiveCls;
    tabManual.className = name === 'manual' ? activeCls : inactiveCls;
    tabAuto.setAttribute('aria-selected', String(name === 'auto'));
    tabDet.setAttribute('aria-selected', String(name === 'det'));
    tabManual.setAttribute('aria-selected', String(name === 'manual'));
    panelAuto.classList.toggle('hidden', name !== 'auto');
    panelDet.classList.toggle('hidden', name !== 'det');
    panelManual.classList.toggle('hidden', name !== 'manual');
    if (name === 'manual' && state.manualHistory.length === 0) syncManualFromInput();
    if (name === 'det') renderDeterminantResults();
  }

  tabAuto.addEventListener('click', () => setActiveTab('auto'));
  tabDet.addEventListener('click', () => setActiveTab('det'));
  tabManual.addEventListener('click', () => setActiveTab('manual'));

  // Make Square helper button in Determinant tab
  document.getElementById('btn-make-square').addEventListener('click', () => {
    if (state.augmented) {
      state.cols = Math.min(8, state.rows + 1);
      if (state.cols - 1 !== state.rows) state.rows = state.cols - 1;
    } else {
      state.cols = state.rows;
    }
    state.manualHistory = [];
    renderInputGrid();
    runCalculation(true);
    syncManualFromInput();
    showToast('Ukuran matriks disesuaikan menjadi persegi.');
  });

  // Copy Determinant LaTeX
  document.getElementById('btn-copy-det-latex').addEventListener('click', () => {
    copyText(generateDetLatexString(), 'Kode LaTeX Determinan berhasil disalin!');
  });

  // Dimensions
  document.getElementById('btn-rows-dec').addEventListener('click', () => {
    if (state.rows > 1) {
      state.rows--;
      renderInputGrid();
      runCalculation(true);
    }
  });
  document.getElementById('btn-rows-inc').addEventListener('click', () => {
    if (state.rows < 8) {
      state.rows++;
      renderInputGrid();
      runCalculation(true);
    }
  });
  document.getElementById('btn-cols-dec').addEventListener('click', () => {
    if (state.cols > 1) {
      state.cols--;
      renderInputGrid();
      runCalculation(true);
    }
  });
  document.getElementById('btn-cols-inc').addEventListener('click', () => {
    if (state.cols < 8) {
      state.cols++;
      renderInputGrid();
      runCalculation(true);
    }
  });

  // Augmented toggle
  document.getElementById('toggle-augmented').addEventListener('change', (e) => {
    state.augmented = e.target.checked;
    renderInputGrid();
    runCalculation(false);
    renderManualPanel();
  });

  // Format toggle
  const btnFrac = document.getElementById('fmt-fraction');
  const btnDec = document.getElementById('fmt-decimal');
  btnFrac.addEventListener('click', () => {
    state.format = 'fraction';
    btnFrac.className = 'px-2.5 py-1 text-xs font-medium rounded-md bg-white text-indigo-700 shadow-sm transition';
    btnDec.className = 'px-2.5 py-1 text-xs font-medium rounded-md text-slate-600 hover:text-slate-900 transition';
    runCalculation(false);
    renderManualPanel();
  });
  btnDec.addEventListener('click', () => {
    state.format = 'decimal';
    btnDec.className = 'px-2.5 py-1 text-xs font-medium rounded-md bg-white text-indigo-700 shadow-sm transition';
    btnFrac.className = 'px-2.5 py-1 text-xs font-medium rounded-md text-slate-600 hover:text-slate-900 transition';
    runCalculation(false);
    renderManualPanel();
  });

  // Presets
  document.querySelectorAll('.preset-btn').forEach(btn => {
    btn.addEventListener('click', () => {
      const p = PRESETS[btn.dataset.preset];
      if (!p) return;
      state.rows = p.rows;
      state.cols = p.cols;
      state.augmented = p.augmented;
      state.rawValues = p.values.map(r => [...r]);
      state.manualHistory = [];
      renderInputGrid();
      runCalculation(true);
      syncManualFromInput();
      showToast(`Contoh "${btn.textContent.trim()}" dimuat.`);
    });
  });

  // Random Matrix
  document.getElementById('btn-random').addEventListener('click', () => {
    state.rawValues = Array.from({ length: state.rows }, () =>
      Array.from({ length: state.cols }, () => String(Math.floor(Math.random() * 11) - 4))
    );
    state.manualHistory = [];
    renderInputGrid();
    runCalculation(true);
    syncManualFromInput();
    showToast('Matriks acak berhasil dibuat.');
  });

  // Clear to zero
  document.getElementById('btn-clear').addEventListener('click', () => {
    state.rawValues = Array.from({ length: state.rows }, () => Array(state.cols).fill('0'));
    state.manualHistory = [];
    renderInputGrid();
    runCalculation(true);
    syncManualFromInput();
  });

  // Calculate button
  document.getElementById('btn-calculate').addEventListener('click', () => {
    state.manualHistory = [];
    runCalculation(true);
    syncManualFromInput();
    showToast('MEBT berhasil dihitung dengan metode OBE!');
  });

  // Copy LaTeX
  document.getElementById('btn-copy-latex').addEventListener('click', () => {
    copyText(generateLatexString());
  });

  // Step view toggle
  const viewAll = document.getElementById('view-all-steps');
  const viewSlide = document.getElementById('view-slide-steps');
  viewAll.addEventListener('click', () => {
    state.stepView = 'all';
    viewAll.className = 'px-3 py-1 text-xs font-medium rounded-md bg-indigo-50 text-indigo-700 transition inline-flex items-center gap-1';
    viewSlide.className = 'px-3 py-1 text-xs font-medium rounded-md text-slate-600 hover:text-slate-900 transition inline-flex items-center gap-1';
    renderStepsList();
  });
  viewSlide.addEventListener('click', () => {
    state.stepView = 'slide';
    viewSlide.className = 'px-3 py-1 text-xs font-medium rounded-md bg-indigo-50 text-indigo-700 transition inline-flex items-center gap-1';
    viewAll.className = 'px-3 py-1 text-xs font-medium rounded-md text-slate-600 hover:text-slate-900 transition inline-flex items-center gap-1';
    renderStepsList();
  });

  // Slide navigation
  document.getElementById('btn-step-first').addEventListener('click', () => { state.currentSlide = 0; renderStepsList(); });
  document.getElementById('btn-step-prev').addEventListener('click', () => { if (state.currentSlide > 0) { state.currentSlide--; renderStepsList(); } });
  document.getElementById('btn-step-next').addEventListener('click', () => { if (state.currentSlide < state.steps.length - 1) { state.currentSlide++; renderStepsList(); } });
  document.getElementById('btn-step-last').addEventListener('click', () => { state.currentSlide = state.steps.length - 1; renderStepsList(); });

  // Manual OBE controls
  document.getElementById('btn-op-swap').addEventListener('click', () => {
    showManualError('');
    const r1 = Number(document.getElementById('op-swap-r1').value);
    const r2 = Number(document.getElementById('op-swap-r2').value);
    if (r1 === r2) {
      showManualError('Pilih dua baris yang berbeda untuk ditukar.');
      return;
    }
    state.manualHistory.push({
      prev: cloneMatrix(state.manualMatrix),
      notation: `${rowLabel(r1)} ↔ ${rowLabel(r2)}`
    });
    const tmp = state.manualMatrix[r1];
    state.manualMatrix[r1] = state.manualMatrix[r2];
    state.manualMatrix[r2] = tmp;
    renderManualPanel();
  });

  document.getElementById('btn-op-scale').addEventListener('click', () => {
    showManualError('');
    const r = Number(document.getElementById('op-scale-r').value);
    let k;
    try {
      k = Fraction.parse(document.getElementById('op-scale-k').value);
    } catch (err) {
      showManualError(err.message);
      return;
    }
    if (k.isZero()) {
      showManualError('Skalar k tidak boleh bernilai 0 pada OBE perkalian baris.');
      return;
    }
    state.manualHistory.push({
      prev: cloneMatrix(state.manualMatrix),
      notation: `${formatScalar(k, state.format)} · ${rowLabel(r)} → ${rowLabel(r)}`
    });
    state.manualMatrix[r] = state.manualMatrix[r].map(v => v.mul(k));
    renderManualPanel();
  });

  document.getElementById('btn-op-add').addEventListener('click', () => {
    showManualError('');
    const target = Number(document.getElementById('op-add-target').value);
    const source = Number(document.getElementById('op-add-source').value);
    if (target === source) {
      showManualError('Baris target dan baris sumber harus berbeda.');
      return;
    }
    let k;
    try {
      k = Fraction.parse(document.getElementById('op-add-k').value);
    } catch (err) {
      showManualError(err.message);
      return;
    }
    if (k.isZero()) {
      showManualError('Skalar k tidak boleh 0 (tidak mengubah matriks).');
      return;
    }
    state.manualHistory.push({
      prev: cloneMatrix(state.manualMatrix),
      notation: formatAddNotation(target, source, k, state.format)
    });
    for (let c = 0; c < state.manualMatrix[0].length; c++) {
      state.manualMatrix[target][c] = state.manualMatrix[target][c].add(k.mul(state.manualMatrix[source][c]));
    }
    renderManualPanel();
  });

  document.getElementById('manual-undo').addEventListener('click', () => {
    showManualError('');
    const last = state.manualHistory.pop();
    if (last) {
      state.manualMatrix = last.prev;
      renderManualPanel();
    }
  });

  document.getElementById('manual-reset').addEventListener('click', () => {
    showManualError('');
    syncManualFromInput();
    showToast('Matriks latihan direset ke kondisi awal.');
  });

  document.getElementById('manual-auto-finish').addEventListener('click', () => {
    showManualError('');
    const res = computeGaussJordan(state.manualMatrix, state.augmented);
    if (res.steps.length <= 1) {
      showToast('Matriks sudah dalam bentuk MEBT!');
      return;
    }
    for (let i = 1; i < res.steps.length; i++) {
      state.manualHistory.push({
        prev: cloneMatrix(res.steps[i - 1].matrix),
        notation: res.steps[i].notation
      });
    }
    state.manualMatrix = res.finalMatrix;
    renderManualPanel();
    showToast(`Diselesaikan otomatis dalam ${res.steps.length - 1} langkah OBE!`);
  });
}

// Boot
window.addEventListener('DOMContentLoaded', () => {
  if (window.lucide && typeof window.lucide.createIcons === 'function') {
    window.lucide.createIcons();
  }
  bindEvents();
  renderInputGrid();
  runCalculation(true);
  syncManualFromInput();
});
