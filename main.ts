import { mkdirSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";

// ===================== 可调确定性预算参数 (v9.10 · 极速剪枝版：保 843,270，压进 ≤22s，防决赛超时) =====================
// 核心优化（基于 v9.9 实测 843,270 / 60-63s PROFILE 精准手术）：
// 1. 保留全套核心加速底座：4-bit 精确 prunP1Big (67.2 MiB) + 2.89 MiB 8角 PDB (prunCorner8) + Lazy 3 轴
//    + 专用尾搜 ida1_3ax + maxTotalLen = bestLen - 1 - lenY + 4M MITM 表（总常驻内存 ~119 MB << 512 MB）；
// 2. 砍掉实测零产出阶段（立省 ~20.1s）：砍掉 S13_17 (12.9s)、砍掉 S13_18 (3.2s)、E2B 收紧至仅 bestLen >= 18 且仅 |Y|=1..3 (~0.3s)；
// 3. 热循环三项零损耗提速（S14 单节点吞吐显著提升）：
//    (a) nRemT=9 改为懒回放 pCp（仅首条过 prunP1Big 子节点回放，省 ~50% cpMove18 查表），并直接传 ncp 进专用 ida1_remT8（100% 消除 nRemT=8 的 pCp 重复回放）；
//    (b) nRemT=8 拆分 ax1 / ax2 独立懒回放（ax1 淘汰 78.6%，ax2 回放次数直降 4.5x）；
//    (c) 全线改为先查 prunFS（1.01 MB，剪枝率全层高于 prunTS）再查 prunTS，复用 fs = nfl * 495 + nsl；
// 4. S14_18 聚焦零开销最高效双片 (12,2) + (13,1)（去掉高设置开销的 (10,4)/(11,3)），预计算 696 候选全部 3 轴 + cp0 坐标
//    并在 6 面完整块 [0..5]/[6..11]/[12..17] 上交替扫 (12,2) 与 (13,1)，配合确定性全局配额池 (260M) + 单题上限 (190M)；
// 5. 自包含集成 18 行入口驱动，直接 `node main.ts` 可跑，0 不可擦除语法，两次运行逐字节一致。

const P1A_FAST_NODES = 25_000;        // Stage 1A (所有题): |Y|=0 d1 <= 10，极速收紧 bestLen
const P1A_DEEP_NODES = 1_600_000;     // Stage 1B (所有题): |Y|=0 d1 = 11..12 (100% 扫满不截断)
const E2A_Y1_NODES = 25_000;          // Stage 2 (E2A, 所有题): |Y|=1 d1 <= 10 (S <= 11)
const E2A_Y2_NODES = 4_000;           // Stage 2 (E2A, 所有题): |Y|=2 d1 <= 9 (S <= 11)
const E2A_Y3_NODES = 800;             // Stage 2 (E2A, 所有题): |Y|=3 d1 <= 8 (S <= 11)

// Stage 4 (E2B-18): 仅对 bestLen >= 18 扫精确 S = 12 (|Y|=1..3)，单硬题 ~0.3s，决赛强兜底
const E2B_Y1_NODES = 160_000;
const E2B_Y2_NODES = 20_000;
const E2B_Y3_NODES = 2_000;

// Stage 5 (S14-18): 仅对仍 bestLen >= 18 按 6 面完整块轮扫 (12,2) + (13,1)（命中 <= 17 立即早停）
const S14_GLOBAL_NODES = 260_000_000; // 全 10 题确定性 S=14 节点总池 (防决赛多硬题超时，最坏 << 60s)
const S14_CUBE_NODES = 190_000_000;   // 单道 >=18 硬题最多分配 190M 节点
const S14_Y2_CAP_FM = 50_000;         // (12,2) 单根步单候选硬上限
const S14_Y1_CAP_FM = 600_000;        // (13,1) 单根步单候选硬上限

// 可选分段性能剖析开关：仅在环境变量 PROFILE_SOLVER=1 时生效，默认零开销、零额外输出
const PROFILE = typeof process !== "undefined" && process.env.PROFILE_SOLVER === "1";
const _stderr = PROFILE ? process.stderr : null;
let profCubeIdx = 0;
let profTotInit = 0, profTotP1A = 0, profTotE2A = 0, profTotE3A = 0;
let profTotE2B = 0, profTotS14_18 = 0;

// 确定性全局 S=14 节点配额池（绝不看时钟，保证两次运行逐字节一致）
let s14GlobalLeft = S14_GLOBAL_NODES;
let lastNodesUsed = 0;

// ===================== 基础常量 =====================
const FACE_CHARS = "URFDLB";
const POW_CHARS = ["", "2", "'"];
const OPP_FACE = new Int8Array([3, 4, 5, 0, 1, 2]);
const INV_MOVE = new Int8Array(18);
const MOVE_NAMES: string[] = [];
for (let f = 0; f < 6; f++) {
  for (let p = 0; p < 3; p++) {
    INV_MOVE[f * 3 + p] = f * 3 + (2 - p);
    MOVE_NAMES.push(FACE_CHARS[f] + POW_CHARS[p]);
  }
}

const G1_MOVES = new Int8Array([0, 1, 2, 4, 7, 9, 10, 11, 13, 16]);
const G1_FACE = new Int8Array([0, 0, 0, 1, 2, 3, 3, 3, 4, 5]);
const NON_G1_MOVES = new Int8Array([3, 5, 6, 8, 12, 14, 15, 17]);
const NON_G1_FACE = new Int8Array([1, 1, 2, 2, 4, 4, 5, 5]);
const IS_G1 = new Uint8Array(18);
for (let i = 0; i < 10; i++) IS_G1[G1_MOVES[i]] = 1;

// 根步面分散顺序：每 6 步覆盖全部 6 面 ([0..5]=+90°, [6..11]=180°, [12..17]=-90°)
const ROOT_MOVES = new Int8Array([3, 6, 12, 15, 0, 9, 4, 7, 13, 16, 1, 10, 5, 8, 14, 17, 2, 11]);

// 预计算各 lastF (0..5, 6=无上一步) 下的合法后继步
const NEXT_M = new Int8Array(7 * 18);
const NEXT_F = new Int8Array(7 * 18);
const NEXT_LEN = new Int8Array(7);
const NEXT_NG1_NI = new Int8Array(7 * 8);
const NEXT_NG1_M = new Int8Array(7 * 8);
const NEXT_NG1_LEN = new Int8Array(7);
const NEXT_G1_I = new Int8Array(7 * 10);
const NEXT_G1_F = new Int8Array(7 * 10);
const NEXT_G1_LEN = new Int8Array(7);

for (let lf = 0; lf <= 6; lf++) {
  let c1 = 0, c2 = 0, c3 = 0;
  if (lf === 6) {
    for (let i = 0; i < 18; i++) {
      const m = ROOT_MOVES[i];
      NEXT_M[6 * 18 + i] = m;
      NEXT_F[6 * 18 + i] = (m / 3) | 0;
    }
    NEXT_LEN[6] = 18;
  } else {
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (face === lf || (face === OPP_FACE[lf] && face < lf)) continue;
      NEXT_M[lf * 18 + c1] = m;
      NEXT_F[lf * 18 + c1] = face;
      c1++;
    }
    NEXT_LEN[lf] = c1;
  }
  for (let ni = 0; ni < 8; ni++) {
    const face = NON_G1_FACE[ni];
    if (lf < 6 && (face === lf || (face === OPP_FACE[lf] && face < lf))) continue;
    NEXT_NG1_NI[lf * 8 + c2] = ni;
    NEXT_NG1_M[lf * 8 + c2] = NON_G1_MOVES[ni];
    c2++;
  }
  NEXT_NG1_LEN[lf] = c2;
  for (let mi = 0; mi < 10; mi++) {
    const face = G1_FACE[mi];
    if (lf < 6 && (face === lf || (face === OPP_FACE[lf] && face < lf))) continue;
    NEXT_G1_I[lf * 10 + c3] = mi;
    NEXT_G1_F[lf * 10 + c3] = face;
    c3++;
  }
  NEXT_G1_LEN[lf] = c3;
}

const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const CORNER_COLOR = [
  [0, 1, 2], [0, 2, 4], [0, 4, 5], [0, 5, 1],
  [3, 2, 1], [3, 4, 2], [3, 5, 4], [3, 1, 5],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const EDGE_COLOR = [
  [0, 1], [0, 2], [0, 4], [0, 5],
  [3, 1], [3, 2], [3, 4], [3, 5],
  [2, 1], [2, 4], [5, 4], [5, 1],
];

// ===================== Cubie 与零 GC 原地运算 =====================
interface Cubie { cp: Uint8Array; co: Uint8Array; ep: Uint8Array; eo: Uint8Array; }

function allocCubie(): Cubie {
  return { cp: new Uint8Array(8), co: new Uint8Array(8), ep: new Uint8Array(12), eo: new Uint8Array(12) };
}
function makeCubie(cp: number[], co: number[], ep: number[], eo: number[]): Cubie {
  return { cp: Uint8Array.from(cp), co: Uint8Array.from(co), ep: Uint8Array.from(ep), eo: Uint8Array.from(eo) };
}
function copyCubie(src: Cubie, dst: Cubie): void {
  dst.cp.set(src.cp); dst.co.set(src.co); dst.ep.set(src.ep); dst.eo.set(src.eo);
}
function multCubieInto(a: Cubie, b: Cubie, out: Cubie): void {
  const acp = a.cp, aco = a.co, aep = a.ep, aeo = a.eo;
  const bcp = b.cp, bco = b.co, bep = b.ep, beo = b.eo;
  const ocp = out.cp, oco = out.co, oep = out.ep, oeo = out.eo;
  for (let i = 0; i < 8; i++) {
    const k = bcp[i]; ocp[i] = acp[k];
    const s = aco[k] + bco[i]; oco[i] = s >= 3 ? s - 3 : s;
  }
  for (let i = 0; i < 12; i++) {
    const k = bep[i]; oep[i] = aep[k]; oeo[i] = aeo[k] ^ beo[i];
  }
}
function multPermOnlyInto(a: Cubie, b: Cubie, out: Cubie): void {
  const acp = a.cp, aep = a.ep, bcp = b.cp, bep = b.ep, ocp = out.cp, oep = out.ep;
  for (let i = 0; i < 8; i++) ocp[i] = acp[bcp[i]];
  for (let i = 0; i < 12; i++) oep[i] = aep[bep[i]];
}
function multCubie(a: Cubie, b: Cubie): Cubie { const o = allocCubie(); multCubieInto(a, b, o); return o; }
function invCubie(a: Cubie): Cubie {
  const o = allocCubie();
  for (let i = 0; i < 8; i++) { const k = a.cp[i]; o.cp[k] = i; o.co[k] = a.co[i] === 0 ? 0 : 3 - a.co[i]; }
  for (let i = 0; i < 12; i++) { const k = a.ep[i]; o.ep[k] = i; o.eo[k] = a.eo[i]; }
  return o;
}
function isSolved(a: Cubie): boolean {
  for (let i = 0; i < 8; i++) if (a.cp[i] !== i || a.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (a.ep[i] !== i || a.eo[i] !== 0) return false;
  return true;
}
function eqCubie(a: Cubie, b: Cubie): boolean {
  for (let i = 0; i < 8; i++) if (a.cp[i] !== b.cp[i] || a.co[i] !== b.co[i]) return false;
  for (let i = 0; i < 12; i++) if (a.ep[i] !== b.ep[i] || a.eo[i] !== b.eo[i]) return false;
  return true;
}

const ID = makeCubie(
  [0, 1, 2, 3, 4, 5, 6, 7], [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
);
const BASE_MOVES: Cubie[] = [
  makeCubie([3, 0, 1, 2, 4, 5, 6, 7], [0, 0, 0, 0, 0, 0, 0, 0], [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  makeCubie([4, 1, 2, 0, 7, 5, 6, 3], [2, 0, 0, 1, 1, 0, 0, 2], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  makeCubie([1, 5, 2, 3, 0, 4, 6, 7], [1, 2, 0, 0, 2, 1, 0, 0], [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0]),
  makeCubie([0, 1, 2, 3, 5, 6, 7, 4], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  makeCubie([0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 2, 0, 0, 2, 1, 0], [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  makeCubie([0, 1, 3, 7, 4, 5, 2, 6], [0, 0, 1, 2, 0, 0, 2, 1], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1]),
];
const MOVES: Cubie[] = [];
for (let f = 0; f < 6; f++) {
  const m1 = BASE_MOVES[f], m2 = multCubie(m1, m1), m3 = multCubie(m2, m1);
  MOVES.push(m1, m2, m3);
}

// ===================== 3 轴旋转 (S_URF3) 与 16 对称性 (D4h) =====================
const S_URF3 = makeCubie([0, 4, 5, 1, 3, 7, 6, 2], [1, 2, 1, 2, 2, 1, 2, 1], [1, 8, 5, 9, 3, 11, 7, 10, 0, 4, 6, 2], [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1]);
const S_URF3_INV = invCubie(S_URF3);
const conjTmp = allocCubie();
function conjURF3(c: Cubie): Cubie { return multCubie(multCubie(S_URF3, c), S_URF3_INV); }
function conjURF3Into(c: Cubie, out: Cubie): void {
  multCubieInto(S_URF3, c, conjTmp);
  multCubieInto(conjTmp, S_URF3_INV, out);
}

const S_F2 = makeCubie([5, 4, 7, 6, 1, 0, 3, 2], [0, 0, 0, 0, 0, 0, 0, 0], [6, 5, 4, 7, 2, 1, 0, 3, 9, 8, 11, 10], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
const S_U4 = makeCubie([3, 0, 1, 2, 7, 4, 5, 6], [0, 0, 0, 0, 0, 0, 0, 0], [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]);
const S_LR2_CP = [1, 0, 3, 2, 5, 4, 7, 6], S_LR2_EP = [2, 1, 0, 3, 6, 5, 4, 7, 9, 8, 11, 10];
const ROT8: Cubie[] = [], ROT8_INV: Cubie[] = [];
for (let f2 = 0; f2 < 2; f2++) {
  for (let u4 = 0; u4 < 4; u4++) {
    let r = ID;
    if (f2) r = multCubie(r, S_F2);
    for (let k = 0; k < u4; k++) r = multCubie(r, S_U4);
    ROT8.push(r); ROT8_INV.push(invCubie(r));
  }
}
function conjLR2(c: Cubie): Cubie {
  const o = allocCubie();
  for (let i = 0; i < 8; i++) { o.cp[i] = S_LR2_CP[c.cp[S_LR2_CP[i]]]; const v = c.co[S_LR2_CP[i]]; o.co[i] = v === 0 ? 0 : 3 - v; }
  for (let i = 0; i < 12; i++) { o.ep[i] = S_LR2_EP[c.ep[S_LR2_EP[i]]]; o.eo[i] = c.eo[S_LR2_EP[i]]; }
  return o;
}
function applySym(sIdx: number, c: Cubie): Cubie {
  const cur = (sIdx & 1) ? conjLR2(c) : c;
  return multCubie(multCubie(ROT8[sIdx >> 1], cur), ROT8_INV[sIdx >> 1]);
}

const URF3_MOVE_MAP = new Int8Array(18);
const URF3_MAP2 = new Int8Array(18);
const AX_INV_MAP: Int8Array[] = [];
const MOVE_SYM = new Int8Array(16 * 18);
const SYM_MULT = new Uint8Array(16 * 16);
const SYM_INV = new Uint8Array(16);

// ===================== 坐标编码与零循环叶子加速表 =====================
const COMB = new Uint16Array(13 * 5);
for (let n = 0; n <= 12; n++) {
  COMB[n * 5] = 1;
  for (let k = 1; k <= Math.min(n, 4); k++) COMB[n * 5 + k] = COMB[(n - 1) * 5 + k - 1] + COMB[(n - 1) * 5 + k];
}
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const POW3 = new Int16Array([729, 243, 81, 27, 9, 3, 1, 0]);
const FLIP_BIT = new Int32Array([1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1, 0]);
const DELTA_CO = new Int8Array([0, 1, 2, 0, 1, -1, 0, -2, -1]);

function binom(n: number, k: number): number {
  if (k < 0 || k > n) return 0;
  let r = 1; for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1); return r;
}
const SL_S3 = new Int16Array(12), SL_S2 = new Int16Array(12), SL_S1 = new Int16Array(12), SL_S0 = new Int16Array(12);
for (let p = 0; p < 12; p++) {
  SL_S3[p] = 495 + binom(p, 3) - binom(p + 1, 4);
  SL_S2[p] = binom(p, 2) - binom(p + 1, 3);
  SL_S1[p] = binom(p, 1) - binom(p + 1, 2);
  SL_S0[p] = -binom(p + 1, 1);
}
const leafCK = new Uint8Array(32), leafCA = new Uint8Array(32), leafHasFlip = new Uint8Array(8);
const leafEF = new Uint8Array(32), leafEPre = new Uint8Array(32);
for (let ni = 0; ni < 8; ni++) {
  const mv = MOVES[INV_MOVE[NON_G1_MOVES[ni]]];
  let ci = 0, fi = 0, pi = 0;
  for (let k = 0; k < 8; k++) if (mv.co[k] !== 0) { leafCK[ni * 4 + ci] = k; leafCA[ni * 4 + ci] = mv.co[k]; ci++; }
  for (let k = 0; k < 12; k++) {
    if (mv.eo[k] === 1) leafEF[ni * 4 + fi++] = k;
    if (mv.ep[k] >= 8) leafEPre[ni * 4 + pi++] = k;
  }
  leafHasFlip[ni] = fi > 0 ? 1 : 0;
}

function permToIdx(arr: Uint8Array | number[], offset: number, n: number, sub = 0): number {
  let idx = 0;
  for (let i = 0; i < n - 1; i++) {
    let cnt = 0; const ai = arr[offset + i] - sub;
    for (let j = i + 1; j < n; j++) if (arr[offset + j] - sub < ai) cnt++;
    idx = idx * (n - i) + cnt;
  }
  return idx;
}
const permValsBuf = new Uint8Array(8);
function idxToPermInto(idx: number, n: number, out: Uint8Array): void {
  for (let i = 0; i < n; i++) permValsBuf[i] = i;
  let rem = n;
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (idx / f) | 0;
    idx -= q * f;
    out[i] = permValsBuf[q];
    rem--;
    for (let j = q; j < rem; j++) permValsBuf[j] = permValsBuf[j + 1];
  }
}
function getTwist(co: Uint8Array): number { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; }
function setTwist(t: number): Uint8Array {
  const co = new Uint8Array(8); let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; sum += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3; return co;
}
function getFlip(eo: Uint8Array): number { let fl = 0; for (let i = 0; i < 11; i++) fl = (fl << 1) | eo[i]; return fl; }
function setFlip(fl: number): Uint8Array {
  const eo = new Uint8Array(12); let par = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = fl & 1; par ^= eo[i]; fl >>= 1; }
  eo[11] = par; return eo;
}
function getSlice(ep: Uint8Array): number {
  let s = 0, k = 4;
  for (let i = 11; i >= 0; i--) { if (ep[i] >= 8) { if (--k === 0) break; } else s += COMB[i * 5 + k - 1]; }
  return s;
}
const ssValsBuf = new Uint8Array(4);
function getSS(ep: Uint8Array): number {
  let s = 0, k = 4;
  for (let i = 11; i >= 0; i--) {
    if (ep[i] >= 8) { ssValsBuf[--k] = ep[i] - 8; if (k === 0) break; }
    else s += COMB[i * 5 + k - 1];
  }
  return s * 24 + permToIdx(ssValsBuf, 0, 4);
}
const ssPerm4Buf = new Uint8Array(4);
function setSS(ss: number): Uint8Array {
  let s = (ss / 24) | 0;
  idxToPermInto(ss - s * 24, 4, ssPerm4Buf);
  const ep = new Uint8Array(12); let k = 4, other = 0, pi = 3;
  for (let i = 11; i >= 0; i--) {
    const c = COMB[i * 5 + k - 1];
    if (k > 0 && s >= c) { s -= c; ep[i] = other++; } else if (k > 0) { ep[i] = 8 + ssPerm4Buf[pi--]; k--; } else ep[i] = other++;
  }
  return ep;
}

// ===================== 全局查表：67.2MB 4-bit 大表 + 2.89MB 8角 PDB + 38MB 4M MITM (总 ~119MB) =====================
const twistMove = new Uint16Array(2187 * 18);
const flipMove = new Uint16Array(2048 * 18);
const sliceMove = new Uint16Array(495 * 18);
const ssMove18 = new Uint16Array(11880 * 18);
const ssToSlice = new Uint16Array(11880);
const cpMove18 = new Uint16Array(40320 * 18);
const cpMove10 = new Uint16Array(40320 * 10);
const epMove10 = new Uint16Array(40320 * 10);
const spMove10 = new Uint8Array(24 * 10);

const prunTS = new Uint8Array(2187 * 495);
const prunFS = new Uint8Array(2048 * 495);
const prunCP = new Uint8Array(40320 * 24);
const prunEP = new Uint8Array(40320 * 24);

const twistSym = new Uint16Array(2187 * 16);
const flipSym = new Uint16Array(2048 * 16);
const sliceSym = new Uint16Array(495 * 16);
const sliceFlipXor = new Uint16Array(495 * 16);
const sliceMinVal = new Uint16Array(495);
const sliceMinOff = new Uint16Array(496);
const sliceMinSyms = new Uint8Array(495 * 16);

// 4-bit 精确 Phase-1 大表 (64,430 FlipSlice 类 × 2,187 Twist，d=0..8 精确，>=9 记 9，67.2 MiB)
const fsSymPacked = new Uint32Array(2048 * 495);
const prunP1Big = new Uint8Array(Math.ceil((64430 * 2187) / 2));

// 4-bit 精确 8 角 PDB (2,768 cp D4h 类 × 2,187 Twist，d=0..9 精确，>=10 记 10，2.89 MiB 常驻 L3)
const cpSymPacked = new Uint32Array(40320);
const prunCorner8 = new Uint8Array(Math.ceil((2768 * 2187) / 2));

// Engine 2: 短尾段 Y (|Y| = 1..3, 8 + 108 + 1440 = 1556 条)
interface ShortYEntry { moves: Int8Array; cubie: Cubie; lastF: number; }
const SHORT_Y: ShortYEntry[] = [];
const shortYOff = new Int32Array(4); // [0, 8, 116, 1556]

// Engine 3: 16x 破缺 MITM Y-Table (d_Y <= 7, 4M 槽 = 36 MB + 2 MB 布隆过滤器)
const Y_BITS = 22, Y_CAP = 1 << Y_BITS, Y_MASK = Y_CAP - 1;
const yKeys = new Uint32Array(Y_CAP);
const yMoves = new Uint32Array(Y_CAP);
const yMeta = new Uint8Array(Y_CAP);
const yBloom = new Uint32Array(1 << 19); // 2 MB = 16,777,216 bits (2^24)

// Stage 5 S14 预计算候选坐标缓冲 (48 + 648 = 696 候选 × 10 u16 = 13.9 KB，跨 fm 零重复建坐标)
const S14_MAX_CANDS = 696;
const s14T0 = new Uint16Array(S14_MAX_CANDS);
const s14F0 = new Uint16Array(S14_MAX_CANDS);
const s14Sl0 = new Uint16Array(S14_MAX_CANDS);
const s14Cp0 = new Uint16Array(S14_MAX_CANDS);
const s14T1 = new Uint16Array(S14_MAX_CANDS);
const s14F1 = new Uint16Array(S14_MAX_CANDS);
const s14Sl1 = new Uint16Array(S14_MAX_CANDS);
const s14T2 = new Uint16Array(S14_MAX_CANDS);
const s14F2 = new Uint16Array(S14_MAX_CANDS);
const s14Sl2 = new Uint16Array(S14_MAX_CANDS);
const s14Ax = new Uint8Array(S14_MAX_CANDS);
const s14Dir = new Uint8Array(S14_MAX_CANDS);
const s14Yi = new Uint16Array(S14_MAX_CANDS);

const cubiePool: Cubie[] = Array.from({ length: 16 }, () => allocCubie());
const leafCubie = allocCubie(), tmpCubieA = allocCubie(), tmpCubieB = allocCubie(), e2Cubie = allocCubie();
const ax1Cubie = allocCubie(), ax2Cubie = allocCubie();
const epBufA = new Uint8Array(12), epBufB = new Uint8Array(12);
const cPosBuf = new Uint8Array(8), ePosBuf = new Uint8Array(12);
const e2Lb1Cache = new Uint8Array(6 * 1556);
let isInitialized = false;

let outCanon = 0, outSym = 0;
function canonicalizeFast(t: number, fl: number, sl: number): void {
  const start = sliceMinOff[sl], end = sliceMinOff[sl + 1];
  const tOff = t << 4, fOff = fl << 4, sOff = sl << 4;
  let s = sliceMinSyms[start];
  let minTf = (twistSym[tOff + s] << 11) | (flipSym[fOff + s] ^ sliceFlipXor[sOff + s]);
  let minS = s;
  for (let i = start + 1; i < end; i++) {
    s = sliceMinSyms[i];
    const tf = (twistSym[tOff + s] << 11) | (flipSym[fOff + s] ^ sliceFlipXor[sOff + s]);
    if (tf < minTf) { minTf = tf; minS = s; }
  }
  outCanon = (minTf * 495 + sliceMinVal[sl]) >>> 0;
  outSym = minS;
}

function getP1Bound(t: number, fl: number, sl: number): number {
  const fs = (fl * 495 + sl) | 0;
  const p = fsSymPacked[fs];
  const idx = (p >>> 4) + twistSym[(t << 4) | (p & 15)];
  const d = (prunP1Big[idx >>> 1] >>> ((idx & 1) << 2)) & 15;
  if (d < 9) return d;
  const a = prunFS[fs], b = prunTS[t * 495 + sl];
  const ab = a > b ? a : b;
  return ab > 9 ? ab : 9;
}

function buildBFSPrun(out: Uint8Array, moveA: Uint16Array, moveB: Uint16Array | Uint8Array, nA: number, nB: number, nMoves: number): void {
  out.fill(255);
  const q = new Int32Array(nA * nB);
  let head = 0, tail = 0;
  out[0] = 0; q[tail++] = 0;
  while (head < tail) {
    const st = q[head++], d = out[st] + 1;
    const a = (st / nB) | 0, b = st - a * nB;
    const aOff = a * nMoves, bOff = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const ns = moveA[aOff + m] * nB + moveB[bOff + m];
      if (out[ns] === 255) { out[ns] = d; q[tail++] = ns; }
    }
  }
}

export function initSolver(): void {
  if (isInitialized) return;
  isInitialized = true;
  s14GlobalLeft = S14_GLOBAL_NODES;
  const tInit0 = PROFILE ? performance.now() : 0;

  for (let m = 0; m < 18; m++) {
    const cm = conjURF3(MOVES[m]);
    for (let k = 0; k < 18; k++) if (eqCubie(cm, MOVES[k])) { URF3_MOVE_MAP[m] = k; break; }
  }
  for (let m = 0; m < 18; m++) URF3_MAP2[m] = URF3_MOVE_MAP[URF3_MOVE_MAP[m]];
  AX_INV_MAP.push(
    Int8Array.from({ length: 18 }, (_, i) => i),
    Int8Array.from({ length: 18 }, (_, i) => URF3_MAP2[i]),
    Int8Array.from({ length: 18 }, (_, i) => URF3_MOVE_MAP[i])
  );
  for (let s = 0; s < 16; s++) {
    for (let m = 0; m < 18; m++) {
      const sm = applySym(s, MOVES[m]);
      for (let k = 0; k < 18; k++) if (eqCubie(sm, MOVES[k])) { MOVE_SYM[s * 18 + m] = k; break; }
    }
  }
  const probe = multCubie(MOVES[0], multCubie(MOVES[3], MOVES[6]));
  for (let s1 = 0; s1 < 16; s1++) {
    for (let s2 = 0; s2 < 16; s2++) {
      const c12 = applySym(s1, applySym(s2, probe));
      for (let s3 = 0; s3 < 16; s3++) {
        if (eqCubie(applySym(s3, probe), c12)) {
          SYM_MULT[s1 * 16 + s2] = s3;
          if (s3 === 0) SYM_INV[s1] = s2;
          break;
        }
      }
    }
  }

  for (let t = 0; t < 2187; t++) {
    const c: Cubie = { cp: ID.cp, co: setTwist(t), ep: ID.ep, eo: ID.eo };
    for (let m = 0; m < 18; m++) twistMove[t * 18 + m] = getTwist(multCubie(c, MOVES[m]).co);
    for (let s = 0; s < 16; s++) twistSym[(t << 4) + s] = getTwist(applySym(s, c).co);
  }
  for (let fl = 0; fl < 2048; fl++) {
    const c: Cubie = { cp: ID.cp, co: ID.co, ep: ID.ep, eo: setFlip(fl) };
    for (let m = 0; m < 18; m++) flipMove[fl * 18 + m] = getFlip(multCubie(c, MOVES[m]).eo);
    for (let s = 0; s < 16; s++) flipSym[(fl << 4) + s] = getFlip(applySym(s, c).eo);
  }

  const tmp12 = new Uint8Array(12);
  for (let ss = 0; ss < 11880; ss++) {
    ssToSlice[ss] = (ss / 24) | 0;
    const ep = setSS(ss), off = ss * 18;
    for (let m = 0; m < 18; m++) {
      const mep = MOVES[m].ep;
      for (let i = 0; i < 12; i++) tmp12[i] = ep[mep[i]];
      ssMove18[off + m] = getSS(tmp12);
    }
  }
  let symCursor = 0;
  for (let sl = 0; sl < 495; sl++) {
    const ssOff = sl * 24 * 18;
    for (let m = 0; m < 18; m++) sliceMove[sl * 18 + m] = ssToSlice[ssMove18[ssOff + m]];
    const c: Cubie = { cp: ID.cp, co: ID.co, ep: setSS(sl * 24), eo: ID.eo };
    let minSl = 495;
    for (let s = 0; s < 16; s++) {
      const sc = applySym(s, c), nsl = getSlice(sc.ep);
      sliceSym[(sl << 4) + s] = nsl;
      sliceFlipXor[(sl << 4) + s] = getFlip(sc.eo);
      if (nsl < minSl) minSl = nsl;
    }
    sliceMinVal[sl] = minSl; sliceMinOff[sl] = symCursor;
    for (let s = 0; s < 16; s++) if (sliceSym[(sl << 4) + s] === minSl) sliceMinSyms[symCursor++] = s;
  }
  sliceMinOff[495] = symCursor;
  for (let sp = 0; sp < 24; sp++) for (let mi = 0; mi < 10; mi++) spMove10[sp * 10 + mi] = ssMove18[sp * 18 + G1_MOVES[mi]];

  const p8 = new Uint8Array(8), tmp8 = new Uint8Array(8);
  for (let idx = 0; idx < 40320; idx++) {
    idxToPermInto(idx, 8, p8);
    const off18 = idx * 18, off10 = idx * 10;
    for (let m = 0; m < 18; m++) {
      const mcp = MOVES[m].cp;
      for (let i = 0; i < 8; i++) tmp8[i] = p8[mcp[i]];
      cpMove18[off18 + m] = permToIdx(tmp8, 0, 8);
    }
    for (let mi = 0; mi < 10; mi++) {
      const g1m = G1_MOVES[mi];
      cpMove10[off10 + mi] = cpMove18[off18 + g1m];
      const mep = MOVES[g1m].ep;
      for (let i = 0; i < 8; i++) tmp8[i] = p8[mep[i]];
      epMove10[off10 + mi] = permToIdx(tmp8, 0, 8);
    }
  }

  buildBFSPrun(prunTS, twistMove, sliceMove, 2187, 495, 18);
  buildBFSPrun(prunFS, flipMove, sliceMove, 2048, 495, 18);
  buildBFSPrun(prunCP, cpMove10, spMove10, 40320, 24, 10);
  buildBFSPrun(prunEP, epMove10, spMove10, 40320, 24, 10);
  const tInitSmall = PROFILE ? performance.now() : 0;

  // 构建 64,430 FlipSlice 等价类 + 稳定子自对称掩码 + 67.2 MiB 4-bit 精确 prunP1Big (d=0..8 精确，>=9 记 9)
  const canonMap = new Int32Array(2048 * 495).fill(-1);
  const fsToCls = new Uint16Array(2048 * 495);
  const fsSymRepFl = new Uint16Array(64430);
  const fsSymRepSl = new Uint16Array(64430);
  const fsClassSelfSym = new Uint16Array(64430);
  let numClasses = 0;

  for (let fl = 0; fl < 2048; fl++) {
    const fOff = fl << 4;
    for (let sl = 0; sl < 495; sl++) {
      const fs = fl * 495 + sl, start = sliceMinOff[sl], end = sliceMinOff[sl + 1], sOff = sl << 4;
      let minFs = 0x7fffffff, minS = 0;
      for (let i = start; i < end; i++) {
        const s = sliceMinSyms[i];
        const cfs = (flipSym[fOff + s] ^ sliceFlipXor[sOff + s]) * 495 + sliceMinVal[sl];
        if (cfs < minFs) { minFs = cfs; minS = s; }
      }
      let cls = canonMap[minFs];
      if (cls === -1) {
        cls = numClasses++;
        canonMap[minFs] = cls;
        const rFl = (minFs / 495) | 0;
        const rSl = minFs - rFl * 495;
        fsSymRepFl[cls] = rFl;
        fsSymRepSl[cls] = rSl;
        let mask = 0;
        const rfOff = rFl << 4, rsOff = rSl << 4;
        for (let s = 0; s < 16; s++) {
          if (sliceSym[rsOff + s] === rSl && (flipSym[rfOff + s] ^ sliceFlipXor[rsOff + s]) === rFl) {
            mask |= 1 << s;
          }
        }
        fsClassSelfSym[cls] = mask;
      }
      fsToCls[fs] = cls;
      fsSymPacked[fs] = (((cls * 2187) << 4) | minS) >>> 0;
    }
  }

  prunP1Big.fill(0x99);
  prunP1Big[0] &= 0xf0;
  let q = new Int32Array(1);
  q[0] = 0;
  let profD6 = 0, profD7 = 0, profD8 = 0;

  for (let d = 1; d <= 7; d++) {
    let nq = new Int32Array(d <= 5 ? 20_000 : (d === 6 ? 200_000 : 2_350_000));
    let tail = 0;
    for (let qi = 0; qi < q.length; qi++) {
      const st = q[qi];
      const cls = st >>> 12, tw = st & 4095;
      const tOff = tw * 18, fOff = fsSymRepFl[cls] * 18, sOff = fsSymRepSl[cls] * 18;
      for (let m = 0; m < 18; m++) {
        const nFs = flipMove[fOff + m] * 495 + sliceMove[sOff + m];
        const p = fsSymPacked[nFs];
        const baseIdx = p >>> 4;
        const nTw = twistSym[(twistMove[tOff + m] << 4) | (p & 15)];
        const nIdx = baseIdx + nTw;
        const bIdx = nIdx >>> 1, sh = (nIdx & 1) << 2;
        if (((prunP1Big[bIdx] >>> sh) & 15) === 9) {
          prunP1Big[bIdx] = (prunP1Big[bIdx] & ~(15 << sh)) | (d << sh);
          const nCls = fsToCls[nFs];
          if (tail === nq.length) {
            const bigger = new Int32Array(nq.length + (nq.length >>> 1));
            bigger.set(nq);
            nq = bigger;
          }
          nq[tail++] = (nCls << 12) | nTw;
          const selfMask = fsClassSelfSym[nCls];
          if (selfMask > 1) {
            const twBase = nTw << 4;
            for (let s = 1; s < 16; s++) {
              if ((selfMask & (1 << s)) === 0) continue;
              const sTw = twistSym[twBase + s];
              const sIdx = baseIdx + sTw;
              const sb = sIdx >>> 1, ssh = (sIdx & 1) << 2;
              if (((prunP1Big[sb] >>> ssh) & 15) === 9) {
                prunP1Big[sb] = (prunP1Big[sb] & ~(15 << ssh)) | (d << ssh);
                if (tail === nq.length) {
                  const bigger = new Int32Array(nq.length + (nq.length >>> 1));
                  bigger.set(nq);
                  nq = bigger;
                }
                nq[tail++] = (nCls << 12) | sTw;
              }
            }
          }
        }
      }
    }
    if (d === 6) profD6 = tail;
    if (d === 7) profD7 = tail;
    q = nq.subarray(0, tail);
  }

  for (let qi = 0; qi < q.length; qi++) {
    const st = q[qi];
    const cls = st >>> 12, tw = st & 4095;
    const tOff = tw * 18, fOff = fsSymRepFl[cls] * 18, sOff = fsSymRepSl[cls] * 18;
    for (let m = 0; m < 18; m++) {
      const nFs = flipMove[fOff + m] * 495 + sliceMove[sOff + m];
      const p = fsSymPacked[nFs];
      const baseIdx = p >>> 4;
      const nTw = twistSym[(twistMove[tOff + m] << 4) | (p & 15)];
      const nIdx = baseIdx + nTw;
      const bIdx = nIdx >>> 1, sh = (nIdx & 1) << 2;
      if (((prunP1Big[bIdx] >>> sh) & 15) === 9) {
        prunP1Big[bIdx] = (prunP1Big[bIdx] & ~(15 << sh)) | (8 << sh);
        if (PROFILE) profD8++;
        const nCls = fsToCls[nFs];
        const selfMask = fsClassSelfSym[nCls];
        if (selfMask > 1) {
          const twBase = nTw << 4;
          for (let s = 1; s < 16; s++) {
            if ((selfMask & (1 << s)) === 0) continue;
            const sIdx = baseIdx + twistSym[twBase + s];
            const sb = sIdx >>> 1, ssh = (sIdx & 1) << 2;
            if (((prunP1Big[sb] >>> ssh) & 15) === 9) {
              prunP1Big[sb] = (prunP1Big[sb] & ~(15 << ssh)) | (8 << ssh);
              if (PROFILE) profD8++;
            }
          }
        }
      }
    }
  }
  const tInitBig = PROFILE ? performance.now() : 0;

  // 构建 2.89 MiB 4-bit 精确 8 角 PDB (prunCorner8: 2768 D4h 类 × 2187 twist, d=0..9 精确, >=10 记 10)
  const symP = new Uint8Array(16 * 8);
  const symPInv = new Uint8Array(16 * 8);
  for (let s = 0; s < 16; s++) {
    const rcp = ROT8[s >> 1].cp;
    const off = s << 3;
    for (let i = 0; i < 8; i++) {
      const v = (s & 1) ? rcp[S_LR2_CP[i]] : rcp[i];
      symP[off + i] = v;
      symPInv[off + v] = i;
    }
  }
  const cpCanonMap = new Int32Array(40320).fill(-1);
  const cpToCls = new Uint16Array(40320);
  const cpSymRep = new Uint16Array(2768);
  const cpClassSelfSym = new Uint16Array(2768);
  let numCpCls = 0;
  const rp8 = new Uint8Array(8);

  for (let idx = 0; idx < 40320; idx++) {
    idxToPermInto(idx, 8, p8);
    let minCp = 40320, minS = 0;
    for (let s = 0; s < 16; s++) {
      const off = s << 3;
      for (let i = 0; i < 8; i++) tmp8[i] = symP[off + p8[symPInv[off + i]]];
      const sc = permToIdx(tmp8, 0, 8);
      if (sc < minCp) { minCp = sc; minS = s; }
    }
    let cls = cpCanonMap[minCp];
    if (cls === -1) {
      cls = numCpCls++;
      cpCanonMap[minCp] = cls;
      cpSymRep[cls] = minCp;
      idxToPermInto(minCp, 8, rp8);
      let mask = 0;
      for (let s = 0; s < 16; s++) {
        const off = s << 3;
        for (let i = 0; i < 8; i++) tmp8[i] = symP[off + rp8[symPInv[off + i]]];
        if (permToIdx(tmp8, 0, 8) === minCp) mask |= 1 << s;
      }
      cpClassSelfSym[cls] = mask;
    }
    cpToCls[idx] = cls;
    cpSymPacked[idx] = (((cls * 2187) << 4) | minS) >>> 0;
  }

  prunCorner8.fill(0xaa);
  prunCorner8[0] &= 0xf0;
  let cq = new Int32Array(1);
  cq[0] = 0;
  const cqSizes = [0, 8, 32, 256, 2_100, 14_500, 82_000, 380_000, 1_450_000];
  for (let d = 1; d <= 8; d++) {
    let ncq = new Int32Array(cqSizes[d]);
    let tail = 0;
    for (let qi = 0; qi < cq.length; qi++) {
      const st = cq[qi];
      const cls = st >>> 12, tw = st & 4095;
      const cpOff = cpSymRep[cls] * 18, tOff = tw * 18;
      for (let m = 0; m < 18; m++) {
        const nCp = cpMove18[cpOff + m];
        const pk = cpSymPacked[nCp];
        const baseIdx = pk >>> 4;
        const nTw = twistSym[(twistMove[tOff + m] << 4) | (pk & 15)];
        const nIdx = baseIdx + nTw;
        const bIdx = nIdx >>> 1, sh = (nIdx & 1) << 2;
        if (((prunCorner8[bIdx] >>> sh) & 15) === 10) {
          prunCorner8[bIdx] = (prunCorner8[bIdx] & ~(15 << sh)) | (d << sh);
          const nCls = cpToCls[nCp];
          if (tail === ncq.length) {
            const bigger = new Int32Array(ncq.length + (ncq.length >>> 1));
            bigger.set(ncq);
            ncq = bigger;
          }
          ncq[tail++] = (nCls << 12) | nTw;
          const selfMask = cpClassSelfSym[nCls];
          if (selfMask > 1) {
            const twBase = nTw << 4;
            for (let s = 1; s < 16; s++) {
              if ((selfMask & (1 << s)) === 0) continue;
              const sTw = twistSym[twBase + s];
              const sIdx = baseIdx + sTw;
              const sb = sIdx >>> 1, ssh = (sIdx & 1) << 2;
              if (((prunCorner8[sb] >>> ssh) & 15) === 10) {
                prunCorner8[sb] = (prunCorner8[sb] & ~(15 << ssh)) | (d << ssh);
                if (tail === ncq.length) {
                  const bigger = new Int32Array(ncq.length + (ncq.length >>> 1));
                  bigger.set(ncq);
                  ncq = bigger;
                }
                ncq[tail++] = (nCls << 12) | sTw;
              }
            }
          }
        }
      }
    }
    cq = ncq.subarray(0, tail);
  }
  for (let qi = 0; qi < cq.length; qi++) {
    const st = cq[qi];
    const cls = st >>> 12, tw = st & 4095;
    const cpOff = cpSymRep[cls] * 18, tOff = tw * 18;
    for (let m = 0; m < 18; m++) {
      const nCp = cpMove18[cpOff + m];
      const pk = cpSymPacked[nCp];
      const baseIdx = pk >>> 4;
      const nTw = twistSym[(twistMove[tOff + m] << 4) | (pk & 15)];
      const nIdx = baseIdx + nTw;
      const bIdx = nIdx >>> 1, sh = (nIdx & 1) << 2;
      if (((prunCorner8[bIdx] >>> sh) & 15) === 10) {
        prunCorner8[bIdx] = (prunCorner8[bIdx] & ~(15 << sh)) | (9 << sh);
        const nCls = cpToCls[nCp];
        const selfMask = cpClassSelfSym[nCls];
        if (selfMask > 1) {
          const twBase = nTw << 4;
          for (let s = 1; s < 16; s++) {
            if ((selfMask & (1 << s)) === 0) continue;
            const sIdx = baseIdx + twistSym[twBase + s];
            const sb = sIdx >>> 1, ssh = (sIdx & 1) << 2;
            if (((prunCorner8[sb] >>> ssh) & 15) === 10) {
              prunCorner8[sb] = (prunCorner8[sb] & ~(15 << ssh)) | (9 << ssh);
            }
          }
        }
      }
    }
  }
  const tInitC8 = PROFILE ? performance.now() : 0;

  // 构建 Engine 2 SHORT_Y (|Y| = 1..3)
  const yPath3: number[] = [];
  function genShortY(d: number, lim: number, lastF: number, cur: Cubie): void {
    if (d === lim) { SHORT_Y.push({ moves: Int8Array.from(yPath3), cubie: cur, lastF }); return; }
    for (let m = 0; m < 18; m++) {
      if (d === 0 && IS_G1[m]) continue;
      const face = (m / 3) | 0;
      if (face === lastF || (lastF !== -1 && face === OPP_FACE[lastF] && face < lastF)) continue;
      yPath3.push(m); genShortY(d + 1, lim, face, multCubie(cur, MOVES[m])); yPath3.pop();
    }
  }
  shortYOff[0] = 0;
  for (let l = 1; l <= 3; l++) {
    genShortY(0, l, -1, ID);
    shortYOff[l] = SHORT_Y.length;
  }

  // 构建 Engine 3 的 16x 破缺 MITM Y-Table (d_Y = 0..7, 4M 槽) + 2 MB 布隆过滤器
  function insertY(key: number, lenY: number, sY: number, packedTail: number, cap: number): void {
    const h1 = Math.imul(key, 2654435761) >>> 0;
    let slot = (h1 >>> (32 - Y_BITS)) & Y_MASK, sameCnt = 0;
    while (true) {
      const k = yKeys[slot];
      if (k === 0) {
        yKeys[slot] = key; yMoves[slot] = packedTail >>> 0; yMeta[slot] = (sY << 3) | lenY;
        const b1 = h1 >>> 8, b2 = Math.imul(key ^ (h1 >>> 16), 2246822519) >>> 8;
        yBloom[b1 >>> 5] |= 1 << (b1 & 31); yBloom[b2 >>> 5] |= 1 << (b2 & 31);
        return;
      }
      if (k === key) { if ((yMeta[slot] & 7) < lenY) return; if (++sameCnt >= cap) return; }
      slot = (slot + 1) & Y_MASK;
    }
  }
  insertY(1, 0, 0, 0, 1);
  let curLim = 0, curCap = 1;
  function dfsY(d: number, lastF: number, t: number, fl: number, sl: number, broken: boolean, packed: number): void {
    if (d === curLim) { canonicalizeFast(t, fl, sl); insertY((outCanon + 1) >>> 0, curLim, outSym, packed, curCap); return; }
    const tOff = t * 18, fOff = fl * 18, sOff = sl * 18, shift = (d - 1) * 5;
    for (let m = 0; m < 18; m++) {
      if (d === 1 && m === 13) continue;
      const face = (m / 3) | 0;
      if (face === lastF || (face === OPP_FACE[lastF] && face < lastF)) continue;
      let nb = broken;
      if (!broken) { if (face === 3 || face === 5) continue; if (face === 0 || face === 2) nb = true; }
      dfsY(d + 1, face, twistMove[tOff + m], flipMove[fOff + m], sliceMove[sOff + m], nb, packed | (m << shift));
    }
  }
  const tR = twistMove[3], fR = flipMove[3], sR = sliceMove[3];
  for (let lim = 1; lim <= 7; lim++) {
    curLim = lim;
    curCap = lim <= 5 ? 8 : (lim === 6 ? 4 : 2);
    dfsY(1, 1, tR, fR, sR, false, 0);
  }

  if (PROFILE) {
    const tEnd = performance.now();
    profTotInit = tEnd - tInit0;
    _stderr?.write(
      `[PROF init] total=${profTotInit.toFixed(0)}ms (small=${(tInitSmall - tInit0).toFixed(0)}ms, ` +
      `bigP1=${(tInitBig - tInitSmall).toFixed(0)}ms [d6=${profD6},d7=${profD7},d8=${profD8}], ` +
      `c8=${(tInitC8 - tInitBig).toFixed(0)}ms [cls=${numCpCls}], mitmY=${(tEnd - tInitC8).toFixed(0)}ms)\n`
    );
  }
}

// ===================== 面块解析与步数合并 =====================
function parseFacelets(str: string): Cubie {
  const s = str.trim();
  if (s.length !== 54) throw new Error(`Invalid facelet length: ${s.length}`);
  const centerMap = new Map<string, number>();
  for (let i = 0; i < 6; i++) centerMap.set(s[i * 9 + 4], i);
  const f = new Uint8Array(54);
  for (let i = 0; i < 54; i++) f[i] = centerMap.get(s[i])!;
  const out = allocCubie();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    for (; ori < 3; ori++) { const col = f[CORNER_FACELET[i][ori]]; if (col === 0 || col === 3) break; }
    const c1 = f[CORNER_FACELET[i][(ori + 1) % 3]], c2 = f[CORNER_FACELET[i][(ori + 2) % 3]];
    for (let j = 0; j < 8; j++) if (c1 === CORNER_COLOR[j][1] && c2 === CORNER_COLOR[j][2]) { out.cp[i] = j; out.co[i] = ori; break; }
  }
  for (let i = 0; i < 12; i++) {
    const c0 = f[EDGE_FACELET[i][0]], c1 = f[EDGE_FACELET[i][1]];
    for (let j = 0; j < 12; j++) {
      if (c0 === EDGE_COLOR[j][0] && c1 === EDGE_COLOR[j][1]) { out.ep[i] = j; out.eo[i] = 0; break; }
      if (c0 === EDGE_COLOR[j][1] && c1 === EDGE_COLOR[j][0]) { out.ep[i] = j; out.eo[i] = 1; break; }
    }
  }
  return out;
}

function mergeMoves(seq: number[]): number[] {
  const res: number[] = [];
  for (let i = 0; i < seq.length; i++) {
    const m = seq[i], f = (m / 3) | 0; let p = (m % 3) + 1;
    while (res.length > 0) {
      const top = res[res.length - 1], lf = (top / 3) | 0;
      if (lf === f) {
        const np = ((top % 3) + 1 + p) & 3; res.pop();
        if (np === 0) { p = 0; break; }
        p = np;
      } else if (lf === OPP_FACE[f] && res.length >= 2 && ((res[res.length - 2] / 3) | 0) === f) {
        const np = ((res[res.length - 2] % 3) + 1 + p) & 3;
        const mid = res.pop()!; res.pop();
        if (np !== 0) res.push(f * 3 + np - 1);
        res.push(mid); p = 0; break;
      } else break;
    }
    if (p !== 0) res.push(f * 3 + p - 1);
  }
  return res;
}

// ===================== 通用搜索引擎 (4-bit prunP1Big + 8角 PDB + 懒 pCp/ax1/ax2 + ida1_remT8 + ida1_3ax) =====================
const p1Path = new Int8Array(32), p2Path = new Int8Array(32), xPath = new Int8Array(16);

function ida2(rem: number, lastF: number, cp: number, ep: number, sp: number, depth: number): boolean {
  const h1 = prunCP[cp * 24 + sp], h2 = prunEP[ep * 24 + sp];
  const h = h1 > h2 ? h1 : h2;
  if (h > rem) return false;
  if (h === 0) return true;
  const cpOff = cp * 10, epOff = ep * 10, spOff = sp * 10;
  const base = lastF * 10, end = base + NEXT_G1_LEN[lastF];
  for (let k = base; k < end; k++) {
    const mi = NEXT_G1_I[k];
    p2Path[depth] = G1_MOVES[mi];
    if (ida2(rem - 1, NEXT_G1_F[k], cpMove10[cpOff + mi], epMove10[epOff + mi], spMove10[spOff + mi], depth + 1)) return true;
  }
  return false;
}

function solvePhase2(cp: number, ep: number, sp: number, maxD: number): number {
  const h1 = prunCP[cp * 24 + sp], h2 = prunEP[ep * 24 + sp];
  const lb = h1 > h2 ? h1 : h2;
  if (lb > maxD) return -1;
  if (lb === 0) return 0;
  for (let lim = lb; lim <= maxD; lim++) if (ida2(lim, 6, cp, ep, sp, 0)) return lim;
  return -1;
}

// 通用 Phase 1+2 引擎：支持预计算 (t0,f0,sl0,cp0,ax1,ax2) 与懒加载 Cubie（S14 零设置开销）
function runTwoPhaseBig(
  C: Cubie | null,
  maxTotalLen: number,
  nodeBudget: number,
  onHit: (d1: number, len2: number) => number,
  minLim = 0,
  maxLim = 32,
  fmStart = 0,
  fmEnd = 18,
  stopBelow = 0,
  use3Ax = false,
  preT = -1,
  preF = -1,
  preSl = -1,
  preCp = -1,
  preT1 = -1,
  preF1 = -1,
  preSl1 = -1,
  preT2 = -1,
  preF2 = -1,
  preSl2 = -1,
  lazyCubie: (() => Cubie) | null = null
): number {
  lastNodesUsed = 0;
  if (fmStart >= fmEnd || nodeBudget <= 0) return fmEnd;
  let curC = C;
  const t0 = preT >= 0 ? preT : getTwist(curC!.co);
  const f0 = preF >= 0 ? preF : getFlip(curC!.eo);
  const sl0 = preSl >= 0 ? preSl : getSlice(curC!.ep);
  const lb1 = getP1Bound(t0, f0, sl0);
  const startLim = lb1 > minLim ? lb1 : minLim;
  if (startLim > maxTotalLen || startLim > maxLim) return fmEnd;

  let nodes = 0, curLimit = maxTotalLen;
  let cp0 = preCp, ss0 = -1;
  let axInit = preT1 >= 0;
  let t1_0 = preT1, f1_0 = preF1, sl1_0 = preSl1;
  let t2_0 = preT2, f2_0 = preF2, sl2_0 = preSl2;
  let stopped = false;
  let resumeFm = fmEnd;

  function ensureCubie(): Cubie {
    if (curC === null) curC = lazyCubie!();
    return curC;
  }

  function ensureAxCoords(): void {
    if (axInit) return;
    axInit = true;
    const c = ensureCubie();
    conjURF3Into(c, ax1Cubie);
    t1_0 = getTwist(ax1Cubie.co); f1_0 = getFlip(ax1Cubie.eo); sl1_0 = getSlice(ax1Cubie.ep);
    conjURF3Into(ax1Cubie, ax2Cubie);
    t2_0 = getTwist(ax2Cubie.co); f2_0 = getFlip(ax2Cubie.eo); sl2_0 = getSlice(ax2Cubie.ep);
  }

  function tryPhase2(len1: number): void {
    const rem2 = curLimit - len1;
    if (rem2 < 0) return;
    const c = ensureCubie();
    const baseEp = c.ep;
    if (cp0 < 0) cp0 = permToIdx(c.cp, 0, 8);
    if (ss0 < 0) ss0 = getSS(baseEp);
    let cp = cp0, ss = ss0;
    for (let i = 0; i < len1; i++) {
      const m = p1Path[i];
      cp = cpMove18[cp * 18 + m];
      ss = ssMove18[ss * 18 + m];
    }
    if (prunCP[cp * 24 + ss] > rem2) return;
    let cur = epBufA, nxt = epBufB;
    cur.set(baseEp);
    for (let i = 0; i < len1; i++) {
      const mep = MOVES[p1Path[i]].ep;
      for (let j = 0; j < 12; j++) nxt[j] = cur[mep[j]];
      const tmp = cur; cur = nxt; nxt = tmp;
    }
    const ep = permToIdx(cur, 0, 8);
    if (prunEP[ep * 24 + ss] > rem2) return;
    const len2 = solvePhase2(cp, ep, ss, rem2);
    if (len2 >= 0) {
      curLimit = onHit(len1, len2);
      if (stopBelow > 0 && curLimit < stopBelow) stopped = true;
    }
  }

  function solveRem1(d: number, lastF: number, t: number, fl: number, sl: number): void {
    const tOff = t * 18, fOff = fl * 18, slOff = sl * 18;
    const base = lastF * 8, end = base + NEXT_NG1_LEN[lastF];
    for (let k = base; k < end; k++) {
      if (stopped) return;
      const m = NEXT_NG1_M[k];
      if (flipMove[fOff + m] !== 0 || sliceMove[slOff + m] !== 0 || twistMove[tOff + m] !== 0) continue;
      if (curLimit - d - 1 < 0) continue;
      p1Path[d] = m;
      tryPhase2(d + 1);
    }
  }

  // 专用 3 轴 + 8 角联合尾搜 (进入时 remT <= 8，子节点 nRemT <= 7，先查 prunFS 再查 prunTS)
  function ida1_3ax(
    d: number, rem: number, lastF: number,
    t: number, fl: number, sl: number, cp: number,
    t1: number, f1: number, sl1: number,
    t2: number, f2: number, sl2: number
  ): void {
    const nRem = rem - 1;
    const nRemT = curLimit - (d + 1);
    if (nRemT < nRem) return;
    const tOff = t * 18, fOff = fl * 18, slOff = sl * 18, cpOff = cp * 18;
    const t1Off = t1 * 18, f1Off = f1 * 18, sl1Off = sl1 * 18;
    const t2Off = t2 * 18, f2Off = f2 * 18, sl2Off = sl2 * 18;
    const base = lastF * 18, end = base + NEXT_LEN[lastF];

    if (nRem === 1) {
      for (let k = base; k < end; k++) {
        if (++nodes > nodeBudget) return;
        const m = NEXT_M[k];
        const nfl = flipMove[fOff + m], nsl = sliceMove[slOff + m];
        if (prunFS[nfl * 495 + nsl] > 1) continue;
        const nt = twistMove[tOff + m];
        if (prunTS[nt * 495 + nsl] > 1) continue;
        const ncp = cpMove18[cpOff + m];
        const cpk = cpSymPacked[ncp];
        const cIdx = (cpk >>> 4) + twistSym[(nt << 4) | (cpk & 15)];
        if (((prunCorner8[cIdx >>> 1] >>> ((cIdx & 1) << 2)) & 15) > nRemT) continue;
        const m1 = URF3_MOVE_MAP[m];
        const nf1 = flipMove[f1Off + m1], nsl1 = sliceMove[sl1Off + m1];
        const fs1 = nf1 * 495 + nsl1;
        if (prunFS[fs1] > nRemT) continue;
        const nt1 = twistMove[t1Off + m1];
        if (prunTS[nt1 * 495 + nsl1] > nRemT) continue;
        const p1 = fsSymPacked[fs1];
        const i1 = (p1 >>> 4) + twistSym[(nt1 << 4) | (p1 & 15)];
        if (((prunP1Big[i1 >>> 1] >>> ((i1 & 1) << 2)) & 15) > nRemT) continue;
        const m2 = URF3_MAP2[m];
        const nf2 = flipMove[f2Off + m2], nsl2 = sliceMove[sl2Off + m2];
        const fs2 = nf2 * 495 + nsl2;
        if (prunFS[fs2] > nRemT) continue;
        const nt2 = twistMove[t2Off + m2];
        if (prunTS[nt2 * 495 + nsl2] > nRemT) continue;
        const p2 = fsSymPacked[fs2];
        const i2 = (p2 >>> 4) + twistSym[(nt2 << 4) | (p2 & 15)];
        if (((prunP1Big[i2 >>> 1] >>> ((i2 & 1) << 2)) & 15) > nRemT) continue;
        p1Path[d] = m;
        solveRem1(d + 1, NEXT_F[k], nt, nfl, nsl);
        if (stopped || d + 1 > curLimit) return;
      }
      return;
    }

    for (let k = base; k < end; k++) {
      if (++nodes > nodeBudget) return;
      const m = NEXT_M[k];
      const nfl = flipMove[fOff + m], nsl = sliceMove[slOff + m];
      const fs = nfl * 495 + nsl;
      if (prunFS[fs] > nRem) continue;
      const nt = twistMove[tOff + m];
      if (prunTS[nt * 495 + nsl] > nRem) continue;
      const p0 = fsSymPacked[fs];
      const i0 = (p0 >>> 4) + twistSym[(nt << 4) | (p0 & 15)];
      if (((prunP1Big[i0 >>> 1] >>> ((i0 & 1) << 2)) & 15) > nRem) continue;
      const ncp = cpMove18[cpOff + m];
      const cpk = cpSymPacked[ncp];
      const cIdx = (cpk >>> 4) + twistSym[(nt << 4) | (cpk & 15)];
      if (((prunCorner8[cIdx >>> 1] >>> ((cIdx & 1) << 2)) & 15) > nRemT) continue;
      const m1 = URF3_MOVE_MAP[m];
      const nf1 = flipMove[f1Off + m1], nsl1 = sliceMove[sl1Off + m1];
      const fs1 = nf1 * 495 + nsl1;
      if (prunFS[fs1] > nRemT) continue;
      const nt1 = twistMove[t1Off + m1];
      if (prunTS[nt1 * 495 + nsl1] > nRemT) continue;
      const p1 = fsSymPacked[fs1];
      const i1 = (p1 >>> 4) + twistSym[(nt1 << 4) | (p1 & 15)];
      if (((prunP1Big[i1 >>> 1] >>> ((i1 & 1) << 2)) & 15) > nRemT) continue;
      const m2 = URF3_MAP2[m];
      const nf2 = flipMove[f2Off + m2], nsl2 = sliceMove[sl2Off + m2];
      const fs2 = nf2 * 495 + nsl2;
      if (prunFS[fs2] > nRemT) continue;
      const nt2 = twistMove[t2Off + m2];
      if (prunTS[nt2 * 495 + nsl2] > nRemT) continue;
      const p2 = fsSymPacked[fs2];
      const i2 = (p2 >>> 4) + twistSym[(nt2 << 4) | (p2 & 15)];
      if (((prunP1Big[i2 >>> 1] >>> ((i2 & 1) << 2)) & 15) > nRemT) continue;
      p1Path[d] = m;
      ida1_3ax(d + 1, nRem, NEXT_F[k], nt, nfl, nsl, ncp, nt1, nf1, nsl1, nt2, nf2, nsl2);
      if (stopped || d + 1 > curLimit || nodes > nodeBudget) return;
    }
  }

  // 专用 nRemT <= 8 核心截断层：直收上层传入的 cp（零 pCp 回放）+ ax1/ax2 分离懒回放
  function ida1_remT8(d: number, rem: number, lastF: number, t: number, fl: number, sl: number, cp: number): void {
    const nRem = rem - 1;
    const nRemT = curLimit - (d + 1);
    if (nRemT < nRem) return;
    const tOff = t * 18, fOff = fl * 18, slOff = sl * 18, cpOff = cp * 18;
    const base = lastF * 18, end = base + NEXT_LEN[lastF];
    let ax1Ready = false, pt1Off = 0, pf1Off = 0, psl1Off = 0;
    let ax2Ready = false, pt2Off = 0, pf2Off = 0, psl2Off = 0;

    for (let k = base; k < end; k++) {
      if (++nodes > nodeBudget) return;
      const m = NEXT_M[k];
      const nfl = flipMove[fOff + m], nsl = sliceMove[slOff + m];
      const fs = nfl * 495 + nsl;
      if (nRem <= 7 && prunFS[fs] > nRem) continue;
      const nt = twistMove[tOff + m];
      if (nRem <= 7 && prunTS[nt * 495 + nsl] > nRem) continue;
      if (nRem <= 8) {
        const p0 = fsSymPacked[fs];
        const i0 = (p0 >>> 4) + twistSym[(nt << 4) | (p0 & 15)];
        if (((prunP1Big[i0 >>> 1] >>> ((i0 & 1) << 2)) & 15) > nRem) continue;
      }
      // 8 角 L3 常驻表先剪 68.8% (nRemT=8) 或 >92% (nRemT<=7)
      const ncp = cpMove18[cpOff + m];
      const cpk = cpSymPacked[ncp];
      const cIdx = (cpk >>> 4) + twistSym[(nt << 4) | (cpk & 15)];
      if (((prunCorner8[cIdx >>> 1] >>> ((cIdx & 1) << 2)) & 15) > nRemT) continue;
      // 懒回放轴 1（仅 ~27% 父节点触发）
      if (!ax1Ready) {
        ax1Ready = true;
        ensureAxCoords();
        let t1 = t1_0, f1 = f1_0, sl1 = sl1_0;
        for (let i = 0; i < d; i++) {
          const pm1 = URF3_MOVE_MAP[p1Path[i]];
          t1 = twistMove[t1 * 18 + pm1]; f1 = flipMove[f1 * 18 + pm1]; sl1 = sliceMove[sl1 * 18 + pm1];
        }
        pt1Off = t1 * 18; pf1Off = f1 * 18; psl1Off = sl1 * 18;
      }
      const m1 = URF3_MOVE_MAP[m];
      const nf1 = flipMove[pf1Off + m1], nsl1 = sliceMove[psl1Off + m1];
      const fs1 = nf1 * 495 + nsl1;
      if (nRemT <= 7 && prunFS[fs1] > nRemT) continue;
      const nt1 = twistMove[pt1Off + m1];
      if (nRemT <= 7 && prunTS[nt1 * 495 + nsl1] > nRemT) continue;
      const p1 = fsSymPacked[fs1];
      const i1 = (p1 >>> 4) + twistSym[(nt1 << 4) | (p1 & 15)];
      if (((prunP1Big[i1 >>> 1] >>> ((i1 & 1) << 2)) & 15) > nRemT) continue;
      // 独立懒回放轴 2（仅 ~6% 父节点触发，省 78% 轴 2 回放！）
      if (!ax2Ready) {
        ax2Ready = true;
        let t2 = t2_0, f2 = f2_0, sl2 = sl2_0;
        for (let i = 0; i < d; i++) {
          const pm2 = URF3_MAP2[p1Path[i]];
          t2 = twistMove[t2 * 18 + pm2]; f2 = flipMove[f2 * 18 + pm2]; sl2 = sliceMove[sl2 * 18 + pm2];
        }
        pt2Off = t2 * 18; pf2Off = f2 * 18; psl2Off = sl2 * 18;
      }
      const m2 = URF3_MAP2[m];
      const nf2 = flipMove[pf2Off + m2], nsl2 = sliceMove[psl2Off + m2];
      const fs2 = nf2 * 495 + nsl2;
      if (nRemT <= 7 && prunFS[fs2] > nRemT) continue;
      const nt2 = twistMove[pt2Off + m2];
      if (nRemT <= 7 && prunTS[nt2 * 495 + nsl2] > nRemT) continue;
      const p2 = fsSymPacked[fs2];
      const i2 = (p2 >>> 4) + twistSym[(nt2 << 4) | (p2 & 15)];
      if (((prunP1Big[i2 >>> 1] >>> ((i2 & 1) << 2)) & 15) > nRemT) continue;

      p1Path[d] = m;
      if (nRem === 1) solveRem1(d + 1, NEXT_F[k], nt, nfl, nsl);
      else ida1_3ax(d + 1, nRem, NEXT_F[k], nt, nfl, nsl, ncp, nt1, nf1, nsl1, nt2, nf2, nsl2);
      if (stopped || d + 1 > curLimit || nodes > nodeBudget) return;
    }
  }

  // 主 Phase 1 IDA*
  function ida1(d: number, rem: number, lastF: number, t: number, fl: number, sl: number): void {
    const nRem = rem - 1;
    const tOff = t * 18, fOff = fl * 18, slOff = sl * 18;
    const base = lastF * 18;
    const startK = d === 0 ? base + fmStart : base;
    const endK = d === 0 ? base + fmEnd : base + NEXT_LEN[lastF];

    if (nRem === 1) {
      for (let k = startK; k < endK; k++) {
        if (++nodes > nodeBudget) { if (d === 0) resumeFm = k - base; return; }
        const m = NEXT_M[k];
        const nfl = flipMove[fOff + m], nsl = sliceMove[slOff + m];
        if (prunFS[nfl * 495 + nsl] > 1) continue;
        const nt = twistMove[tOff + m];
        if (prunTS[nt * 495 + nsl] > 1) continue;
        p1Path[d] = m;
        solveRem1(d + 1, NEXT_F[k], nt, nfl, nsl);
        if (stopped || d + 1 > curLimit) return;
      }
      return;
    }

    if (use3Ax) {
      const nRemT = curLimit - (d + 1);
      if (nRemT < nRem) return;

      // 触发层 1：nRemT === 9 (先查 P1 剪掉 92%，再懒回放一次 pCp，查 8角剪 17.5%，直传 ncp 进 ida1_remT8)
      if (nRemT === 9) {
        let cpReady = false, cpOff = 0;
        for (let k = startK; k < endK; k++) {
          if (++nodes > nodeBudget) { if (d === 0) resumeFm = k - base; return; }
          const m = NEXT_M[k];
          const nfl = flipMove[fOff + m], nsl = sliceMove[slOff + m];
          const fs = nfl * 495 + nsl;
          if (nRem <= 7 && prunFS[fs] > nRem) continue;
          const nt = twistMove[tOff + m];
          if (nRem <= 7 && prunTS[nt * 495 + nsl] > nRem) continue;
          if (nRem <= 8) {
            const p0 = fsSymPacked[fs];
            const i0 = (p0 >>> 4) + twistSym[(nt << 4) | (p0 & 15)];
            if (((prunP1Big[i0 >>> 1] >>> ((i0 & 1) << 2)) & 15) > nRem) continue;
          }
          if (!cpReady) {
            cpReady = true;
            if (cp0 < 0) cp0 = permToIdx(ensureCubie().cp, 0, 8);
            let pCp = cp0;
            for (let i = 0; i < d; i++) pCp = cpMove18[pCp * 18 + p1Path[i]];
            cpOff = pCp * 18;
          }
          const ncp = cpMove18[cpOff + m];
          const cpk = cpSymPacked[ncp];
          const cIdx = (cpk >>> 4) + twistSym[(nt << 4) | (cpk & 15)];
          if (((prunCorner8[cIdx >>> 1] >>> ((cIdx & 1) << 2)) & 15) > 9) continue;
          p1Path[d] = m;
          ida1_remT8(d + 1, nRem, NEXT_F[k], nt, nfl, nsl, ncp);
          if (stopped || d + 1 > curLimit) return;
          if (nodes > nodeBudget) { if (d === 0) resumeFm = k - base; return; }
        }
        return;
      }

      // 兜底：若从根步直接进入 nRemT <= 8 (极浅树)
      if (nRemT <= 8) {
        if (cp0 < 0) cp0 = permToIdx(ensureCubie().cp, 0, 8);
        let pCp = cp0;
        for (let i = 0; i < d; i++) pCp = cpMove18[pCp * 18 + p1Path[i]];
        const cpOff = pCp * 18;
        for (let k = startK; k < endK; k++) {
          if (++nodes > nodeBudget) { if (d === 0) resumeFm = k - base; return; }
          const m = NEXT_M[k];
          const nfl = flipMove[fOff + m], nsl = sliceMove[slOff + m];
          const fs = nfl * 495 + nsl;
          if (nRem <= 7 && prunFS[fs] > nRem) continue;
          const nt = twistMove[tOff + m];
          if (nRem <= 7 && prunTS[nt * 495 + nsl] > nRem) continue;
          if (nRem <= 8) {
            const p0 = fsSymPacked[fs];
            const i0 = (p0 >>> 4) + twistSym[(nt << 4) | (p0 & 15)];
            if (((prunP1Big[i0 >>> 1] >>> ((i0 & 1) << 2)) & 15) > nRem) continue;
          }
          const ncp = cpMove18[cpOff + m];
          const cpk = cpSymPacked[ncp];
          const cIdx = (cpk >>> 4) + twistSym[(nt << 4) | (cpk & 15)];
          if (((prunCorner8[cIdx >>> 1] >>> ((cIdx & 1) << 2)) & 15) > nRemT) continue;
          p1Path[d] = m;
          ida1_remT8(d + 1, nRem, NEXT_F[k], nt, nfl, nsl, ncp);
          if (stopped || d + 1 > curLimit) return;
          if (nodes > nodeBudget) { if (d === 0) resumeFm = k - base; return; }
        }
        return;
      }
    }

    // 常规高速单轴剪枝 (先查 prunFS 再查 prunTS，再查 4-bit prunP1Big)
    if (nRem <= 7) {
      for (let k = startK; k < endK; k++) {
        if (++nodes > nodeBudget) { if (d === 0) resumeFm = k - base; return; }
        const m = NEXT_M[k];
        const nfl = flipMove[fOff + m], nsl = sliceMove[slOff + m];
        const fs = nfl * 495 + nsl;
        if (prunFS[fs] > nRem) continue;
        const nt = twistMove[tOff + m];
        if (prunTS[nt * 495 + nsl] > nRem) continue;
        const p = fsSymPacked[fs];
        const idx = (p >>> 4) + twistSym[(nt << 4) | (p & 15)];
        if (((prunP1Big[idx >>> 1] >>> ((idx & 1) << 2)) & 15) > nRem) continue;
        p1Path[d] = m;
        ida1(d + 1, nRem, NEXT_F[k], nt, nfl, nsl);
        if (stopped || d + 1 > curLimit) return;
        if (nodes > nodeBudget) { if (d === 0) resumeFm = k - base; return; }
      }
      return;
    }

    if (nRem === 8) {
      for (let k = startK; k < endK; k++) {
        if (++nodes > nodeBudget) { if (d === 0) resumeFm = k - base; return; }
        const m = NEXT_M[k];
        const nfl = flipMove[fOff + m], nsl = sliceMove[slOff + m];
        const p = fsSymPacked[nfl * 495 + nsl];
        const nt = twistMove[tOff + m];
        const idx = (p >>> 4) + twistSym[(nt << 4) | (p & 15)];
        if (((prunP1Big[idx >>> 1] >>> ((idx & 1) << 2)) & 15) === 9) continue;
        p1Path[d] = m;
        ida1(d + 1, 8, NEXT_F[k], nt, nfl, nsl);
        if (stopped || d + 1 > curLimit) return;
        if (nodes > nodeBudget) { if (d === 0) resumeFm = k - base; return; }
      }
      return;
    }

    // nRem >= 9
    for (let k = startK; k < endK; k++) {
      if (++nodes > nodeBudget) { if (d === 0) resumeFm = k - base; return; }
      const m = NEXT_M[k];
      p1Path[d] = m;
      ida1(d + 1, nRem, NEXT_F[k], twistMove[tOff + m], flipMove[fOff + m], sliceMove[slOff + m]);
      if (stopped || d + 1 > curLimit) return;
      if (nodes > nodeBudget) { if (d === 0) resumeFm = k - base; return; }
    }
  }

  for (let lim = startLim; lim <= curLimit && lim <= maxLim; lim++) {
    if (stopped || ++nodes > nodeBudget) break;
    resumeFm = fmEnd;
    if (lim === 0) {
      tryPhase2(0);
    } else if (lim === 1) {
      solveRem1(0, 6, t0, f0, sl0);
    } else {
      ida1(0, lim, 6, t0, f0, sl0);
    }
  }
  lastNodesUsed = nodes;
  return resumeFm;
}

// ===================== 主求解器 (v9.10) =====================
export function solveCube(facelets: string): string {
  if (!isInitialized) initSolver();
  const C_orig = parseFacelets(facelets);
  if (isSolved(C_orig)) return "";

  const t0 = PROFILE ? performance.now() : 0;
  let bestLen = 28;
  let bestSol: number[] = [];
  let bestTag = "";

  const axesC: Cubie[] = [C_orig, conjURF3(C_orig), ID];
  axesC[2] = conjURF3(axesC[1]);
  const axesCInv: Cubie[] = [invCubie(axesC[0]), invCubie(axesC[1]), invCubie(axesC[2])];
  const bases: Cubie[] = [axesC[0], axesCInv[0], axesC[1], axesCInv[1], axesC[2], axesCInv[2]];

  function record(raw: number[], ax: number, isInv: boolean, tag = ""): void {
    const merged = mergeMoves(raw);
    if (merged.length < bestLen) {
      bestLen = merged.length;
      if (PROFILE) bestTag = tag;
      if (!isInv) bestSol = merged.map((m) => AX_INV_MAP[ax][m]);
      else {
        bestSol = [];
        for (let i = merged.length - 1; i >= 0; i--) bestSol.push(AX_INV_MAP[ax][INV_MOVE[merged[i]]]);
      }
    }
  }

  function runSandwichCand(
    ax: number,
    dir: number,
    yi: number,
    minLim: number,
    maxLim: number,
    budget: number,
    tagPrefix: string,
    fmStart = 0,
    fmEnd = 18,
    stopBelowTotal = 0,
    use3Ax = false,
    strictShorter = false
  ): number {
    const yEntry = SHORT_Y[yi];
    const yMoves = yEntry.moves;
    const lenY = yMoves.length;
    const targetSubMax = strictShorter ? bestLen - 1 - lenY : bestLen - lenY;
    if (fmStart >= fmEnd || minLim > targetSubMax || budget <= 0) { lastNodesUsed = 0; return fmEnd; }
    if (stopBelowTotal > 0 && bestLen < stopBelowTotal) { lastNodesUsed = 0; return fmEnd; }
    multCubieInto(yEntry.cubie, bases[ax * 2 + dir], e2Cubie);
    const stopBelowSub = stopBelowTotal > 0 ? (strictShorter ? stopBelowTotal - 1 - lenY : stopBelowTotal - lenY) : 0;
    return runTwoPhaseBig(e2Cubie, targetSubMax, budget, (d1, len2) => {
      const raw: number[] = [];
      for (let k = 0; k < d1; k++) raw.push(p1Path[k]);
      for (let k = 0; k < len2; k++) raw.push(p2Path[k]);
      for (let k = 0; k < lenY; k++) raw.push(yMoves[k]);
      record(raw, ax, dir === 1, PROFILE ? `${tagPrefix}(y=${lenY},d1=${d1},d2=${len2})` : "");
      return strictShorter ? bestLen - 1 - lenY : bestLen - lenY;
    }, minLim, maxLim, fmStart, fmEnd, stopBelowSub, use3Ax);
  }

  // ---------- Stage 1 (Pass 1A): 两段零重复扫满精确 d1 <= 12 (所有题) ----------
  for (let ax = 0; ax < 3; ax++) {
    for (let dir = 0; dir < 2; dir++) {
      const base = bases[ax * 2 + dir];
      runTwoPhaseBig(base, bestLen, P1A_FAST_NODES, (d1, len2) => {
        const raw: number[] = [];
        for (let i = 0; i < d1; i++) raw.push(p1Path[i]);
        for (let i = 0; i < len2; i++) raw.push(p2Path[i]);
        record(raw, ax, dir === 1, PROFILE ? `P1A(ax=${ax},d=${dir},d1=${d1},d2=${len2})` : "");
        return bestLen;
      }, 0, 10);
    }
  }
  for (let ax = 0; ax < 3; ax++) {
    for (let dir = 0; dir < 2; dir++) {
      const base = bases[ax * 2 + dir];
      runTwoPhaseBig(base, bestLen, P1A_DEEP_NODES, (d1, len2) => {
        const raw: number[] = [];
        for (let i = 0; i < d1; i++) raw.push(p1Path[i]);
        for (let i = 0; i < len2; i++) raw.push(p2Path[i]);
        record(raw, ax, dir === 1, PROFILE ? `P1A(ax=${ax},d=${dir},d1=${d1},d2=${len2})` : "");
        return bestLen;
      }, 11, 12);
    }
  }
  const tP1A = PROFILE ? performance.now() : 0;
  const lenAfterP1A = bestLen;

  // ---------- Stage 2 (E2A): 全覆盖精确 S <= 11 Sandwich (|Y| = 1..3，所有题) ----------
  interface CandE2 { score: number; lb1: number; lenY: number; ax: number; dir: number; yi: number; }
  const candsA: CandE2[] = [];
  const totalY = SHORT_Y.length;
  for (let ax = 0; ax < 3; ax++) {
    for (let dir = 0; dir < 2; dir++) {
      const bd = ax * 2 + dir;
      const base = bases[bd];
      const cacheOff = bd * totalY;
      for (let yi = 0; yi < totalY; yi++) {
        const yEntry = SHORT_Y[yi];
        const lenY = yEntry.moves.length;
        multCubieInto(yEntry.cubie, base, e2Cubie);
        const lb1 = getP1Bound(getTwist(e2Cubie.co), getFlip(e2Cubie.eo), getSlice(e2Cubie.ep));
        e2Lb1Cache[cacheOff + yi] = lb1;
        const score = lb1 + lenY;
        if (score <= 11 && score < bestLen) candsA.push({ score, lb1, lenY, ax, dir, yi });
      }
    }
  }
  candsA.sort((a, b) => a.score - b.score || a.lenY - b.lenY || a.ax - b.ax || a.dir - b.dir || a.yi - b.yi);
  for (let i = 0; i < candsA.length; i++) {
    const c = candsA[i];
    if (c.score >= bestLen) break;
    const maxLim = 11 - c.lenY;
    const budget = c.lenY === 1 ? E2A_Y1_NODES : (c.lenY === 2 ? E2A_Y2_NODES : E2A_Y3_NODES);
    runSandwichCand(c.ax, c.dir, c.yi, c.lb1, maxLim, budget, "E2A");
  }
  const tE2A = PROFILE ? performance.now() : 0;
  const lenAfterE2A = bestLen;

  // ---------- Stage 3 (E3A): 16x 破缺 MITM (4M 槽, d_Y <= 7, d_X = 1..5，所有题) ----------
  function checkHits(slotStart: number, key: number, sX: number, S: Cubie, dx: number, ax: number, isInv: boolean): void {
    let slot = slotStart;
    while (true) {
      const k = yKeys[slot];
      if (k === 0) break;
      if (k === key) {
        const meta = yMeta[slot], lenY = meta & 7, rem2 = bestLen - dx - lenY;
        if (rem2 >= 0) {
          const sY = meta >>> 3, packed = yMoves[slot];
          const s = SYM_MULT[SYM_INV[sX] * 16 + sY], symOff = s * 18;
          tmpCubieA.cp.set(S.cp); tmpCubieA.ep.set(S.ep);
          for (let i = lenY - 1; i >= 0; i--) {
            const ym = i === 0 ? 3 : ((packed >>> ((i - 1) * 5)) & 31);
            multPermOnlyInto(tmpCubieA, MOVES[INV_MOVE[MOVE_SYM[symOff + ym]]], tmpCubieB);
            tmpCubieA.cp.set(tmpCubieB.cp); tmpCubieA.ep.set(tmpCubieB.ep);
          }
          const cp = permToIdx(tmpCubieA.cp, 0, 8), sp = permToIdx(tmpCubieA.ep, 8, 4, 8);
          if (prunCP[cp * 24 + sp] <= rem2) {
            const ep = permToIdx(tmpCubieA.ep, 0, 8);
            if (prunEP[ep * 24 + sp] <= rem2) {
              const len2 = solvePhase2(cp, ep, sp, rem2);
              if (len2 >= 0) {
                const raw: number[] = [];
                for (let i = 0; i < dx; i++) raw.push(xPath[i]);
                for (let i = len2 - 1; i >= 0; i--) raw.push(INV_MOVE[p2Path[i]]);
                if (lenY > 0) {
                  raw.push(MOVE_SYM[symOff + 3]);
                  for (let i = 1; i < lenY; i++) raw.push(MOVE_SYM[symOff + ((packed >>> ((i - 1) * 5)) & 31)]);
                }
                record(raw, ax, isInv, PROFILE ? `E3(dx=${dx},d2=${len2},dy=${lenY})` : "");
              }
            }
          }
        }
      }
      slot = (slot + 1) & Y_MASK;
    }
  }

  function runMitmDepth(ax: number, dir: number, targetD: number, leafBudget: number, stopBelow = 0): void {
    const isInv = dir === 1;
    copyCubie(dir === 0 ? axesCInv[ax] : axesC[ax], cubiePool[0]);
    let leaves = 0;
    function dfsX(d: number, lastF: number): void {
      if (leaves >= leafBudget || bestLen < stopBelow) return;
      const curS = cubiePool[d];
      if (d === targetD - 1) {
        const curT = getTwist(curS.co), curF = getFlip(curS.eo);
        const scp = curS.cp, sco = curS.co, sep = curS.ep;
        for (let i = 0; i < 8; i++) cPosBuf[scp[i]] = i;
        for (let i = 0; i < 12; i++) ePosBuf[sep[i]] = i;
        const base = lastF * 8, end = base + NEXT_NG1_LEN[lastF];
        for (let k = base; k < end; k++) {
          if (++leaves > leafBudget || bestLen < stopBelow) return;
          const ni = NEXT_NG1_NI[k];
          const o4 = ni << 2;
          const p0 = cPosBuf[leafCK[o4]], p1 = cPosBuf[leafCK[o4 + 1]], p2 = cPosBuf[leafCK[o4 + 2]], p3 = cPosBuf[leafCK[o4 + 3]];
          const t = curT + DELTA_CO[sco[p0] * 3 + leafCA[o4]] * POW3[p0] + DELTA_CO[sco[p1] * 3 + leafCA[o4 + 1]] * POW3[p1]
            + DELTA_CO[sco[p2] * 3 + leafCA[o4 + 2]] * POW3[p2] + DELTA_CO[sco[p3] * 3 + leafCA[o4 + 3]] * POW3[p3];
          let fl = curF;
          if (leafHasFlip[ni]) {
            fl ^= FLIP_BIT[ePosBuf[leafEF[o4]]] ^ FLIP_BIT[ePosBuf[leafEF[o4 + 1]]]
              ^ FLIP_BIT[ePosBuf[leafEF[o4 + 2]]] ^ FLIP_BIT[ePosBuf[leafEF[o4 + 3]]];
          }
          let a = ePosBuf[leafEPre[o4]], b = ePosBuf[leafEPre[o4 + 1]], c = ePosBuf[leafEPre[o4 + 2]], e = ePosBuf[leafEPre[o4 + 3]];
          if (a > b) { const x = a; a = b; b = x; } if (c > e) { const x = c; c = e; e = x; }
          if (a > c) { const x = a; a = c; c = x; } if (b > e) { const x = b; b = e; e = x; }
          if (b > c) { const x = b; b = c; c = x; }
          canonicalizeFast(t, fl, SL_S3[e] + SL_S2[c] + SL_S1[b] + SL_S0[a]);
          const key = (outCanon + 1) >>> 0, h1 = Math.imul(key, 2654435761) >>> 0;
          const b1 = h1 >>> 8;
          if (((yBloom[b1 >>> 5] >>> (b1 & 31)) & 1) === 0) continue;
          const b2 = Math.imul(key ^ (h1 >>> 16), 2246822519) >>> 8;
          if (((yBloom[b2 >>> 5] >>> (b2 & 31)) & 1) === 0) continue;
          let slot = (h1 >>> (32 - Y_BITS)) & Y_MASK;
          while (true) {
            const yk = yKeys[slot];
            if (yk === 0) break;
            if (yk === key) {
              const m = NON_G1_MOVES[ni]; xPath[d] = m;
              multPermOnlyInto(MOVES[INV_MOVE[m]], curS, leafCubie);
              checkHits(slot, key, outSym, leafCubie, targetD, ax, isInv);
              break;
            }
            slot = (slot + 1) & Y_MASK;
          }
        }
        return;
      }
      const nxtS = cubiePool[d + 1];
      const base = lastF * 18, end = base + NEXT_LEN[lastF];
      for (let k = base; k < end; k++) {
        const m = NEXT_M[k];
        xPath[d] = m; multCubieInto(MOVES[INV_MOVE[m]], curS, nxtS);
        dfsX(d + 1, NEXT_F[k]);
        if (leaves >= leafBudget || bestLen < stopBelow) return;
      }
    }
    dfsX(0, 6);
  }

  for (let dx = 1; dx <= 5; dx++) {
    if (dx >= bestLen) break;
    for (let ax = 0; ax < 3; ax++) for (let dir = 0; dir < 2; dir++) runMitmDepth(ax, dir, dx, 1_000_000);
  }
  const tE3A = PROFILE ? performance.now() : 0;
  const lenAfterE3A = bestLen;

  // ---------- Stage 4 (E2B-18): 仅对 bestLen >= 18 极速扫满 S = 12 (|Y| = 1..3，单硬题 ~0.3s) ----------
  if (bestLen >= 18) {
    interface CandY { lb1: number; ax: number; dir: number; yi: number; }
    const y1List: CandY[] = [];
    const y2List: CandY[] = [];
    for (let ax = 0; ax < 3; ax++) {
      for (let dir = 0; dir < 2; dir++) {
        const cacheOff = (ax * 2 + dir) * totalY;
        for (let yi = shortYOff[0]; yi < shortYOff[1]; yi++) y1List.push({ lb1: e2Lb1Cache[cacheOff + yi], ax, dir, yi });
        for (let yi = shortYOff[1]; yi < shortYOff[2]; yi++) y2List.push({ lb1: e2Lb1Cache[cacheOff + yi], ax, dir, yi });
      }
    }
    y1List.sort((a, b) => a.lb1 - b.lb1 || a.ax - b.ax || a.dir - b.dir || a.yi - b.yi);
    y2List.sort((a, b) => a.lb1 - b.lb1 || a.ax - b.ax || a.dir - b.dir || a.yi - b.yi);

    for (let i = 0; i < y1List.length && bestLen >= 18; i++) {
      const c = y1List[i];
      runSandwichCand(c.ax, c.dir, c.yi, 11, 11, E2B_Y1_NODES, "E2B1", 0, 18, 18, false, true);
    }
    for (let i = 0; i < y2List.length && bestLen >= 18; i++) {
      const c = y2List[i];
      runSandwichCand(c.ax, c.dir, c.yi, 10, 10, E2B_Y2_NODES, "E2B2", 0, 18, 18, false, true);
    }
    if (bestLen >= 18) {
      for (let tier = 0; tier < 3 && bestLen >= 18; tier++) {
        for (let ax = 0; ax < 3 && bestLen >= 18; ax++) {
          for (let dir = 0; dir < 2 && bestLen >= 18; dir++) {
            const cacheOff = (ax * 2 + dir) * totalY;
            for (let yi = shortYOff[2]; yi < shortYOff[3]; yi++) {
              if (bestLen < 18) break;
              const lb1 = e2Lb1Cache[cacheOff + yi];
              if (tier === 0 ? lb1 > 7 : (tier === 1 ? lb1 !== 8 : lb1 <= 8)) continue;
              runSandwichCand(ax, dir, yi, 9, 9, E2B_Y3_NODES, "E2B3", 0, 18, 18, false, true);
            }
          }
        }
      }
    }
  }
  const tE2B = PROFILE ? performance.now() : 0;
  const lenAfterE2B = bestLen;

  // ---------- Stage 5 (S14-18): 仅对仍 bestLen >= 18 预计算坐标并按 6 面完整块轮扫 (12,2) + (13,1) ----------
  let s14NodesThisCube = 0;
  if (bestLen >= 18 && s14GlobalLeft > 0) {
    let cubeBudgetLeft = s14GlobalLeft < S14_CUBE_NODES ? s14GlobalLeft : S14_CUBE_NODES;

    // 一次性预计算全部 648 条 Y2 + 48 条 Y1 的 3 轴坐标与 cp0 (< 0.5 ms，跨 fm 零重复建坐标)
    let nY2 = 0;
    for (let ax = 0; ax < 3; ax++) {
      for (let dir = 0; dir < 2; dir++) {
        const base = bases[ax * 2 + dir];
        for (let yi = shortYOff[1]; yi < shortYOff[2]; yi++) {
          multCubieInto(SHORT_Y[yi].cubie, base, e2Cubie);
          s14T0[nY2] = getTwist(e2Cubie.co);
          s14F0[nY2] = getFlip(e2Cubie.eo);
          s14Sl0[nY2] = getSlice(e2Cubie.ep);
          s14Cp0[nY2] = permToIdx(e2Cubie.cp, 0, 8);
          conjURF3Into(e2Cubie, ax1Cubie);
          s14T1[nY2] = getTwist(ax1Cubie.co);
          s14F1[nY2] = getFlip(ax1Cubie.eo);
          s14Sl1[nY2] = getSlice(ax1Cubie.ep);
          conjURF3Into(ax1Cubie, ax2Cubie);
          s14T2[nY2] = getTwist(ax2Cubie.co);
          s14F2[nY2] = getFlip(ax2Cubie.eo);
          s14Sl2[nY2] = getSlice(ax2Cubie.ep);
          s14Ax[nY2] = ax;
          s14Dir[nY2] = dir;
          s14Yi[nY2] = yi;
          nY2++;
        }
      }
    }
    const y1Start = nY2;
    let nTot = nY2;
    for (let ax = 0; ax < 3; ax++) {
      for (let dir = 0; dir < 2; dir++) {
        const base = bases[ax * 2 + dir];
        for (let yi = shortYOff[0]; yi < shortYOff[1]; yi++) {
          multCubieInto(SHORT_Y[yi].cubie, base, e2Cubie);
          s14T0[nTot] = getTwist(e2Cubie.co);
          s14F0[nTot] = getFlip(e2Cubie.eo);
          s14Sl0[nTot] = getSlice(e2Cubie.ep);
          s14Cp0[nTot] = permToIdx(e2Cubie.cp, 0, 8);
          conjURF3Into(e2Cubie, ax1Cubie);
          s14T1[nTot] = getTwist(ax1Cubie.co);
          s14F1[nTot] = getFlip(ax1Cubie.eo);
          s14Sl1[nTot] = getSlice(ax1Cubie.ep);
          conjURF3Into(ax1Cubie, ax2Cubie);
          s14T2[nTot] = getTwist(ax2Cubie.co);
          s14F2[nTot] = getFlip(ax2Cubie.eo);
          s14Sl2[nTot] = getSlice(ax2Cubie.ep);
          s14Ax[nTot] = ax;
          s14Dir[nTot] = dir;
          s14Yi[nTot] = yi;
          nTot++;
        }
      }
    }

    function runPrecompS14(ci: number, d1Target: number, lenY: number, fm: number, cap: number, tagPrefix: string): void {
      const ax = s14Ax[ci], dir = s14Dir[ci], yi = s14Yi[ci];
      const yEntry = SHORT_Y[yi];
      const yMoves = yEntry.moves;
      const targetSubMax = bestLen - 1 - lenY;
      if (d1Target > targetSubMax || cap <= 0) { lastNodesUsed = 0; return; }
      const stopBelowSub = 18 - 1 - lenY;
      const bd = ax * 2 + dir;
      runTwoPhaseBig(
        null, targetSubMax, cap,
        (d1, len2) => {
          const raw: number[] = [];
          for (let k = 0; k < d1; k++) raw.push(p1Path[k]);
          for (let k = 0; k < len2; k++) raw.push(p2Path[k]);
          for (let k = 0; k < lenY; k++) raw.push(yMoves[k]);
          record(raw, ax, dir === 1, PROFILE ? `${tagPrefix}(y=${lenY},fm=${fm},d1=${d1},d2=${len2})` : "");
          return bestLen - 1 - lenY;
        },
        d1Target, d1Target, fm, fm + 1, stopBelowSub, true,
        s14T0[ci], s14F0[ci], s14Sl0[ci], s14Cp0[ci],
        s14T1[ci], s14F1[ci], s14Sl1[ci],
        s14T2[ci], s14F2[ci], s14Sl2[ci],
        () => { multCubieInto(yEntry.cubie, bases[bd], e2Cubie); return e2Cubie; }
      );
    }

    // 按 6 面完整块 [0..5](+90°), [6..11](180°), [12..17](-90°) 交替推进 (12,2) 与 (13,1)
    for (let blk = 0; blk < 18 && bestLen >= 18 && cubeBudgetLeft > 0; blk += 6) {
      const blkEnd = blk + 6;
      // 5A: (12, 2) — |Y| = 2, d1 = 12 (648 候选，零重复设坐标)
      for (let fm = blk; fm < blkEnd && bestLen >= 18 && cubeBudgetLeft > 0; fm++) {
        for (let ci = 0; ci < nY2 && bestLen >= 18 && cubeBudgetLeft > 0; ci++) {
          const cap = cubeBudgetLeft < S14_Y2_CAP_FM ? cubeBudgetLeft : S14_Y2_CAP_FM;
          runPrecompS14(ci, 12, 2, fm, cap, "S14Y2");
          cubeBudgetLeft -= lastNodesUsed;
          s14NodesThisCube += lastNodesUsed;
        }
      }
      // 5B: (13, 1) — |Y| = 1, d1 = 13 (48 候选，零重复设坐标)
      for (let fm = blk; fm < blkEnd && bestLen >= 18 && cubeBudgetLeft > 0; fm++) {
        for (let ci = y1Start; ci < nTot && bestLen >= 18 && cubeBudgetLeft > 0; ci++) {
          const cap = cubeBudgetLeft < S14_Y1_CAP_FM ? cubeBudgetLeft : S14_Y1_CAP_FM;
          runPrecompS14(ci, 13, 1, fm, cap, "S14Y1");
          cubeBudgetLeft -= lastNodesUsed;
          s14NodesThisCube += lastNodesUsed;
        }
      }
    }

    s14GlobalLeft -= s14NodesThisCube;
    if (s14GlobalLeft < 0) s14GlobalLeft = 0;
  }
  const tS14_18 = PROFILE ? performance.now() : 0;

  if (PROFILE) {
    profCubeIdx++;
    const dP1A = tP1A - t0, dE2A = tE2A - tP1A, dE3A = tE3A - tE2A;
    const dE2B = tE2B - tE3A, dS14_18 = tS14_18 - tE2B;
    profTotP1A += dP1A; profTotE2A += dE2A; profTotE3A += dE3A;
    profTotE2B += dE2B; profTotS14_18 += dS14_18;
    _stderr?.write(
      `[PROF #${profCubeIdx}] total=${(tS14_18 - t0).toFixed(0)}ms len=${bestLen} ` +
      `P1A=${dP1A.toFixed(0)}ms(${lenAfterP1A}) E2A=${dE2A.toFixed(0)}ms(${lenAfterE2A}) ` +
      `E3A=${dE3A.toFixed(0)}ms(${lenAfterE3A}) E2B=${dE2B.toFixed(0)}ms(${lenAfterE2B}) ` +
      `S14_18=${dS14_18.toFixed(0)}ms(${bestLen},n=${(s14NodesThisCube / 1e6).toFixed(1)}M) best=${bestTag}\n`
    );
    if (profCubeIdx === 10) {
      const grand = profTotInit + profTotP1A + profTotE2A + profTotE3A + profTotE2B + profTotS14_18;
      _stderr?.write(
        `[PROF SUM 10] grand=${grand.toFixed(0)}ms | init=${profTotInit.toFixed(0)}ms ` +
        `P1A=${profTotP1A.toFixed(0)}ms E2A=${profTotE2A.toFixed(0)}ms E3A=${profTotE3A.toFixed(0)}ms ` +
        `E2B=${profTotE2B.toFixed(0)}ms S14_18=${profTotS14_18.toFixed(0)}ms\n`
      );
    }
  }

  // 独立自检
  copyCubie(C_orig, tmpCubieA);
  for (let i = 0; i < bestSol.length; i++) {
    multCubieInto(tmpCubieA, MOVES[bestSol[i]], tmpCubieB);
    copyCubie(tmpCubieB, tmpCubieA);
  }
  if (!isSolved(tmpCubieA)) throw new Error("Self-verification failed!");
  return bestSol.map((m) => MOVE_NAMES[m]).join(" ");
}

// ---- entry driver: the harness executes `node main.ts` directly; the entry must do its own I/O ----
const I = process.env.MAKEFUN_INPUT_DIR ?? "/input";
const O = process.env.MAKEFUN_OUTPUT_DIR ?? "/output";
initSolver();
for (const id of readdirSync(I).sort()) {
  const facelets = readFileSync(join(I, id, "cube.txt"), "utf8").trim();
  const solution = solveCube(facelets);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, "solution.txt"), solution + "\n");
}
