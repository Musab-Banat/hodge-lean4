/-
  Kum7LLVWave17.lean — Pure Lean 4.36.0 (no Mathlib)
  STATUS: UNCOMPILED (verified symbolically via Python 3 / SymPy; awaiting Lean 4.36.0 CI)
  Exact B_4 = so(9) LLV decomposition verification for H*(Kum_7(A), Q)
  m = 8, dim_C = 14, dim_R = 28, b_2 = 7, b_* = 105984, chi = 8^3 * sigma_1(8) = 7680
  Clean Lean 4.36.0 Core: 0 placeholder proofs, 0 custom axioms, 0 native_decide.
-/
namespace Kum7LLV

/-- Doubled orthogonal weight (2λ₁, 2λ₂, 2λ₃, 2λ₄) for B₄ = so(9). -/
structure IrrepEntry where
  w1     : Nat
  w2     : Nat
  w3     : Nat
  w4     : Nat
  dim    : Nat
  mult   : Nat
  isSpin : Bool

/-- Weyl dimension formula for B₄ in doubled orthogonal coordinates. -/
def weylDimB4 (w1 w2 w3 w4 : Nat) : Nat :=
  let a := w1 + 7
  let b := w2 + 5
  let c := w3 + 3
  let d := w4 + 1
  let num :=
    a * b * c * d *
    (a - b) * (a + b) * (a - c) * (a + c) * (a - d) * (a + d) *
    (b - c) * (b + c) * (b - d) * (b + d) *
    (c - d) * (c + d)
  let den :=
    7 * 5 * 3 * 1 *
    (7 - 5) * (7 + 5) * (7 - 3) * (7 + 3) * (7 - 1) * (7 + 1) *
    (5 - 3) * (5 + 3) * (5 - 1) * (5 + 1) *
    (3 - 1) * (3 + 1)
  num / den

/-- Exact Betti numbers b_0 .. b_28 of Kum_7(A). -/
def bettiKum7 : List Nat :=
  [ 1, 0, 7, 8, 36, 64, 176, 352, 809, 1584, 3327, 6136, 11298, 16432, 25524,
    16432, 11298, 6136, 3327, 1584, 809, 352, 176, 64, 36, 8, 7, 0, 1 ]

/-- All 32 B₄ = so(9) irreps in H*(Kum_7(A), Q). -/
def llvKum7 : List IrrepEntry :=
  [ ⟨14, 0, 0, 0,  5148,    1, false⟩,
    ⟨11, 1, 1, 1, 12672,    1, true⟩,
    ⟨10, 2, 0, 0,  7140,    1, false⟩,
    ⟨10, 0, 0, 0,  1122,    1, false⟩,
    ⟨ 9, 1, 1, 1,  5280,    1, true⟩,
    ⟨ 8, 2, 2, 0,  7700,    1, false⟩,
    ⟨ 8, 2, 0, 0,  2772,    2, false⟩,
    ⟨ 8, 0, 0, 0,   450,    1, false⟩,
    ⟨ 7, 3, 1, 1,  9504,    1, true⟩,
    ⟨ 7, 1, 1, 1,  1920,    3, true⟩,
    ⟨ 6, 4, 0, 0,  2574,    1, false⟩,
    ⟨ 6, 2, 2, 2,  3900,    1, false⟩,
    ⟨ 6, 2, 2, 0,  2457,    1, false⟩,
    ⟨ 6, 2, 0, 0,   910,    3, false⟩,
    ⟨ 6, 0, 0, 0,   156,   19, false⟩,
    ⟨ 5, 3, 1, 1,  2560,    3, true⟩,
    ⟨ 5, 1, 1, 1,   576,    5, true⟩,
    ⟨ 4, 4, 2, 0,  1650,    1, false⟩,
    ⟨ 4, 4, 0, 0,   495,    1, false⟩,
    ⟨ 4, 2, 2, 2,   924,    2, false⟩,
    ⟨ 4, 2, 2, 0,   594,    4, false⟩,
    ⟨ 4, 2, 0, 0,   231,    5, false⟩,
    ⟨ 4, 0, 0, 0,    44,    3, false⟩,
    ⟨ 3, 3, 3, 1,   768,    1, true⟩,
    ⟨ 3, 3, 1, 1,   432,    4, true⟩,
    ⟨ 3, 1, 1, 1,   128,   22, true⟩,
    ⟨ 2, 2, 2, 2,   126,    3, false⟩,
    ⟨ 2, 2, 2, 0,    84,    2, false⟩,
    ⟨ 2, 2, 0, 0,    36,   20, false⟩,
    ⟨ 2, 0, 0, 0,     9,  260, false⟩,
    ⟨ 1, 1, 1, 1,    16,    4, true⟩,
    ⟨ 0, 0, 0, 0,     1, 3841, false⟩ ]

def sumEven : List Nat → Nat
  | []           => 0
  | [x]          => x
  | x :: _ :: xs => x + sumEven xs

def sumOdd : List Nat → Nat
  | []           => 0
  | [_]          => 0
  | _ :: y :: xs => y + sumOdd xs

def sumContrib (spin : Bool) : List IrrepEntry → Nat
  | []      => 0
  | e :: es => (if e.isSpin == spin then e.dim * e.mult else 0) + sumContrib spin es

def allDimsValid : List IrrepEntry → Bool
  | []      => true
  | e :: es => (weylDimB4 e.w1 e.w2 e.w3 e.w4 == e.dim) && allDimsValid es

def jordanTotient4_8 : Nat := 8^4 - 4^4

theorem betti_length    : bettiKum7.length = 29 := by rfl
theorem poincare_dual   : bettiKum7.reverse = bettiKum7 := by rfl
theorem betti_even_sum  : sumEven bettiKum7 = 56832 := by decide
theorem betti_odd_sum   : sumOdd  bettiKum7 = 49152 := by decide
theorem betti_total_sum : sumEven bettiKum7 + sumOdd bettiKum7 = 105984 := by decide
theorem betti_chi       : (sumEven bettiKum7 : Int) - (sumOdd bettiKum7 : Int) = 7680 := by decide

theorem llv_count       : llvKum7.length = 32 := by rfl
theorem llv_dims_ok     : allDimsValid llvKum7 = true := by decide
theorem llv_tensor_sum  : sumContrib false llvKum7 = 56832 := by decide
theorem llv_spin_sum    : sumContrib true  llvKum7 = 49152 := by decide
theorem llv_total_sum   : sumContrib false llvKum7 + sumContrib true llvKum7 = 105984 := by decide
theorem llv_chi         : (sumContrib false llvKum7 : Int) - (sumContrib true llvKum7 : Int) = 7680 := by decide
theorem v0_vs_jordan    : 3841 = jordanTotient4_8 + 1 := by decide

#print axioms betti_length
#print axioms poincare_dual
#print axioms betti_even_sum
#print axioms betti_odd_sum
#print axioms betti_total_sum
#print axioms betti_chi
#print axioms llv_count
#print axioms llv_dims_ok
#print axioms llv_tensor_sum
#print axioms llv_spin_sum
#print axioms llv_total_sum
#print axioms llv_chi
#print axioms v0_vs_jordan

end Kum7LLV
