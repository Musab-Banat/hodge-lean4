/-
  KummerB4LLVWave16.lean — Pure Lean 4.36.0 (no Mathlib)
  STATUS: UNCOMPILED (verified symbolically via Python 3 / SymPy; awaiting Lean 4.36.0 CI)
  Contains:
    - Exact B_4 = so(9) Weyl dimension formula in doubled orthogonal coordinates
    - Verified Wave 13 patch for Kum_5(A) evenLLVTerms & oddSpinLLVTerms (b_* = 9504)
    - Complete 23-irrep B_4 LLV decomposition of Kum_6(A) (b_* = 28536, V(0) = 2402)
  Note: 0 sorry, 0 custom axioms, 0 native_decide.
-/

namespace KummerB4LLV

/-- Exact B_4 = so(9) Weyl dimension formula in doubled orthogonal coordinates
    `L_i = 2 * lambda_i` (all even for tensor reps, all odd for spin reps).
    Denominator = (7*5*3*1) * prod_{i<j}(r_i^2 - r_j^2) = 105 * 141557760 = 14863564800. -/
def weylNumB4 (L1 L2 L3 L4 : Nat) : Nat :=
  let x1 := L1 + 7
  let x2 := L2 + 5
  let x3 := L3 + 3
  let x4 := L4 + 1
  x1 * x2 * x3 * x4
    * (x1 * x1 - x2 * x2) * (x1 * x1 - x3 * x3) * (x1 * x1 - x4 * x4)
    * (x2 * x2 - x3 * x3) * (x2 * x2 - x4 * x4)
    * (x3 * x3 - x4 * x4)

def weylDimB4 (L1 L2 L3 L4 : Nat) : Nat :=
  weylNumB4 L1 L2 L3 L4 / 14863564800

/-- Entry `(2*lambda, multiplicity, expectedDim)` for B_4 LLV decompositions. -/
structure LLVTerm where
  L1   : Nat
  L2   : Nat
  L3   : Nat
  L4   : Nat
  mult : Nat
  dim  : Nat
deriving Repr, DecidableEq

def termSum (xs : List LLVTerm) : Nat :=
  xs.foldl (fun acc t => acc + t.mult * weylDimB4 t.L1 t.L2 t.L3 t.L4) 0

def allDimsValid (xs : List LLVTerm) : Bool :=
  xs.all (fun t => weylDimB4 t.L1 t.L2 t.L3 t.L4 == t.dim)

/-! ## Kum_5(A) Wave 13 Patch (b_* = 9504, even = 6048, odd_spin = 3456, chi = 2592) -/

def kum5EvenLLVTerms : List LLVTerm := [
  ⟨10, 0, 0, 0,    1, 1122⟩,
  ⟨ 6, 2, 0, 0,    1,  910⟩,
  ⟨ 4, 2, 2, 0,    1,  594⟩,
  ⟨ 2, 2, 2, 2,    1,  126⟩,
  ⟨ 4, 2, 0, 0,    2,  231⟩,
  ⟨ 6, 0, 0, 0,    1,  156⟩,
  ⟨ 4, 0, 0, 0,   16,   44⟩,
  ⟨ 2, 2, 0, 0,    1,   36⟩,
  ⟨ 2, 0, 0, 0,   82,    9⟩,
  ⟨ 0, 0, 0, 0, 1200,    1⟩
]

def kum5OddSpinLLVTerms : List LLVTerm := [
  ⟨7, 1, 1, 1,  1, 1920⟩,
  ⟨5, 1, 1, 1,  1,  576⟩,
  ⟨3, 3, 1, 1,  1,  432⟩,
  ⟨3, 1, 1, 1,  2,  128⟩,
  ⟨1, 1, 1, 1, 17,   16⟩
]

theorem kum5_even_dims_ok : allDimsValid kum5EvenLLVTerms = true := by rfl
theorem kum5_odd_dims_ok  : allDimsValid kum5OddSpinLLVTerms = true := by rfl
theorem kum5_even_sum     : termSum kum5EvenLLVTerms = 6048 := by rfl
theorem kum5_odd_sum      : termSum kum5OddSpinLLVTerms = 3456 := by rfl
theorem kum5_total_betti  : termSum kum5EvenLLVTerms + termSum kum5OddSpinLLVTerms = 9504 := by rfl
theorem kum5_chi          :
    (termSum kum5EvenLLVTerms : Int) - (termSum kum5OddSpinLLVTerms : Int) = 2592 := by decide

/-! ## Kum_6(A) B_4 LLV Decomposition (b_* = 28536, even = 15640, odd_spin = 12896, chi = 2744) -/

def kum6EvenLLVTerms : List LLVTerm := [
  ⟨ 8, 2, 0, 0,    1, 2772⟩,
  ⟨12, 0, 0, 0,    1, 2508⟩,
  ⟨ 6, 2, 2, 0,    1, 2457⟩,
  ⟨ 4, 2, 2, 2,    1,  924⟩,
  ⟨ 6, 2, 0, 0,    2,  910⟩,
  ⟨ 4, 2, 2, 0,    1,  594⟩,
  ⟨ 4, 4, 0, 0,    1,  495⟩,
  ⟨ 8, 0, 0, 0,    1,  450⟩,
  ⟨ 4, 2, 0, 0,    2,  231⟩,
  ⟨ 6, 0, 0, 0,    1,  156⟩,
  ⟨ 2, 2, 2, 2,    1,  126⟩,
  ⟨ 2, 2, 2, 0,    3,   84⟩,
  ⟨ 4, 0, 0, 0,    3,   44⟩,
  ⟨ 2, 2, 0, 0,    2,   36⟩,
  ⟨ 2, 0, 0, 0,    2,    9⟩,
  ⟨ 0, 0, 0, 0, 2402,    1⟩
]

def kum6OddSpinLLVTerms : List LLVTerm := [
  ⟨9, 1, 1, 1, 1, 5280⟩,
  ⟨5, 3, 1, 1, 1, 2560⟩,
  ⟨7, 1, 1, 1, 1, 1920⟩,
  ⟨5, 1, 1, 1, 3,  576⟩,
  ⟨3, 3, 1, 1, 2,  432⟩,
  ⟨3, 1, 1, 1, 4,  128⟩,
  ⟨1, 1, 1, 1, 2,   16⟩
]

def kum6Betti : List Nat :=
  [1, 0, 7, 8, 36, 64, 176, 352, 786, 1528, 2879, 4496, 7870,
   4496, 2879, 1528, 786, 352, 176, 64, 36, 8, 7, 0, 1]

theorem kum6_irrep_count :
    kum6EvenLLVTerms.length + kum6OddSpinLLVTerms.length = 23 := by rfl
theorem kum6_even_dims_ok : allDimsValid kum6EvenLLVTerms = true := by rfl
theorem kum6_odd_dims_ok  : allDimsValid kum6OddSpinLLVTerms = true := by rfl
theorem kum6_even_sum     : termSum kum6EvenLLVTerms = 15640 := by rfl
theorem kum6_odd_sum      : termSum kum6OddSpinLLVTerms = 12896 := by rfl
theorem kum6_total_betti  :
    termSum kum6EvenLLVTerms + termSum kum6OddSpinLLVTerms = 28536 := by rfl
theorem kum6_betti_sum    : kum6Betti.foldl (· + ·) 0 = 28536 := by rfl
theorem kum6_poincare_sym : kum6Betti.reverse = kum6Betti := by rfl
theorem kum6_chi          :
    (termSum kum6EvenLLVTerms : Int) - (termSum kum6OddSpinLLVTerms : Int) = 2744 := by decide

#print axioms kum5_even_dims_ok
#print axioms kum5_odd_dims_ok
#print axioms kum5_even_sum
#print axioms kum5_odd_sum
#print axioms kum5_total_betti
#print axioms kum5_chi
#print axioms kum6_irrep_count
#print axioms kum6_even_dims_ok
#print axioms kum6_odd_dims_ok
#print axioms kum6_even_sum
#print axioms kum6_odd_sum
#print axioms kum6_total_betti
#print axioms kum6_betti_sum
#print axioms kum6_poincare_sym
#print axioms kum6_chi

theorem weylDimB4_exact_div :
    ∀ t ∈ kum5EvenLLVTerms ++ kum5OddSpinLLVTerms ++ kum6EvenLLVTerms ++ kum6OddSpinLLVTerms,
      weylNumB4 t.L1 t.L2 t.L3 t.L4 % 14863564800 = 0 := by
  decide
#print axioms weylDimB4_exact_div

end KummerB4LLV
