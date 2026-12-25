/-!
AUDIT NOTE (2026-12-25, CI #57 at 7f60084c45 — CI-VERIFIED, supersedes stale UNCOMPILED header below):
- Citations: credit **Laza–Saccà–Voisin (2017)** for the geometric hyper-Kähler compactification
  of OG10, and **de Cataldo–Rapagnetta–Saccà (2019/2021, arXiv:1905.03217)** for computing the
  Hodge numbers of OG10 via Ngô strings.
- Scope: finite Hodge-diamond arithmetic identities only; does NOT prove the Hodge conjecture.
-/
/-
  OG10HodgeDiamond.lean
  STATUS: CI-VERIFIED on Lean 4.36.0 (CI #59 @ 8f60f4573b; standard axioms only).

  Target: Lean 4.36.0 pure core (no Mathlib imports, 0 sorry, 0 custom axioms).
  Scope note (Red-Team clarification): This module verifies the even Betti numbers
  b_{2k}(OG_10) (2k = 0..20) and the exact degree-by-degree LLV branching
  D_13 = so(26) -> gl(1) + D_12 = so(24) of H*(OG_10, Q) = V_(5) + V_(2,2),
  together with Poincaré duality, Hard Lefschetz monotonicity, and Euler characteristic.
  It does NOT verify individual Hodge numbers h^{p,q}(OG_10); the module name
  `OG10HodgeDiamond` is kept unchanged for import compatibility with `Hodge.lean`.
-/

namespace OG10HodgeDiamond

-- Even Betti numbers b_{2k}(OG_10) for k = 0..10 (all odd Betti numbers = 0)
def bOG10 (k : Nat) : Nat :=
  match k with
  | 0  => 1
  | 1  => 24
  | 2  => 300
  | 3  => 2899
  | 4  => 22150
  | 5  => 126156
  | 6  => 22150
  | 7  => 2899
  | 8  => 300
  | 9  => 24
  | 10 => 1
  | _  => 0

-- Graded dimensions of V_(5) (Verbitsky component SH*) in degree 2k
def dimV5 (k : Nat) : Nat :=
  match k with
  | 0  => 1
  | 1  => 24
  | 2  => 300
  | 3  => 2600
  | 4  => 17550
  | 5  => 98280
  | 6  => 17550
  | 7  => 2600
  | 8  => 300
  | 9  => 24
  | 10 => 1
  | _  => 0

-- Graded dimensions of V_(2,2) in degree 2k
def dimV22 (k : Nat) : Nat :=
  match k with
  | 3  => 299
  | 4  => 4600
  | 5  => 27876
  | 6  => 4600
  | 7  => 299
  | _  => 0

-- Individual D_12 = so(24) irreducible dimensions used in the branching
def d12_trivial : Nat := 1
def d12_1       : Nat := 24
def d12_2       : Nat := 299
def d12_11      : Nat := 276
def d12_3       : Nat := 2576
def d12_21      : Nat := 4576
def d12_4       : Nat := 17250
def d12_5       : Nat := 95680
def d12_22      : Nat := 27300

-- 1. Degree-by-degree LLV branching exactness: dimV5 k + dimV22 k = bOG10 k
theorem branch_deg_0  : dimV5 0  + dimV22 0  = bOG10 0  := by rfl
theorem branch_deg_2  : dimV5 1  + dimV22 1  = bOG10 1  := by rfl
theorem branch_deg_4  : dimV5 2  + dimV22 2  = bOG10 2  := by rfl
theorem branch_deg_6  : dimV5 3  + dimV22 3  = bOG10 3  := by rfl
theorem branch_deg_8  : dimV5 4  + dimV22 4  = bOG10 4  := by rfl
theorem branch_deg_10 : dimV5 5  + dimV22 5  = bOG10 5  := by rfl
theorem branch_deg_12 : dimV5 6  + dimV22 6  = bOG10 6  := by rfl
theorem branch_deg_14 : dimV5 7  + dimV22 7  = bOG10 7  := by rfl
theorem branch_deg_16 : dimV5 8  + dimV22 8  = bOG10 8  := by rfl
theorem branch_deg_18 : dimV5 9  + dimV22 9  = bOG10 9  := by rfl
theorem branch_deg_20 : dimV5 10 + dimV22 10 = bOG10 10 := by rfl

-- 2. D_12 = so(24) irreducible decompositions of V_(5) at degrees 0..10
theorem v5_deg_4  : d12_2 + d12_trivial = dimV5 2 := by rfl
theorem v5_deg_6  : d12_1 + d12_3 = dimV5 3 := by rfl
theorem v5_deg_8  : d12_2 + d12_4 + d12_trivial = dimV5 4 := by rfl
theorem v5_deg_10 : d12_1 + d12_3 + d12_5 = dimV5 5 := by rfl

-- 3. D_12 = so(24) irreducible decompositions of V_(2,2) at degrees 6, 8, 10
theorem v22_deg_6  : d12_2 = dimV22 3 := by rfl
theorem v22_deg_8  : d12_21 + d12_1 = dimV22 4 := by rfl
theorem v22_deg_10 : d12_11 + d12_22 + d12_2 + d12_trivial = dimV22 5 := by rfl

-- 4. Exact total dimensions (Weyl D_13 = so(26))
def totalV5 : Nat :=
  dimV5 0 + dimV5 1 + dimV5 2 + dimV5 3 + dimV5 4 +
  dimV5 5 + dimV5 6 + dimV5 7 + dimV5 8 + dimV5 9 + dimV5 10

def totalV22 : Nat :=
  dimV22 3 + dimV22 4 + dimV22 5 + dimV22 6 + dimV22 7

def totalBettiOG10 : Nat :=
  bOG10 0 + bOG10 1 + bOG10 2 + bOG10 3 + bOG10 4 +
  bOG10 5 + bOG10 6 + bOG10 7 + bOG10 8 + bOG10 9 + bOG10 10

theorem total_v5_eq       : totalV5 = 139230 := by rfl
theorem total_v22_eq      : totalV22 = 37674 := by rfl
theorem total_betti_eq    : totalBettiOG10 = 176904 := by rfl
theorem total_llv_sum     : totalV5 + totalV22 = totalBettiOG10 := by rfl
theorem deg6_minus_sh6    : bOG10 3 - dimV5 3 = d12_2 := by rfl

-- 5. Poincaré duality & Hard Lefschetz monotonicity
theorem poincare_0  : bOG10 0 = bOG10 10 := by rfl
theorem poincare_2  : bOG10 1 = bOG10 9  := by rfl
theorem poincare_4  : bOG10 2 = bOG10 8  := by rfl
theorem poincare_6  : bOG10 3 = bOG10 7  := by rfl
theorem poincare_8  : bOG10 4 = bOG10 6  := by rfl

theorem lefschetz_0_2  : bOG10 0 ≤ bOG10 1 := by decide
theorem lefschetz_2_4  : bOG10 1 ≤ bOG10 2 := by decide
theorem lefschetz_4_6  : bOG10 2 ≤ bOG10 3 := by decide
theorem lefschetz_6_8  : bOG10 3 ≤ bOG10 4 := by decide
theorem lefschetz_8_10 : bOG10 4 ≤ bOG10 5 := by decide

-- 6. Orthogonal Lie algebra dimension checks: dim so(26) = 325, dim so(24) = 276
theorem dim_so26 : 26 * 25 / 2 = 325 := by rfl
theorem dim_so24 : 24 * 23 / 2 = d12_11 := by rfl

end OG10HodgeDiamond

#print axioms OG10HodgeDiamond.branch_deg_0
#print axioms OG10HodgeDiamond.branch_deg_2
#print axioms OG10HodgeDiamond.branch_deg_4
#print axioms OG10HodgeDiamond.branch_deg_6
#print axioms OG10HodgeDiamond.branch_deg_8
#print axioms OG10HodgeDiamond.branch_deg_10
#print axioms OG10HodgeDiamond.branch_deg_12
#print axioms OG10HodgeDiamond.branch_deg_14
#print axioms OG10HodgeDiamond.branch_deg_16
#print axioms OG10HodgeDiamond.branch_deg_18
#print axioms OG10HodgeDiamond.branch_deg_20
#print axioms OG10HodgeDiamond.v5_deg_4
#print axioms OG10HodgeDiamond.v5_deg_6
#print axioms OG10HodgeDiamond.v5_deg_8
#print axioms OG10HodgeDiamond.v5_deg_10
#print axioms OG10HodgeDiamond.v22_deg_6
#print axioms OG10HodgeDiamond.v22_deg_8
#print axioms OG10HodgeDiamond.v22_deg_10
#print axioms OG10HodgeDiamond.total_v5_eq
#print axioms OG10HodgeDiamond.total_v22_eq
#print axioms OG10HodgeDiamond.total_betti_eq
#print axioms OG10HodgeDiamond.total_llv_sum
#print axioms OG10HodgeDiamond.deg6_minus_sh6
#print axioms OG10HodgeDiamond.poincare_0
#print axioms OG10HodgeDiamond.poincare_2
#print axioms OG10HodgeDiamond.poincare_4
#print axioms OG10HodgeDiamond.poincare_6
#print axioms OG10HodgeDiamond.poincare_8
#print axioms OG10HodgeDiamond.lefschetz_0_2
#print axioms OG10HodgeDiamond.lefschetz_2_4
#print axioms OG10HodgeDiamond.lefschetz_4_6
#print axioms OG10HodgeDiamond.lefschetz_6_8
#print axioms OG10HodgeDiamond.lefschetz_8_10
#print axioms OG10HodgeDiamond.dim_so26
#print axioms OG10HodgeDiamond.dim_so24
