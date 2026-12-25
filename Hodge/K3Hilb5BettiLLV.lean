/-!
  K3Hilb5BettiLLV.lean

  STATUS: CI-VERIFIED on Lean 4.36.0 (CI #59 @ 8f60f4573b; standard axioms only).

  Target: Pure Lean 4.36.0 core (zero imports, zero Mathlib)

  Exact Nat arithmetic identities for the Hilbert scheme of 5 points on a K3
  surface, K3^[5]:
    - Complex dimension:       dim_C = 10   (real dimension 20)
    - Second Betti number:     b_2   = 23
    - Topological Euler char:  χ     = 176256
    - Total Betti number:      totalBetti = 176256 (odd Betti numbers vanish)
    - LLV Lie algebra:         so(25) (type B_12, rank 12, dim V = 25)

  Six irreducible so(25) LLV summands in H*(K3^[5], Q):
    V_(5)   = 115830  (Verbitsky component: Sym^5 V - Sym^3 V)
    V_(3,1) =  52026  (S_(3,1) V - (Sym^2 V - 1) - Λ^2 V)
    V_(2,1) =   5175  (S_(2,1) V - V)
    V_(3)   =   2900  (Sym^3 V - V)
    V_(1,1) =    300  (Λ^2 V = 25 * 24 / 2)
    V_(1)   =     25  (V)

  Even-degree Betti numbers [b_0, b_2, ..., b_20] match the degree-by-degree
  so(2) weight multiplicities (weight k - 5 for H^{2k}) and satisfy
  Poincaré duality symmetry.
-/

namespace K3Hilb5BettiLLV

/-- Complex dimension of `K3^[5]`. -/
def dimC : Nat := 10

/-- Real dimension of `K3^[5]`. -/
def dimR : Nat := 2 * dimC

/-- Second Betti number `b_2(K3^[5])`. -/
def b2 : Nat := 23

/-- Dimension of the standard representation `V` of the LLV algebra `so(25)`. -/
def dimV : Nat := b2 + 2

/-- Rank of `so(25)` (Cartan type `B_12`). -/
def lieRank : Nat := 12

/-- Topological Euler characteristic `χ(K3^[5])`. -/
def eulerChar : Nat := 176256

/-- Total Betti number of `K3^[5]` (all odd Betti numbers are 0). -/
def totalBetti : Nat := 176256

/-- Dimension of `Sym^2(C^n)`. -/
def sym2 (n : Nat) : Nat := n * (n + 1) / 2

/-- Dimension of `Sym^3(C^n)`. -/
def sym3 (n : Nat) : Nat := n * (n + 1) * (n + 2) / 6

/-- Dimension of `Sym^4(C^n)`. -/
def sym4 (n : Nat) : Nat := n * (n + 1) * (n + 2) * (n + 3) / 24

/-- Dimension of `Sym^5(C^n)`. -/
def sym5 (n : Nat) : Nat := n * (n + 1) * (n + 2) * (n + 3) * (n + 4) / 120

/-- Dimension of `Λ^2(C^n)`. -/
def ext2 (n : Nat) : Nat := n * (n - 1) / 2

/-- LLV irreducible summand dimensions for `K3^[5]` under `so(25)`. -/
def dimV5  : Nat := 115830
def dimV31 : Nat := 52026
def dimV21 : Nat := 5175
def dimV3  : Nat := 2900
def dimV11 : Nat := 300
def dimV1  : Nat := 25

theorem dimV_eq : dimV = 25 := by
  rfl

theorem lieType_rank_eq : 2 * lieRank + 1 = dimV := by
  rfl

theorem dimV5_verbitsky : sym5 dimV - sym3 dimV = dimV5 := by
  rfl

theorem dimV31_formula :
    sym3 dimV * dimV - sym4 dimV - (sym2 dimV - 1) - ext2 dimV = dimV31 := by
  rfl

theorem dimV21_formula :
    sym2 dimV * dimV - sym3 dimV - dimV = dimV21 := by
  rfl

theorem dimV3_formula : sym3 dimV - dimV = dimV3 := by
  rfl

theorem dimV11_formula : ext2 dimV = dimV11 := by
  rfl

theorem dimV1_formula : dimV = dimV1 := by
  rfl

theorem llv_sum_eq_total :
    dimV5 + dimV31 + dimV21 + dimV3 + dimV11 + dimV1 = totalBetti := by
  rfl

theorem llv_sum_eq_euler :
    dimV5 + dimV31 + dimV21 + dimV3 + dimV11 + dimV1 = eulerChar := by
  rfl

/-- Sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Pointwise sum of two lists of natural numbers. -/
def zipAdd : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => (x + y) :: zipAdd xs ys
  | _, _ => []

/-- Even-degree Betti numbers `[b_0, b_2, b_4, ..., b_20]` of `K3^[5]`. -/
def bettiEven : List Nat :=
  [1, 23, 300, 2875, 22127, 125604, 22127, 2875, 300, 23, 1]

/-- Degree-by-degree `so(2)` weight multiplicities for each LLV summand. -/
def wV5  : List Nat := [1, 23, 276, 2300, 14950, 80730, 14950, 2300, 276, 23, 1]
def wV31 : List Nat := [0, 0, 23, 529, 6348, 38226, 6348, 529, 23, 0, 0]
def wV21 : List Nat := [0, 0, 0, 23, 529, 4071, 529, 23, 0, 0, 0]
def wV3  : List Nat := [0, 0, 1, 23, 276, 2300, 276, 23, 1, 0, 0]
def wV11 : List Nat := [0, 0, 0, 0, 23, 254, 23, 0, 0, 0, 0]
def wV1  : List Nat := [0, 0, 0, 0, 1, 23, 1, 0, 0, 0, 0]

/-- Pointwise sum of the six LLV summand degree vectors. -/
def llvDegSum : List Nat :=
  zipAdd wV5 (zipAdd wV31 (zipAdd wV21 (zipAdd wV3 (zipAdd wV11 wV1))))

theorem bettiEven_length : bettiEven.length = dimC + 1 := by
  rfl

theorem bettiEven_sum : listSum bettiEven = totalBetti := by
  rfl

theorem wV5_sum : listSum wV5 = dimV5 := by
  rfl

theorem wV31_sum : listSum wV31 = dimV31 := by
  rfl

theorem wV21_sum : listSum wV21 = dimV21 := by
  rfl

theorem wV3_sum : listSum wV3 = dimV3 := by
  rfl

theorem wV11_sum : listSum wV11 = dimV11 := by
  rfl

theorem wV1_sum : listSum wV1 = dimV1 := by
  rfl

theorem llv_deg_sum_eq_betti : llvDegSum = bettiEven := by
  rfl

theorem bettiEven_poincare : bettiEven.reverse = bettiEven := by
  rfl

theorem wV5_poincare : wV5.reverse = wV5 := by
  rfl

theorem wV31_poincare : wV31.reverse = wV31 := by
  rfl

theorem wV21_poincare : wV21.reverse = wV21 := by
  rfl

theorem wV3_poincare : wV3.reverse = wV3 := by
  rfl

theorem wV11_poincare : wV11.reverse = wV11 := by
  rfl

theorem wV1_poincare : wV1.reverse = wV1 := by
  rfl

end K3Hilb5BettiLLV

#print axioms K3Hilb5BettiLLV.dimV_eq
#print axioms K3Hilb5BettiLLV.lieType_rank_eq
#print axioms K3Hilb5BettiLLV.dimV5_verbitsky
#print axioms K3Hilb5BettiLLV.dimV31_formula
#print axioms K3Hilb5BettiLLV.dimV21_formula
#print axioms K3Hilb5BettiLLV.dimV3_formula
#print axioms K3Hilb5BettiLLV.dimV11_formula
#print axioms K3Hilb5BettiLLV.dimV1_formula
#print axioms K3Hilb5BettiLLV.llv_sum_eq_total
#print axioms K3Hilb5BettiLLV.llv_sum_eq_euler
#print axioms K3Hilb5BettiLLV.bettiEven_length
#print axioms K3Hilb5BettiLLV.bettiEven_sum
#print axioms K3Hilb5BettiLLV.wV5_sum
#print axioms K3Hilb5BettiLLV.wV31_sum
#print axioms K3Hilb5BettiLLV.wV21_sum
#print axioms K3Hilb5BettiLLV.wV3_sum
#print axioms K3Hilb5BettiLLV.wV11_sum
#print axioms K3Hilb5BettiLLV.wV1_sum
#print axioms K3Hilb5BettiLLV.llv_deg_sum_eq_betti
#print axioms K3Hilb5BettiLLV.bettiEven_poincare
#print axioms K3Hilb5BettiLLV.wV5_poincare
#print axioms K3Hilb5BettiLLV.wV31_poincare
#print axioms K3Hilb5BettiLLV.wV21_poincare
#print axioms K3Hilb5BettiLLV.wV3_poincare
#print axioms K3Hilb5BettiLLV.wV11_poincare
#print axioms K3Hilb5BettiLLV.wV1_poincare
