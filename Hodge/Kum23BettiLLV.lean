/-
  File: Kum23BettiLLV.lean
  Lean version: 4.36.0 (pure core, zero imports, zero Mathlib)
  Date: 2026-12-21
  STATUS: CI-VERIFIED on Lean 4.36.0 (CI #59 @ 8f60f4573b; standard axioms only).


  Exact Nat and Int arithmetic blueprint for the Betti numbers and
  Looijenga-Lunts-Verbitsky (LLV) decompositions of the generalized
  Kummer varieties Kum_2 (dim_C = 4) and Kum_3 (dim_C = 6) under
  so(4,5) = so(9) (type B_4, rank 4, dimV = 9).
-/

namespace Kum23BettiLLV

/-! ## Lie algebra B_4 = so(9) parameters -/

def rankB4 : Nat := 4
def dimV   : Nat := 9
def b2Kum  : Nat := 7

/-! ## Core list helpers (zero imports) -/

def sumNat : List Nat → Nat
  | []      => 0
  | x :: xs => x + sumNat xs

def eulerAltAux (sign : Int) : List Nat → Int
  | []      => 0
  | x :: xs => sign * Int.ofNat x + eulerAltAux (-sign) xs

def eulerAlt (bs : List Nat) : Int :=
  eulerAltAux 1 bs

def zipAdd : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => (x + y) :: zipAdd xs ys
  | xs,      []      => xs
  | [],      ys      => ys

def sumProfiles : List (List Nat) → List Nat
  | []        => []
  | p :: rest => zipAdd p (sumProfiles rest)

def isPalindrome (bs : List Nat) : Bool :=
  bs == bs.reverse

/-! ## Jordan totient J_4 identities -/

def jordanJ4_3 : Nat := 3 ^ 4 - 1
def jordanJ4_4 : Nat := 4 ^ 4 - 2 ^ 4

theorem jordanJ4_3_eq : jordanJ4_3 = 80 := by decide
theorem jordanJ4_4_eq : jordanJ4_4 = 240 := by decide

/-! ## Irreducible so(9) dimensions (highest weights in orthogonal basis) -/

def dimV0000  : Nat := 1
def dimV1000  : Nat := 9
def dimV2000  : Nat := 44
def dimV3000  : Nat := 156
def dimV1100  : Nat := 36
def dimVHalf  : Nat := 16
def dimV3Half : Nat := 128

theorem dimV2000_sym2_eq : dimV * (dimV + 1) / 2 - dimV0000 = dimV2000 := by decide
theorem dimV3000_sym3_eq : dimV * (dimV + 1) * (dimV + 2) / 6 - dimV1000 = dimV3000 := by decide
theorem dimV1100_wedge2_eq : dimV * (dimV - 1) / 2 = dimV1100 := by decide
theorem dimV3Half_tensor_eq : dimV1000 * dimVHalf - dimVHalf = dimV3Half := by decide
theorem dimV_eq_b2_plus_two : dimV = b2Kum + 2 := by decide

/-! ## Kum_2: dim_C = 4, b_2 = 7, chi = 108, totalBetti = 140 -/

def kum2DimC : Nat := 4
def kum2TotalBetti : Nat := 140
def kum2Chi : Int := 108

def kum2V2000  : List Nat := [1, 0, 7, 0, 28, 0, 7, 0, 1]
def kum2Triv80 : List Nat := [0, 0, 0, 0, 80, 0, 0, 0, 0]
def kum2Spin   : List Nat := [0, 0, 0, 8, 0, 8, 0, 0, 0]

def kum2Betti : List Nat := [1, 0, 7, 8, 108, 8, 7, 0, 1]

theorem kum2V2000_sum_eq  : sumNat kum2V2000 = dimV2000 := by decide
theorem kum2Triv80_sum_eq : sumNat kum2Triv80 = 80 * dimV0000 := by decide
theorem kum2Spin_sum_eq   : sumNat kum2Spin = dimVHalf := by decide
theorem kum2_triv_eq_jordan : 80 * dimV0000 = jordanJ4_3 := by decide

theorem kum2_llv_total_eq :
    dimV2000 + 80 * dimV0000 + dimVHalf = kum2TotalBetti := by decide

theorem kum2_degree_sum_eq :
    sumProfiles [kum2V2000, kum2Triv80, kum2Spin] = kum2Betti := by decide

theorem kum2_betti_length_eq : kum2Betti.length = 2 * kum2DimC + 1 := by decide
theorem kum2_betti_total_eq  : sumNat kum2Betti = kum2TotalBetti := by decide
theorem kum2_poincare_duality : isPalindrome kum2Betti = true := by decide
theorem kum2_euler_eq : eulerAlt kum2Betti = kum2Chi := by decide

/-! ## Kum_3: dim_C = 6, b_2 = 7, chi = 448, totalBetti = 704 -/

def kum3DimC : Nat := 6
def kum3TotalBetti : Nat := 704
def kum3Chi : Int := 448

def kum3V3000   : List Nat := [1, 0, 7, 0, 28, 0, 84, 0, 28, 0, 7, 0, 1]
def kum3V1100   : List Nat := [0, 0, 0, 0, 7, 0, 22, 0, 7, 0, 0, 0, 0]
def kum3Std16   : List Nat := [0, 0, 0, 0, 16, 0, 112, 0, 16, 0, 0, 0, 0]
def kum3Triv240 : List Nat := [0, 0, 0, 0, 0, 0, 240, 0, 0, 0, 0, 0, 0]
def kum3Spin32  : List Nat := [0, 0, 0, 8, 0, 56, 0, 56, 0, 8, 0, 0, 0]

def kum3Betti : List Nat := [1, 0, 7, 8, 51, 56, 458, 56, 51, 8, 7, 0, 1]

theorem kum3V3000_sum_eq   : sumNat kum3V3000 = dimV3000 := by decide
theorem kum3V1100_sum_eq   : sumNat kum3V1100 = dimV1100 := by decide
theorem kum3Std16_sum_eq   : sumNat kum3Std16 = 16 * dimV1000 := by decide
theorem kum3Triv240_sum_eq : sumNat kum3Triv240 = 240 * dimV0000 := by decide
theorem kum3Spin32_sum_eq  : sumNat kum3Spin32 = dimV3Half := by decide
theorem kum3_std_eq        : 16 * dimV1000 = 144 := by decide
theorem kum3_triv_eq_jordan : 240 * dimV0000 = jordanJ4_4 := by decide

theorem kum3_llv_total_eq :
    dimV3000 + dimV1100 + 16 * dimV1000 + 240 * dimV0000 + dimV3Half = kum3TotalBetti := by decide

theorem kum3_degree_sum_eq :
    sumProfiles [kum3V3000, kum3V1100, kum3Std16, kum3Triv240, kum3Spin32] = kum3Betti := by decide

theorem kum3_betti_length_eq  : kum3Betti.length = 2 * kum3DimC + 1 := by decide
theorem kum3_betti_total_eq   : sumNat kum3Betti = kum3TotalBetti := by decide
theorem kum3_poincare_duality : isPalindrome kum3Betti = true := by decide
theorem kum3_euler_eq         : eulerAlt kum3Betti = kum3Chi := by decide

end Kum23BettiLLV

#print axioms Kum23BettiLLV.jordanJ4_3_eq
#print axioms Kum23BettiLLV.jordanJ4_4_eq
#print axioms Kum23BettiLLV.dimV2000_sym2_eq
#print axioms Kum23BettiLLV.dimV3000_sym3_eq
#print axioms Kum23BettiLLV.dimV1100_wedge2_eq
#print axioms Kum23BettiLLV.dimV3Half_tensor_eq
#print axioms Kum23BettiLLV.dimV_eq_b2_plus_two
#print axioms Kum23BettiLLV.kum2V2000_sum_eq
#print axioms Kum23BettiLLV.kum2Triv80_sum_eq
#print axioms Kum23BettiLLV.kum2Spin_sum_eq
#print axioms Kum23BettiLLV.kum2_triv_eq_jordan
#print axioms Kum23BettiLLV.kum2_llv_total_eq
#print axioms Kum23BettiLLV.kum2_degree_sum_eq
#print axioms Kum23BettiLLV.kum2_betti_length_eq
#print axioms Kum23BettiLLV.kum2_betti_total_eq
#print axioms Kum23BettiLLV.kum2_poincare_duality
#print axioms Kum23BettiLLV.kum2_euler_eq
#print axioms Kum23BettiLLV.kum3V3000_sum_eq
#print axioms Kum23BettiLLV.kum3V1100_sum_eq
#print axioms Kum23BettiLLV.kum3Std16_sum_eq
#print axioms Kum23BettiLLV.kum3Triv240_sum_eq
#print axioms Kum23BettiLLV.kum3Spin32_sum_eq
#print axioms Kum23BettiLLV.kum3_std_eq
#print axioms Kum23BettiLLV.kum3_triv_eq_jordan
#print axioms Kum23BettiLLV.kum3_llv_total_eq
#print axioms Kum23BettiLLV.kum3_degree_sum_eq
#print axioms Kum23BettiLLV.kum3_betti_length_eq
#print axioms Kum23BettiLLV.kum3_betti_total_eq
#print axioms Kum23BettiLLV.kum3_poincare_duality
#print axioms Kum23BettiLLV.kum3_euler_eq
