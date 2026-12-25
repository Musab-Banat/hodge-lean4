/-
  Kum4BettiLLV.lean
  STATUS: CI-VERIFIED on Lean 4.36.0 (CI #59 @ 8f60f4573b; standard axioms only).


  Pure Lean 4.36.0 core blueprint (zero imports, zero Mathlib).
  Degree-by-degree (k = 0..16, length 17) LLV decomposition of the
  generalized Kummer variety Kum_4 (dim_C = 8, b_2 = 7, chi = 750,
  total Betti = 2190 = 1470 + 720) under B_4 = so(9).

  The 9 irreducible B_4 = so(9) LLV summands (orthogonal highest weights):
    Even (integer weights, 6 summands, total 1470):
      - v4000 : (4, 0, 0, 0)         Dynkin (4, 0, 0, 0)  dim 450, mult 1
      - v2100 : (2, 1, 0, 0)         Dynkin (1, 1, 0, 0)  dim 231, mult 1
      - v2000 : (2, 0, 0, 0)         Dynkin (2, 0, 0, 0)  dim  44, mult 1
      - v1110 : (1, 1, 1, 0)         Dynkin (0, 0, 1, 0)  dim  84, mult 1
      - v1100 : (1, 1, 0, 0)         Dynkin (0, 1, 0, 0)  dim  36, mult 1
      - v0000 : (0, 0, 0, 0)         Dynkin (0, 0, 0, 0)  dim   1, mult 625
    Odd (half-integer weights, 3 summands, total 720):
      - s5111 : (5/2, 1/2, 1/2, 1/2) Dynkin (2, 0, 0, 1)  dim 576, mult 1
      - s3111 : (3/2, 1/2, 1/2, 1/2) Dynkin (1, 0, 0, 1)  dim 128, mult 1
      - s1111 : (1/2, 1/2, 1/2, 1/2) Dynkin (0, 0, 0, 1)  dim  16, mult 1

  Trivial multiplicity: 625 = 1 + J_4(5), where J_4(5) = 5^4 - 1 = 624.
-/

namespace Kum4BettiLLV

/-- Sum of entries in a list of natural numbers. -/
def sumList : List Nat -> Nat
  | []      => 0
  | x :: xs => x + sumList xs

/-- Scalar multiplication of a weight vector. -/
def scaleVec (c : Nat) : List Nat -> List Nat
  | []      => []
  | x :: xs => (c * x) :: scaleVec c xs

/-- Pointwise addition of two weight vectors. -/
def addVec : List Nat -> List Nat -> List Nat
  | x :: xs, y :: ys => (x + y) :: addVec xs ys
  | [],      ys      => ys
  | xs,      []      => xs

/-- Alternating sum (Euler characteristic) of a Betti vector in Int. -/
def altSumFrom (k : Nat) : List Nat -> Int
  | []      => 0
  | x :: xs =>
      let term : Int := if k % 2 == 0 then Int.ofNat x else - Int.ofNat x
      term + altSumFrom (k + 1) xs

def eulerChar (bs : List Nat) : Int :=
  altSumFrom 0 bs

/-- Jordan totient J_4(p) for a prime p: J_4(p) = p^4 - 1. -/
def jordanTotient4Prime (p : Nat) : Nat :=
  p ^ 4 - 1

/-- Target Betti vector of Kum_4 for cohomological degrees k = 0..16. -/
def kum4Betti : List Nat :=
  [1, 0, 7, 8, 36, 64, 168, 288, 1046, 288, 168, 64, 36, 8, 7, 0, 1]

/-! ### Even B_4 = so(9) LLV summand weight vectors (k = 0..16) -/

def v4000 : List Nat := [1, 0, 7, 0, 28, 0, 84, 0, 210, 0, 84, 0, 28, 0, 7, 0, 1]
def v2100 : List Nat := [0, 0, 0, 0,  7, 0, 49, 0, 119, 0, 49, 0,  7, 0, 0, 0, 0]
def v2000 : List Nat := [0, 0, 0, 0,  1, 0,  7, 0,  28, 0,  7, 0,  1, 0, 0, 0, 0]
def v1110 : List Nat := [0, 0, 0, 0,  0, 0, 21, 0,  42, 0, 21, 0,  0, 0, 0, 0, 0]
def v1100 : List Nat := [0, 0, 0, 0,  0, 0,  7, 0,  22, 0,  7, 0,  0, 0, 0, 0, 0]
def v0000 : List Nat := [0, 0, 0, 0,  0, 0,  0, 0,   1, 0,  0, 0,  0, 0, 0, 0, 0]

/-! ### Odd B_4 = so(9) LLV summand weight vectors (k = 0..16) -/

def s5111 : List Nat := [0, 0, 0, 8, 0, 56, 0, 224, 0, 224, 0, 56, 0, 8, 0, 0, 0]
def s3111 : List Nat := [0, 0, 0, 0, 0,  8, 0,  56, 0,  56, 0,  8, 0, 0, 0, 0, 0]
def s1111 : List Nat := [0, 0, 0, 0, 0,  0, 0,   8, 0,   8, 0,  0, 0, 0, 0, 0, 0]

/-- Sum of the even LLV summands. -/
def evenSumVec : List Nat :=
  addVec v4000
    (addVec v2100
      (addVec v2000
        (addVec v1110
          (addVec v1100 (scaleVec 625 v0000)))))

/-- Sum of the odd LLV summands. -/
def oddSumVec : List Nat :=
  addVec s5111 (addVec s3111 s1111)

/-- Full LLV weight-vector sum across all 9 irreducible summands. -/
def llvTotalVec : List Nat :=
  addVec evenSumVec oddSumVec

/-! ### Vector lengths (all equal to 17) -/

theorem kum4Betti_length : kum4Betti.length = 17 := rfl
theorem v4000_length : v4000.length = 17 := rfl
theorem v2100_length : v2100.length = 17 := rfl
theorem v2000_length : v2000.length = 17 := rfl
theorem v1110_length : v1110.length = 17 := rfl
theorem v1100_length : v1100.length = 17 := rfl
theorem v0000_length : v0000.length = 17 := rfl
theorem s5111_length : s5111.length = 17 := rfl
theorem s3111_length : s3111.length = 17 := rfl
theorem s1111_length : s1111.length = 17 := rfl

/-! ### Exact dimensions of all 9 irreps -/

theorem dim_v4000 : sumList v4000 = 450 := rfl
theorem dim_v2100 : sumList v2100 = 231 := rfl
theorem dim_v2000 : sumList v2000 = 44 := rfl
theorem dim_v1110 : sumList v1110 = 84 := rfl
theorem dim_v1100 : sumList v1100 = 36 := rfl
theorem dim_v0000 : sumList v0000 = 1 := rfl
theorem dim_v0000_mult : sumList (scaleVec 625 v0000) = 625 := rfl
theorem dim_s5111 : sumList s5111 = 576 := rfl
theorem dim_s3111 : sumList s3111 = 128 := rfl
theorem dim_s1111 : sumList s1111 = 16 := rfl

/-! ### Even, odd, and total Betti sums -/

theorem even_sum_eq_1470 : sumList evenSumVec = 1470 := rfl
theorem odd_sum_eq_720 : sumList oddSumVec = 720 := rfl
theorem total_betti_eq_2190 : sumList llvTotalVec = 2190 := rfl
theorem even_plus_odd_eq_total : 1470 + 720 = 2190 := rfl
theorem kum4Betti_total_eq_2190 : sumList kum4Betti = 2190 := rfl

/-! ### Exact degree-by-degree match with kum4Betti -/

theorem llv_sum_matches_kum4Betti : llvTotalVec = kum4Betti := rfl

/-! ### Exact Poincare duality palindromes -/

theorem kum4Betti_palindrome : kum4Betti.reverse = kum4Betti := rfl
theorem v4000_palindrome : v4000.reverse = v4000 := rfl
theorem v2100_palindrome : v2100.reverse = v2100 := rfl
theorem v2000_palindrome : v2000.reverse = v2000 := rfl
theorem v1110_palindrome : v1110.reverse = v1110 := rfl
theorem v1100_palindrome : v1100.reverse = v1100 := rfl
theorem v0000_palindrome : v0000.reverse = v0000 := rfl
theorem s5111_palindrome : s5111.reverse = s5111 := rfl
theorem s3111_palindrome : s3111.reverse = s3111 := rfl
theorem s1111_palindrome : s1111.reverse = s1111 := rfl
theorem llvTotalVec_palindrome : llvTotalVec.reverse = llvTotalVec := rfl

/-! ### Exact alternating Euler characteristic in Int -/

theorem kum4_euler_char_eq_750 : eulerChar kum4Betti = (750 : Int) := rfl
theorem llv_euler_char_eq_750 : eulerChar llvTotalVec = (750 : Int) := rfl
theorem even_minus_odd_eq_750 : (1470 : Int) - (720 : Int) = (750 : Int) := rfl

/-! ### Jordan totient J_4(5) = 5^4 - 1 = 624 and trivial multiplicity 625 -/

theorem jordan_totient_4_5_eq_624 : jordanTotient4Prime 5 = 624 := rfl
theorem trivial_mult_eq_one_plus_j4_5 : 1 + jordanTotient4Prime 5 = 625 := rfl

end Kum4BettiLLV

#print axioms Kum4BettiLLV.kum4Betti_length
#print axioms Kum4BettiLLV.v4000_length
#print axioms Kum4BettiLLV.v2100_length
#print axioms Kum4BettiLLV.v2000_length
#print axioms Kum4BettiLLV.v1110_length
#print axioms Kum4BettiLLV.v1100_length
#print axioms Kum4BettiLLV.v0000_length
#print axioms Kum4BettiLLV.s5111_length
#print axioms Kum4BettiLLV.s3111_length
#print axioms Kum4BettiLLV.s1111_length
#print axioms Kum4BettiLLV.dim_v4000
#print axioms Kum4BettiLLV.dim_v2100
#print axioms Kum4BettiLLV.dim_v2000
#print axioms Kum4BettiLLV.dim_v1110
#print axioms Kum4BettiLLV.dim_v1100
#print axioms Kum4BettiLLV.dim_v0000
#print axioms Kum4BettiLLV.dim_v0000_mult
#print axioms Kum4BettiLLV.dim_s5111
#print axioms Kum4BettiLLV.dim_s3111
#print axioms Kum4BettiLLV.dim_s1111
#print axioms Kum4BettiLLV.even_sum_eq_1470
#print axioms Kum4BettiLLV.odd_sum_eq_720
#print axioms Kum4BettiLLV.total_betti_eq_2190
#print axioms Kum4BettiLLV.even_plus_odd_eq_total
#print axioms Kum4BettiLLV.kum4Betti_total_eq_2190
#print axioms Kum4BettiLLV.llv_sum_matches_kum4Betti
#print axioms Kum4BettiLLV.kum4Betti_palindrome
#print axioms Kum4BettiLLV.v4000_palindrome
#print axioms Kum4BettiLLV.v2100_palindrome
#print axioms Kum4BettiLLV.v2000_palindrome
#print axioms Kum4BettiLLV.v1110_palindrome
#print axioms Kum4BettiLLV.v1100_palindrome
#print axioms Kum4BettiLLV.v0000_palindrome
#print axioms Kum4BettiLLV.s5111_palindrome
#print axioms Kum4BettiLLV.s3111_palindrome
#print axioms Kum4BettiLLV.s1111_palindrome
#print axioms Kum4BettiLLV.llvTotalVec_palindrome
#print axioms Kum4BettiLLV.kum4_euler_char_eq_750
#print axioms Kum4BettiLLV.llv_euler_char_eq_750
#print axioms Kum4BettiLLV.even_minus_odd_eq_750
#print axioms Kum4BettiLLV.jordan_totient_4_5_eq_624
#print axioms Kum4BettiLLV.trivial_mult_eq_one_plus_j4_5
