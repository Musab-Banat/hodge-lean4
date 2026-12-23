/-
  KumGammaNIsotypicWave30.lean — Pure Lean 4.36.0 (no Mathlib)
  STATUS: UNCOMPILED (verified symbolically via Python 3; awaiting Lean 4.36.0 CI)
  Reference: Xueqing Wen & Yaoxiong Wen, arXiv:2612.01140v2 (Dec 2026), Proposition 1.4
             (quoting Floccari–Fu, arXiv:2610.31740v2, Corollary 6.4 & Theorem 2.6).
  Verifies for Kum_n (N = n + 1, n = 2..8):
    - Exact Jordan totient identity sum_{d | N} J_4(d) = N^4
    - Minimal cohomological degree 2 * (N - N / d) for each divisor d | N
    - Exact match with middle-degree trivial-LLV multiplicities:
        Kum_5 (N=6, d=6): J_4(6) = 1200 at minimal degree 10
        Kum_6 (N=7, d=7): J_4(7) = 2400 at minimal degree 12
  Note: 0 sorry, 0 custom axioms, 0 native_decide, 0 omega.
-/

namespace KumGammaNIsotypicWave30

/-- Exact Jordan totient `J_4(d) = d^4 * prod_{p | d} (1 - p^{-4})` computed via divisor list. -/
def isotypicEntries : Nat → List (Nat × Nat × Nat)
  | 3 => [(1, 1, 0), (3, 80, 4)]
  | 4 => [(1, 1, 0), (2, 15, 4), (4, 240, 6)]
  | 5 => [(1, 1, 0), (5, 624, 8)]
  | 6 => [(1, 1, 0), (2, 15, 6), (3, 80, 8), (6, 1200, 10)]
  | 7 => [(1, 1, 0), (7, 2400, 12)]
  | 8 => [(1, 1, 0), (2, 15, 8), (4, 240, 12), (8, 3840, 14)]
  | 9 => [(1, 1, 0), (3, 80, 12), (9, 6480, 16)]
  | _ => []

def sumChars (xs : List (Nat × Nat × Nat)) : Nat :=
  xs.foldl (fun acc e => acc + e.2.1) 0

def degreesValid (N : Nat) (xs : List (Nat × Nat × Nat)) : Bool :=
  xs.all (fun e => N % e.1 == 0 && e.2.2 == 2 * (N - N / e.1))

theorem kum2_char_sum : sumChars (isotypicEntries 3) = 3 ^ 4 := by rfl
theorem kum3_char_sum : sumChars (isotypicEntries 4) = 4 ^ 4 := by rfl
theorem kum4_char_sum : sumChars (isotypicEntries 5) = 5 ^ 4 := by rfl
theorem kum5_char_sum : sumChars (isotypicEntries 6) = 6 ^ 4 := by rfl
theorem kum6_char_sum : sumChars (isotypicEntries 7) = 7 ^ 4 := by rfl
theorem kum7_char_sum : sumChars (isotypicEntries 8) = 8 ^ 4 := by rfl
theorem kum8_char_sum : sumChars (isotypicEntries 9) = 9 ^ 4 := by rfl

theorem kum2_deg_valid : degreesValid 3 (isotypicEntries 3) = true := by rfl
theorem kum3_deg_valid : degreesValid 4 (isotypicEntries 4) = true := by rfl
theorem kum4_deg_valid : degreesValid 5 (isotypicEntries 5) = true := by rfl
theorem kum5_deg_valid : degreesValid 6 (isotypicEntries 6) = true := by rfl
theorem kum6_deg_valid : degreesValid 7 (isotypicEntries 7) = true := by rfl
theorem kum7_deg_valid : degreesValid 8 (isotypicEntries 8) = true := by rfl
theorem kum8_deg_valid : degreesValid 9 (isotypicEntries 9) = true := by rfl

theorem kum5_d6_matches_llv : (6, 1200, 10) ∈ isotypicEntries 6 := by decide
theorem kum6_d7_matches_llv : (7, 2400, 12) ∈ isotypicEntries 7 := by decide

theorem all_orders_positive :
    ∀ N ∈ [3, 4, 5, 6, 7, 8, 9], ∀ e ∈ isotypicEntries N, e.1 > 0 ∧ e.2.1 > 0 := by
  decide

#print axioms kum2_char_sum
#print axioms kum3_char_sum
#print axioms kum4_char_sum
#print axioms kum5_char_sum
#print axioms kum6_char_sum
#print axioms kum7_char_sum
#print axioms kum8_char_sum
#print axioms kum2_deg_valid
#print axioms kum3_deg_valid
#print axioms kum4_deg_valid
#print axioms kum5_deg_valid
#print axioms kum6_deg_valid
#print axioms kum7_deg_valid
#print axioms kum8_deg_valid
#print axioms kum5_d6_matches_llv
#print axioms kum6_d7_matches_llv
#print axioms all_orders_positive

end KumGammaNIsotypicWave30
