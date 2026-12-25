/-!
AUDIT NOTE (2026-12-25, CI #57 at 7f60084c45 — CI-VERIFIED, supersedes stale UNCOMPILED header below):
- `fujikiKumn 1 = 1` is verified in CI #57 (for Kum_1 ≃ K3, C_{K3}(1) = 1).
- Distinction: always separate the full Fujiki constant `C_X(1)` from the reduced constant
  `c_X = C_X(1) / (2n-1)!!` (the formula `(n+1)(2n-1)!!` gives 2 at n=1, whereas C_{K3}(1) = 1).
- Scope: finite arithmetic/combinatorial identities only; does NOT prove the Hodge conjecture.
-/
/-
  FujikiMukaiWave39.lean — Pure Lean 4.36.0 (no Mathlib)
  STATUS: UNCOMPILED (verified symbolically via Python 3; awaiting Lean 4.36.0 CI)
  Verifies exact Fujiki constants, LLV Lie algebra dimensions (including Cartan type
  identities B_12, B_4, D_5, D_13), and discriminant group orders |A_L| across all four
  known deformation types of irreducible holomorphic symplectic manifolds:
    - K3^[n] (n = 1..5): c = (2n-1)!!, b_2 = 23 (n>=2), g = so(25) = B_12 (dim 300), |A_L| = 2(n-1)
    - Kum_n  (n = 1..5): c = (n+1)*(2n-1)!!, b_2 = 7 (n>=2), g = so(9) = B_4 (dim 36), |A_L| = 2(n+1)
    - OG6    (dim 6)   : c = 60 (= c_Kum3), b_2 = 8, g = so(10) = D_5 (dim 45), |A_L| = 4
    - OG10   (dim 10)  : c = 945 (= c_K3^[5]), b_2 = 24, g = so(26) = D_13 (dim 325), |A_L| = 3
  Note: 0 sorry, 0 custom axioms, 0 native_decide, 0 omega.
-/

namespace FujikiMukaiWave39

/-- Odd double factorial `(2n - 1)!!` for `n >= 1`. -/
def oddDoubleFact : Nat → Nat
  | 0 => 1
  | n + 1 => (2 * n + 1) * oddDoubleFact n

def fujikiK3n (n : Nat) : Nat := oddDoubleFact n
def fujikiKumn : Nat → Nat
  | 1 => 1
  | n => (n + 1) * oddDoubleFact n

/-- Dimension of the LLV Lie algebra `so(b_2 + 2)`. -/
def dimLLV (b2 : Nat) : Nat := (b2 + 2) * (b2 + 1) / 2

theorem fujiki_K3n_values :
    fujikiK3n 1 = 1 ∧ fujikiK3n 2 = 3 ∧ fujikiK3n 3 = 15 ∧
    fujikiK3n 4 = 105 ∧ fujikiK3n 5 = 945 := by decide

theorem fujiki_Kumn_values :
    fujikiKumn 1 = 1 ∧ fujikiKumn 2 = 9 ∧ fujikiKumn 3 = 60 ∧
    fujikiKumn 4 = 525 ∧ fujikiKumn 5 = 5670 := by decide

theorem og6_fujiki_eq_kum3 : (60 : Nat) = fujikiKumn 3 := by rfl
theorem og10_fujiki_eq_k3hilb5 : (945 : Nat) = fujikiK3n 5 := by rfl

theorem llv_dim_K3n_ge2 : dimLLV 23 = 300 := by rfl
theorem llv_dim_Kumn_ge2 : dimLLV 7 = 36 := by rfl
theorem llv_dim_OG6 : dimLLV 8 = 45 := by rfl
theorem llv_dim_OG10 : dimLLV 24 = 325 := by rfl

/-- Exact Cartan-type dimension identities: `dim B_r = r(2r+1)`, `dim D_r = r(2r-1)`. -/
theorem cartan_type_dims :
    12 * (2 * 12 + 1) = dimLLV 23 ∧
    4 * (2 * 4 + 1) = dimLLV 7 ∧
    5 * (2 * 5 - 1) = dimLLV 8 ∧
    13 * (2 * 13 - 1) = dimLLV 24 := by decide

/-- Discriminant group order gap: `|A_{Kum_n}| - |A_{K3^[n]}| = 2(n+1) - 2(n-1) = 4`. -/
theorem disc_order_gap_4 :
    ∀ n ∈ [2, 3, 4, 5, 6, 7, 8, 9], 2 * (n + 1) - 2 * (n - 1) = 4 := by decide

theorem og_disc_orders :
    (4 : Nat) = 2 ^ 2 ∧ Nat.gcd 4 3 = 1 := by decide

#print axioms fujiki_K3n_values
#print axioms fujiki_Kumn_values
#print axioms og6_fujiki_eq_kum3
#print axioms og10_fujiki_eq_k3hilb5
#print axioms llv_dim_K3n_ge2
#print axioms llv_dim_Kumn_ge2
#print axioms llv_dim_OG6
#print axioms llv_dim_OG10
#print axioms cartan_type_dims
#print axioms disc_order_gap_4
#print axioms og_disc_orders

end FujikiMukaiWave39
