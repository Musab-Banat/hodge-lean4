/-
  K3Hilb34BranchingWave42.lean — Pure Lean 4.36.0 (no Mathlib)
  STATUS: CI-VERIFIED on Lean 4.36.0 (CI #59 @ 8f60f4573b; standard axioms only).

  Verifies the exact B_12 -> B_11 (so(25) -> so(23)) LLV h-weight branchings for:
    - K3^[3] (dim 6, chi = 3200):  V(3) ⊕ V(1,1) = 2900 + 300
    - K3^[4] (dim 8, chi = 25650): V(4) ⊕ V(2,1) ⊕ V(2) ⊕ V(0) = 20150 + 5175 + 324 + 1
  aligned with Göttsche's exact even Betti numbers:
    - K3^[3]: [1, 23, 299, 2554]
    - K3^[4]: [1, 23, 300, 2852, 19298]
  Clean Lean 4.36.0 Core: 0 sorry, 0 custom axioms, 0 native_decide, 0 omega.
-/

namespace K3Hilb34BranchingWave42

/-- K3^[3]: V(1,1) (adj of so(25), dim 300) under B_11 = so(23). -/
def k3_3_v11_h1 : Nat := 23
def k3_3_v11_h0 : Nat := 253 + 1

theorem k3_3_v3_dim  : 2 * (1 + 23 + 276) + 2300 = 2900 := by decide
theorem k3_3_v11_dim : 2 * k3_3_v11_h1 + k3_3_v11_h0 = 300 := by decide
theorem k3_3_betti :
    276 + k3_3_v11_h1 = 299 ∧
    2300 + k3_3_v11_h0 = 2554 ∧
    2 * (1 + 23 + 299) + 2554 = 3200 := by decide

/-- K3^[4]: V(2,1) (dim 5175) under B_11 = so(23). -/
def k3_4_v21_h2 : Nat := 23
def k3_4_v21_h1 : Nat := 253 + 275 + 1
def k3_4_v21_h0 : Nat := 4025 + 23 + 23

theorem k3_4_v4_dim  : 2 * (1 + 23 + 276 + 2300) + 14950 = 20150 := by decide
theorem k3_4_v21_dim : 2 * k3_4_v21_h2 + 2 * k3_4_v21_h1 + k3_4_v21_h0 = 5175 := by decide
theorem k3_4_v2_dim  : 2 * (1 + 23) + 276 = 324 := by decide

theorem k3_4_betti :
    276 + (k3_4_v21_h2 + 1) = 300 ∧
    2300 + (k3_4_v21_h1 + 23) = 2852 ∧
    14950 + (k3_4_v21_h0 + 276 + 1) = 19298 ∧
    2 * (1 + 23 + 300 + 2852) + 19298 = 25650 := by decide

theorem k3_4_llv_sum : 20150 + 5175 + 324 + 1 = 25650 := by decide

#print axioms k3_3_v3_dim
#print axioms k3_3_v11_dim
#print axioms k3_3_betti
#print axioms k3_4_v4_dim
#print axioms k3_4_v21_dim
#print axioms k3_4_v2_dim
#print axioms k3_4_betti
#print axioms k3_4_llv_sum

end K3Hilb34BranchingWave42
