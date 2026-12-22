import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic

namespace Hodge

structure LefschetzModule (K : Type*) [Field K] [CharZero K] (n : ℕ) where
  V : Type*
  [addCommGroupV : AddCommGroup V]
  [moduleKV : Module K V]
  grade : ℕ → Submodule K V
  grade_eq_bot_of_gt : ∀ k : ℕ, 2 * n < k → grade k = ⊥
  L : V →ₗ[K] V
  Λ : V →ₗ[K] V
  H : V →ₗ[K] V
  L_maps_grade : ∀ (k : ℕ) (x : V), x ∈ grade k → L x ∈ grade (k + 2)
  Λ_maps_grade : ∀ (k : ℕ) (x : V), x ∈ grade (k + 2) → Λ x ∈ grade k
  H_on_grade : ∀ (k : ℕ) (x : V), x ∈ grade k → H x = ((k : K) - (n : K)) • x
  comm_H_L : ∀ x : V, H (L x) - L (H x) = (2 : K) • L x
  comm_H_Λ : ∀ x : V, H (Λ x) - Λ (H x) = (-2 : K) • Λ x
  comm_L_Λ : ∀ x : V, L (Λ x) - Λ (L x) = H x

attribute [instance] LefschetzModule.addCommGroupV
attribute [instance] LefschetzModule.moduleKV

namespace LefschetzModule

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

def Lpow (M : LefschetzModule K n) : ℕ → (M.V →ₗ[K] M.V)
  | 0 => LinearMap.id
  | r + 1 => M.L.comp (M.Lpow r)

@[simp]
theorem Lpow_zero (M : LefschetzModule K n) (x : M.V) : M.Lpow 0 x = x := rfl

@[simp]
theorem Lpow_succ (M : LefschetzModule K n) (r : ℕ) (x : M.V) :
    M.Lpow (r + 1) x = M.L (M.Lpow r x) := rfl

theorem Lpow_maps_grade (M : LefschetzModule K n) (r : ℕ) :
    ∀ (k : ℕ) (x : M.V), x ∈ M.grade k → M.Lpow r x ∈ M.grade (k + 2 * r) := by
  induction r with
  | zero =>
    intro k x hx
    simpa using hx
  | succ r ih =>
    intro k x hx
    have h1 : M.Lpow r x ∈ M.grade (k + 2 * r) := ih k x hx
    have h2 : M.L (M.Lpow r x) ∈ M.grade (k + 2 * r + 2) := M.L_maps_grade _ _ h1
    have heq : k + 2 * r + 2 = k + 2 * (r + 1) := by omega
    rw [heq] at h2
    exact h2

def primitiveSubspace (M : LefschetzModule K n) (k : ℕ) : Submodule K M.V :=
  M.grade k ⊓ LinearMap.ker M.Λ

theorem mem_primitiveSubspace {M : LefschetzModule K n} {k : ℕ} {x : M.V} :
    x ∈ M.primitiveSubspace k ↔ x ∈ M.grade k ∧ M.Λ x = 0 := by
  simp [primitiveSubspace, LinearMap.mem_ker]

theorem Λ_Lpow_on_grade (M : LefschetzModule K n) (r : ℕ) :
    ∀ (k : ℕ) (x : M.V), x ∈ M.grade k →
      M.Λ (M.Lpow (r + 1) x) =
        M.Lpow (r + 1) (M.Λ x) +
          (((r + 1 : ℕ) : K) * ((n : K) - (k : K) - (r : K))) • M.Lpow r x := by
  induction r with
  | zero =>
    intro k x hx
    simp only [Lpow_succ, Lpow_zero, Nat.cast_zero, sub_zero]
    have hcomm : M.L (M.Λ x) - M.Λ (M.L x) = M.H x := M.comm_L_Λ x
    have hH : M.H x = ((k : K) - (n : K)) • x := M.H_on_grade k x hx
    have h1 : M.Λ (M.L x) = M.L (M.Λ x) - M.H x := by
      rw [← hcomm]
      abel
    rw [h1, hH, sub_eq_add_neg, ← neg_smul]
    congr 1
    congr 1
    push_cast
    ring
  | succ r ih =>
    intro k x hx
    have hdeg : M.Lpow (r + 1) x ∈ M.grade (k + 2 * (r + 1)) := M.Lpow_maps_grade (r + 1) k x hx
    have hcomm : M.L (M.Λ (M.Lpow (r + 1) x)) - M.Λ (M.L (M.Lpow (r + 1) x)) =
        M.H (M.Lpow (r + 1) x) := M.comm_L_Λ (M.Lpow (r + 1) x)
    have hstep : M.Λ (M.L (M.Lpow (r + 1) x)) =
        M.L (M.Λ (M.Lpow (r + 1) x)) - M.H (M.Lpow (r + 1) x) := by
      rw [← hcomm]
      abel
    have hH : M.H (M.Lpow (r + 1) x) =
        (((k + 2 * (r + 1) : ℕ) : K) - (n : K)) • M.Lpow (r + 1) x :=
      M.H_on_grade _ _ hdeg
    rw [Lpow_succ, hstep, ih k x hx, map_add, map_smul, hH]
    rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← Lpow_succ, ← Lpow_succ, ← add_smul]
    congr 1
    congr 1
    push_cast
    ring

theorem Λ_Lpow_of_primitive (M : LefschetzModule K n) (r k : ℕ) {x : M.V}
    (hx : x ∈ M.primitiveSubspace k) :
    M.Λ (M.Lpow (r + 1) x) =
      (((r + 1 : ℕ) : K) * ((n : K) - (k : K) - (r : K))) • M.Lpow r x := by
  rcases mem_primitiveSubspace.mp hx with ⟨hgrade, hΛ⟩
  rw [M.Λ_Lpow_on_grade r k x hgrade, hΛ, map_zero, zero_add]

theorem Lpow_injective_on_primitive (M : LefschetzModule K n) {k : ℕ} (hk : k ≤ n) :
    ∀ (r : ℕ), r ≤ n - k → ∀ {x : M.V}, x ∈ M.primitiveSubspace k → M.Lpow r x = 0 → x = 0 := by
  intro r
  induction r with
  | zero =>
    intro _ x _ h0
    simpa using h0
  | succ r ih =>
    intro hr x hx h0
    have hΛ0 : M.Λ (M.Lpow (r + 1) x) = 0 := by
      rw [h0, map_zero]
    rw [M.Λ_Lpow_of_primitive r k hx] at hΛ0
    have hcoeff_ne : (((r + 1 : ℕ) : K) * ((n : K) - (k : K) - (r : K))) ≠ 0 := by
      apply mul_ne_zero
      · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      · intro hzero
        have hcast : ((k + r : ℕ) : K) = (n : K) := by
          push_cast
          linear_combination -hzero
        have hnat : k + r = n := Nat.cast_injective hcast
        omega
    have hprev : M.Lpow r x = 0 := (smul_eq_zero.mp hΛ0).resolve_left hcoeff_ne
    exact ih (by omega) hx hprev

theorem hard_lefschetz_primitive_injective (M : LefschetzModule K n) {k : ℕ} (hk : k ≤ n)
    {x : M.V} (hx : x ∈ M.primitiveSubspace k) (h0 : M.Lpow (n - k) x = 0) : x = 0 :=
  M.Lpow_injective_on_primitive hk (n - k) le_rfl hx h0

end LefschetzModule

end Hodge

-- Added in Red-Team CI #36 fix for explicit #print axioms coverage
#print axioms Hodge.LefschetzModule.Lpow_zero
#print axioms Hodge.LefschetzModule.Lpow_succ
#print axioms Hodge.LefschetzModule.Lpow_maps_grade
#print axioms Hodge.LefschetzModule.mem_primitiveSubspace
#print axioms Hodge.LefschetzModule.Λ_Lpow_on_grade
#print axioms Hodge.LefschetzModule.Λ_Lpow_of_primitive
#print axioms Hodge.LefschetzModule.Lpow_injective_on_primitive
#print axioms Hodge.LefschetzModule.hard_lefschetz_primitive_injective
