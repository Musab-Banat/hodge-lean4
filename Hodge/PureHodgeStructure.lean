import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace Hodge

open scoped BigOperators

structure PureHodgeStructure (n : ℤ) where
  V : Type*
  [addCommGroupV : AddCommGroup V]
  [moduleQV : Module ℚ V]
  VC : Type*
  [addCommGroupVC : AddCommGroup VC]
  [moduleCVC : Module ℂ VC]
  embed : V →+ VC
  conj : VC →+ VC
  conj_involutive : ∀ x : VC, conj (conj x) = x
  conj_smul : ∀ (c : ℂ) (x : VC), conj (c • x) = starRingEnd ℂ c • conj x
  conj_embed : ∀ v : V, conj (embed v) = embed v
  comp : ℤ → ℤ → Submodule ℂ VC
  weight_cond : ∀ p q : ℤ, p + q ≠ n → comp p q = ⊥
  hodge_symm : ∀ (p q : ℤ) (x : VC), x ∈ comp p q → conj x ∈ comp q p
  support : Finset ℤ
  proj : ℤ → (VC →ₗ[ℂ] VC)
  proj_mem : ∀ (p : ℤ) (x : VC), proj p x ∈ comp p (n - p)
  proj_eq_self : ∀ (p : ℤ) (x : VC), x ∈ comp p (n - p) → proj p x = x
  proj_orth : ∀ (p p' : ℤ) (x : VC), p ≠ p' → proj p (proj p' x) = 0
  sum_proj : ∀ x : VC, (∑ p ∈ support, proj p x) = x

attribute [instance] PureHodgeStructure.addCommGroupV
attribute [instance] PureHodgeStructure.moduleQV
attribute [instance] PureHodgeStructure.addCommGroupVC
attribute [instance] PureHodgeStructure.moduleCVC

namespace PureHodgeStructure

variable {n : ℤ}

theorem mem_comp_iff_conj (H : PureHodgeStructure n) (p q : ℤ) (x : H.VC) :
    x ∈ H.comp p q ↔ H.conj x ∈ H.comp q p := by
  constructor
  · exact H.hodge_symm p q x
  · intro h
    have h' := H.hodge_symm q p (H.conj x) h
    rw [H.conj_involutive] at h'
    exact h'

theorem proj_eq_zero_of_mem_ne (H : PureHodgeStructure n) {p p' : ℤ} (hne : p' ≠ p)
    {x : H.VC} (hx : x ∈ H.comp p (n - p)) : H.proj p' x = 0 := by
  rw [← H.proj_eq_self p x hx]
  exact H.proj_orth p' p x hne

theorem comp_disjoint (H : PureHodgeStructure n) {p p' : ℤ} (hne : p ≠ p') :
    Disjoint (H.comp p (n - p)) (H.comp p' (n - p')) := by
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h1 : H.proj p x = x := H.proj_eq_self p x hx
  have h2 : H.proj p x = 0 := H.proj_eq_zero_of_mem_ne hne hx'
  rw [← h1, h2]

def hodgeClasses {k : ℤ} (H : PureHodgeStructure (2 * k)) : Set H.V :=
  { v : H.V | H.embed v ∈ H.comp k k }

theorem zero_mem_hodgeClasses {k : ℤ} (H : PureHodgeStructure (2 * k)) :
    (0 : H.V) ∈ H.hodgeClasses := by
  change H.embed 0 ∈ H.comp k k
  rw [map_zero]
  exact Submodule.zero_mem _

theorem add_mem_hodgeClasses {k : ℤ} (H : PureHodgeStructure (2 * k)) {u v : H.V}
    (hu : u ∈ H.hodgeClasses) (hv : v ∈ H.hodgeClasses) :
    u + v ∈ H.hodgeClasses := by
  change H.embed (u + v) ∈ H.comp k k
  rw [map_add]
  exact Submodule.add_mem _ hu hv

theorem neg_mem_hodgeClasses {k : ℤ} (H : PureHodgeStructure (2 * k)) {v : H.V}
    (hv : v ∈ H.hodgeClasses) :
    -v ∈ H.hodgeClasses := by
  change H.embed (-v) ∈ H.comp k k
  rw [map_neg]
  exact Submodule.neg_mem _ hv

theorem conj_embed_eq_of_hodgeClass {k : ℤ} (H : PureHodgeStructure (2 * k)) {v : H.V}
    (_hv : v ∈ H.hodgeClasses) : H.conj (H.embed v) = H.embed v :=
  H.conj_embed v

structure Polarization (H : PureHodgeStructure n) where
  Q : H.V →ₗ[ℚ] H.V →ₗ[ℚ] ℚ
  QC : H.VC →ₗ[ℂ] H.VC →ₗ[ℂ] ℂ
  QC_embed : ∀ u v : H.V, QC (H.embed u) (H.embed v) = (Q u v : ℂ)
  Q_symm : ∀ u v : H.V, Q u v = if Even n then Q v u else -Q v u
  hr_orth : ∀ (p q p' q' : ℤ) (x y : H.VC),
    x ∈ H.comp p q → y ∈ H.comp p' q' → (p + p' ≠ n ∨ q + q' ≠ n) → QC x y = 0

noncomputable def tate (k : ℤ) : PureHodgeStructure (-2 * k) where
  V := ℚ
  VC := ℂ
  embed :=
    { toFun := fun q => (q : ℂ)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  conj := starRingEnd ℂ
  conj_involutive := fun x => by simp
  conj_smul := fun c x => by simp
  conj_embed := fun v => by simp
  comp := fun p q => if p = -k ∧ q = -k then ⊤ else ⊥
  weight_cond := fun p q hne => by
    have hnot : ¬ (p = -k ∧ q = -k) := by
      rintro ⟨rfl, rfl⟩
      apply hne
      ring
    simp [hnot]
  hodge_symm := fun p q x hx => by
    by_cases h : p = -k ∧ q = -k
    · rcases h with ⟨rfl, rfl⟩
      simp
    · simp [h] at hx
      subst hx
      simp
  support := {-k}
  proj := fun p => if p = -k then LinearMap.id else 0
  proj_mem := fun p x => by
    by_cases h : p = -k
    · subst h
      have hsub : -2 * k - -k = -k := by ring
      rw [hsub]
      simp
    · simp [h]
  proj_eq_self := fun p x hx => by
    by_cases h : p = -k
    · simp [h]
    · simp [h] at hx
      subst hx
      simp [h]
  proj_orth := fun p p' x hne => by
    by_cases h1 : p = -k <;> by_cases h2 : p' = -k
    · exfalso
      exact hne (h1.trans h2.symm)
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  sum_proj := fun x => by
    simp

theorem mem_hodgeClasses_tate (k : ℤ) (q : ℚ) :
    ((q : ℂ)) ∈ (tate k).comp (-k) (-k) := by
  change ((q : ℂ)) ∈ if -k = -k ∧ -k = -k then (⊤ : Submodule ℂ ℂ) else ⊥
  simp

end PureHodgeStructure

end Hodge

-- Added in Red-Team CI #36 fix for explicit #print axioms coverage
#print axioms Hodge.PureHodgeStructure.mem_comp_iff_conj
#print axioms Hodge.PureHodgeStructure.proj_eq_zero_of_mem_ne
#print axioms Hodge.PureHodgeStructure.comp_disjoint
#print axioms Hodge.PureHodgeStructure.zero_mem_hodgeClasses
#print axioms Hodge.PureHodgeStructure.add_mem_hodgeClasses
#print axioms Hodge.PureHodgeStructure.neg_mem_hodgeClasses
#print axioms Hodge.PureHodgeStructure.conj_embed_eq_of_hodgeClass
#print axioms Hodge.PureHodgeStructure.mem_hodgeClasses_tate
