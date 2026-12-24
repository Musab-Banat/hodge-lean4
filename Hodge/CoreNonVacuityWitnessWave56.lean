/-
UNCOMPILED DRAFT (Wave 56) — Non-Vacuity Witnesses for PureHodgeStructure & LefschetzModule.
Status: UNCOMPILED on Lean 4.36.0 + Mathlib (pending CI run on hodge-lean4).
Layer-3 Formal Statement Review:
  - Genuine nontrivial (Nontrivial V) concrete instances:
      1. tateHodge0   : PureHodgeStructure 0   (model of H^0(pt) = ℚ, V = ℚ, VC = ℂ)
      2. cp1Lefschetz : LefschetzModule ℚ 1    (model of H^*(ℂℙ^1) = ℚ × ℚ, L(a,b)=(0,a), Λ(a,b)=(b,0), H(a,b)=(-a,b))
  - Zero copied Python constants, zero sorry, zero custom axioms.
  - Note for future refinement of PureHodgeStructure: `embed : V →+ VC` currently lacks `ℚ`-linearity and injectivity fields.
-/
import Hodge.PureHodgeStructure
import Hodge.HardLefschetzSL2

namespace Hodge.Wave56

/-- Concrete nontrivial witness for `PureHodgeStructure 0`: the trivial weight-0
    Hodge structure `ℚ(0) = H^0(pt, ℚ)` with `V = ℚ`, `VC = ℂ`, `comp 0 0 = ⊤`. -/
def tateHodge0 : PureHodgeStructure 0 where
  V := ℚ
  VC := ℂ
  embed := (Rat.castHom ℂ).toAddMonoidHom
  conj := (starRingEnd ℂ).toAddMonoidHom
  conj_involutive x := Complex.conj_conj x
  conj_smul c x := by simp [smul_eq_mul, map_mul]
  conj_embed v := by simp
  comp p q := if p = 0 ∧ q = 0 then ⊤ else ⊥
  weight_cond p q h := by
    have : ¬(p = 0 ∧ q = 0) := by intro ⟨hp, hq⟩; subst hp; subst hq; exact h rfl
    simp [this]
  hodge_symm p q x hx := by
    by_cases h : p = 0 ∧ q = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h] at hx; subst hx; simp
  support := {0}
  proj p := if p = 0 then LinearMap.id else 0
  proj_mem p x := by
    by_cases hp : p = 0
    · subst hp; simp
    · simp [hp]
  proj_eq_self p x hx := by
    by_cases hp : p = 0
    · subst hp; simp
    · have : ¬(p = 0 ∧ (0 : ℤ) - p = 0) := by intro h; exact hp h.1
      simp [this] at hx; subst hx; simp [hp]
  proj_orth p p' x hne := by
    by_cases hp : p = 0
    · subst hp
      have hp' : p' ≠ 0 := fun h => hne h.symm
      simp [hp']
    · simp [hp]
  sum_proj x := by simp

theorem tateHodge0_nonvacuous : Nonempty (PureHodgeStructure 0) :=
  ⟨tateHodge0⟩

theorem one_mem_tateHodge0_hodgeClasses :
    (1 : tateHodge0.V) ∈ tateHodge0.hodgeClasses := by
  change (1 : ℂ) ∈ (if (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 then (⊤ : Submodule ℂ ℂ) else ⊥)
  simp

/-- Concrete nontrivial witness for `LefschetzModule ℚ 1`: `H^*(ℂℙ^1, ℚ) ≃ ℚ × ℚ`
    with degree 0 = `ℚ × {0}`, degree 2 = `{0} × ℚ`, `L(a,b)=(0,a)`, `Λ(a,b)=(b,0)`,
    and `H(a,b)=(-a,b)`. -/
def cp1Lefschetz : LefschetzModule ℚ 1 where
  V := ℚ × ℚ
  grade k :=
    if k = 0 then LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)
    else if k = 2 then LinearMap.ker (LinearMap.fst ℚ ℚ ℚ)
    else ⊥
  grade_eq_bot_of_gt k hk := by
    have h0 : k ≠ 0 := by omega
    have h2 : k ≠ 2 := by omega
    simp [h0, h2]
  L := (LinearMap.inr ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ)
  Λ := (LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ)
  H := (LinearMap.inl ℚ ℚ ℚ).comp (-(LinearMap.fst ℚ ℚ ℚ)) +
       (LinearMap.inr ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ)
  L_maps_grade k x hx := by
    by_cases h0 : k = 0
    · subst h0; simp
    · by_cases h2 : k = 2
      · subst h2; rcases x with ⟨a, b⟩; simp at hx; subst hx; simp
      · simp [h0, h2] at hx; subst hx; simp
  Λ_maps_grade k x hx := by
    by_cases h0 : k = 0
    · subst h0; simp
    · by_cases h2 : k = 2
      · subst h2; rcases x with ⟨a, b⟩; simp at hx; subst hx; simp
      · simp [h0, h2] at hx; subst hx; simp
  H_on_grade k x hx := by
    by_cases h0 : k = 0
    · subst h0; rcases x with ⟨a, b⟩; simp at hx; subst hx; ext <;> simp
    · by_cases h2 : k = 2
      · subst h2; rcases x with ⟨a, b⟩; simp at hx; subst hx; ext <;> norm_num
      · simp [h0, h2] at hx; subst hx; simp
  comm_H_L x := by rcases x with ⟨a, b⟩; ext <;> ring
  comm_H_Λ x := by rcases x with ⟨a, b⟩; ext <;> ring
  comm_L_Λ x := by rcases x with ⟨a, b⟩; ext <;> ring

theorem cp1Lefschetz_nonvacuous : Nonempty (LefschetzModule ℚ 1) :=
  ⟨cp1Lefschetz⟩

/-- Exact Hard Lefschetz isomorphism `L : H^0(ℂℙ^1) ≃ H^2(ℂℙ^1)` on the witness. -/
theorem cp1_hard_lefschetz_bijective :
    Function.Bijective (fun x : cp1Lefschetz.grade 0 =>
      (⟨cp1Lefschetz.L x.1, cp1Lefschetz.L_maps_grade 0 x.1 x.2⟩ : cp1Lefschetz.grade 2)) := by
  constructor
  · intro x y h
    rcases x with ⟨⟨a, b⟩, hx⟩
    rcases y with ⟨⟨c, d⟩, hy⟩
    simp [cp1Lefschetz] at hx hy h
    subst hx; subst hy
    ext <;> simp [h]
  · intro y
    rcases y with ⟨⟨a, b⟩, hy⟩
    have ha : a = 0 := by simpa [cp1Lefschetz] using hy
    refine ⟨⟨(b, 0), by simp [cp1Lefschetz]⟩, ?_⟩
    ext <;> simp [cp1Lefschetz, ha]

#print axioms tateHodge0_nonvacuous
#print axioms one_mem_tateHodge0_hodgeClasses
#print axioms cp1Lefschetz_nonvacuous
#print axioms cp1_hard_lefschetz_bijective

end Hodge.Wave56
