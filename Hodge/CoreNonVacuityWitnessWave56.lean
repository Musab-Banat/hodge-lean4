import Hodge.PureHodgeStructure
import Hodge.HardLefschetzSL2

/-
Non-Vacuity Witnesses for PureHodgeStructure & LefschetzModule (Wave 56 / Wave 70 fix).
Lean 4.36.0 + Mathlib.
  1. tateHodge0   : PureHodgeStructure.{0, 0} 0   (reuses PureHodgeStructure.tate 0)
  2. cp1Lefschetz : LefschetzModule.{0, 0} ℚ 1    (model of H^*(ℂℙ^1) = ℚ × ℚ)
Zero sorry, zero custom axioms, zero native_decide.
-/

namespace Hodge.Wave56

/-- Concrete nontrivial witness for `PureHodgeStructure 0`, reusing `PureHodgeStructure.tate 0`. -/
noncomputable abbrev tateHodge0 : PureHodgeStructure.{0, 0} 0 :=
  PureHodgeStructure.tate 0

theorem tateHodge0_nonvacuous : Nonempty (PureHodgeStructure.{0, 0} 0) :=
  ⟨tateHodge0⟩

theorem one_mem_tateHodge0_hodgeClasses :
    ((1 : ℚ) : tateHodge0.V) ∈ PureHodgeStructure.hodgeClasses (k := 0) tateHodge0 := by
  change (1 : ℂ) ∈ (PureHodgeStructure.tate 0).comp 0 0
  simp only [PureHodgeStructure.tate, and_self, ↓reduceIte]
  exact Submodule.mem_top

/-- Concrete nontrivial witness for `LefschetzModule ℚ 1`: `H^*(ℂℙ^1, ℚ) ≃ ℚ × ℚ`
    with degree 0 = `ℚ × {0}`, degree 2 = `{0} × ℚ`, `L(a,b)=(0,a)`, `Λ(a,b)=(b,0)`,
    and `H(a,b)=(-a,b)`. -/
noncomputable def cp1Lefschetz : LefschetzModule.{0, 0} ℚ 1 where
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
    · subst h0
      simp
    · by_cases h2 : k = 2
      · subst h2
        rcases x with ⟨a, b⟩
        have ha : a = 0 := by simpa using hx
        subst ha
        change ((0 : ℚ), (0 : ℚ)) ∈ _
        exact Submodule.zero_mem _
      · have hx0 : x = 0 := by
          simpa [h0, h2] using hx
        subst hx0
        change ((0 : ℚ), (0 : ℚ)) ∈ _
        exact Submodule.zero_mem _
  Λ_maps_grade k x hx := by
    by_cases h0 : k = 0
    · subst h0
      simp
    · by_cases h2 : k = 2
      · subst h2
        have hx0 : x = 0 := by
          simpa using hx
        subst hx0
        change ((0 : ℚ), (0 : ℚ)) ∈ _
        exact Submodule.zero_mem _
      · have hk0 : k + 2 ≠ 0 := by omega
        have hk2 : k + 2 ≠ 2 := by omega
        rw [if_neg hk0, if_neg hk2] at hx
        have hx0 : x = 0 := by
          simpa using hx
        subst hx0
        change ((0 : ℚ), (0 : ℚ)) ∈ _
        exact Submodule.zero_mem _
  H_on_grade k x hx := by
    by_cases h0 : k = 0
    · subst h0
      rcases x with ⟨a, b⟩
      have hb : b = 0 := by simpa using hx
      subst hb
      ext <;> simp
    · by_cases h2 : k = 2
      · subst h2
        rcases x with ⟨a, b⟩
        have ha : a = 0 := by simpa using hx
        subst ha
        ext <;> simp <;> ring
      · have hx0 : x = 0 := by
          simpa [h0, h2] using hx
        subst hx0
        simp
  comm_H_L x := by
    rcases x with ⟨a, b⟩
    ext <;> simp <;> ring
  comm_H_Λ x := by
    rcases x with ⟨a, b⟩
    ext <;> simp <;> ring
  comm_L_Λ x := by
    rcases x with ⟨a, b⟩
    ext <;> simp <;> ring

theorem cp1Lefschetz_nonvacuous : Nonempty (LefschetzModule.{0, 0} ℚ 1) :=
  ⟨cp1Lefschetz⟩

/-- Exact Hard Lefschetz isomorphism `L : H^0(ℂℙ^1) ≃ H^2(ℂℙ^1)` on the witness. -/
theorem cp1_hard_lefschetz_bijective :
    Function.Bijective (fun x : cp1Lefschetz.grade 0 =>
      (⟨cp1Lefschetz.L x.1, cp1Lefschetz.L_maps_grade 0 x.1 x.2⟩ : cp1Lefschetz.grade 2)) := by
  constructor
  · intro x y h
    rcases x with ⟨⟨a, b⟩, hx⟩
    rcases y with ⟨⟨c, d⟩, hy⟩
    have hb : b = 0 := by
      have hx' : (a, b) ∈ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := by
        simpa [cp1Lefschetz] using hx
      simpa using LinearMap.mem_ker.mp hx'
    have hd : d = 0 := by
      have hy' : (c, d) ∈ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := by
        simpa [cp1Lefschetz] using hy
      simpa using LinearMap.mem_ker.mp hy'
    have hac : a = c := by
      have hval := congrArg (fun z : cp1Lefschetz.grade 2 => z.1.2) h
      simpa [cp1Lefschetz, LinearMap.comp_apply] using hval
    apply Subtype.ext
    exact Prod.ext hac (hb.trans hd.symm)
  · intro y
    rcases y with ⟨⟨a, b⟩, hy⟩
    have ha : a = 0 := by
      have hy' : (a, b) ∈ LinearMap.ker (LinearMap.fst ℚ ℚ ℚ) := by
        simpa [cp1Lefschetz] using hy
      simpa using LinearMap.mem_ker.mp hy'
    refine ⟨⟨(b, 0), by change (b, (0 : ℚ)) ∈ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ); simp⟩, ?_⟩
    apply Subtype.ext
    exact Prod.ext ha.symm rfl

#print axioms tateHodge0_nonvacuous
#print axioms one_mem_tateHodge0_hodgeClasses
#print axioms cp1Lefschetz_nonvacuous
#print axioms cp1_hard_lefschetz_bijective

end Hodge.Wave56
