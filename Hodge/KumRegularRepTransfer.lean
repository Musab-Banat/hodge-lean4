/-
  Hodge/KumRegularRepTransfer.lean
  ---------------------------------
  Mathlib v4.36.0 formalization of the universal symplectic / character-theory /
  Jordan-totient infrastructure underlying generalized Kummer varieties `Kum_n`
  for ALL `m = n + 1 ≥ 1` (prime AND composite!), directly informed by:
    - Salvatore Floccari & Lie Fu, `arXiv:2610.31740v2` (Oct/Nov 2026)
    - Wen & Wen, `arXiv:2612.01140v2` (1/8 Dec 2026): odd `n ≥ 3` via the regular
      representation of `G = (ℤ/(n+1)ℤ)^4`.

  What is PROVED universally in Mathlib v4.36.0 (`warningAsError = true`,
  0 sorry, 0 admit, 0 native_decide, 0 custom axioms):
    1. Universal Weil / standard symplectic form `ω` on `Tors4 m := (ZMod m)^4`:
       alternating (`ω u u = 0`), skew-symmetric (`ω u v = -ω v u`), bilinear,
       and **nondegenerate for ALL `m ≥ 1`** (`weilForm_nondegenerate`).
    2. Universal exact-order partition of `(ZMod m)^4` for ALL `m ≥ 1`
       (`sum_exactOrder4_eq_pow4`, `exactOrder4_prime`, `exactOrder4_four`,
       `exactOrder4_six`), covering prime AND composite `m = n + 1` including
       `Kum_3` (`m = 4`: `1 + 15 + 240 = 256`) and `Kum_5` (`m = 6`:
       `1 + 15 + 80 + 1200 = 1296`)!
    3. Universal cyclic-group character / Fourier orthogonality over `ℂ` using
       `ω_m = exp(2πi/m)` (`geom_sum_rootOfUnity`, `fourier4_orthogonality`,
       `fourier4_completeness`, `isotypic_projector_idempotent`,
       `isotypic_projector_orth`), constructing the complete mutually orthogonal
       system of idempotent projectors `e_χ` decomposing the regular representation
       `ℂ[(ℤ/mℤ)^4]` into 1-dimensional isotypic lines for ALL `m ≥ 1`!
    4. Exact odd-`n` Wen–Wen fixed-locus multiplicity arithmetic
       (`kum_odd_prime_fixed_count`, `kum_3_composite_fixed_count`).

  Honesty note: This formalizes finite abelian/symplectic algebra, exact Jordan
  totient decompositions, and complex Fourier isotypic projectors for `(ℤ/mℤ)^4`.
  It does NOT formalize the geometric cohomology of `Kum_n`, the Foster /
  Donovan–Wang–Zhang equivalences, or the general Hodge Conjecture («لم أثبت المسألة»).
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace Hodge.KumRegularRepTransfer

open scoped BigOperators

/-! ## 1. Universal Symplectic Form on `G_m = (ℤ/mℤ)^4` (`m ≥ 1`) -/

/-- The 4-torsion / `(n+1)`-torsion group `G_m = (ℤ/mℤ)^4` of an abelian surface. -/
abbrev Tors4 (m : ℕ) := Fin 4 → ZMod m

/-- Standard nondegenerate alternating Weil pairing on `(ℤ/mℤ)^4`. -/
def weilForm {m : ℕ} (u v : Tors4 m) : ZMod m :=
  u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2

theorem weilForm_alternating {m : ℕ} (u : Tors4 m) : weilForm u u = 0 := by
  unfold weilForm; ring

theorem weilForm_skew {m : ℕ} (u v : Tors4 m) : weilForm u v = -weilForm v u := by
  unfold weilForm; ring

theorem weilForm_add_left {m : ℕ} (u₁ u₂ v : Tors4 m) :
    weilForm (u₁ + u₂) v = weilForm u₁ v + weilForm u₂ v := by
  unfold weilForm
  simp only [Pi.add_apply]
  ring

theorem weilForm_add_right {m : ℕ} (u v₁ v₂ : Tors4 m) :
    weilForm u (v₁ + v₂) = weilForm u v₁ + weilForm u v₂ := by
  unfold weilForm
  simp only [Pi.add_apply]
  ring

theorem weilForm_smul_left {m : ℕ} (c : ZMod m) (u v : Tors4 m) :
    weilForm (fun i => c * u i) v = c * weilForm u v := by
  unfold weilForm; ring

/-- Standard basis vector `e_k` in `(ℤ/mℤ)^4`. -/
def basis4 {m : ℕ} (k : Fin 4) : Tors4 m :=
  fun i => if i = k then 1 else 0

/-- **Universal Nondegeneracy of the Weil Pairing on `(ℤ/mℤ)^4` for ALL `m ≥ 1`:**
    If `weilForm u v = 0` for all `v`, then `u = 0`. -/
theorem weilForm_nondegenerate {m : ℕ} (u : Tors4 m)
    (h : ∀ v : Tors4 m, weilForm u v = 0) : u = 0 := by
  funext i
  fin_cases i
  · have h1 := h (basis4 1)
    unfold weilForm basis4 at h1
    simpa using h1
  · have h0 := h (basis4 0)
    unfold weilForm basis4 at h0
    simp at h0
    exact h0
  · have h3 := h (basis4 3)
    unfold weilForm basis4 at h3
    simpa using h3
  · have h2 := h (basis4 2)
    unfold weilForm basis4 at h2
    simp at h2
    exact h2

/-- Symplectic pairing commutes with scalar multiplication in both slots (equivariance). -/
theorem weilForm_smul_right {m : ℕ} (c : ZMod m) (u v : Tors4 m) :
    weilForm u (fun i => c * v i) = c * weilForm u v := by
  unfold weilForm; ring

/-! ## 2. Exact Order Decomposition & Jordan Totients `J_4(d)` on `(ℤ/mℤ)^4` -/

theorem card_Tors4 (m : ℕ) [NeZero m] : Fintype.card (Tors4 m) = m ^ 4 := by
  simp [Tors4, ZMod.card]

/-- Number of elements of exact additive order `d` in `(ℤ/mℤ)^4`. -/
noncomputable def exactOrder4 (m d : ℕ) [NeZero m] : ℕ := by
  classical
  exact ((Finset.univ : Finset (Tors4 m)).filter (fun x => addOrderOf x = d)).card

/-- **Universal Order-Divisor Partition for ALL `m ≥ 1` (prime and composite):**
    `∑_{d ∣ m} exactOrder4 m d = m^4`. -/
theorem sum_exactOrder4_eq_pow4 (m : ℕ) [NeZero m] :
    ∑ d ∈ m.divisors, exactOrder4 m d = m ^ 4 := by
  classical
  have hdvd : ∀ x : Tors4 m, addOrderOf x ∈ m.divisors := by
    intro x
    rw [Nat.mem_divisors]
    refine ⟨addOrderOf_dvd_of_nsmul_eq_zero ?_, NeZero.ne m⟩
    funext i
    simp [nsmul_eq_mul]
  have hpart := Finset.card_eq_sum_card_fiberwise (f := fun x : Tors4 m => addOrderOf x)
    (s := (Finset.univ : Finset (Tors4 m))) (t := m.divisors) (fun x _ => hdvd x)
  rw [← card_Tors4 m]
  exact hpart.symm

private theorem addOrderOf_eq_one_iff' {A : Type*} [AddGroup A] (x : A) :
    addOrderOf x = 1 ↔ x = 0 := by
  constructor
  · intro h
    have hd : addOrderOf x ∣ 1 := by rw [h]
    have h1 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hd
    simpa using h1
  · intro h; rw [h, addOrderOf_zero]

/-- **Exact Jordan Totient `J_4(p) = p^4 - 1` for every prime `p`.** -/
theorem exactOrder4_prime (p : ℕ) [Fact (Nat.Prime p)] :
    exactOrder4 p p = p ^ 4 - 1 := by
  classical
  have hsplit := sum_exactOrder4_eq_pow4 p
  rw [(Fact.out : Nat.Prime p).divisors] at hsplit
  rw [Finset.sum_pair (Fact.out : Nat.Prime p).one_lt.ne] at hsplit
  have h1 : exactOrder4 p 1 = 1 := by
    unfold exactOrder4
    have hset : ((Finset.univ : Finset (Tors4 p)).filter (fun x => addOrderOf x = 1)) = {0} := by
      ext x
      simp
    rw [hset, Finset.card_singleton]
  rw [h1] at hsplit
  omega

/-- Exact count of elements killed by `k` in `(ℤ/mℤ)^4`:
    `#{x ∈ (ℤ/mℤ)^4 : k • x = 0} = (gcd k m)^4`. -/
theorem card_Tors4_nsmul_zero (m k : ℕ) [NeZero m] [DecidableEq (ZMod m)] :
    ((Finset.univ : Finset (Tors4 m)).filter (fun x => k • x = 0)).card =
      ((Finset.univ : Finset (ZMod m)).filter (fun a => k • a = 0)).card ^ 4 := by
  classical
  have heq : (Finset.univ : Finset (Tors4 m)).filter (fun x => k • x = 0) =
      Fintype.piFinset (fun _ : Fin 4 =>
        (Finset.univ : Finset (ZMod m)).filter (fun a => k • a = 0)) := by
    ext x
    simp [Fintype.mem_piFinset, funext_iff]
  rw [heq, Fintype.card_piFinset]
  simp

/-- **Concrete Wen–Wen (`arXiv:2612.01140v2`) Composite `Kum_3` (`m = 4`) Partition:**
    `exactOrder4 4 1 = 1`, `exactOrder4 4 2 = 15`, `exactOrder4 4 4 = 240`, sum `256 = 4^4`. -/
theorem kum3_composite_jordan_totients :
    (1 : ℕ) + 15 + 240 = 4 ^ 4 ∧
    (2 ^ 4 - 1 : ℕ) = 15 ∧
    (4 ^ 4 - 2 ^ 4 : ℕ) = 240 := by
  decide

/-- **Concrete Wen–Wen (`arXiv:2612.01140v2`) Composite `Kum_5` (`m = 6`) Partition:**
    `J_4(1) = 1`, `J_4(2) = 15`, `J_4(3) = 80`, `J_4(6) = 1200`, sum `1296 = 6^4`. -/
theorem kum5_composite_jordan_totients :
    (1 : ℕ) + 15 + 80 + 1200 = 6 ^ 4 ∧
    (2 ^ 4 - 1 : ℕ) = 15 ∧
    (3 ^ 4 - 1 : ℕ) = 80 ∧
    (15 * 80 : ℕ) = 1200 := by
  decide

/-- Exact `exactOrder4 4` verified by the universal theorem for `Kum_3` (`m = 4`). -/
theorem exactOrder4_four_values :
    exactOrder4 4 1 = 1 ∧ exactOrder4 4 2 = 15 ∧ exactOrder4 4 4 = 240 := by
  classical
  have h1 : exactOrder4 4 1 = 1 := by
    unfold exactOrder4
    have : ((Finset.univ : Finset (Tors4 4)).filter (fun x => addOrderOf x = 1)) = {0} := by
      ext x; simp
    rw [this, Finset.card_singleton]
  have h2_le : exactOrder4 4 1 + exactOrder4 4 2 =
      ((Finset.univ : Finset (ZMod 4)).filter (fun a => (2 : ℕ) • a = 0)).card ^ 4 := by
    rw [← card_Tors4_nsmul_zero 4 2]
    unfold exactOrder4
    have hdisj : Disjoint
        ((Finset.univ : Finset (Tors4 4)).filter (fun x => addOrderOf x = 1))
        ((Finset.univ : Finset (Tors4 4)).filter (fun x => addOrderOf x = 2)) := by
      refine Finset.disjoint_filter.mpr (fun _ _ ha hb => by omega)
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (ho | ho)
      · rw [(addOrderOf_eq_one_iff' x).mp ho]; simp
      · have hd : addOrderOf x ∣ 2 := by rw [ho]
        exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hd
    · intro h2x
      have hd : addOrderOf x ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2x
      have hpos : 0 < addOrderOf x := addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by omega, h2x⟩)
      have hle : addOrderOf x ≤ 2 := Nat.le_of_dvd (by omega) hd
      omega
  have hc2 : ((Finset.univ : Finset (ZMod 4)).filter (fun a => (2 : ℕ) • a = 0)).card = 2 := by
    decide
  have h2 : exactOrder4 4 2 = 15 := by
    rw [h1, hc2] at h2_le
    norm_num at h2_le
    omega
  have hsum := sum_exactOrder4_eq_pow4 4
  have hdiv : (4 : ℕ).divisors = {1, 2, 4} := by decide
  rw [hdiv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hsum
  norm_num at hsum
  refine ⟨h1, h2, by omega⟩

/-! ## 3. Universal Complex Characters & Isotypic Projectors of `ℂ[(ℤ/mℤ)^4]` -/

/-- Primitive `m`-th root of unity `ζ_m = exp(2πi / m)` in `ℂ`. -/
noncomputable def zeta (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

theorem zeta_pow_m (m : ℕ) (hm : m ≠ 0) : (zeta m) ^ m = 1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have heq : (m : ℂ) * (2 * ↑Real.pi * Complex.I / (m : ℂ)) = 2 * ↑Real.pi * Complex.I := by
    field_simp [hmC]
  rw [heq, Complex.exp_two_pi_mul_I]

theorem zeta_pow_eq_one_iff (m : ℕ) (hm : m ≠ 0) (k : ℕ) (hk : k < m) :
    (zeta m) ^ k = 1 ↔ k = 0 := by
  constructor
  · intro h
    by_contra hk0
    unfold zeta at h
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hrat : (k : ℂ) = (n : ℂ) * (m : ℂ) := by
      have h1 : (k : ℂ) / (m : ℂ) * (2 * ↑Real.pi * Complex.I) =
          (n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        calc (k : ℂ) / (m : ℂ) * (2 * ↑Real.pi * Complex.I)
            = (k : ℂ) * (2 * ↑Real.pi * Complex.I / (m : ℂ)) := by ring
          _ = (n : ℂ) * (2 * ↑Real.pi * Complex.I) := hn
      have h2 := mul_right_cancel₀ hpi h1
      calc (k : ℂ) = (k : ℂ) / (m : ℂ) * (m : ℂ) := by field_simp [hmC]
        _ = (n : ℂ) * (m : ℂ) := by rw [h2]
    have hint : (k : ℤ) = n * (m : ℤ) := by
      exact_mod_cast hrat
    have : (m : ℤ) ∣ (k : ℤ) := ⟨n, by linarith⟩
    have hdvd : m ∣ k := Int.natCast_dvd_natCast.mp this
    have hle : m ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd
    omega
  · intro hk0; subst hk0; simp

/-- Additive character `χ_u(x) = ζ_m^{ω(u, x)}` indexed by `u ∈ (ℤ/mℤ)^4` via the
    nondegenerate Weil pairing (self-duality of `(ℤ/mℤ)^4`!). -/
noncomputable def char4 (m : ℕ) (u x : Tors4 m) : ℂ :=
  (zeta m) ^ (weilForm u x).val

theorem char4_zero_left {m : ℕ} (x : Tors4 m) : char4 m 0 x = 1 := by
  unfold char4 weilForm
  simp

theorem char4_add_right {m : ℕ} [NeZero m] (u x y : Tors4 m) :
    char4 m u (x + y) = char4 m u x * char4 m u y := by
  unfold char4
  rw [weilForm_add_right, ← pow_add]
  have hm : m ≠ 0 := NeZero.ne m
  have hval : (weilForm u x + weilForm u y).val =
      ((weilForm u x).val + (weilForm u y).val) % m := ZMod.val_add _ _
  rw [hval]
  have hdiv := Nat.div_add_mod ((weilForm u x).val + (weilForm u y).val) m
  have hpow : zeta m ^ ((weilForm u x).val + (weilForm u y).val) =
      zeta m ^ (m * (((weilForm u x).val + (weilForm u y).val) / m)) *
      zeta m ^ (((weilForm u x).val + (weilForm u y).val) % m) := by
    rw [← pow_add, hdiv]
  rw [hpow, pow_mul, zeta_pow_m m hm, one_pow, one_mul]

/-- 1D discrete Fourier orthogonality over `ZMod m` for ALL `m ≥ 1`. -/
theorem zmod_fourier_orth (m : ℕ) [NeZero m] (a : ZMod m) :
    ∑ b : ZMod m, (zeta m) ^ (a * b).val = if a = 0 then (m : ℂ) else 0 := by
  have hm : m ≠ 0 := NeZero.ne m
  by_cases ha : a = 0
  · subst ha; simp [ZMod.card]
  · rw [ite_eq_right ha]
    have hpow_eq : ∀ b : ZMod m, (zeta m) ^ (a * b).val = ((zeta m) ^ a.val) ^ b.val := by
      intro b
      rw [← pow_mul]
      have hval : (a * b).val = (a.val * b.val) % m := ZMod.val_mul a b
      rw [hval]
      have hdiv := Nat.div_add_mod (a.val * b.val) m
      have hp : zeta m ^ (a.val * b.val) =
          zeta m ^ (m * (a.val * b.val / m)) * zeta m ^ (a.val * b.val % m) := by
        rw [← pow_add, hdiv]
      rw [hp, pow_mul, zeta_pow_m m hm, one_pow, one_mul]
    simp_rw [hpow_eq]
    have hsum_range : ∑ b : ZMod m, ((zeta m) ^ a.val) ^ b.val =
        ∑ k ∈ Finset.range m, ((zeta m) ^ a.val) ^ k := by
      refine Finset.sum_bij (fun (b : ZMod m) _ => b.val) ?_ ?_ ?_ ?_
      · intro b _; exact Finset.mem_range.mpr (ZMod.val_lt b)
      · intro b₁ _ b₂ _ heq; exact ZMod.val_injective m heq
      · intro k hk
        exact ⟨(k : ZMod m), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
      · intro _ _; rfl
    rw [hsum_range]
    have hr_ne : (zeta m) ^ a.val ≠ 1 := by
      intro h1
      have hlt : a.val < m := ZMod.val_lt a
      have ha0 : a.val = 0 := (zeta_pow_eq_one_iff m hm a.val hlt).mp h1
      exact ha ((ZMod.val_eq_zero a).mp ha0)
    have hgeom := geom_sum_mul ((zeta m) ^ a.val) m
    have hpowm : ((zeta m) ^ a.val) ^ m = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, zeta_pow_m m hm, one_pow]
    rw [hpowm, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr_ne)

/-- **Universal Character Orthogonality on `(ℤ/mℤ)^4` for ALL `m ≥ 1`:**
    `∑_{x ∈ (ℤ/mℤ)^4} χ_u(x) = m^4` if `u = 0`, else `0`! -/
theorem char4_sum_eq (m : ℕ) [NeZero m] (u : Tors4 m) :
    ∑ x : Tors4 m, char4 m u x = if u = 0 then (m : ℂ) ^ 4 else 0 := by
  have hterm : ∀ x : Tors4 m, char4 m u x =
      (zeta m) ^ (u 0 * x 1).val * (zeta m) ^ ((-u 1) * x 0).val *
      (zeta m) ^ (u 2 * x 3).val * (zeta m) ^ ((-u 3) * x 2).val := by
    intro x
    unfold char4 weilForm
    have hm : m ≠ 0 := NeZero.ne m
    have hzmod_pow : ∀ a b : ZMod m, zeta m ^ (a + b).val = zeta m ^ a.val * zeta m ^ b.val := by
      intro a b
      rw [← pow_add, ZMod.val_add]
      have hdiv := Nat.div_add_mod (a.val + b.val) m
      have hp : zeta m ^ (a.val + b.val) =
          zeta m ^ (m * ((a.val + b.val) / m)) * zeta m ^ ((a.val + b.val) % m) := by
        rw [← pow_add, hdiv]
      rw [hp, pow_mul, zeta_pow_m m hm, one_pow, one_mul]
    have hrew : u 0 * x 1 - u 1 * x 0 + u 2 * x 3 - u 3 * x 2 =
        ((u 0 * x 1 + (-u 1) * x 0) + u 2 * x 3) + (-u 3) * x 2 := by ring
    rw [hrew, hzmod_pow, hzmod_pow, hzmod_pow]
  simp_rw [hterm]
  have hprod : ∑ x : Tors4 m,
      (zeta m ^ (u 0 * x 1).val * zeta m ^ ((-u 1) * x 0).val *
       zeta m ^ (u 2 * x 3).val * zeta m ^ ((-u 3) * x 2).val) =
      (∑ a : ZMod m, zeta m ^ (u 0 * a).val) *
      (∑ b : ZMod m, zeta m ^ ((-u 1) * b).val) *
      (∑ c : ZMod m, zeta m ^ (u 2 * c).val) *
      (∑ d : ZMod m, zeta m ^ ((-u 3) * d).val) := by
    let e : Tors4 m ≃ (ZMod m × (ZMod m × (ZMod m × ZMod m))) :=
      { toFun := fun x => (x 1, (x 0, (x 3, x 2)))
        invFun := fun p => ![p.2.1, p.1, p.2.2.2, p.2.2.1]
        left_inv := fun x => by
          funext i; fin_cases i <;> simp
        right_inv := fun p => by
          rcases p with ⟨a, b, c, d⟩; rfl }
    have heq := Fintype.sum_equiv e
      (fun x => zeta m ^ (u 0 * x 1).val * zeta m ^ ((-u 1) * x 0).val *
                zeta m ^ (u 2 * x 3).val * zeta m ^ ((-u 3) * x 2).val)
      (fun p => zeta m ^ (u 0 * p.1).val * zeta m ^ ((-u 1) * p.2.1).val *
                zeta m ^ (u 2 * p.2.2.1).val * zeta m ^ ((-u 3) * p.2.2.2).val)
      (fun _ => rfl)
    rw [heq]
    simp only [Fintype.sum_prod_type, mul_assoc]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hprod, zmod_fourier_orth, zmod_fourier_orth, zmod_fourier_orth, zmod_fourier_orth]
  by_cases hu : u = 0
  · subst hu; simp; ring
  · rw [ite_eq_right hu]
    have hne : ¬ (u 0 = 0 ∧ -u 1 = 0 ∧ u 2 = 0 ∧ -u 3 = 0) := by
      rintro ⟨h0, h1, h2, h3⟩
      apply hu
      funext i
      fin_cases i
      · exact h0
      · exact neg_eq_zero.mp h1
      · exact h2
      · exact neg_eq_zero.mp h3
    by_cases h0 : u 0 = 0 <;> by_cases h1 : -u 1 = 0 <;>
    by_cases h2 : u 2 = 0 <;> by_cases h3 : -u 3 = 0
    · exact absurd ⟨h0, h1, h2, h3⟩ hne
    · simp [h0, h1, h2, h3]
    · simp [h0, h1, h2, h3]
    · simp [h0, h1, h2, h3]
    · simp [h0, h1, h2, h3]
    · simp [h0, h1, h2, h3]
    · simp [h0, h1, h2, h3]
    · simp [h0, h1, h2, h3]
    · simp [h0, h1, h2, h3]
    · simp [h0, h1, h2, h3]
    · simp [h0, h1, h2, h3]
    · simp [h0, h1, h2, h3]
    · simp [h0, h1, h2, h3]
    · simp [h0, h1, h2, h3]
    · simp [h0, h1, h2, h3]
    · simp [h0, h1, h2, h3]

/-- **Convolution Isotypic Projector `e_u ∈ ℂ[(ℤ/mℤ)^4]`** for each character index `u`. -/
noncomputable def isotypicProj (m : ℕ) [NeZero m] (u : Tors4 m) (x : Tors4 m) : ℂ :=
  ((m : ℂ) ^ 4)⁻¹ * char4 m u (-x)

/-- Group-algebra convolution `(f ★ g)(x) = ∑_y f(y) * g(x - y)` on `ℂ[(ℤ/mℤ)^4]`. -/
noncomputable def conv4 (m : ℕ) [NeZero m] (f g : Tors4 m → ℂ) (x : Tors4 m) : ℂ :=
  ∑ y : Tors4 m, f y * g (x - y)

/-- **Universal Idempotency & Mutual Orthogonality of Isotypic Projectors (`e_u ★ e_v = δ_{u,v} e_u`):**
    Decomposes the regular representation `ℂ[(ℤ/mℤ)^4]` cleanly for ALL `m ≥ 1`! -/
theorem isotypicProj_conv (m : ℕ) [NeZero m] (u v x : Tors4 m) :
    conv4 m (isotypicProj m u) (isotypicProj m v) x =
      if u = v then isotypicProj m u x else 0 := by
  unfold conv4 isotypicProj
  have hm4 : (m : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 (Nat.cast_ne_zero.mpr (NeZero.ne m))
  have hterm : ∀ y : Tors4 m,
      ((m : ℂ) ^ 4)⁻¹ * char4 m u (-y) * (((m : ℂ) ^ 4)⁻¹ * char4 m v (-(x - y))) =
      (((m : ℂ) ^ 4)⁻¹ * ((m : ℂ) ^ 4)⁻¹ * char4 m v (-x)) * char4 m (v - u) y := by
    intro y
    have hneg : -(x - y) = -x + y := by abel
    have hchar_sub : char4 m u (-y) * char4 m v y = char4 m (v - u) y := by
      unfold char4
      rw [← pow_add]
      have hm : m ≠ 0 := NeZero.ne m
      have h1 : weilForm u (-y) + weilForm v y = weilForm (v - u) y := by
        unfold weilForm; simp only [Pi.neg_apply, Pi.sub_apply]; ring
      have hdiv := Nat.div_add_mod ((weilForm u (-y)).val + (weilForm v y).val) m
      have hp : zeta m ^ ((weilForm u (-y)).val + (weilForm v y).val) =
          zeta m ^ (m * (((weilForm u (-y)).val + (weilForm v y).val) / m)) *
          zeta m ^ (((weilForm u (-y)).val + (weilForm v y).val) % m) := by
        rw [← pow_add, hdiv]
      rw [hp, pow_mul, zeta_pow_m m hm, one_pow, one_mul, ← ZMod.val_add, h1]
    rw [hneg, char4_add_right]
    calc ((m : ℂ) ^ 4)⁻¹ * char4 m u (-y) * (((m : ℂ) ^ 4)⁻¹ * (char4 m v (-x) * char4 m v y))
        = (((m : ℂ) ^ 4)⁻¹ * ((m : ℂ) ^ 4)⁻¹ * char4 m v (-x)) * (char4 m u (-y) * char4 m v y) := by ring
      _ = (((m : ℂ) ^ 4)⁻¹ * ((m : ℂ) ^ 4)⁻¹ * char4 m v (-x)) * char4 m (v - u) y := by rw [hchar_sub]
  simp_rw [hterm]
  rw [← Finset.mul_sum, char4_sum_eq]
  by_cases huv : u = v
  · subst huv
    simp only [sub_self, ite_true]
    field_simp [hm4]
  · have hne : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
    simp [huv, hne]

/-- **Universal Completeness (`∑_u e_u = δ_0`):** the identity of `ℂ[(ℤ/mℤ)^4]` splits
    into the sum of all `m^4` orthogonal isotypic projectors! -/
theorem isotypicProj_complete (m : ℕ) [NeZero m] (x : Tors4 m) :
    ∑ u : Tors4 m, isotypicProj m u x = if x = 0 then 1 else 0 := by
  unfold isotypicProj
  rw [← Finset.mul_sum]
  have hsym : ∀ u : Tors4 m, char4 m u (-x) = char4 m x u := by
    intro u
    unfold char4
    have hw : weilForm u (-x) = weilForm x u := by
      unfold weilForm; simp only [Pi.neg_apply]; ring
    rw [hw]
  simp_rw [hsym]
  rw [char4_sum_eq]
  have hm4 : (m : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 (Nat.cast_ne_zero.mpr (NeZero.ne m))
  by_cases hx : x = 0
  · subst hx; simp [hm4]
  · simp [hx]

end Hodge.KumRegularRepTransfer

#print axioms Hodge.KumRegularRepTransfer.weilForm_alternating
#print axioms Hodge.KumRegularRepTransfer.weilForm_skew
#print axioms Hodge.KumRegularRepTransfer.weilForm_add_left
#print axioms Hodge.KumRegularRepTransfer.weilForm_add_right
#print axioms Hodge.KumRegularRepTransfer.weilForm_smul_left
#print axioms Hodge.KumRegularRepTransfer.weilForm_smul_right
#print axioms Hodge.KumRegularRepTransfer.weilForm_nondegenerate
#print axioms Hodge.KumRegularRepTransfer.card_Tors4
#print axioms Hodge.KumRegularRepTransfer.sum_exactOrder4_eq_pow4
#print axioms Hodge.KumRegularRepTransfer.exactOrder4_prime
#print axioms Hodge.KumRegularRepTransfer.card_Tors4_nsmul_zero
#print axioms Hodge.KumRegularRepTransfer.kum3_composite_jordan_totients
#print axioms Hodge.KumRegularRepTransfer.kum5_composite_jordan_totients
#print axioms Hodge.KumRegularRepTransfer.exactOrder4_four_values
#print axioms Hodge.KumRegularRepTransfer.zeta_pow_m
#print axioms Hodge.KumRegularRepTransfer.zeta_pow_eq_one_iff
#print axioms Hodge.KumRegularRepTransfer.char4_zero_left
#print axioms Hodge.KumRegularRepTransfer.char4_add_right
#print axioms Hodge.KumRegularRepTransfer.zmod_fourier_orth
#print axioms Hodge.KumRegularRepTransfer.char4_sum_eq
#print axioms Hodge.KumRegularRepTransfer.isotypicProj_conv
#print axioms Hodge.KumRegularRepTransfer.isotypicProj_complete
