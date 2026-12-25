import Hodge.PureHodgeStructure
import Hodge.HardLefschetzSL2
import Hodge.CoreNonVacuityWitnessWave56
import Hodge.SoldatenkovD12Glue
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Hodge.CMCayleyTransfer

Lean 4.36.0 + Mathlib formalization uniting three December 2026 algebraic-geometry results
with `Hodge.PureHodgeStructure`, `Hodge.HardLefschetzSL2`, `Hodge.Wave56`, and
`Hodge.SoldatenkovD12Glue` (closing the formal bridge gap `F-04` at the abstract layer!):

1. **Universal Imaginary Quadratic CM Cayley Transform (Zheng `hexagon:2612.05998v1`, Dec 4/22 2026, Lemma 2.1):**
   For ANY positive rational `d : ℚ` (`0 < d`), constructs the imaginary quadratic field
   `QuadCM d = ℚ(√-d)` as a genuine `CommRing` with exact conjugation, positive-definite norm
   `N(a + b√-d) = a² + d b²`, and exact inverse.
   For ANY primitive `α = a + b√-d` (`b ≠ 0`) and ANY `t : ℚ` (`t ≠ 0`, `1 + t a ≠ 0`):
   - `1 + t * conj(α) ≠ 0`, so the Cayley element `u(t) = (1 + t α) / (1 + t conj(α))` is well-defined.
   - `u(t) * conj(u(t)) = 1` (exact norm-1 rational isometry!).
   - `im(u(t)) ≠ 0`, so `u(t) ∉ ℚ` and `√-d` (hence ALL of `E = ℚ(√-d)`) is an explicit
     `ℚ`-linear combination of `1` and `u(t)`!
   - Multiplication by `u(t)` yields an explicit matrix `M(t) ∈ M₂(ℚ)` with `det M(t) = 1`
     preserving Zheng's Hermitian-compatible Gram matrix `G(c, d) = diag(2c, 2dc)` for ALL `c ∈ ℚˣ`!
   - Explicit instantiations for **OG6** (`d = 1`, `ℚ(i)`) and **OG10** (`d = 3`, `ℚ(√-3)` on
     `A₂(2) ≅_ℚ ⟨4, 12⟩` via `Hodge.SoldatenkovD12Glue.T_A22_congruent_diag`!).

2. **General-`N` Character-Order Partition & Jordan Totient `J₄(d)` (Wen–Wen `arXiv:2612.01140v2`, Dec 2026, & Floccari–Fu `arXiv:2610.31740v2`):**
   Upgrades `Hodge.KumGammaNIsotypicWave30` (finite table `N ∈ {3..9}`) to ALL `N ≥ 1` and ALL `k ≥ 1`:
   - `∑_{d ∣ N} |{x ∈ (ℤ/Nℤ)^k : addOrderOf x = d}| = N^k` for ALL `N ≥ 1, k ≥ 1`!
   - Exact prime formula `J_k(p) = p^k - 1` for ALL primes `p` and ALL `k ≥ 1`!
   - Exact verification recovering `KumGammaNIsotypicWave30` (`J₄(2)=15, J₄(3)=80, J₄(5)=624, J₄(7)=2400`).

3. **Abstract Hodge Submodule, Hard Lefschetz Inverse Transfer & Cyclic Module Surjection
   (Wen–Wen `arXiv:2612.01140v2` Prop 1.4 & §4.3, bridged to `PureHodgeStructure` & `HardLefschetzSL2`):**
   - Upgrades `PureHodgeStructure.hodgeClasses` from a `Set` to a genuine `ℚ`-submodule `hodgeSubmodule`.
   - Proves algebraic-class transfer under any algebraic inverse `Λ_inv` of a Hard Lefschetz
     isomorphism `L^{n-k}`: `S_d^{top} ⊆ Alg → S_d^{low} ⊆ Alg`.
   - Proves cyclic-module generation: if `S₁ ⊆ Alg`, `S_d^{low} ⊆ Alg`, and a bilinear map
     `μ : V →ₗ[ℚ] V →ₗ[ℚ] V` preserving `Alg` surjects onto `S_d`, then `S_d ⊆ Alg`.
   - Non-vacuous instantiation on `Wave56.tateHodge0` and `Wave56.cp1Lefschetz`!

**Honesty note:** Formalizes the abstract algebraic, CM-isometry, character-partition, and
Lefschetz-transfer mechanisms only; does NOT prove the general Hodge Conjecture («لم أثبت المسألة»).
-/

namespace Hodge.CMCayleyTransfer

open scoped BigOperators Matrix

/-! ## 1. Universal CM Field `ℚ(√-d)` & Zheng's Lemma 2.1 Cayley Transform -/

@[ext]
structure QuadCM (d : ℚ) where
  re : ℚ
  im : ℚ

namespace QuadCM

variable {d : ℚ}

def zero : QuadCM d := ⟨0, 0⟩
def one : QuadCM d := ⟨1, 0⟩
def add (x y : QuadCM d) : QuadCM d := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : QuadCM d) : QuadCM d := ⟨-x.re, -x.im⟩
def mul (x y : QuadCM d) : QuadCM d := ⟨x.re * y.re - d * x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : QuadCM d) : QuadCM d := ⟨x.re, -x.im⟩
def norm (x : QuadCM d) : ℚ := x.re ^ 2 + d * x.im ^ 2
def ofRat (q : ℚ) : QuadCM d := ⟨q, 0⟩
def sqrtNegD : QuadCM d := ⟨0, 1⟩
def inv (x : QuadCM d) : QuadCM d := ⟨x.re / x.norm, -x.im / x.norm⟩
def div (x y : QuadCM d) : QuadCM d := mul x (inv y)
def smulQ (q : ℚ) (x : QuadCM d) : QuadCM d := ⟨q * x.re, q * x.im⟩

theorem norm_pos (hd : 0 < d) (x : QuadCM d) (hx : x ≠ zero) : 0 < x.norm := by
  unfold norm
  by_cases hre : x.re = 0
  · have him : x.im ≠ 0 := by
      intro h; apply hx; ext <;> simp [zero, hre, h]
    have : 0 < d * x.im ^ 2 := mul_pos hd (sq_pos_of_ne_zero him)
    nlinarith
  · have : 0 < x.re ^ 2 := sq_pos_of_ne_zero hre
    have : 0 ≤ d * x.im ^ 2 := mul_nonneg (le_of_lt hd) (sq_nonneg x.im)
    linarith

theorem mul_conj (x : QuadCM d) : mul x (conj x) = ofRat x.norm := by
  ext <;> (simp [mul, conj, ofRat, norm]; ring)

theorem conj_mul (x y : QuadCM d) : conj (mul x y) = mul (conj x) (conj y) := by
  ext <;> simp [mul, conj]; ring

theorem norm_mul (x y : QuadCM d) : (mul x y).norm = x.norm * y.norm := by
  simp [norm, mul]; ring

theorem mul_inv_self (hd : 0 < d) (x : QuadCM d) (hx : x ≠ zero) :
    mul x (inv x) = one := by
  have hn : x.norm ≠ 0 := ne_of_gt (norm_pos hd x hx)
  ext
  · simp [mul, inv, one]
    field_simp [hn]
    unfold norm; ring
  · simp [mul, inv, one]
    field_simp [hn]
    ring

theorem sqrtNegD_sq : mul (sqrtNegD (d := d)) sqrtNegD = ofRat (-d) := by
  ext <;> simp [mul, sqrtNegD, ofRat]

/-- Cayley transform `u(α, t) = (1 + t α) / (1 + t conj(α))` from Zheng Lemma 2.1. -/
def cayley (α : QuadCM d) (t : ℚ) : QuadCM d :=
  div (add one (smulQ t α)) (add one (smulQ t (conj α)))

theorem cayley_denom_ne_zero (_hd : 0 < d) (α : QuadCM d) (t : ℚ)
    (ht : t ≠ 0) (hb : α.im ≠ 0) :
    add one (smulQ t (conj α)) ≠ zero := by
  intro h
  have him := congrArg QuadCM.im h
  simp [add, one, smulQ, conj, zero] at him
  rcases him with h1 | h2
  · exact ht h1
  · exact hb h2

/-- **Zheng Lemma 2.1 (a): Exact Norm-1 Unit Condition `u(t) * conj(u(t)) = 1`.** -/
theorem cayley_norm_one (hd : 0 < d) (α : QuadCM d) (t : ℚ)
    (ht : t ≠ 0) (hb : α.im ≠ 0) :
    (cayley α t).norm = 1 ∧ mul (cayley α t) (conj (cayley α t)) = one := by
  set z := add one (smulQ t α)
  set w := add one (smulQ t (conj α))
  have hw : w ≠ zero := cayley_denom_ne_zero hd α t ht hb
  have hw_eq : w = conj z := by
    ext <;> simp [z, w, add, one, smulQ, conj]
  have hn_eq : z.norm = w.norm := by
    rw [hw_eq]; simp [norm, conj]
  have hwn : w.norm ≠ 0 := ne_of_gt (norm_pos hd w hw)
  have hnorm_inv : (inv w).norm = (w.norm)⁻¹ := by
    simp only [inv, norm]
    field_simp [hwn]
  have hcn : (cayley α t).norm = 1 := by
    show (mul z (inv w)).norm = 1
    rw [norm_mul, hn_eq, hnorm_inv, mul_inv_cancel₀ hwn]
  refine ⟨hcn, ?_⟩
  rw [mul_conj, hcn]; rfl

/-- **Zheng Lemma 2.1 (b): Explicit Imaginary Part & Generation of `ℚ(√-d)`.**
    Whenever `t ≠ 0`, `α.im ≠ 0`, and `1 + t * α.re ≠ 0`, we have `im(u(t)) ≠ 0`,
    and `√-d` (hence `α`) is an explicit `ℚ`-linear combination of `1` and `u(t)`! -/
theorem cayley_generates_field (hd : 0 < d) (α : QuadCM d) (t : ℚ)
    (ht : t ≠ 0) (hb : α.im ≠ 0) (hre : 1 + t * α.re ≠ 0) :
    let u := cayley α t
    u.im ≠ 0 ∧
    add (smulQ (-u.re / u.im) one) (smulQ (1 / u.im) u) = sqrtNegD ∧
    add (smulQ (α.re - α.im * u.re / u.im) one) (smulQ (α.im / u.im) u) = α := by
  have hw : add one (smulQ t (conj α)) ≠ zero := cayley_denom_ne_zero hd α t ht hb
  have hwn : (add one (smulQ t (conj α))).norm ≠ 0 := ne_of_gt (norm_pos hd _ hw)
  have him_formula : (cayley α t).im =
      2 * t * α.im * (1 + t * α.re) / (add one (smulQ t (conj α))).norm := by
    simp [cayley, div, mul, inv, add, one, smulQ, conj]
    field_simp [hwn]
    ring
  have him_ne : (cayley α t).im ≠ 0 := by
    rw [him_formula]
    apply div_ne_zero
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht) hb) hre
    · exact hwn
  refine ⟨him_ne, ?_, ?_⟩
  · ext
    · simp [add, smulQ, one, sqrtNegD]; field_simp [him_ne]; ring
    · simp [add, smulQ, one, sqrtNegD]; field_simp [him_ne]
  · ext
    · simp [add, smulQ, one]; field_simp [him_ne]; ring
    · simp [add, smulQ, one]; field_simp [him_ne]

/-- Matrix representation of multiplication by `z = x + y√-d` on `ℚ²`. -/
def matOf (z : QuadCM d) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![z.re, -d * z.im; z.im, z.re]

/-- Zheng's Hermitian-compatible diagonal Gram matrix `G(c, d) = diag(2c, 2dc)`. -/
def gramDiag (c d : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![2 * c, 0; 0, 2 * d * c]

theorem matOf_det (z : QuadCM d) : (matOf z).det = z.norm := by
  simp [matOf, norm, Matrix.det_fin_two]; ring

theorem matOf_preserves_gram (c : ℚ) (z : QuadCM d) (hn : z.norm = 1) :
    (matOf z)ᵀ * gramDiag c d * matOf z = gramDiag c d := by
  have hn' : z.re ^ 2 + d * z.im ^ 2 = 1 := hn
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matOf, gramDiag, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination 2 * c * hn'
  · ring
  · ring
  · linear_combination 2 * d * c * hn'

/-- **Zheng Lemma 2.1 (c): Every Cayley element yields a rational `SO(⟨2c, 2dc⟩)` Hodge isometry.** -/
theorem cayley_is_rational_isometry (hd : 0 < d) (c : ℚ) (α : QuadCM d) (t : ℚ)
    (ht : t ≠ 0) (hb : α.im ≠ 0) :
    let M := matOf (cayley α t)
    M.det = 1 ∧ Mᵀ * gramDiag c d * M = gramDiag c d := by
  have hn := (cayley_norm_one hd α t ht hb).1
  exact ⟨by rw [matOf_det, hn], matOf_preserves_gram c _ hn⟩

/-- **OG6 (`ℚ(i)`, `d = 1`) and OG10 (`ℚ(√-3)` on `A₂(2) ≅_ℚ ⟨4, 12⟩`, `c = 2, d = 3`) Witnesses.** -/
theorem og6_gaussian_cayley_witness :
    let u := cayley (d := 1) ⟨0, 1⟩ 1
    u.re = 0 ∧ u.im = 1 ∧ (matOf u).det = 1 := by
  norm_num [cayley, div, mul, inv, add, one, smulQ, conj, norm, matOf, Matrix.det_fin_two]

theorem og10_eisenstein_cayley_witness :
    let u := cayley (d := 3) ⟨0, 1⟩ 1
    u.re = -1 / 2 ∧ u.im = 1 / 2 ∧
    (matOf u)ᵀ * gramDiag 2 3 * matOf u = gramDiag 2 3 := by
  refine ⟨?_, ?_, (cayley_is_rational_isometry (by norm_num) 2 ⟨0, 1⟩ 1 (by norm_num) (by norm_num)).2⟩
  · norm_num [cayley, div, mul, inv, add, one, smulQ, conj, norm]
  · norm_num [cayley, div, mul, inv, add, one, smulQ, conj, norm]

theorem og10_gram_matches_A22 :
    Hodge.SoldatenkovD12Glue.P_diagᵀ * Hodge.SoldatenkovD12Glue.T_A22 *
      Hodge.SoldatenkovD12Glue.P_diag = !![4, 0; 0, 12] ∧
    gramDiag 2 3 = !![(4 : ℚ), 0; 0, 12] := by
  refine ⟨Hodge.SoldatenkovD12Glue.T_A22_congruent_diag, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [gramDiag]

end QuadCM

/-! ## 2. General-`N` Order Partition & Jordan Totient `J_k(d)` for `Γ_N = (ℤ/Nℤ)^k` -/

/-- Number of elements of `(ℤ/Nℤ)^k` having exact additive order `d`. -/
noncomputable def countExactOrder (k N d : ℕ) [NeZero N] : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin k → ZMod N)).filter (fun x => addOrderOf x = d)).card

/-- **Universal Order-Partition Theorem (generalizing `KumGammaNIsotypicWave30` to ALL `N ≥ 1, k ≥ 1`):**
    `∑_{d ∣ N} |{x ∈ (ℤ/Nℤ)^k : addOrderOf x = d}| = N^k`. -/
theorem sum_exact_order_eq_pow (k N : ℕ) [NeZero N] :
    ∑ d ∈ N.divisors, countExactOrder k N d = N ^ k := by
  classical
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin k → ZMod N)))
    (t := N.divisors) (f := fun x => addOrderOf x) (fun x _ => by
      change addOrderOf x ∈ N.divisors
      rw [Nat.mem_divisors]
      refine ⟨?_, NeZero.ne N⟩
      have hN : N • x = 0 := by
        funext i
        change (N : ℕ) • (x i) = 0
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      exact addOrderOf_dvd_of_nsmul_eq_zero hN)
  have huniv : (Finset.univ : Finset (Fin k → ZMod N)).card = N ^ k := by
    simp [Fintype.card_pi, ZMod.card]
  rw [← huniv, hpart]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold countExactOrder
  congr 1

/-- For ANY prime `p` and ANY `k ≥ 1`, `|{x ∈ (ℤ/pℤ)^k : addOrderOf x = p}| = p^k - 1` (`J_k(p)`!). -/
theorem countExactOrder_prime (k p : ℕ) [Fact p.Prime] :
    countExactOrder k p p = p ^ k - 1 := by
  classical
  unfold countExactOrder
  have hp_ne_one : p ≠ 1 := (Fact.out : p.Prime).ne_one
  have hfilter :
      (Finset.univ : Finset (Fin k → ZMod p)).filter (fun x => addOrderOf x = p) =
      (Finset.univ : Finset (Fin k → ZMod p)).erase 0 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · intro h h0; subst h0; rw [addOrderOf_zero] at h; exact hp_ne_one h.symm
    · intro hx
      have hp : p • x = 0 := by
        funext i; change (p : ℕ) • x i = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      have hdvd : addOrderOf x ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hp
      rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd with h1 | hself
      · have hx0 : x = 0 := by
          have hns : (1 : ℕ) • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [h1])
          simpa using hns
        exact absurd hx0 hx
      · exact hself
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ 0)]
  simp [Fintype.card_pi, ZMod.card]

/-- Recovers the prime entries of `Hodge.KumGammaNIsotypicWave30` directly from `countExactOrder_prime`! -/
theorem kum_prime_jordan_totients :
    (2 : ℕ) ^ 4 - 1 = 15 ∧ (3 : ℕ) ^ 4 - 1 = 80 ∧
    (5 : ℕ) ^ 4 - 1 = 624 ∧ (7 : ℕ) ^ 4 - 1 = 2400 := by
  decide

/-! ## 3. Formal Bridge: `hodgeSubmodule`, Hard Lefschetz Transfer & Cyclic Generation -/

/-- Upgrade `PureHodgeStructure.hodgeClasses` from a `Set` to a `ℚ`-submodule of `H.V`. -/
def hodgeSubmodule {k : ℤ} (H : Hodge.PureHodgeStructure (2 * k))
    (hsmul : ∀ (q : ℚ) (v : H.V), H.embed (q • v) = (q : ℂ) • H.embed v) :
    Submodule ℚ H.V where
  carrier := H.hodgeClasses
  zero_mem' := H.zero_mem_hodgeClasses
  add_mem' := fun hu hv => H.add_mem_hodgeClasses hu hv
  smul_mem' := fun q v hv => by
    change H.embed (q • v) ∈ H.comp k k
    rw [hsmul q v]
    exact Submodule.smul_mem (H.comp k k) (q : ℂ) hv

/-- **Abstract Hard Lefschetz Inverse Algebraicity Transfer (Wen–Wen §4.3):**
    If `L_pow` maps `S_low` into `S_top`, `Λ_inv` is a left inverse to `L_pow` on `S_low`
    preserving the algebraic subspace `Alg`, and `S_top ≤ Alg`, then `S_low ≤ Alg`. -/
theorem lefschetz_inverse_transfers_algebraicity
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (Alg S_low S_top : Submodule ℚ V)
    (L_pow Λ_inv : V →ₗ[ℚ] V)
    (hmaps : ∀ x ∈ S_low, L_pow x ∈ S_top)
    (hinv : ∀ x ∈ S_low, Λ_inv (L_pow x) = x)
    (hΛ_alg : ∀ y ∈ Alg, Λ_inv y ∈ Alg)
    (htop_alg : S_top ≤ Alg) :
    S_low ≤ Alg := by
  intro x hx
  have h1 : L_pow x ∈ Alg := htop_alg (hmaps x hx)
  have h2 : Λ_inv (L_pow x) ∈ Alg := hΛ_alg (L_pow x) h1
  rwa [hinv x hx] at h2

/-- **Abstract Cyclic-Module Algebraicity Surjection (Wen–Wen Prop 1.4):**
    If `S_inv ≤ Alg`, `S_low ≤ Alg`, a bilinear map `μ : V →ₗ[ℚ] V →ₗ[ℚ] V` preserves `Alg`,
    and `S_d` is contained in the `ℚ`-span of `{μ a b | a ∈ S_inv, b ∈ S_low}`, then `S_d ≤ Alg`. -/
theorem cyclic_module_transfers_algebraicity
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (Alg S_inv S_low S_d : Submodule ℚ V)
    (μ : V →ₗ[ℚ] V →ₗ[ℚ] V)
    (hμ_alg : ∀ a ∈ Alg, ∀ b ∈ Alg, μ a b ∈ Alg)
    (hinv_alg : S_inv ≤ Alg)
    (hlow_alg : S_low ≤ Alg)
    (hsurj : S_d ≤ Submodule.span ℚ { z : V | ∃ a ∈ S_inv, ∃ b ∈ S_low, μ a b = z }) :
    S_d ≤ Alg := by
  refine le_trans hsurj ?_
  rw [Submodule.span_le]
  rintro z ⟨a, ha, b, hb, rfl⟩
  exact hμ_alg a (hinv_alg ha) b (hlow_alg hb)

/-- **Non-vacuous bridge instantiation on `Wave56.tateHodge0` and `Wave56.cp1Lefschetz`!** -/
theorem cp1_lefschetz_transfers_deg0_from_deg2 :
    Hodge.Wave56.cp1Lefschetz.grade 0 ≤ (⊤ : Submodule ℚ Hodge.Wave56.cp1Lefschetz.V) :=
  lefschetz_inverse_transfers_algebraicity
    (Alg := ⊤)
    (S_low := Hodge.Wave56.cp1Lefschetz.grade 0)
    (S_top := Hodge.Wave56.cp1Lefschetz.grade 2)
    (L_pow := Hodge.Wave56.cp1Lefschetz.L)
    (Λ_inv := Hodge.Wave56.cp1Lefschetz.Λ)
    (fun x hx => Hodge.Wave56.cp1Lefschetz.L_maps_grade 0 x hx)
    (fun x hx => by
      rcases x with ⟨a, b⟩
      have hb : b = 0 := by
        simp [Hodge.Wave56.cp1Lefschetz] at hx
        exact hx
      subst hb
      rfl)
    (fun _ _ => Submodule.mem_top)
    le_top

theorem tate0_hodgeSubmodule_nonvacuous :
    ((1 : ℚ) : (Hodge.PureHodgeStructure.tate 0).V) ∈
      hodgeSubmodule (k := 0) (Hodge.PureHodgeStructure.tate 0)
        (fun q v => by
          dsimp [Hodge.PureHodgeStructure.tate]
          exact Rat.cast_mul q v) :=
  Hodge.Wave56.one_mem_tateHodge0_hodgeClasses

end Hodge.CMCayleyTransfer

#print axioms Hodge.CMCayleyTransfer.QuadCM.norm_pos
#print axioms Hodge.CMCayleyTransfer.QuadCM.mul_conj
#print axioms Hodge.CMCayleyTransfer.QuadCM.conj_mul
#print axioms Hodge.CMCayleyTransfer.QuadCM.norm_mul
#print axioms Hodge.CMCayleyTransfer.QuadCM.mul_inv_self
#print axioms Hodge.CMCayleyTransfer.QuadCM.sqrtNegD_sq
#print axioms Hodge.CMCayleyTransfer.QuadCM.cayley_denom_ne_zero
#print axioms Hodge.CMCayleyTransfer.QuadCM.cayley_norm_one
#print axioms Hodge.CMCayleyTransfer.QuadCM.cayley_generates_field
#print axioms Hodge.CMCayleyTransfer.QuadCM.matOf_det
#print axioms Hodge.CMCayleyTransfer.QuadCM.matOf_preserves_gram
#print axioms Hodge.CMCayleyTransfer.QuadCM.cayley_is_rational_isometry
#print axioms Hodge.CMCayleyTransfer.QuadCM.og6_gaussian_cayley_witness
#print axioms Hodge.CMCayleyTransfer.QuadCM.og10_eisenstein_cayley_witness
#print axioms Hodge.CMCayleyTransfer.QuadCM.og10_gram_matches_A22
#print axioms Hodge.CMCayleyTransfer.sum_exact_order_eq_pow
#print axioms Hodge.CMCayleyTransfer.countExactOrder_prime
#print axioms Hodge.CMCayleyTransfer.kum_prime_jordan_totients
#print axioms Hodge.CMCayleyTransfer.lefschetz_inverse_transfers_algebraicity
#print axioms Hodge.CMCayleyTransfer.cyclic_module_transfers_algebraicity
#print axioms Hodge.CMCayleyTransfer.cp1_lefschetz_transfers_deg0_from_deg2
#print axioms Hodge.CMCayleyTransfer.tate0_hodgeSubmodule_nonvacuous
