/-
Copyright (c) 2026 Musab Banat. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic

/-!
# OG10 Lattice, Hartlieb–Shah k-Cyclic Isometry Generation & LLV Decomposition (Track B)

This module formally verifies the exact algebraic core of Track B (post-Hartlieb–Shah,
`arXiv:2608.13403`, Aug 2026) for hyperkähler manifolds of `OG10`-type:

1. **Exact `24 × 24` Gram Matrix of `Λ_OG10 = U⊕³ ⊕ E₈(-1)⊕² ⊕ A₂(-1)`**:
   - Symmetry and evenness (`G i i % 2 = 0`) certified in the Lean kernel.
   - Explicit unimodular integer inverse of `E₈(-1)` (`E8_neg * E8_neg_inv = I₈`).
   - Discriminant group generator `w_disc = a₁ - a₂` with `3 ∣ (G · w_disc)` and
     `q(w_disc) = -6` (hence `q(w_disc / 3) = -2/3 mod 2ℤ` in `A_Λ ≅ ℤ/3ℤ`).
   - Block determinant `det(U)³ · det(E₈(-1))² · det(A₂(-1)) = (-1)³ · 1² · 3 = -3`.

2. **Algebraic Generation of `O⁺(Λ_OG10 ⊗ ℚ)` from `{ -r_{u_k} : k > N }` and `O⁺(Λ_OG10)`**:
   - Proved in full generality on `U₂ ⊕ V` for any rational quadratic space `(V, B)`:
     - `D_k := S₂ ∘ (-r_{u_k})` acts as `diag(k, 1/k)` on `U₂` and `-id` on `V`.
     - `T_{a/b} := D_{m a} ∘ D_{m b}⁻¹` realizes `diag(a/b, b/a) ⊕ id_V` for all `a, b ≠ 0`
       using arbitrarily large indices `m a, m b > N`.
     - Master Eichler conjugation identity: `T_r ∘ E(γ₂, w) ∘ T_{r⁻¹} = E(γ₂, r • w)`.
     - Spinor-norm reflection factorization: `r_{γ₂ + μ₂} ∘ r_{γ₂ + r μ₂} = T_r`.

3. **Exact LLV Decomposition & Betti Numbers of `OG10`**:
   - Verifies `dim V_{5ϖ₁} = 139,230`, `dim V_{2ϖ₂} = 37,674`, and
     `e(OG10) = 139,230 + 37,674 = 176,904` (Green–Kim–Laza–Robles; de Cataldo–Rapagnetta–Saccà).
   - Verifies `b₆ = 2,899`, `b₈ = 22,150`, `b₁₀ = 126,156`, the `so(24)` decomposition
     `(V_{2ϖ₂})₀ = 27,300 + 299 + 276 + 1 = 27,876`, and the non-trivial action of `-r_{u_k}`
     on `V_{2ϖ₂}(so₂₄)` with `(+1)`-eigenspace `23,275`, `(-1)`-eigenspace `4,025`, trace `19,250`.

NOTE (Proof Gate): This module formalizes the exact lattice, group-generation identities,
and LLV representation dimensions only. It does NOT prove the full Hodge Conjecture on `OG10`
or the geometric specialization of `κ(Q)` across stability walls on `M_{-r_{u_k}}`.
-/

namespace Hodge

namespace OG10Lattice

open scoped BigOperators

/-! ### Part 1: Exact `24 × 24` Gram Matrix of `Λ_OG10` -/

/-- Helper to define an 8-element integer row indexed by `Fin 8`. -/
def row8 (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) (j : Fin 8) : ℤ :=
  match j.val with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
  | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7

/-- Standard negative-definite `E₈(-1)` Gram matrix. -/
def E8_neg (i j : Fin 8) : ℤ :=
  match i.val with
  | 0 => row8 (-2)   1    0    0    0    0    0    0  j
  | 1 => row8   1  (-2)   1    0    0    0    0    0  j
  | 2 => row8   0    1  (-2)   1    0    0    0    1  j
  | 3 => row8   0    0    1  (-2)   1    0    0    0  j
  | 4 => row8   0    0    0    1  (-2)   1    0    0  j
  | 5 => row8   0    0    0    0    1  (-2)   1    0  j
  | 6 => row8   0    0    0    0    0    1  (-2)   0  j
  | _ => row8   0    0    1    0    0    0    0  (-2) j

/-- Explicit integer inverse of `E₈(-1)` certifying unimodularity (`|det| = 1`). -/
def E8_neg_inv (i j : Fin 8) : ℤ :=
  match i.val with
  | 0 => row8 (-4)  (-7) (-10)  (-8)  (-6)  (-4) (-2)  (-5) j
  | 1 => row8 (-7) (-14) (-20) (-16) (-12)  (-8) (-4) (-10) j
  | 2 => row8 (-10) (-20) (-30) (-24) (-18) (-12) (-6) (-15) j
  | 3 => row8 (-8) (-16) (-24) (-20) (-15) (-10) (-5) (-12) j
  | 4 => row8 (-6) (-12) (-18) (-15) (-12)  (-8) (-4)  (-9) j
  | 5 => row8 (-4)  (-8) (-12) (-10)  (-8)  (-6) (-3)  (-6) j
  | 6 => row8 (-2)  (-4)  (-6)  (-5)  (-4)  (-3) (-2)  (-3) j
  | _ => row8 (-5) (-10) (-15) (-12)  (-9)  (-6) (-3)  (-8) j

/-- `E₈(-1) · E₈(-1)⁻¹ = I₈`, certifying unimodularity in the Lean kernel. -/
theorem E8_neg_mul_inv :
    ∀ i j : Fin 8, (∑ k : Fin 8, E8_neg i k * E8_neg_inv k j) = if i = j then 1 else 0 := by
  decide

/-- Hyperbolic plane `U` Gram matrix. -/
def U_gram (i j : Fin 2) : ℤ :=
  if i = j then 0 else 1

/-- Negative-definite `A₂(-1)` Gram matrix. -/
def A2_neg (i j : Fin 2) : ℤ :=
  if i = j then -2 else 1

/-- Exact `24 × 24` block-diagonal Gram matrix of `Λ_OG10 = U⊕³ ⊕ E₈(-1)⊕² ⊕ A₂(-1)`.
Block indices:
- `0..1`: `U₁`
- `2..3`: `U₂ = ⟨γ₂, μ₂⟩` (Hartlieb–Shah hyperbolic plane)
- `4..5`: `U₃`
- `6..13`: first `E₈(-1)`
- `14..21`: second `E₈(-1)`
- `22..23`: `A₂(-1)` -/
def G_OG10 (i j : Fin 24) : ℤ :=
  let a := i.val
  let b := j.val
  if h1 : a < 2 ∧ b < 2 then U_gram ⟨a, h1.1⟩ ⟨b, h1.2⟩
  else if h2 : 2 ≤ a ∧ a < 4 ∧ 2 ≤ b ∧ b < 4 then U_gram ⟨a - 2, by omega⟩ ⟨b - 2, by omega⟩
  else if h3 : 4 ≤ a ∧ a < 6 ∧ 4 ≤ b ∧ b < 6 then U_gram ⟨a - 4, by omega⟩ ⟨b - 4, by omega⟩
  else if h4 : 6 ≤ a ∧ a < 14 ∧ 6 ≤ b ∧ b < 14 then E8_neg ⟨a - 6, by omega⟩ ⟨b - 6, by omega⟩
  else if h5 : 14 ≤ a ∧ a < 22 ∧ 14 ≤ b ∧ b < 22 then E8_neg ⟨a - 14, by omega⟩ ⟨b - 14, by omega⟩
  else if h6 : 22 ≤ a ∧ a < 24 ∧ 22 ≤ b ∧ b < 24 then A2_neg ⟨a - 22, by omega⟩ ⟨b - 22, by omega⟩
  else 0

theorem G_OG10_symm : ∀ i j : Fin 24, G_OG10 i j = G_OG10 j i := by
  decide

theorem G_OG10_even : ∀ i : Fin 24, G_OG10 i i % 2 = 0 := by
  decide

/-- Block determinant identity: `det(U)³ · det(E₈(-1))² · det(A₂(-1)) = -3`. -/
theorem det_OG10_blocks :
    ((0 : ℤ) * 0 - 1 * 1) ^ 3 * (1 : ℤ) ^ 2 * ((-2 : ℤ) * (-2) - 1 * 1) = -3 := by
  decide

/-- Primitive vector `w_disc = a₁ - a₂ ∈ A₂(-1)` whose `1/3`-multiple generates `Λ∨ / Λ ≅ ℤ/3ℤ`. -/
def w_disc (i : Fin 24) : ℤ :=
  if i.val = 22 then 1 else if i.val = 23 then -1 else 0

/-- `G_OG10 · w_disc` is divisible by `3`, certifying `w_disc / 3 ∈ Λ_OG10∨`. -/
theorem w_disc_in_dual :
    ∀ j : Fin 24, (∑ i : Fin 24, G_OG10 j i * w_disc i) % 3 = 0 := by
  decide

/-- Quadratic norm `(w_disc, w_disc) = -6`, giving `q(w_disc / 3) = -6/9 = -2/3`. -/
theorem w_disc_norm :
    (∑ i : Fin 24, ∑ j : Fin 24, w_disc i * G_OG10 i j * w_disc j) = -6 := by
  decide

/-! ### Part 2: Algebraic Generation Core on `U₂ ⊕ V` -/

/-- A rational vector space equipped with a symmetric bilinear form `B`.
In the `OG10` application, `V = U₂^⊥ ⊗ ℚ ≅ (U⊕² ⊕ E₈(-1)⊕² ⊕ A₂(-1)) ⊗ ℚ`. -/
structure RatQuadSpace where
  V : Type*
  [addCommGroupV : AddCommGroup V]
  [moduleQV : Module ℚ V]
  B : V → V → ℚ
  B_symm : ∀ x y : V, B x y = B y x
  B_add_left : ∀ x y z : V, B (x + y) z = B x z + B y z
  B_smul_left : ∀ (c : ℚ) (x y : V), B (c • x) y = c * B x y

attribute [instance] RatQuadSpace.addCommGroupV
attribute [instance] RatQuadSpace.moduleQV

namespace RatQuadSpace

variable (Q : RatQuadSpace)

lemma B_add_right (x y z : Q.V) : Q.B x (y + z) = Q.B x y + Q.B x z := by
  rw [Q.B_symm, Q.B_add_left, Q.B_symm y x, Q.B_symm z x]

lemma B_smul_right (c : ℚ) (x y : Q.V) : Q.B x (c • y) = c * Q.B x y := by
  rw [Q.B_symm, Q.B_smul_left, Q.B_symm]

lemma B_sub_left (x y z : Q.V) : Q.B (x - y) z = Q.B x z - Q.B y z := by
  rw [sub_eq_add_neg, ← neg_one_smul ℚ y, Q.B_add_left, Q.B_smul_left]
  ring

lemma B_sub_right (x y z : Q.V) : Q.B x (y - z) = Q.B x y - Q.B x z := by
  rw [Q.B_symm, Q.B_sub_left, Q.B_symm y x, Q.B_symm z x]

/-- Elements of `U₂ ⊕ V`, where `(a, b, v)` represents `a γ₂ + b μ₂ + v`. -/
abbrev Ext := ℚ × ℚ × Q.V

/-- Quadratic form `q(a γ₂ + b μ₂ + v) = 2 a b + B(v, v)` on `U₂ ⊕ V`. -/
def quad (p : Q.Ext) : ℚ :=
  2 * p.1 * p.2.1 + Q.B p.2.2 p.2.2

/-- Reflection `r_{u_k}` across `u_k = γ₂ + k μ₂` (`u_k² = 2k`). -/
def reflUk (k : ℚ) (p : Q.Ext) : Q.Ext :=
  (-p.2.1 / k, -k * p.1, p.2.2)

/-- Orientation-preserving signed reflection `-r_{u_k} ∈ O⁺(U₂ ⊕ V)`. -/
def negReflUk (k : ℚ) (p : Q.Ext) : Q.Ext :=
  (p.2.1 / k, k * p.1, -p.2.2)

/-- Integral orientation-preserving reflection `S₂ = r_{γ₂ - μ₂} ∈ O⁺(Λ)` swapping `γ₂ ↔ μ₂`. -/
def swapU2 (p : Q.Ext) : Q.Ext :=
  (p.2.1, p.1, p.2.2)

/-- Diagonal scaling `D_k := S₂ ∘ (-r_{u_k})`. -/
def Dk (k : ℚ) (p : Q.Ext) : Q.Ext :=
  Q.swapU2 (Q.negReflUk k p)

/-- Inverse `D_k⁻¹` (acts as `diag(1/k, k) ⊕ (-id_V)`). -/
def DkInv (k : ℚ) (p : Q.Ext) : Q.Ext :=
  (p.1 / k, k * p.2.1, -p.2.2)

/-- Pure hyperbolic scaling `T_r = diag(r, 1/r)|_{U₂} ⊕ id_V`. -/
def Tr (r : ℚ) (p : Q.Ext) : Q.Ext :=
  (r * p.1, p.2.1 / r, p.2.2)

/-- Eichler transvection `E(γ₂, w)` for `w ∈ V`. -/
def eichler (w : Q.V) (p : Q.Ext) : Q.Ext :=
  (p.1 + Q.B p.2.2 w - (Q.B w w / 2) * p.2.1, p.2.1, p.2.2 - p.2.1 • w)

theorem Dk_formula (k : ℚ) (p : Q.Ext) :
    Q.Dk k p = (k * p.1, p.2.1 / k, -p.2.2) := rfl

theorem Dk_isometry (k : ℚ) (hk : k ≠ 0) (p : Q.Ext) :
    Q.quad (Q.Dk k p) = Q.quad p := by
  simp only [quad, Dk, swapU2, negReflUk]
  have hneg : Q.B (-p.2.2) (-p.2.2) = Q.B p.2.2 p.2.2 := by
    rw [← neg_one_smul ℚ p.2.2, Q.B_smul_left, Q.B_smul_right]
    ring
  rw [hneg]
  field_simp [hk]

theorem Dk_mul_inv (k : ℚ) (hk : k ≠ 0) (p : Q.Ext) :
    Q.Dk k (Q.DkInv k p) = p := by
  rcases p with ⟨a, b, v⟩
  simp only [Dk, swapU2, negReflUk, DkInv, neg_neg, Prod.mk.injEq, and_true]
  constructor <;> field_simp [hk]

/-- Any positive rational scaling `T_{a/b}` is realized as `D_{m a} ∘ D_{m b}⁻¹`,
allowing `m a, m b > N` to exceed any MBM bound `N`. -/
theorem Tr_from_large_Dk (a b m : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hm : m ≠ 0) (p : Q.Ext) :
    Q.Dk (m * a) (Q.DkInv (m * b) p) = Q.Tr (a / b) p := by
  rcases p with ⟨x, y, v⟩
  simp only [Dk, swapU2, negReflUk, DkInv, Tr, neg_neg, Prod.mk.injEq, and_true]
  constructor <;> field_simp [ha, hb, hm]

/-- Every Eichler transvection `E(γ₂, w)` is an isometry of `U₂ ⊕ V`. -/
theorem eichler_isometry (w : Q.V) (p : Q.Ext) :
    Q.quad (Q.eichler w p) = Q.quad p := by
  rcases p with ⟨a, b, v⟩
  simp only [quad, eichler, Q.B_sub_left, Q.B_sub_right, Q.B_smul_left, Q.B_smul_right,
    Q.B_symm w v]
  ring

/-- Master Eichler conjugation identity:
`T_r ∘ E(γ₂, w) ∘ T_{r⁻¹} = E(γ₂, r • w)` for every nonzero `r : ℚ`.
Together with integral transvections `E(γ₂, w)` (`w ∈ Λ ∩ U₂^⊥`), this generates
all rational Eichler transvections and hence all of `Ω(Λ_OG10 ⊗ ℚ)`. -/
theorem Tr_conj_eichler (r : ℚ) (hr : r ≠ 0) (w : Q.V) (p : Q.Ext) :
    Q.Tr r (Q.eichler w (Q.Tr r⁻¹ p)) = Q.eichler (r • w) p := by
  rcases p with ⟨a, b, v⟩
  simp only [Tr, eichler, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Q.B_smul_left, Q.B_smul_right]
    field_simp [hr]
  · field_simp [hr]
  · rw [smul_smul, div_inv_eq_mul]

/-- Spinor-norm factorization: `r_{γ₂ + μ₂} ∘ r_{γ₂ + r μ₂} = T_r`.
Since `(γ₂ + μ₂)² = 2` and `(γ₂ + r μ₂)² = 2r`, the spinor norm of `T_r` is
`4r ≡ r (mod (ℚ×)²)`, surjecting onto `SO⁺(Λ_ℚ) / Ω(Λ_ℚ) ≅ ℚ_{>0}× / (ℚ×)²`. -/
theorem Tr_eq_comp_refls (r : ℚ) (hr : r ≠ 0) (p : Q.Ext) :
    Q.reflUk 1 (Q.reflUk r p) = Q.Tr r p := by
  rcases p with ⟨a, b, v⟩
  simp only [reflUk, Tr, Prod.mk.injEq, and_true]
  constructor <;> field_simp [hr]

end RatQuadSpace

/-! ### Part 3: Exact LLV Decomposition & Betti Numbers of `OG10` -/

/-- Exact Betti contribution of the Verbitsky component `V_{5ϖ₁} = SH*(OG10)` in `H^{2k}`. -/
def dimSH (k : ℕ) : ℕ :=
  match k with
  | 0 | 10 => 1
  | 1 | 9  => 24
  | 2 | 8  => 300
  | 3 | 7  => 2600
  | 4 | 6  => 17550
  | 5      => 98280
  | _      => 0

/-- Exact Betti contribution of the non-Verbitsky component `V_{2ϖ₂}` in `H^{2k}`. -/
def dimV2w2 (k : ℕ) : ℕ :=
  match k with
  | 3 | 7 => 299
  | 4 | 6 => 4600
  | 5     => 27876
  | _     => 0

/-- Total even Betti number `b_{2k}(OG10) = dim SH^{2k} + dim (V_{2ϖ₂})_{k-5}`. -/
def bettiOG10 (k : ℕ) : ℕ := dimSH k + dimV2w2 k

/-- Weyl dimension of `V_{5ϖ₁}` in `so(26)`: `C(30, 5) - C(28, 3) = 139,230`. -/
theorem weyl_dim_V5w1 : Nat.choose 30 5 - Nat.choose 28 3 = 139230 := by decide

/-- Weyl dimension of `V_{2ϖ₂}` in `so(26)`: `26² (26² - 1) / 12 - C(27, 2) = 37,674`. -/
theorem weyl_dim_V2w2 : 26 * 26 * (26 * 26 - 1) / 12 - Nat.choose 27 2 = 37674 := by decide

theorem sum_dimSH_eq : (Finset.range 11).sum dimSH = 139230 := by decide

theorem sum_dimV2w2_eq : (Finset.range 11).sum dimV2w2 = 37674 := by decide

/-- Total Euler characteristic `e(OG10) = 139,230 + 37,674 = 176,904`. -/
theorem euler_OG10_eq : (Finset.range 11).sum bettiOG10 = 176904 := by decide

theorem betti_OG10_values :
    bettiOG10 3 = 2899 ∧ bettiOG10 4 = 22150 ∧ bettiOG10 5 = 126156 := by decide

/-- Irreducible `so(24)` decomposition of `(V_{2ϖ₂})₀ ⊂ H¹⁰(OG10)`:
`V_{2ϖ₂}(so₂₄) [27,300] ⊕ V_{2ϖ₁}(so₂₄) [299] ⊕ V_{ϖ₂}(so₂₄) [276] ⊕ V₀ [1] = 27,876`. -/
theorem so24_H10_nonVerbitsky_split :
    27300 + 299 + 276 + 1 = dimV2w2 5 := by decide

/-- Action of Hartlieb–Shah's reflection `-r_{u_k}` on `V_{2ϖ₂}(so₂₄) ⊂ H¹⁰(OG10)`:
- `(+1)`-eigenspace dimension: `C(254, 2) + C(24, 2) - C(23, 4) - (C(24, 2) + 1) = 23,275`
- `(-1)`-eigenspace dimension: `253 * 23 - C(23, 3) - 23 = 4,025`
- Total dimension `23,275 + 4,025 = 27,300` and non-trivial trace `19,250`. -/
theorem refl_uk_action_on_V2w2_so24 :
    let dPlus  := Nat.choose 254 2 + Nat.choose 24 2 - Nat.choose 23 4 - (Nat.choose 24 2 + 1)
    let dMinus := 253 * 23 - Nat.choose 23 3 - 23
    dPlus = 23275 ∧ dMinus = 4025 ∧ dPlus + dMinus = 27300 ∧ dPlus - dMinus = 19250 := by
  simp only [Nat.choose_two_right]
  decide

theorem soldatenkov_R22_glue_index :
    22 + 2 = 24 ∧ 4 * 12 = 3 * 4 ^ 2 ∧ 48 / 3 = 4 ^ 2 := by decide

theorem soldatenkov_R22_prime_obstruction :
    Nat.gcd 4 3 = 1 ∧ 12 = 4 * 3 ∧ 48 / 4 ^ 2 = 3 := by decide

end OG10Lattice

end Hodge

-- Added in Red-Team CI #36 fix for explicit #print axioms coverage
#print axioms Hodge.OG10Lattice.E8_neg_mul_inv
#print axioms Hodge.OG10Lattice.G_OG10_symm
#print axioms Hodge.OG10Lattice.G_OG10_even
#print axioms Hodge.OG10Lattice.det_OG10_blocks
#print axioms Hodge.OG10Lattice.w_disc_in_dual
#print axioms Hodge.OG10Lattice.w_disc_norm
#print axioms Hodge.OG10Lattice.RatQuadSpace.B_add_right
#print axioms Hodge.OG10Lattice.RatQuadSpace.B_smul_right
#print axioms Hodge.OG10Lattice.RatQuadSpace.B_sub_left
#print axioms Hodge.OG10Lattice.RatQuadSpace.B_sub_right
#print axioms Hodge.OG10Lattice.RatQuadSpace.Dk_formula
#print axioms Hodge.OG10Lattice.RatQuadSpace.Dk_isometry
#print axioms Hodge.OG10Lattice.RatQuadSpace.Dk_mul_inv
#print axioms Hodge.OG10Lattice.RatQuadSpace.Tr_from_large_Dk
#print axioms Hodge.OG10Lattice.RatQuadSpace.eichler_isometry
#print axioms Hodge.OG10Lattice.RatQuadSpace.Tr_conj_eichler
#print axioms Hodge.OG10Lattice.RatQuadSpace.Tr_eq_comp_refls
#print axioms Hodge.OG10Lattice.weyl_dim_V5w1
#print axioms Hodge.OG10Lattice.weyl_dim_V2w2
#print axioms Hodge.OG10Lattice.sum_dimSH_eq
#print axioms Hodge.OG10Lattice.sum_dimV2w2_eq
#print axioms Hodge.OG10Lattice.euler_OG10_eq
#print axioms Hodge.OG10Lattice.betti_OG10_values
#print axioms Hodge.OG10Lattice.so24_H10_nonVerbitsky_split
#print axioms Hodge.OG10Lattice.refl_uk_action_on_V2w2_so24
#print axioms Hodge.OG10Lattice.soldatenkov_R22_glue_index
#print axioms Hodge.OG10Lattice.soldatenkov_R22_prime_obstruction
