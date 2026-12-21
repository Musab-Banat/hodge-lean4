import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.Tactic

/-!
# LLVStructure — Elementary Algebraic Blueprint

Target toolchain: Lean 4.36.0 + Mathlib

Covers:
1. Special orthogonal Lie algebra dimension identity `so_dim_eq`.
2. LLV Lie algebra dimension decomposition and strict positivity for `b2 ≥ 3`.
3. Weil subspace dimension theorem (`dim_ℚ W_K = 2`) for rank-4 representations
   over an imaginary quadratic field `K`, plus Hodge-type parity checks.
-/

namespace LLVStructure

/-- Dimension of the special orthogonal Lie algebra `so(m)`. -/
def soDim (m : ℕ) : ℕ :=
  m * (m - 1) / 2

/-- Dimension of the Looijenga–Lunts–Verbitsky (LLV) Lie algebra `so(b2 + 2)`
for a compact hyper-Kähler manifold with second Betti number `b2`. -/
def llvDim (b2 : ℕ) : ℕ :=
  soDim (b2 + 2)

/-- Combinatorial dimension of the top exterior power `⋀^rankK_K V` viewed over `ℚ`,
where `degK = [K : ℚ]` and `rankK = dim_K V`. -/
def weilDim (degK rankK : ℕ) : ℕ :=
  degK * Nat.choose rankK rankK

/-! ### 1. Lie algebra dimension identity -/

/-- `m * (m - 1)` is divisible by `2` for every natural number `m`. -/
theorem two_dvd_mul_pred (m : ℕ) : 2 ∣ m * (m - 1) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by
      rw [Nat.add_sub_cancel]
      ring⟩

/-- Identity relating the `so(m)` dimension formula to the binomial coefficient `C(m, 2)`. -/
theorem so_dim_eq (m : ℕ) : m * (m - 1) / 2 = Nat.choose m 2 :=
  (Nat.choose_two_right m).symm

/-- Twice `soDim m` recovers `m * (m - 1)` exactly (no truncation loss). -/
theorem two_mul_soDim (m : ℕ) : 2 * soDim m = m * (m - 1) :=
  Nat.mul_div_cancel' (two_dvd_mul_pred m)

/-! ### 2. LLV dimension decomposition and positivity for `b2 ≥ 3` -/

/-- The LLV algebra dimension equals `C(b2 + 2, 2)`. -/
theorem llv_dim_eq_choose (b2 : ℕ) : llvDim b2 = Nat.choose (b2 + 2) 2 :=
  so_dim_eq (b2 + 2)

/-- `sl₂`-grading dimension identity:
`dim g(X) = dim so(b2) + b2 (Lefschetz) + b2 (dual Lefschetz) + 1 (grading element)`. -/
theorem llv_dim_eq_grading (b2 : ℕ) : llvDim b2 = soDim b2 + 2 * b2 + 1 := by
  cases b2 with
  | zero =>
    rfl
  | succ k =>
    have h1 : 2 * llvDim (k + 1) = (k + 3) * (k + 2) := by
      have h0 := two_mul_soDim (k + 1 + 2)
      have hsub : k + 1 + 2 - 1 = k + 2 := by omega
      have hadd : k + 1 + 2 = k + 3 := by omega
      rw [llvDim, h0, hsub, hadd]
    have h2 : 2 * soDim (k + 1) = (k + 1) * k := by
      have h0 := two_mul_soDim (k + 1)
      have hsub : k + 1 - 1 = k := by omega
      rw [h0, hsub]
    have hmul : (k + 3) * (k + 2) = (k + 1) * k + 4 * (k + 1) + 2 := by
      ring
    omega

/-- For any hyper-Kähler manifold with `b2 ≥ 3`, the LLV algebra has dimension at least `10`. -/
theorem llv_dim_ge_ten {b2 : ℕ} (h : b2 ≥ 3) : 10 ≤ llvDim b2 := by
  have h1 : 2 * llvDim b2 = (b2 + 2) * (b2 + 1) := by
    have h0 := two_mul_soDim (b2 + 2)
    have hsub : b2 + 2 - 1 = b2 + 1 := by omega
    rw [llvDim, h0, hsub]
  have h5 : 5 ≤ b2 + 2 := by omega
  have h4 : 4 ≤ b2 + 1 := by omega
  have hmul : 5 * 4 ≤ (b2 + 2) * (b2 + 1) := Nat.mul_le_mul h5 h4
  omega

/-- Strict positivity of the LLV algebra dimension when `b2 ≥ 3`. -/
theorem llv_dim_pos {b2 : ℕ} (h : b2 ≥ 3) : 0 < llvDim b2 := by
  have h10 := llv_dim_ge_ten h
  omega

/-! ### 3. Weil subspace dimension theorem and Hodge-type parity checks -/

/-- General combinatorial dimension of the Weil top exterior line `⋀^r_K V` over `ℚ`. -/
theorem weil_dim_eq_deg (degK rankK : ℕ) : weilDim degK rankK = degK := by
  unfold weilDim
  rw [Nat.choose_self, Nat.mul_one]

/-- For a quadratic field `K` (`[K : ℚ] = 2`) and a rank-4 representation,
the Weil subspace satisfies `dim_ℚ W_K = 2`. -/
theorem weil_dim_rank4 : weilDim 2 4 = 2 :=
  weil_dim_eq_deg 2 4

/-- Tower-law version of the Weil subspace dimension theorem:
if `[K : ℚ] = 2` and `dim_K W = 1`, then `dim_ℚ W = 2`. -/
theorem finrank_weil_subspace
    (K W : Type*)
    [Field K] [Algebra ℚ K] [Module.Finite ℚ K]
    [AddCommGroup W] [Module ℚ W] [Module K W]
    [IsScalarTower ℚ K W] [Module.Finite K W]
    (hK : Module.finrank ℚ K = 2)
    (hW : Module.finrank K W = 1) :
    Module.finrank ℚ W = 2 := by
  calc
    Module.finrank ℚ W = Module.finrank ℚ K * Module.finrank K W :=
      (Module.finrank_mul_finrank ℚ K W).symm
    _ = 2 * 1 := by rw [hK, hW]
    _ = 2 := rfl

/-- Every pure `(p, p)` Hodge class has even total weight `p + p`. -/
theorem hodge_weight_even (p : ℕ) : Even (p + p) :=
  ⟨p, rfl⟩

/-- Any symmetric Hodge type `(p, q)` with `p = q` has even total weight `p + q`. -/
theorem hodge_type_even_of_eq {p q : ℕ} (h : p = q) : Even (p + q) := by
  subst h
  exact ⟨p, rfl⟩

/-- In a rank-4 Weil representation (`r + s = 4`), signature components share the same parity. -/
theorem weil_signature_same_parity {r s : ℕ} (hrs : r + s = 4) : Even r ↔ Even s := by
  rw [Nat.even_iff, Nat.even_iff]
  omega

/-- Split Weil signature (`r + s = 4` and `r = s`) forces Hodge type `(2, 2)` with even weight. -/
theorem weil_hodge_type_two_two {r s : ℕ} (hrs : r + s = 4) (hsym : r = s) :
    r = 2 ∧ s = 2 ∧ Even (r + s) := by
  refine ⟨by omega, by omega, ?_⟩
  rw [hrs]
  exact ⟨2, rfl⟩

end LLVStructure

#print axioms LLVStructure.two_dvd_mul_pred
#print axioms LLVStructure.so_dim_eq
#print axioms LLVStructure.two_mul_soDim
#print axioms LLVStructure.llv_dim_eq_choose
#print axioms LLVStructure.llv_dim_eq_grading
#print axioms LLVStructure.llv_dim_ge_ten
#print axioms LLVStructure.llv_dim_pos
#print axioms LLVStructure.weil_dim_eq_deg
#print axioms LLVStructure.weil_dim_rank4
#print axioms LLVStructure.finrank_weil_subspace
#print axioms LLVStructure.hodge_weight_even
#print axioms LLVStructure.hodge_type_even_of_eq
#print axioms LLVStructure.weil_signature_same_parity
#print axioms LLVStructure.weil_hodge_type_two_two
