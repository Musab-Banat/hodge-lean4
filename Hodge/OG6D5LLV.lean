/-
  OG6D5LLV.lean
  STATUS: CI-VERIFIED on Lean 4.36.0 (CI #59 @ 8f60f4573b; standard axioms only).


  Pure Lean 4.36.0 core arithmetic blueprint for O'Grady's 6-dimensional
  hyper-Kähler manifold OG_6 under the Looijenga-Lunts-Verbitsky (LLV)
  Lie algebra D_5 = so(10).

  Reference:
    Green, Kim, Laza, Robles (GKLR), arXiv:1906.03432v4, eq. 1.5:
      H*(OG_6, Q) ≅ V_(3,0,0,0,0) ⊕ V_(1,1,1,0,0) ⊕ 135 V_(1,0,0,0,0) ⊕ 240 V_(0,0,0,0,0)

  Constraints satisfied:
    - Zero external imports (pure Lean 4 core only)
    - Uses only core tactics: rfl, decide, omega
    - Explicit #print axioms checks after `end OG6D5LLV`
-/

namespace OG6D5LLV

/-! ## Lie algebra dimension: D_5 = so(10) -/

/-- Dimension of the Lie algebra so(n) is n * (n - 1) / 2. -/
def dimSO (n : Nat) : Nat := n * (n - 1) / 2

theorem dim_so10 : dimSO 10 = 45 := by rfl

/-! ## Betti numbers of OG_6 (k = 0 .. 12) -/

/-- Betti numbers [b_0, b_1, ..., b_12] of OG_6. -/
def bettiList : List Nat :=
  [1, 0, 8, 0, 199, 0, 1504, 0, 199, 0, 8, 0, 1]

/-- Indexed Betti number function for OG_6. -/
def betti : Nat → Nat
  | 0  => 1
  | 1  => 0
  | 2  => 8
  | 3  => 0
  | 4  => 199
  | 5  => 0
  | 6  => 1504
  | 7  => 0
  | 8  => 199
  | 9  => 0
  | 10 => 8
  | 11 => 0
  | 12 => 1
  | _  => 0

/-- Pure core list summation to avoid external typeclass dependencies. -/
def sumNat : List Nat → Nat
  | []      => 0
  | x :: xs => x + sumNat xs

/-- Alternating sum (topological Euler characteristic) from index k. -/
def eulerFrom : Nat → List Nat → Int
  | _, []      => 0
  | k, x :: xs =>
    let term : Int := if k % 2 = 0 then (x : Int) else -(x : Int)
    term + eulerFrom (k + 1) xs

/-- Topological Euler characteristic χ(OG_6). -/
def eulerChar : Int := eulerFrom 0 bettiList

theorem bettiList_length : bettiList.length = 13 := by decide

theorem bettiList_matches_fn : ∀ k : Fin 13, bettiList[k.val]? = some (betti k.val) := by
  decide

theorem odd_betti_zero : ∀ k : Fin 13, k.val % 2 = 1 → betti k.val = 0 := by
  decide

theorem total_betti_sum : sumNat bettiList = 1920 := by rfl

theorem euler_char_eq_1920 : eulerChar = 1920 := by rfl

theorem erroneous_192_ne_1920 : (192 : Nat) ≠ 1920 := by omega

theorem total_betti_sum_ne_192 : sumNat bettiList ≠ 192 := by decide

/-! ## Poincaré duality: b_k = b_(12 - k) -/

theorem poincare_duality : ∀ k : Fin 13, betti k.val = betti (12 - k.val) := by
  decide

theorem poincare_duality_0_12 : betti 0 = betti 12 := by rfl
theorem poincare_duality_1_11 : betti 1 = betti 11 := by rfl
theorem poincare_duality_2_10 : betti 2 = betti 10 := by rfl
theorem poincare_duality_3_9  : betti 3 = betti 9  := by rfl
theorem poincare_duality_4_8  : betti 4 = betti 8  := by rfl
theorem poincare_duality_5_7  : betti 5 = betti 7  := by rfl
theorem poincare_duality_6_6  : betti 6 = betti 6  := by rfl

/-! ## Exact LLV decomposition under D_5 = so(10) (GKLR arXiv:1906.03432v4 eq. 1.5) -/

def dimV_3_0_0_0_0 : Nat := 210
def dimV_1_1_1_0_0 : Nat := 120
def dimV_1_0_0_0_0 : Nat := 10
def dimV_0_0_0_0_0 : Nat := 1

def multV_1_0_0_0_0 : Nat := 135
def multV_0_0_0_0_0 : Nat := 240

/-- Total dimension of the GKLR LLV decomposition of H*(OG_6, Q). -/
def llvTotalDim : Nat :=
  dimV_3_0_0_0_0
    + dimV_1_1_1_0_0
    + multV_1_0_0_0_0 * dimV_1_0_0_0_0
    + multV_0_0_0_0_0 * dimV_0_0_0_0_0

theorem llv_dim_expansion :
    210 + 120 + 135 * 10 + 240 * 1 = 1920 := by omega

theorem llv_total_dim_eq_1920 : llvTotalDim = 1920 := by rfl

theorem llv_total_dim_eq_betti_sum : llvTotalDim = sumNat bettiList := by rfl

theorem llv_total_dim_eq_euler : (llvTotalDim : Int) = eulerChar := by rfl

/-! ## Refutation of the tentative candidate decomposition -/

def tentativeCandidateDim : Nat := 210 + 126 + 126 + 135 * 1

theorem tentative_sum_eq_597 : 210 + 126 + 126 + 135 * 1 = 597 := by omega

theorem tentative_deficit_eq_1323 : 597 + 1323 = 1920 := by omega

theorem tentative_ne_1920 : tentativeCandidateDim ≠ 1920 := by decide

theorem tentative_ne_llv : tentativeCandidateDim ≠ llvTotalDim := by decide

/-! ## Key Hodge numbers and row-sum checks -/

def h2_0 : Nat := 1
def h1_1 : Nat := 6
def h0_2 : Nat := 1

def h4_0 : Nat := 1
def h3_1 : Nat := 12
def h2_2 : Nat := 173
def h1_3 : Nat := 12
def h0_4 : Nat := 1

def h6_0 : Nat := 1
def h5_1 : Nat := 6
def h4_2 : Nat := 173
def h3_3 : Nat := 1144
def h2_4 : Nat := 173
def h1_5 : Nat := 6
def h0_6 : Nat := 1

theorem b2_hodge_sum :
    h2_0 + h1_1 + h0_2 = 8 := by rfl

theorem b2_hodge_eq_betti :
    h2_0 + h1_1 + h0_2 = betti 2 := by rfl

theorem b4_hodge_sum :
    h4_0 + h3_1 + h2_2 + h1_3 + h0_4 = 199 := by rfl

theorem b4_hodge_eq_betti :
    h4_0 + h3_1 + h2_2 + h1_3 + h0_4 = betti 4 := by rfl

theorem b6_hodge_sum :
    h6_0 + h5_1 + h4_2 + h3_3 + h4_2 + h5_1 + h6_0 = 1504 := by rfl

theorem b6_hodge_eq_betti :
    h6_0 + h5_1 + h4_2 + h3_3 + h2_4 + h1_5 + h0_6 = betti 6 := by rfl

/-- Note: using h^{3,1} = 12 in place of h^{5,1} = 6 overcounts b_6 by 12 (1516 ≠ 1504). -/
theorem b6_wrong_h51_check :
    1 + 12 + 173 + 1144 + 173 + 12 + 1 = 1516 := by omega

theorem b6_wrong_h51_ne_betti :
    1 + 12 + 173 + 1144 + 173 + 12 + 1 ≠ betti 6 := by decide

end OG6D5LLV

#print axioms OG6D5LLV.dim_so10
#print axioms OG6D5LLV.bettiList_length
#print axioms OG6D5LLV.bettiList_matches_fn
#print axioms OG6D5LLV.odd_betti_zero
#print axioms OG6D5LLV.total_betti_sum
#print axioms OG6D5LLV.euler_char_eq_1920
#print axioms OG6D5LLV.erroneous_192_ne_1920
#print axioms OG6D5LLV.total_betti_sum_ne_192
#print axioms OG6D5LLV.poincare_duality
#print axioms OG6D5LLV.llv_dim_expansion
#print axioms OG6D5LLV.llv_total_dim_eq_1920
#print axioms OG6D5LLV.llv_total_dim_eq_betti_sum
#print axioms OG6D5LLV.llv_total_dim_eq_euler
#print axioms OG6D5LLV.tentative_sum_eq_597
#print axioms OG6D5LLV.tentative_deficit_eq_1323
#print axioms OG6D5LLV.tentative_ne_1920
#print axioms OG6D5LLV.tentative_ne_llv
#print axioms OG6D5LLV.b2_hodge_eq_betti
#print axioms OG6D5LLV.b4_hodge_sum
#print axioms OG6D5LLV.b4_hodge_eq_betti
#print axioms OG6D5LLV.b6_hodge_sum
#print axioms OG6D5LLV.b6_hodge_eq_betti
#print axioms OG6D5LLV.b6_wrong_h51_check
#print axioms OG6D5LLV.b6_wrong_h51_ne_betti

-- Added in Wave 23 for 100% #print axioms coverage:
#print axioms OG6D5LLV.poincare_duality_0_12
#print axioms OG6D5LLV.poincare_duality_1_11
#print axioms OG6D5LLV.poincare_duality_2_10
#print axioms OG6D5LLV.poincare_duality_3_9
#print axioms OG6D5LLV.poincare_duality_4_8
#print axioms OG6D5LLV.poincare_duality_5_7
#print axioms OG6D5LLV.poincare_duality_6_6
#print axioms OG6D5LLV.b2_hodge_sum
