/-
  STATUS: CI-VERIFIED on Lean 4.36.0 (CI #59 @ 8f60f4573b; standard axioms only).

  Blueprint module: K3Hilb4BettiLLV.lean
  Target: Lean 4.36.0 (pure core — zero imports, zero Mathlib)

  Wave-3 exact arithmetic identities for Hilb^4(K3) (K3^[4]):
    - Complex dimension: 8 (real dimension 8, hyperkähler 4-fold)
    - Second Betti number: b_2(K3^[4]) = 23
    - LLV Lie algebra: so(b_2 + 2) = so(25) (type B_12, rank 12)
    - Standard representation dimension: d = 25

  LLV irreducible summands (total cohomology H^*(K3^[4], C)):
    - V_(4)   = Sym^4_0(C^25)        : dim = 20150  (Verbitsky component)
    - V_(2,1) = S_{(2,1),0}(C^25)    : dim = 5175
    - V_(2)   = Sym^2_0(C^25)        : dim = 324
    - V_(0)   = C (trivial)          : dim = 1
    - Total Betti sum b_*(K3^[4])    : 20150 + 5175 + 324 + 1 = 25650
-/

namespace K3Hilb4BettiLLV

/-- Complex dimension parameter `d = b_2 + 2 = 25` for `so(25)` (type `B_12`, rank 12). -/
def dimV : Nat := 25

/-- Rank of `so(25)` = `B_12`. -/
def rankSO25 : Nat := 12

/-- Second Betti number `b_2(K3^[4]) = 23`. -/
def b2 : Nat := 23

/-- LLV summand dimensions for `H^*(K3^[4], C)` as `so(25)`-representations. -/
def dimV4 : Nat := 20150
def dimV21 : Nat := 5175
def dimV2 : Nat := 324
def dimV0 : Nat := 1

/-- Verified total Betti number `b_*(K3^[4]) = χ_top(K3^[4]) = 25650`. -/
def totalBetti : Nat := 25650

/--
  Closed-form `Nat` dimension formulas for traceless symmetric powers `Sym^k_0(C^d)`
  and the traceless hook representation `V_(2,1)` of `so(d)`.
-/
def sym2 (d : Nat) : Nat :=
  d * (d + 1) / 2

def sym4 (d : Nat) : Nat :=
  d * (d + 1) * (d + 2) * (d + 3) / 24

def dimSym2Traceless (d : Nat) : Nat :=
  sym2 d - 1

def dimSym4Traceless (d : Nat) : Nat :=
  sym4 d - sym2 d

def dimHook21Traceless (d : Nat) : Nat :=
  d * (d - 2) * (d + 2) / 3

/-- Basic consistency of `so(25)` parameters: `dimV = b2 + 2` and `dimV = 2 * rankSO25 + 1`. -/
theorem so25_params : dimV = b2 + 2 ∧ dimV = 2 * rankSO25 + 1 := by
  decide

/-- `Sym^0_0(C^25)` trivial representation dimension. -/
theorem dim_V0_eq : dimV0 = 1 := by
  rfl

/-- `Sym^2_0(C^25)` dimension formula: `C(26, 2) - 1 = 325 - 1 = 324`. -/
theorem dim_V2_eq_sym2_traceless : dimSym2Traceless dimV = dimV2 := by
  rfl

/-- `Sym^4_0(C^25)` (Verbitsky component) dimension formula: `C(28, 4) - C(26, 2) = 20475 - 325 = 20150`. -/
theorem dim_V4_eq_sym4_traceless : dimSym4Traceless dimV = dimV4 := by
  rfl

/-- Exact `so(25)` hook representation `V_(2,1)` dimension: `25 * 23 * 27 / 3 = 5175`. -/
theorem dim_V21_eq_hook : dimHook21Traceless dimV = dimV21 := by
  rfl

/-- Total Betti sum from the four LLV irreducible summands: `20150 + 5175 + 324 + 1 = 25650`. -/
theorem llv_betti_sum : dimV4 + dimV21 + dimV2 + dimV0 = totalBetti := by
  rfl

/-- End-to-end formula identity matching the sum of `so(25)` representation dimensions to `b_*(K3^[4])`. -/
theorem so25_llv_total_eq_betti :
    dimSym4Traceless dimV + dimHook21Traceless dimV + dimSym2Traceless dimV + 1 = totalBetti := by
  rfl

/-- Component sanity check: `sym4 25 = 20475` and `sym2 25 = 325`, so `20475 - 325 = 20150`. -/
theorem verbitsky_components : sym4 dimV = 20475 ∧ sym2 dimV = 325 ∧ sym4 dimV - sym2 dimV = 20150 := by
  decide

/-! ### Explicit axiom audits for every exported theorem -/

#print axioms so25_params
#print axioms dim_V0_eq
#print axioms dim_V2_eq_sym2_traceless
#print axioms dim_V4_eq_sym4_traceless
#print axioms dim_V21_eq_hook
#print axioms llv_betti_sum
#print axioms so25_llv_total_eq_betti
#print axioms verbitsky_components

end K3Hilb4BettiLLV
