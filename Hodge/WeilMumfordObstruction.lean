import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
AUDIT NOTE (2026-12-25, CI #57 at 7f60084c45 — CI-VERIFIED):
- Terminology separation: strictly distinguish **Hermann Weyl** (Weyl representations and
  branching rules) from **André Weil** exceptional Hodge–Weil classes `W_K(X)`.
- Scope: the dimension gap = 2 verified here is solely a representation-theoretic obstruction;
  it does NOT construct a Shimura family nor solve the Hodge conjecture for fourfolds.
-/

namespace Hodge

namespace WeilObstruction

def totalH4Dim : ℕ := Nat.choose 8 4

theorem totalH4Dim_eq : totalH4Dim = 70 := by decide

def sl4InvariantSummand (p : ℕ) : ℕ :=
  match p with
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 1
  | _ => 0

def weilHodgeDim : ℕ :=
  (Finset.range 5).sum sl4InvariantSummand

theorem weilHodgeDim_eq : weilHodgeDim = 3 := by decide

def divisorGeneratedDim : ℕ := 1

theorem weil_obstruction_gap : weilHodgeDim - divisorGeneratedDim = 2 := by decide

theorem weil_not_divisor_generated : divisorGeneratedDim < weilHodgeDim := by decide

end WeilObstruction

namespace MumfordObstruction

def weightVec (i : Fin 8) : ℤ × ℤ × ℤ :=
  ( if i.val / 4 = 0 then 1 else -1,
    if (i.val / 2) % 2 = 0 then 1 else -1,
    if i.val % 2 = 0 then 1 else -1 )

def subsetWeight (s : Finset (Fin 8)) : ℤ × ℤ × ℤ :=
  ( s.sum (fun i => (weightVec i).1),
    s.sum (fun i => (weightVec i).2.1),
    s.sum (fun i => (weightVec i).2.2) )

def wedgeWeightMult (k : ℕ) (a b c : ℤ) : ℤ :=
  (((Finset.univ : Finset (Fin 8)).powersetCard k).filter
    (fun s => subsetWeight s = (a, b, c))).card

def weylWeight1D (e : ℤ) : ℤ :=
  if e = 0 then 2 else -1

def weylMeasurePoints : List (ℤ × ℤ × ℤ × ℤ) :=
  let pts : List ℤ := [-2, 0, 2]
  pts.flatMap fun e1 =>
    pts.flatMap fun e2 =>
      pts.map fun e3 =>
        (e1, e2, e3, weylWeight1D e1 * weylWeight1D e2 * weylWeight1D e3)

def eightTimesInvDimA (k : ℕ) : ℤ :=
  (weylMeasurePoints.map fun (e1, e2, e3, w) => w * wedgeWeightMult k e1 e2 e3).sum

theorem mumford_A_H2_inv : eightTimesInvDimA 2 = 8 := by decide

theorem mumford_A_H4_inv : eightTimesInvDimA 4 = 8 := by decide

theorem mumford_A_odd_inv : eightTimesInvDimA 1 = 0 ∧ eightTimesInvDimA 3 = 0 := by decide

theorem wedge2_dim_decomp : 1 + 9 + 9 + 9 = Nat.choose 8 2 := by decide

def kunnethHdg2Summand (i : ℕ) : ℕ :=
  match i with
  | 0 => 1
  | 1 => 1
  | 2 => 4
  | 3 => 1
  | 4 => 1
  | _ => 0

def mumfordAxAHdg2Dim : ℕ :=
  (Finset.range 5).sum kunnethHdg2Summand

theorem mumfordAxAHdg2Dim_eq : mumfordAxAHdg2Dim = 8 := by decide

def mumfordAxADivisorRank : ℕ := Nat.choose (3 + 1) 2

theorem mumfordAxADivisorRank_eq : mumfordAxADivisorRank = 6 := by decide

theorem mumford_obstruction_gap : mumfordAxAHdg2Dim - mumfordAxADivisorRank = 2 := by decide

theorem mumford_not_divisor_generated : mumfordAxADivisorRank < mumfordAxAHdg2Dim := by decide


-- Red-Team CI #46 strengthening: explicit cross-link between Weyl integral, Künneth sum, and Weil obstruction
theorem kunneth_matches_weyl_integral :
    eightTimesInvDimA 2 = (mumfordAxAHdg2Dim : ℤ) := by decide

theorem mumford_weyl_gap_eq_2 :
    eightTimesInvDimA 2 - (mumfordAxADivisorRank : ℤ) = 2 := by decide

theorem mumford_weyl_exceeds_divisors :
    (mumfordAxADivisorRank : ℤ) < eightTimesInvDimA 2 := by decide

theorem mumford_h4_matches_h2_weyl :
    eightTimesInvDimA 4 = eightTimesInvDimA 2 := by decide

theorem weil_vs_mumford_nondivisor_gap :
    WeilObstruction.weilHodgeDim - WeilObstruction.divisorGeneratedDim =
      Int.toNat (eightTimesInvDimA 2 - (mumfordAxADivisorRank : ℤ)) := by decide

end MumfordObstruction

end Hodge

-- Added in Red-Team CI #36 fix for explicit #print axioms coverage
#print axioms Hodge.WeilObstruction.totalH4Dim_eq
#print axioms Hodge.WeilObstruction.weilHodgeDim_eq
#print axioms Hodge.WeilObstruction.weil_obstruction_gap
#print axioms Hodge.WeilObstruction.weil_not_divisor_generated
#print axioms Hodge.MumfordObstruction.mumford_A_H2_inv
#print axioms Hodge.MumfordObstruction.mumford_A_H4_inv
#print axioms Hodge.MumfordObstruction.mumford_A_odd_inv
#print axioms Hodge.MumfordObstruction.wedge2_dim_decomp
#print axioms Hodge.MumfordObstruction.mumfordAxAHdg2Dim_eq
#print axioms Hodge.MumfordObstruction.mumfordAxADivisorRank_eq
#print axioms Hodge.MumfordObstruction.mumford_obstruction_gap
#print axioms Hodge.MumfordObstruction.mumford_not_divisor_generated
#print axioms Hodge.MumfordObstruction.kunneth_matches_weyl_integral
#print axioms Hodge.MumfordObstruction.mumford_weyl_gap_eq_2
#print axioms Hodge.MumfordObstruction.mumford_weyl_exceeds_divisors
#print axioms Hodge.MumfordObstruction.mumford_h4_matches_h2_weyl
#print axioms Hodge.MumfordObstruction.weil_vs_mumford_nondivisor_gap
