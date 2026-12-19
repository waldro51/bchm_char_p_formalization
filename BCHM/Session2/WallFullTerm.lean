module

public import BCHM.Session2.WallScale
public import BCHM.Session2.WallPrevious
import BCHM.Session1.FrameRelations
import BCHM.Session2.PencilTranscendence
import Mathlib.Tactic.Abel
import BCHM.Comparison
import BCHM.Session2.BundlePositive
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.InitialForm
import BCHM.Session2.Joint
import BCHM.Session2.LocalOrders
import BCHM.Session2.PencilTerm
import BCHM.Session2.LatticeDivisor
import BCHM.Session2.Residues
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! A Laurent expansion with the exponents bounded on both sides by the adjacent labels. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Joint
open Primitive Cuts
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {r : ℕ} {F : Fan r} {o : Fin r} {R : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p o} {ν : Normalization (R.E o.castSucc) Y}

namespace Coordinates
variable (L : Coordinates G T ν) {l m n : ℤ}

theorem fullTerm {s : G.G.F} {z : ℤ} (hz : -n ≤ z) (hz' : z ≤ m)
    (hs : s ∈ Sections (l • G.H + z • twist G F o)) :
    L.U.ι s * L.U.ζ^z ∈ Sections (l • L.H + m • L.U.Zᵢ.divisor + n • L.U.Z₀.divisor) := by
  intro x
  obtain ⟨N,hn,hζ⟩ := L.U.divisor
  have h := L.U.pullLocal G.normal (L.U.sumRest (restrictionInt L.pol l) (restrictionInt hn z))
    (y := x) (hs _)
  have h' : Local (m • L.U.Zᵢ.divisor + n • L.U.Z₀.divisor - z • N) x (L.U.ζ^z) := by
    refine .inr fun Q _ => ?_
    have he := hζ.2 Q
    simp only [Finsupp.add_apply,Finsupp.sub_apply] at he
    simp only [ord,Scheme.ord_zpow,Int.cast_mul,Finsupp.sub_apply,Finsupp.add_apply,
      Finsupp.smul_apply,zsmul_eq_mul]
    unfold ord at he
    rw [← he]
    have hs₀ : 0 ≤ L.U.Z₀.divisor Q := by simp [Prime.divisor,Finsupp.single_apply];split <;> simp
    have hsᵢ : 0 ≤ L.U.Zᵢ.divisor Q := by simp [Prime.divisor,Finsupp.single_apply];split <;> simp
    have h₁ : (0:ℝ) ≤ m-(z:ℝ) := by exact_mod_cast sub_nonneg.mpr hz'
    have h₂ : (0:ℝ) ≤ n+(z:ℝ) := by exact_mod_cast (show (0:ℤ) ≤ n+z by omega)
    linarith [mul_nonneg h₁ hsᵢ,mul_nonneg h₂ hs₀]
  convert localMul h h' using 1
  abel

def Laurent (l m n : ℤ) (f : R.Y.F) : Prop :=
  ∃ s, RestrictsFunction ν.ι f s ∧ L.e s ∈
    Sections (l • L.H + m • L.U.Zᵢ.divisor + n • L.U.Z₀.divisor)

theorem laurentZero : L.Laurent l m n 0 :=
  ⟨0,⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩,fun _ => .inl (map_zero _)⟩

theorem laurentSum {ι : Type*} (s : Finset ι) {v : ι → R.Y.F}
    (h : ∀ i, L.Laurent l m n (v i)) : L.Laurent l m n (∑ i ∈ s, v i) := by
  choose w hw hl using h
  refine ⟨_,PencilExpansion.restrictSum s hw,fun x => ?_⟩
  rw [map_sum]
  exact localSum L.U.normal s _ (fun i => hl i x)

end Coordinates
end BCHM.Comparison.WallChart.Joint
end
