module

public import BCHM.Session5.DimCurve
public import BCHM.Session3.RankCoordinate
public import BCHM.Session3.RankAlternative
import BCHM.Session5.FibreIndex
import BCHM.Session1.ProjectiveAmple
import BCHM.Session1.CurveBounds

/-! A line bundle on a normal variety has positive degree on a curve
exactly when its pullback to the parametrizing curve is ample. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open Stacks.Ample Stacks.RelativeAmple Stacks.RelativeVeryAmple
open Stacks.AmpleLocallyClosed (pullbackModule)
open scoped Classical
universe u
namespace BCHM.Session3.Rank
open Foundations.Rational Session1 Dimension.CurveTheory
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}

theorem curve_rank (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) : RankOne (U := point k) X.toSpec := by
  have hπ : ProjectiveOver (U := point k) X.toSpec := ⟨hp,Category.comp_id _⟩
  refine rank hx hπ ⟨asCurve hp hd hx,fun _ _ => Subsingleton.elim (α := PrimeSpectrum k) _ _⟩
    (proportional_of_no_mixed hx ?_)
  rintro ⟨D,C,E,hD,_,_,h₁,h₂⟩
  obtain ⟨r,hr,hc⟩ := NR.FibreIndex.compare hx hp hd C (realCartier hD)
  obtain ⟨t,ht,he⟩ := NR.FibreIndex.compare hx hp hd E (realCartier hD)
  rw [hc] at h₁
  rw [he] at h₂
  exact h₂.not_ge (mul_nonneg (Nat.cast_nonneg _)
    (pos_of_mul_pos_right h₁ (Nat.cast_nonneg _)).le)

set_option maxHeartbeats 600000 in
theorem curve_test (hx : IsNormal X.S) (C : Curve X)
    {D : Divisor X} (hd : Cartier D) {M : X.S.Modules} [IsInvertibleModule X.S M]
    (e : M ≅ sheaf hx D) :
    IsRelativelyAmple C.T.toSpec (pullbackModule C.f M) ↔ 0 < degree C D := by
  have hπ : ProjectiveOver (U := point k) C.T.toSpec := ⟨C.proper,Category.comp_id _⟩
  let B := asCurve C.proper C.dim C.normal
  have hv : B.Vertical (U := point k) C.T.toSpec := fun _ _ => Subsingleton.elim (α := PrimeSpectrum k) _ _
  obtain ⟨G,hg,⟨i⟩⟩ := represents_pull hx C.normal C.f hd
  have := inv_sheaf C.normal hg.2.1
  have j : pullbackModule C.f M ≅ sheaf C.normal G :=
    (Scheme.Modules.pullback C.f).mapIso e ≪≫ i
  have he : degree C D = degree B G :=
    (degree_cartier hx C hg).trans
      (degree_cartier C.normal B (identityRestriction _ hg.2.1)).symm
  rw [he,isRelativelyAmple_congr _ _ _ j]
  refine (relatively_ample C.normal _ hπ hg.2.1).trans ?_
  obtain ⟨H,hh,_⟩ := effectiveAmple C.normal hπ
  exact ⟨fun h => ample_degree C.normal h hv,
    positive C.normal hπ (curve_rank C.normal C.proper C.dim) hh hg.2.1 hv⟩

end BCHM.Session3.Rank
end
