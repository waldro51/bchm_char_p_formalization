module
public import BCHM.Session3.RankSigns
import BCHM.Session2.ResolutionComposite
import BCHM.Session1.FrameRelations
import BCHM.Session1.RealDegree
import BCHM.Session1.CurveBounds
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! A rank-one test involving two line bundles with ample product.
The two relevant base points must be specialized simultaneously. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session3.Rank
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {π : X.S ⟶ W.S}

theorem positive (hx : IsNormal X.S) (hp : ProjectiveOver π) (hr : RankOne π)
    {H D : Divisor X} (hH : AmpleCartier π H) (hD : Cartier D)
    {C : Curve X} (hv : C.Vertical π) (hd : 0 < degree C D) : AmpleCartier π D := by
  have := isProper_of_isProjectiveMorphism _ hp.1
  have hh := realCartier hH.1
  have hA : Ample π H := ⟨0,fun _ => 1, fun _ => H,fun _ => ⟨one_pos,hH⟩,by simp⟩
  let t := degree C D / degree C H
  have hpos := ample_degree hx hH hv
  have ht : 0 < t := div_pos hd hpos
  apply Resolution.ample_cartier _ hD
  apply (ampleConeCriterion _ hp hx _ (realCartier hD)).mpr
  intro α hα hn
  have h₁ := (ampleConeCriterion _ hp hx H hh).mp hA α hα hn
  have he : α D = α (t • H) := by
    apply cone_eq (realCartier hD) (realSmul hh _) _ hα
    intro E he
    rw [degree_smul hx E hh,show t = degree C D / degree C H from rfl,
      div_mul_eq_mul_div,eq_div_iff hpos.ne']
    exact proportional hx hr D H hD hH.1 E C he hv
  have h0 : RCartier (0 : Divisor X) := by simpa using realSub hh hh
  have h₂ := cone_linear hx h0 hh t hα
  have hzero : α 0 = 0 := by
    have h := cone_linear hx h0 h0 1 hα
    simp only [one_smul,add_zero,one_mul] at h
    linarith
  rw [zero_add,hzero,zero_add] at h₂
  rw [he,h₂]
  exact mul_pos ht h₁

theorem ample_pair (hx : IsNormal X.S) (hp : ProjectiveOver π) (hr : RankOne π)
    {H D : Divisor X} (hH : AmpleCartier π H) (hD : Cartier D) :
    AmpleCartier π D ∨ AmpleCartier π (H + -D) := by
  have ⟨L,hl,hn,_⟩ := hr
  rw [NumEq,sub_zero] at hn
  obtain ⟨C,hv,_⟩ := not_forall.mp (fun h => hn ⟨hl,h⟩) |>.imp fun _ h => not_imp.mp h
  rcases lt_or_ge 0 (degree C D) with h|h
  · exact Or.inl (positive hx hp hr hH hD hv h)
  apply Or.inr
  apply positive hx hp hr hH (cartier_add hH.1 (cartier_neg hD)) hv
  have hd := linearDegree hx C H D (-1) (realCartier hH.1) (realCartier hD)
  rw [neg_one_smul,neg_one_mul] at hd
  rw [hd]
  exact add_pos_of_pos_of_nonneg (ample_degree hx hH hv) (neg_nonneg.mpr h)

theorem no_mixed_of_pair (hx : IsNormal X.S) (H : Divisor X)
    (h : ∀ D : Divisor X, Cartier D → AmpleCartier π D ∨ AmpleCartier π (H + -D))
    (hh : Cartier H) : ¬Mixed π := by
  rintro ⟨D,C,E,hD,hc,he,h₁,h₂⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (degree C H / degree C D))
  have hpos := lt_of_le_of_lt (le_max_left _ _) hn
  have hlt := (div_lt_iff₀ h₁).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  obtain ⟨_,hr⟩ := restrictCartier_exists hx C.f hD
  have hd := (restrict_int hr (n : ℤ)).1
  rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast] at hd
  rcases h _ hd with h'|h'
  · have hp := ample_degree hx h' he
    rw [degree_smul hx E (realCartier hD)] at hp
    exact hp.not_ge (mul_neg_of_pos_of_neg hpos h₂).le
  have hp := ample_degree hx h' hc
  rw [← neg_smul,linearDegree hx C H D _ (realCartier hh) (realCartier hD)] at hp
  linarith

/-- On a Jacobson base, two open subsets covering whole closed fibres
in the alternative also cover whole fibres in the alternative. -/
theorem all_fibres {T V : Scheme.{u}} (f : V ⟶ T) [JacobsonSpace T]
    [LocallyOfFiniteType f] (A B : Set V) (ha : IsOpen A) (hb : IsOpen B)
    (h : ∀ t : T, IsClosed ({t} : Set T) → f ⁻¹' {t} ⊆ A ∨ f ⁻¹' {t} ⊆ B)
    (t : T) : f ⁻¹' {t} ⊆ A ∨ f ⁻¹' {t} ⊆ B := by
  by_contra! hn
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hn.1
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hn.2
  obtain ⟨z,hz,hz'⟩ := Scheme.Pullback.exists_preimage_pullback x y
    ((show f x = t from hx).trans (show f y = t from hy).symm)
  let a := pullback.fst f f
  let b := pullback.snd f f
  have := LocallyOfFiniteType.jacobsonSpace (a ≫ f)
  obtain ⟨u,hu,hcl⟩ := nonempty_inter_closedPoints (Set.singleton_nonempty z).closure
    isClosed_closure.isLocallyClosed
  have hs := specializes_iff_mem_closure.mpr hu
  rcases h _ ((a ≫ f).closedPoints_subset_preimage_closedPoints hcl) with hl|hr
  · have hm : a u ∈ A := hl rfl
    exact hx' (hz ▸ (hs.map a.continuous).mem_open ha hm)
  have he : f (b u) = (a ≫ f) u := by
    rw [← Scheme.Hom.comp_apply, ← pullback.condition]
  exact hy' (hz' ▸ (hs.map b.continuous).mem_open hb (hr he))

end BCHM.Session3.Rank
end
