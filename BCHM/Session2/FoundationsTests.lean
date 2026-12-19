module

public import BCHM.Numerical
import BCHM.Session1.BBRestriction
public import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.FunctionFieldMap
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! Compare vertical degrees with those on a projective compactification.
The restriction and finite-cover calculations specialize the frame
arguments of Session5.DesRestriction and MovCovers. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Foundations
open BCHM.Session1
variable {k : Type u} [Field k] {X Y W V : Variety k}

private theorem fieldHomAt {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.IsFinite f]
    (x : X) (y : Y) (h : f x = y) :
    ∃ e : Y.presheaf.stalk y →+* X.presheaf.stalk x, e.QuasiFinite ∧
      X.fromSpecStalk x ≫ f = Spec.map (CommRingCat.ofHom e) ≫ Y.fromSpecStalk y := by
  subst y
  exact ⟨(f.stalkMap x).hom, f.quasiFiniteAt x, (Scheme.SpecMap_stalkMap_fromSpecStalk f).symm⟩

theorem coverDegree {T R : Variety k} (f : R.S ⟶ T.S) [AlgebraicGeometry.IsFinite f]
    (hf : Function.Surjective f) : ∃ (d : ℕ) (e : T.F →+* R.F), 0 < d ∧
      R.S.fromSpecStalk (genericPoint R.S) ≫ f =
        Spec.map (CommRingCat.ofHom e) ≫ T.S.fromSpecStalk (genericPoint T.S) ∧
      (letI := e.toAlgebra; Module.finrank T.F R.F = d) := by
  have hη : f (genericPoint R.S) = genericPoint T.S := by
    obtain ⟨x,hx⟩ := hf (genericPoint T.S)
    exact ((show f (genericPoint R.S) ⤳ genericPoint T.S from
      hx ▸ (genericPoint_specializes x).map f.continuous).antisymm (genericPoint_specializes _)).eq
  obtain ⟨e,he,h⟩ := fieldHomAt f _ _ hη
  let := e.toAlgebra
  have : Algebra.QuasiFinite T.F R.F := he
  have : Module.Finite T.F R.F := Module.Finite.of_quasiFinite
  exact ⟨_,e,Module.finrank_pos,h,rfl⟩

private theorem pullEquation {a : Modification Y X} (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} {G : Divisor Y} (hd : Cartier D) (hg : PullsTo a D G)
    {y : Y.S} {f : X.F} (he : LocalEquation D (a.f y) f) :
    LocalEquation G y (a.pull f) := by
  obtain ⟨O, ho, hf, H⟩ := he
  refine ⟨a.f ⁻¹ᵁ O, ho, (map_ne_zero a.pull).mpr hf, ?_⟩
  intro F hF
  refine (pullbackCoeffUnique hx hy a F D (realCartier hd)).unique (hg F) ?_
  exact ⟨O, 1, fun _ => 1, fun _ => f, hF, fun _ => hf,
    fun Q hQ => by simpa using H Q hQ, by simp⟩

private theorem pullCartier {a : Modification Y X} (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} {G : Divisor Y} (hd : Cartier D) (hg : PullsTo a D G) : Cartier G := by
  intro y
  obtain ⟨O, f, hyO, hf⟩ := hd (a.f y)
  obtain ⟨U, hu, he⟩ := pullEquation hx hy hd hg (y := y) (f := f) ⟨O, hyO, hf⟩
  exact ⟨U, a.pull f, hu, he⟩

private theorem restrictAfterPull {a : Modification Y X} (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} {G : Divisor Y} {B : Divisor V} (hg : PullsTo a D G)
    (g : V.S ⟶ Y.S) (hr : RestrictsCartier (g ≫ a.f) D B) : RestrictsCartier g G B := by
  obtain ⟨hd, hb, t, s, ht, hs, h⟩ := hr
  refine ⟨pullCartier hx hy hd hg, hb, a.pull t, s, pullEquation hx hy hd hg ht, hs, ?_⟩
  intro P
  obtain ⟨u, v, hu, ⟨z, hz, hv⟩, hn, he⟩ := h P
  refine ⟨a.pull u, v, pullEquation hx hy hd hg hu, ?_, hn, he⟩
  refine ⟨a.f.stalkMap (g (genericPoint V.S)) z, ?_, ?_⟩
  · rw [← map_div₀]
    exact (a.pull_stalk _ z).trans (congrArg a.pull hz)
  · rw [Scheme.Hom.stalkMap_comp] at hv
    exact hv

private theorem restrictedFieldMap {g : Y.S ⟶ X.S} [IsDominant g] (a : X.F) :
    RestrictsFunction g a (dominantFunctionFieldMap g a) := by
  have hη : g (genericPoint Y.S) = genericPoint X.S :=
    ((tfae_isDominant_of_isIntegral g).out 1 2).mp (inferInstance : IsDominant g)
  obtain ⟨b, hb⟩ : ∃ b : X.S.presheaf.stalk (g (genericPoint Y.S)),
      algebraMap (X.S.presheaf.stalk (g (genericPoint Y.S))) X.S.functionField b = a := by
    rw [hη]
    refine ⟨a, ?_⟩
    change X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S)) a = a
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  refine ⟨b, hb, ?_⟩
  rw [← hb, dominantFunctionFieldMap_algebraMap]
  change _ = Y.S.presheaf.stalkSpecializes (specializes_refl (genericPoint Y.S)) _
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

private theorem openCartier (j : W.S ⟶ Y.S) [IsOpenImmersion j]
    {G : Divisor W} {E : Divisor Y} (hg : Cartier G) (he : Cartier E)
    (h : ∀ (P : Prime W) (Q : Prime Y), j P.val = Q.val → G P = E Q) :
    RestrictsCartier j E G := by
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty j)⟩
  let e := dominantFunctionFieldMap j
  obtain ⟨t,ht⟩ := frames_of_cartier he (j (genericPoint W.S))
  have ht0 : t ≠ 0 := by obtain ⟨_,_,h,_⟩ := ht; exact h
  have hne := (map_ne_zero_iff e e.injective).mpr ht0
  refine ⟨he,hg,t,e t,ht,hne, fun P => ?_⟩
  obtain ⟨a,ha⟩ := frames_of_cartier he (j P.val)
  refine ⟨a,e (a/t),ha,restrictedFieldMap (g := j) _,?_,?_⟩
  · obtain ⟨_,_,ha,_⟩ := ha
    exact (map_ne_zero_iff e e.injective).mpr (div_ne_zero ha ht0)
  · let Q : Prime Y := ⟨j P.val,(coheight_eq_of_isDominant_of_isPreimmersion j _).trans P.property⟩
    obtain ⟨_,hv,_,ha⟩ := ha
    rw [h P Q rfl,ha Q hv,map_div₀,mul_div_cancel₀ _ hne]
    exact congrArg (fun z : ℤ => (z : ℝ)) (ord_dominantFunctionFieldMap_of_isPreimmersion j a P.val).symm

/-- Each test on the original variety is a positive scalar multiple of
one degree test upstairs, simultaneously for every extended Cartier frame. -/
theorem transferCurve [IsAlgClosed k] (hx : IsNormal X.S) (hw : IsNormal W.S) (hy : IsNormal Y.S)
    (a : Modification W X) (j : W.S ⟶ Y.S) [IsOpenImmersion j] (hj : j ≫ Y.toSpec = W.toSpec)
    (C : Curve X) (A : Curve W) (f : A.T.S ⟶ C.T.S) (hf : AlgebraicGeometry.IsFinite f)
    (hs : Function.Surjective f) (he : f ≫ C.f = A.f ≫ a.f) :
    ∃ (B : Curve Y) (d : ℝ), d ≠ 0 ∧ ∀ (D : Divisor X) (G : Divisor W) (E : Divisor Y),
      Cartier D → PullsTo a D G → Cartier E →
      (∀ (P : Prime W) (Q : Prime Y), j P.val = Q.val → G P = E Q) →
      degree B E = d * degree C D := by
  obtain ⟨x,y,hxy⟩ := C.nonconstant
  obtain ⟨u,hu⟩ := hs x
  obtain ⟨v,hv⟩ := hs y
  have hn : (A.f ≫ a.f) u ≠ (A.f ≫ a.f) v := by
    rw [← he,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hu,hv]
    exact hxy
  let L : Curve X := ⟨A.T,A.normal,A.dim,A.proper,A.f ≫ a.f,
    by rw [Category.assoc,a.projective.2,A.overK],⟨u,v,hn⟩⟩
  let B : Curve Y := ⟨A.T,A.normal,A.dim,A.proper,A.f ≫ j,
    by rw [Category.assoc,hj,A.overK],
    ⟨u,v,fun e => hn (congrArg a.f (j.isOpenEmbedding.injective e))⟩⟩
  obtain ⟨d,e,hd,hf',he'⟩ := coverDegree (T := C.T) (R := A.T) f hs
  refine ⟨B,d,by exact_mod_cast hd.ne',fun D G E hD hG hE h => ?_⟩
  obtain ⟨M,hM⟩ := restrictCartier_exists hx L.f hD
  obtain ⟨N,hN⟩ := restrictCartier_exists hy B.f hE
  have hM' := restrictAfterPull hx hw hG A.f hM
  have hN' := restrictCartierThrough hy (g := A.f) (openCartier j (pullCartier hx hw hD hG) hE h) hN
  rw [← degreeCover hx C L f he d e hf' he' D (realCartier hD),
    degree_cartier hy B hN, degree_cartier hx L hM]
  exact (degree_cartier hw A hN').symm.trans (degree_cartier hw A hM')

end BCHM.Foundations
end
