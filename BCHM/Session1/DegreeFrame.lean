module

public import BCHM.Session1.FrameRelations
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The generic field map on rational sections, including the change of
rational frame allowed by RestrictsCartier. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Pointwise Topology
universe u
namespace BCHM.Session1.Degree
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y U : Variety k}
  {π : X.S ⟶ U.S} {D H : Divisor X} {G : Divisor Y}
  {f : Y.S ⟶ X.S} {e : X.F →+* Y.F}

def Compatible (f : Y.S ⟶ X.S) (e : X.F →+* Y.F) : Prop :=
  Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
    Spec.map (CommRingCat.ofHom e) ≫ X.S.fromSpecStalk (genericPoint X.S)

lemma Compatible.generic (h : Compatible f e) : f (genericPoint Y.S) = genericPoint X.S := by
  let x := IsLocalRing.closedPoint (Y.S.presheaf.stalk (genericPoint Y.S))
  have hx := congrArg (fun g : Spec (Y.S.presheaf.stalk (genericPoint Y.S)) ⟶ X.S =>
    g x) h
  have hy : Spec.map (CommRingCat.ofHom e) x =
      IsLocalRing.closedPoint (X.S.presheaf.stalk (genericPoint X.S)) :=
    Subsingleton.elim (α := PrimeSpectrum X.F) _ _
  change f (Y.S.fromSpecStalk (genericPoint Y.S) x) =
    X.S.fromSpecStalk (genericPoint X.S) (Spec.map (CommRingCat.ofHom e) x) at hx
  rw [hy,Scheme.fromSpecStalk_closedPoint] at hx
  exact hx.trans Scheme.fromSpecStalk_closedPoint

private theorem stalk_finite {W Z : Scheme.{u}} (g : W ⟶ Z) [AlgebraicGeometry.IsFinite g]
    (x : W) (y : Z) (h : g x = y) :
    ∃ e : Z.presheaf.stalk y →+* W.presheaf.stalk x, e.QuasiFinite ∧
      W.fromSpecStalk x ≫ g = Spec.map (CommRingCat.ofHom e) ≫ Z.fromSpecStalk y := by
  subst y
  exact ⟨(g.stalkMap x).hom,g.quasiFiniteAt x,(Scheme.SpecMap_stalkMap_fromSpecStalk g).symm⟩

lemma Compatible.finite (h : Compatible f e) (hf : AlgebraicGeometry.IsFinite f) :
    letI := e.toAlgebra
    Module.Finite X.F Y.F := by
  obtain ⟨e',he',he⟩ := stalk_finite f _ _ h.generic
  have eq : CommRingCat.ofHom e' = CommRingCat.ofHom e :=
    Spec.map_injective ((cancel_mono (X.S.fromSpecStalk (genericPoint X.S))).mp
      (he.symm.trans h))
  have eq' : e' = e := congrArg CommRingCat.Hom.hom eq
  subst e'
  let := e.toAlgebra
  have : Algebra.QuasiFinite X.F Y.F := he'
  exact Module.Finite.of_quasiFinite

lemma Compatible.germ (h : Compatible f e) (y : Y.S) (u : X.S.presheaf.stalk (f y)) :
    e (algebraMap (X.S.presheaf.stalk (f y)) X.S.functionField u) =
      algebraMap (Y.S.presheaf.stalk y) Y.S.functionField (f.stalkMap y u) := by
  let φ : X.S.presheaf.stalk (genericPoint X.S) ⟶ Y.S.presheaf.stalk (genericPoint Y.S) :=
    CommRingCat.ofHom e
  have he : X.S.presheaf.stalkSpecializes (genericPoint_specializes (f y)) ≫ φ =
      f.stalkMap y ≫ Y.S.presheaf.stalkSpecializes (genericPoint_specializes y) := by
    apply Spec.map_injective
    apply (cancel_mono (X.S.fromSpecStalk (f y))).mp
    simp only [Spec.map_comp,Category.assoc,Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk,Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
    exact Eq.symm h
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) u

lemma Compatible.scalars (h : Compatible f e) (hk : f ≫ X.toSpec = Y.toSpec) (r : k) :
    e (algebraMap k X.F r) = algebraMap k Y.F r := by
  let a := (Scheme.ΓSpecIso (CommRingCat.of k)).inv r
  let y := genericPoint Y.S
  change e (X.S.germToFunctionField ⊤ (X.toSpec.appTop a)) =
    Y.S.germToFunctionField ⊤ (Y.toSpec.appTop a)
  rw [← hk,← X.S.algebraMap_germ_eq_germToFunctionField (x := f y) (U := ⊤) trivial,
    ← Y.S.algebraMap_germ_eq_germToFunctionField (x := y) (U := ⊤) trivial,h.germ]
  rw [f.germ_stalkMap_apply ⊤ y trivial]
  rfl

lemma Compatible.function (h : Compatible f e) (a : X.F) : RestrictsFunction f a (e a) := by
  obtain ⟨b,hb⟩ : ∃ b : X.S.presheaf.stalk (f (genericPoint Y.S)),
      algebraMap (X.S.presheaf.stalk (f (genericPoint Y.S))) X.S.functionField b = a := by
    rw [h.generic]
    refine ⟨a, ?_⟩
    change X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S)) a = a
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  refine ⟨b,hb,?_⟩
  rw [← hb,h.germ]
  change _ = Y.S.presheaf.stalkSpecializes (specializes_refl (genericPoint Y.S)) _
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

lemma Compatible.change_frame (he : Compatible f e) (hx : IsNormal X.S)
    (h : RestrictsCartier f D G) :
    ∃ w : Y.F, w ≠ 0 ∧ ∀ (Q : Prime Y) (a : X.F), LocalEquation D (f Q.val) a →
    G Q + (ord Q w : ℝ) = (ord Q (e a) : ℝ) := by
  obtain ⟨_,_,t,s,ht,hs,hg⟩ := h
  have ht0 : t ≠ 0 := ht.choose_spec.2.1
  have het := (map_ne_zero_iff e e.injective).mpr ht0
  refine ⟨e t / s,div_ne_zero het hs,fun Q a ha => ?_⟩
  obtain ⟨u,v,hu,hv,hv0,eq⟩ := hg Q
  have ha0 : a ≠ 0 := ha.choose_spec.2.1
  have hea := (map_ne_zero_iff e e.injective).mpr ha0
  have hne := (map_ne_zero_iff e e.injective).mpr (div_ne_zero ha0 ht0)
  have ho : ord Q v = ord Q (e (a/t)) :=
    order_agreement hx Q hu ha ha0 hv (he.function _) hne
  rw [map_div₀] at ho
  simp only [ord] at ho
  rw [eq,ord,ord,ord,Scheme.ord_mul hs hv0,Scheme.ord_div _ het hs,ho,
    Scheme.ord_div _ hea het,Int.cast_add,Int.cast_sub,Int.cast_sub]
  ring

lemma Compatible.sections (he : Compatible f e) (hx : IsNormal X.S)
    (h : RestrictsCartier f D G) :
    ∃ w : Y.F, w ≠ 0 ∧
      (∀ t, IsSection D ⊤ 1 t → IsSection G ⊤ 1 (w * e t)) ∧
      (∀ (y : Y.S) (t : X.F), GeneratesAt D 1 t (f y) → GeneratesAt G 1 (w * e t) y) := by
  obtain ⟨w,hw,horder⟩ := he.change_frame hx h
  refine ⟨w,hw,?_,?_⟩
  · intro t ht
    by_cases ht0 : t = 0
    · exact Or.inl (by rw [ht0,map_zero,mul_zero])
    have het := (map_ne_zero_iff e e.injective).mpr ht0
    apply (unroundedSectionTest _ _ _ _ (mul_ne_zero hw het)).mpr
    intro Q _
    obtain ⟨a,ha⟩ := frames_of_cartier h.1 (f Q.val)
    have ho := horder Q a ha
    obtain ⟨V,hv,ha0,heq⟩ := ha
    obtain ⟨z,hz⟩ := germ_of_order_nonneg hx hv (a*t) (fun P hp => by
      rw [ord,Scheme.ord_mul ha0 ht0]
      have hh := (unroundedSectionTest _ _ _ _ ht0).mp ht P trivial
      rw [heq P hp,Nat.cast_one,one_mul,ord,ord] at hh
      rw [add_comm]
      exact_mod_cast hh)
    have hz' := he.germ Q.val z
    rw [hz,map_mul] at hz'
    have hea := (map_ne_zero_iff e e.injective).mpr ha0
    have hn : f.stalkMap Q.val z ≠ 0 := fun h => mul_ne_zero hea het
      (hz'.trans (by rw [h,map_zero]))
    have hp := Scheme.ord_algebraMap_nonneg hn
    rw [← hz',Scheme.ord_mul hea het] at hp
    rw [ord,Scheme.ord_mul hw het,Int.cast_add,Nat.cast_one,one_mul]
    unfold ord at ho
    have hh : (0 : ℝ) ≤ Scheme.ord (e a) Q.val + (Scheme.ord (e t) Q.val : ℝ) := by exact_mod_cast hp
    linarith
  · rintro y t ⟨ht,V,hv,hP⟩
    have het := (map_ne_zero_iff e e.injective).mpr ht
    refine ⟨mul_ne_zero hw het,f ⁻¹ᵁ V,hv,fun Q hQ => ?_⟩
    have ha : LocalEquation D (f Q.val) t⁻¹ := by
      refine ⟨V,hQ,inv_ne_zero ht,fun P hp => ?_⟩
      rw [ord,Scheme.ord_inv,Int.cast_neg]
      have hh := hP P hp
      rw [ord,Nat.cast_one,one_mul] at hh
      linarith
    have ho := horder Q _ ha
    rw [map_inv₀,ord,ord,Scheme.ord_inv,Int.cast_neg] at ho
    rw [ord,Scheme.ord_mul hw het,Int.cast_add,Nat.cast_one,one_mul]
    linarith

end BCHM.Session1.Degree
end
