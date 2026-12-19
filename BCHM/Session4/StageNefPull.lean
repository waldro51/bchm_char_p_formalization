module

public import BCHM.Session4.StageIdeal
import BCHM.Session5.DesProper
import BCHM.Session5.DesDominant
import BCHM.Session5.MovCovers
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtension
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1
variable {k : Type u} [Field k] {X Y U : Variety k}

theorem cartierOfIdealDivisor {I : X.S.IdealSheafData} {D : Divisor X} (h : IdealDivisor I D) :
    Cartier D := by
  intro x
  obtain ⟨U,hx,t,_,he⟩ := h x
  exact ⟨U.val,_,hx,he⟩

theorem restrictIdealDivisor (f : Y.S ⟶ X.S) (hf : Function.Surjective f)
    (hx : IsNormal X.S) {I : X.S.IdealSheafData} {D : Divisor X} {G : Divisor Y}
    (hD : IdealDivisor I D) (hG : IdealDivisor (I.comap f) G) :
    RestrictsCartier f D G := by
  obtain ⟨φ,hφ,hφst⟩ := NV.surjectiveFieldMap hf
  apply NV.properRestricts hf hx _ (cartierOfIdealDivisor hD)
  refine ⟨1,fun _ => 1,fun _ => D,fun _ => cartierOfIdealDivisor hD,by simp,fun P => ?_⟩
  obtain ⟨A,ha,t,hit,ht⟩ := hD (f P.val)
  obtain ⟨B,hb,s,his,hs⟩ := hG P.val
  let t₀ := X.S.presheaf.germ A.val (f P.val) ha t
  let s₀ := Y.S.presheaf.germ B.val P.val hb s
  let a := algebraMap (X.S.presheaf.stalk (f P.val)) X.F t₀
  have hspan : Ideal.span {(f.stalkMap P.val) t₀} = Ideal.span {s₀} := by
    have he₁ : IdealSheafData.stalk I (f P.val) = Ideal.span {t₀} :=
      IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span ha hit
    have he₂ : IdealSheafData.stalk (I.comap f) P.val = Ideal.span {s₀} :=
      IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span hb his
    rw [stalk_comap,he₁,Ideal.map_span,Set.image_singleton] at he₂
    exact he₂
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  refine ⟨fun _ => a,fun _ => φ a,
    fun _ => ⟨⟨A.val,ha,ht⟩,(hφ _ _).mpr rfl,(map_ne_zero φ).mpr ht.1⟩,?_⟩
  rw [Fin.sum_univ_one,one_mul,hs.2 P hb]
  change (ord P (algebraMap (Y.S.presheaf.stalk P.val) Y.F s₀) : ℝ) =
    (ord P (φ (algebraMap (X.S.presheaf.stalk (f P.val)) X.F t₀)) : ℝ)
  have ht0 : algebraMap (Y.S.presheaf.stalk P.val) Y.F (f.stalkMap P.val t₀) ≠ 0 := by
    rw [← hφst]
    exact (map_ne_zero φ).mpr ht.1
  rw [hφst,← hu,map_mul,ord,Scheme.ord_mul
    ht0 (Scheme.algebraMap_functionField_ne_zero u.isUnit.ne_zero),
    Scheme.ord_algebraMap_eq_zero_of_isUnit u.isUnit,add_zero]
  rfl

/-- Nefness pulls back along a map over the same base when the divisor is its actual pullback. -/
theorem nefOfActualRestriction [IsAlgClosed k] {f : Y.S ⟶ X.S}
    {π : X.S ⟶ U.S} (hf : f ≫ X.toSpec = Y.toSpec)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hp : ProjectiveOver π)
    (hpf : ProjectiveOver (f ≫ π)) {D : Divisor X} {G : Divisor Y}
    (hD : Nef π D) (hG : Restricts f D G) : Nef (f ≫ π) G := by
  have hrG : RCartier G := by
    obtain ⟨n,c,A,B,h,_,hB⟩ := hG
    exact ⟨n,c,B,fun i => (h i).2.1,hB⟩
  apply (nefCurveCriterion _ hpf hy _ hrG).mpr
  intro C hv
  have h := NV.mapDegRestriction hy hy hx C C.overK hf hG
  change degree C G = NV.mapDeg C (C.f ≫ f) D at h
  rw [h]
  by_cases he : ∃ s t, (C.f ≫ f) s ≠ (C.f ≫ f) t
  · have hk : (C.f ≫ f) ≫ X.toSpec = C.T.toSpec := by
      rw [Category.assoc,hf,C.overK]
    let C' : Curve X := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ f,hk,he⟩
    exact (nefCurveCriterion π hp hx _ hD.1).mp hD C' hv
  · unfold NV.mapDeg
    push Not at he
    rw [NV.mapDegConst hy C he hD.1,csInf_singleton]

end BCHM.BPF
end
