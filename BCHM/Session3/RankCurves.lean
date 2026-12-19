module
public import BCHM.Numerical
import BCHM.Session4.ContractionIso
import BCHM.Session1.ProjectiveAmple
import BCHM.Session1.CurveBounds
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Ring

/-! A positive-dimensional closed fibre remains positive-dimensional
after extending the constants. The remaining rank-one test only involves
two Cartier divisors and two contracted curves. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session3.Rank
open Session1
variable {k K : Type u} [Field k] [Field K] {X W : Variety k} {Y Z : Variety K}
  {π : X.S ⟶ W.S} {ρ : Y.S ⟶ Z.S}

private theorem infinite_image (C : Curve X) : (Set.range C.f).Infinite := by
  have := X.quasiProjective.isSeparated
  have : IsProper (C.f ≫ X.toSpec) := by
    rw [C.overK]
    exact isProper_of_isProjectiveMorphism _ C.proper
  have := IsProper.of_comp C.f X.toSpec
  have := BPF.locallyOfFiniteTypeOfVariety C.T
  have := LocallyOfFiniteType.jacobsonSpace C.T.toSpec
  intro h
  let S := C.f '' closedPoints C.T.S
  have hfin : S.Finite := h.subset (Set.image_subset_range _ _)
  have hclosed (x) (hx : x ∈ S) : IsClosed ({x} : Set X.S) := by
    obtain ⟨y,hy,rfl⟩ := hx
    rw [← Set.image_singleton]
    exact C.f.isClosedMap _ hy
  have hs : IsClosed S := by
    simpa only [Set.biUnion_of_singleton] using hfin.isClosed_biUnion hclosed
  have hgen : C.f (genericPoint C.T.S) ∈ S := by
    rw [← hs.closure_eq]
    exact image_closure_subset_closure_image C.f.continuous
      ⟨genericPoint C.T.S,by rw [closure_closedPoints]; trivial,rfl⟩
  have he (t : C.T.S) : C.f t = C.f (genericPoint C.T.S) :=
    ((genericPoint_specializes t).map C.f.continuous).mem_closed
      (hclosed _ hgen) (Set.mem_singleton _)
  obtain ⟨x,y,hxy⟩ := C.nonconstant
  exact hxy ((he x).trans (he y).symm)

theorem vertical [IsAlgClosed K] (hπ : ProjectiveOver π) (hr : RankOne π)
    (e : k →+* K) (i : Y.S ⟶ X.S) (j : Z.S ⟶ W.S)
    (hi : IsPullback i Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom e)))
    (hj : IsPullback j Z.toSpec W.toSpec (Spec.map (CommRingCat.ofHom e)))
    (he : i ≫ π = ρ ≫ j) (hp : ProjectiveOver ρ) :
    ∃ C : Curve Y, C.Vertical ρ := by
  obtain ⟨D,hd,hn,_⟩ := hr
  rw [NumEq,sub_zero] at hn
  obtain ⟨C,hC,_⟩ := not_forall.mp (fun h => hn ⟨hd,h⟩) |>.imp fun _ h => not_imp.mp h
  let w := π (C.f (genericPoint C.T.S))
  have hw : IsClosed ({w} : Set W.S) := by
    have := X.quasiProjective.isSeparated
    have : IsProper (C.f ≫ X.toSpec) := by
      rw [C.overK]
      exact isProper_of_isProjectiveMorphism _ C.proper
    have := IsProper.of_comp C.f X.toSpec
    have := isProper_of_isProjectiveMorphism _ hπ.1
    have heq : Set.range (C.f ≫ π) = {w} := by
      ext z
      exact ⟨by rintro ⟨t,rfl⟩; exact hC t _,fun h => ⟨genericPoint C.T.S,h.symm⟩⟩
    rw [← heq]
    exact (C.f ≫ π).isClosedMap.isClosed_range
  obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback hj w (genericPoint (Spec (.of K)))
    (Subsingleton.elim (α := PrimeSpectrum k) _ _)
  have := Z.compact
  obtain ⟨z',hz',hcl⟩ := (hw.preimage j.continuous).exists_closed_singleton ⟨z,hz⟩
  have hs : IsPullback ρ i j π := by
    apply IsPullback.of_right _ he.symm hj.flip
    rw [hπ.2,hp.2]
    exact hi.flip
  by_contra! h
  have idp : ProjectiveOver (𝟙 Y.S) := (Modification.identity Y).projective
  have hfin := Session4.finiteImage hp idp (fun C hc => (h C hc).elim) z' hcl
  apply infinite_image C
  refine (hfin.image i).subset ?_
  rintro _ ⟨t,rfl⟩
  obtain ⟨y,hy,hy'⟩ := Scheme.exists_preimage_of_isPullback hs z' (C.f t)
    ((show j z' = w from hz').trans (hC t _).symm)
  exact ⟨y,⟨y,hy,rfl⟩,hy'⟩

def Proportional (π : X.S ⟶ W.S) : Prop :=
  ∀ (D H : Divisor X), Cartier D → Cartier H → ∀ (C E : Curve X),
    C.Vertical π → E.Vertical π → degree C D * degree E H = degree E D * degree C H

theorem proportional [IsAlgClosed k] (hx : IsNormal X.S) (hr : RankOne π) :
    Proportional π := by
  obtain ⟨G,hG,_,h⟩ := hr
  intro D H hD hH C E hc he
  obtain ⟨d,hd⟩ := h D (realCartier hD)
  obtain ⟨t,ht⟩ := h H (realCartier hH)
  have h₁ {B : Curve X} (hb : B.Vertical π) := degree_eq hx (realCartier hD) (realSmul hG d) hd hb
  have h₂ {B : Curve X} (hb : B.Vertical π) := degree_eq hx (realCartier hH) (realSmul hG t) ht hb
  rw [h₁ hc,h₁ he,h₂ hc,h₂ he,degree_smul hx C hG,degree_smul hx E hG,
    degree_smul hx C hG,degree_smul hx E hG]
  ring

theorem rank [IsAlgClosed k] (hx : IsNormal X.S) (hp : ProjectiveOver π)
    (hc : ∃ C : Curve X, C.Vertical π) (h : Proportional π) : RankOne π := by
  obtain ⟨H,hH,_⟩ := effectiveAmple hx hp
  obtain ⟨E,he⟩ := hc
  have hh := realCartier hH.1
  have hpos := ample_degree hx hH he
  refine ⟨H,hh,fun hz => hpos.ne' (by simpa using hz.2 E he),fun D hd => ?_⟩
  refine ⟨degree E D / degree E H,realSub hd (realSmul hh _),fun C hv => ?_⟩
  have heq : degree C D * degree E H = degree E D * degree C H := by
    obtain ⟨n,c,L,hL,rfl⟩ := hd
    rw [degree_sum hx C _ _ (fun i => realSmul (realCartier (hL i)) _),
      degree_sum hx E _ _ (fun i => realSmul (realCartier (hL i)) _),
      Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [degree_smul hx C (realCartier (hL i)),degree_smul hx E (realCartier (hL i)),
      mul_assoc,mul_assoc,h _ _ (hL i) hH.1 C E hv he]
  have ht : degree C D = degree E D / degree E H * degree C H := by
    rw [div_mul_eq_mul_div,eq_div_iff hpos.ne']
    exact heq
  have hl := linearDegree hx C D H (-(degree E D / degree E H)) hd hh
  simpa only [neg_smul,← sub_eq_add_neg,neg_mul,ht,sub_self] using hl

end BCHM.Session3.Rank
end
