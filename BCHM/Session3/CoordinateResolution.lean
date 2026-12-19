module

public import BCHM.Session3.CoordinateSpan
public import BCHM.Resolution
import BCHM.Session2.ChartOpen
import BCHM.Session2.ResolutionLocus
import BCHM.Session2.ResolutionProduct
import BCHM.Session2.ResolutionStalk
import BCHM.Session3.Crossings
import BCHM.Session3.GStepsSupport

/-! Mark the source divisors and dominate the principalization of
the ideals on the coordinate graph. The polarization of the final
resolution is antiample relative to the original source. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k}
  {a : Modification X W} {K B : Divisor X} {S : Prime X}
  {D : Prime W} {F : Finset X.F}

structure CoordinateResolution (R : CoordinateGraph a D F)
    (A : Finset (Divisor X)) (I : Finset R.Z.S.IdealSheafData) where
  M : Variety k
  c : Modification M X
  d : Modification M R.Z
  comm : c.f ≫ a.f = d.f ≫ R.b.f
  reg : Regular M
  invertible : ∀ i ∈ I, ∀ x, InvertibleAt (i.comap d.f) x
  snc : ∀ L : Divisor M, (∀ P : Prime M, L P ≠ 0 →
    Exceptional c P ∨ ∃ G ∈ A, c.f P.val ∈ support G) → ∀ x, SNCAt L x
  J : Divisor M
  cartier : Cartier J
  effective : 0 ≤ J
  ample : Ample c.f (-J)
  full : ∀ Q, J Q ≠ 0 ↔ Exceptional c Q
  r : ℕ
  E : Fin r → Prime M
  enum : Enumerates c E
  enumW : Enumerates (Resolution.compose a c) E
  span : Spanning d E

theorem CoordinateGraph.resolve_models [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (R : CoordinateGraph a D F) (ha : NegativeFloor a K S B) (hD : a.f S.val = D.val)
    (A : Finset (Divisor X)) (I : Finset R.Z.S.IdealSheafData)
    (hI : ∀ i ∈ I, i.support ≠ ⊤) 
    (L' : Finset (Σ Y : Variety k, Modification Y R.Z)) :
    ∃ Q : CoordinateResolution R A I, ∀ q ∈ L', ∃ g : Modification Q.M q.1,
      g.f ≫ q.2.f = Q.d.f := by
  have hx := ha.2.1.1.2.1.1
  have hs := ha.2.2.2.2.2.1
  have hw := ha.2.2.2.2.2.2.1.2.1
  have : Fact p.Prime := ⟨hp⟩
  have hf : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let N : Markings R.Z := ⟨∅,by simp,I,hI,L',∅,by simp⟩
  have hN : N.GoodOn ⊥ :=
    ⟨by simp,by simp [N],fun J _ => Resolution.iso_of_local J.2.f ⊥ (by simp),by simp [N]⟩
  obtain ⟨Y,b,_,_,hb,_,hi,_⟩ := simultaneousResolution hf R.normal N ⊥ hN
  obtain ⟨T,u,v,_,huv⟩ := commonModel hw a (Resolution.compose R.b b)
  let U : Closeds X.S := ⟨⋃ G ∈ A, support G,isClosed_biUnion_finset (fun _ _ => support_closed _)⟩
  have hU : U ≠ ⊤ := by
    intro h
    have hη : genericPoint X.S ∈ U := by rw [h]; trivial
    obtain ⟨G,_,hg⟩ := Set.mem_iUnion₂.mp hη
    exact Session3.genericOutside G hg
  let q : Σ T : Variety k, Modification T X := ⟨T,u⟩
  let L : Markings X :=
    ⟨{U},fun _ h => (Finset.mem_singleton.mp h).symm ▸ hU,∅,by simp,{q},∅,by simp⟩
  have hL : L.GoodOn ⊥ :=
    ⟨by simp,by simp [L],fun J _ => Resolution.iso_of_local J.2.f ⊥ (by simp),by simp [L]⟩
  obtain ⟨M,c,_,hn,hmodel,_,_,⟨V,hV,hbad,hstr⟩,J,hJ,hpos,hamp,hfull⟩ :=
    simultaneousResolution hf hx L ⊥ hL
  obtain ⟨f,hf⟩ := hmodel q (Finset.mem_singleton_self _)
  obtain ⟨e,he⟩ := Comparison.Refinement.factor c u f hf
  let d := Resolution.compose b (Resolution.compose v e)
  have heq : c.f ≫ a.f = d.f ≫ R.b.f := by
    change c.f ≫ a.f = ((e.f ≫ v.f) ≫ b.f) ≫ R.b.f
    change u.f ≫ a.f = v.f ≫ b.f ≫ R.b.f at huv
    change f ≫ u.f = c.f at hf
    rw [he,← hf,Category.assoc,huv,Category.assoc,Category.assoc]
  let j := (Fintype.equivFin (↥J.support)).symm
  let E := fun i => (j i).val
  have hE : Enumerates c E := by
    refine ⟨Subtype.val_injective.comp j.injective,fun P => ?_⟩
    change _ ↔ Exceptional c P
    rw [← hfull,← Finsupp.mem_support_iff]
    exact ⟨fun ⟨i,h⟩ => h ▸ (j i).property,fun h => ⟨j.symm ⟨P,h⟩,by simp [E]⟩⟩
  have hEW : Enumerates (Resolution.compose a c) E := by
    refine ⟨hE.1, fun P => ?_⟩
    rw [hE.2]
    exact ⟨fun h g => h (Resolution.coheight_one a hw (c.f P.val) g),fun h g => h (hs ⟨_,g⟩)⟩
  have hr : Regular M := fun x => (hstr x).1
  refine ⟨⟨M,c,d,heq,hr,?_,?_,J,hJ,hpos,hamp,hfull,_,E,hE,hEW,
    R.spanning ha hD c d heq hr E hEW⟩,?_⟩
  · intro i h
    change ∀ x, InvertibleAt (i.comap ((Resolution.compose v e).f ≫ b.f)) x
    rw [Scheme.IdealSheafData.comap_comp]
    exact Resolution.invertible_pull _ _ (hi i h)
  · intro G hG x
    refine Session3.sncAtOfStrictAt finiteOrderSupport hn V G ?_ x (hstr x)
    intro y hy
    obtain ⟨P,hp,hy⟩ := Set.mem_iUnion₂.mp hy
    refine closure_minimal (Set.singleton_subset_iff.mpr ?_) V.isClosed hy
    rcases hG P (Finsupp.mem_support_iff.mp hp) with hex | ⟨B,hB,hmem⟩
    · apply hbad
      rintro ⟨O,hO,hiso⟩
      exact hex ((Comparison.Refinement.localHeight hiso P.val hO).trans P.property)
    · rw [show L.closedUnion = U by simp [L,Markings.closedUnion]] at hV
      exact hV (show c.f P.val ∈ U from Set.mem_iUnion₂.mpr ⟨B,hB,hmem⟩)
  · intro q' hq'
    obtain ⟨r,hr⟩ := hb q' hq'
    obtain ⟨t,ht⟩ := Comparison.Refinement.factor b q'.2 r hr
    refine ⟨Resolution.compose t (Resolution.compose v e),?_⟩
    change ((e.f ≫ v.f) ≫ t.f) ≫ q'.2.f = (e.f ≫ v.f) ≫ b.f
    rw [Category.assoc,ht,hr]

theorem CoordinateGraph.resolve [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (R : CoordinateGraph a D F) (ha : NegativeFloor a K S B) (hD : a.f S.val = D.val)
    (A : Finset (Divisor X)) (I : Finset R.Z.S.IdealSheafData)
    (hI : ∀ i ∈ I, i.support ≠ ⊤) : Nonempty (CoordinateResolution R A I) := by
  obtain ⟨Q,_⟩ := R.resolve_models hp ha hD A I hI ∅
  exact ⟨Q⟩

end BCHM.Graphs
end
