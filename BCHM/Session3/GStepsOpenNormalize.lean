module

public import BCHM.Session3.GStepsCutOpen
import BCHM.Session3.OpenModel

/-! Normalization of a retained prime over a smaller ambient open. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session3
variable {k : Type u} [Field k] {X Y : Variety k}

theorem restrict_normalization (j : Y.S ⟶ X.S) [IsOpenImmersion j]
    (hj : j ≫ X.toSpec = Y.toSpec) {P : Prime Y} (N : PrimeNormalization (Open.prime j P)) :
    ∃ (M : PrimeNormalization P) (i : M.T.S ⟶ N.T.S), IsOpenImmersion i ∧
      i ≫ N.T.toSpec = M.T.toSpec ∧ i ≫ N.ν = M.ν ≫ j ∧
      Set.range i = N.ν ⁻¹' Set.range j := by
  let V := N.i ⁻¹ᵁ j.opensRange
  let R := N.n.f ⁻¹ᵁ V
  obtain ⟨x,hx⟩ := N.image.ge (show j P.val ∈ (Open.prime j P).locus from subset_closure rfl)
  have hx' : x ∈ V := show N.i x ∈ Set.range j from ⟨_,hx.symm⟩
  have hv : (V : Set N.S.S).Nonempty := ⟨_,hx'⟩
  obtain ⟨y,hy⟩ := Resolution.surjective N.n x
  have hr : (R : Set N.T.S).Nonempty := ⟨y,show N.n.f y ∈ V from hy.symm ▸ hx'⟩
  let S := Open.openPart N.S V hv
  let T := Open.openPart N.T R hr
  have hs : Set.range (V.ι ≫ N.i) ⊆ Set.range j := by
    rintro _ ⟨a,rfl⟩
    exact a.property
  let i : S.S ⟶ Y.S := IsOpenImmersion.lift j (V.ι ≫ N.i) hs
  have hi : i ≫ j = V.ι ≫ N.i := IsOpenImmersion.lift_fac _ _ _
  have e (a : V) : j (i a) = N.i a.val :=
    congrArg (fun f : V.toScheme ⟶ X.S => f a) hi
  have him : Set.range i = P.locus := by
    ext a
    constructor
    · rintro ⟨b,rfl⟩
      have h : j (i b) ∈ (Open.prime j P).locus := N.image.le ⟨b.val,(e b).symm⟩
      exact specializes_iff_mem_closure.mp (j.isOpenEmbedding.isInducing.specializes_iff.mp
        (specializes_iff_mem_closure.mpr h))
    · intro h
      have h' : j a ∈ (Open.prime j P).locus :=
        specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr h).map j.continuous)
      obtain ⟨b,hb⟩ := N.image.ge h'
      exact ⟨⟨b,show N.i b ∈ Set.range j from ⟨a,hb.symm⟩⟩,
        j.isOpenEmbedding.injective ((e _).trans hb)⟩
  have := N.closed
  have : IsPreimmersion (i ≫ j) := by rw [hi]; infer_instance
  have : IsPreimmersion i := IsPreimmersion.of_comp i j
  have hi' : IsClosedImmersion i := .of_isPreimmersion _ (by rw [him]; exact isClosed_closure)
  have hspec : i ≫ Y.toSpec = S.toSpec := by
    rw [← hj,← Category.assoc,hi,Category.assoc,N.overK]
  obtain ⟨b,hb⟩ := Open.openModel N.n V hv hr
  have := N.finite
  have hfin : AlgebraicGeometry.IsFinite b.f := by rw [hb]; infer_instance
  let M : PrimeNormalization P := ⟨S,T,i,hi',hspec,him,b,hfin,Open.normalOpenPart N.T N.normal R⟩
  refine ⟨M,R.ι,inferInstance,rfl,?_,?_⟩
  · change R.ι ≫ N.n.f ≫ N.i = (b.f ≫ i) ≫ j
    rw [Category.assoc b.f,hi,hb,morphismRestrict_ι_assoc]
  · exact Scheme.Opens.range_ι R

end BCHM.Graphs.Cuts
end
