module

public import BCHM.Session1.SystemsIncidenceAmple
import BCHM.Session1.SystemsMissing
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session3.OpenModel
import BCHM.Session2.ResolutionProduct
import BCHM.Session2.ResolutionGraph
import BCHM.Session2.ResolutionLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic
import Mathlib.AlgebraicGeometry.AffineSpace

/-! Compatibility of affine-line base change with birational models. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Incidence
variable {k : Type u} [Field k] {X Y : Variety k}
    {a : Modification Y X} {b : Modification (line Y) (line X)}
    {D : Divisor X} {F : Divisor Y}

theorem mapGeneric (a : Modification Y X) :
    a.f (genericPoint Y.S) = genericPoint X.S := by
  have := a.birational.isDominant
  exact map_genericPoint_of_isDominant _

theorem lineModification (a : Modification Y X) :
    ∃ b : Modification (line Y) (line X), b.f = lineMap a.f := by
  have hs := linePullback a.f
  have hp : ProjectiveOver (lineMap a.f) := by
    refine ⟨IsProjectiveMorphism.of_iso hs.isoPullback.symm (Iso.refl _) (by simp)
      (IsProjectiveMorphism.baseChange a.projective.1 (proj X)),?_⟩
    change lineMap a.f ≫ proj X ≫ X.toSpec = proj Y ≫ Y.toSpec
    rw [← Category.assoc,← hs.w,Category.assoc,a.projective.2]
  apply Resolution.modification_of_birational _ hp
  obtain ⟨V,hv,hi⟩ := Resolution.iso_generic a
  have hn : ((a.f ⁻¹ᵁ V) : Set Y.S).Nonempty :=
    ⟨genericPoint Y.S,show a.f (genericPoint Y.S) ∈ V from (mapGeneric a).symm ▸ hv⟩
  let Z := Session3.Open.openPart Y _ hn
  let i : Z.S ⟶ Y.S := (a.f ⁻¹ᵁ V).ι
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (a.f ⁻¹ᵁ V).ι)
  have : IsOpenImmersion (i ≫ a.f) := by
    change IsOpenImmersion ((a.f ⁻¹ᵁ V).ι ≫ a.f)
    rw [← morphismRestrict_ι]
    infer_instance
  have : IsOpenImmersion (lineMap i) := MorphismProperty.of_isPullback (linePullback i) inferInstance
  have : IsOpenImmersion (lineMap (i ≫ a.f)) :=
    MorphismProperty.of_isPullback (linePullback (i ≫ a.f)) inferInstance
  have := (Session3.Open.birational (lineMap i)).isDominant
  apply Resolution.birational_of_section (lineMap i)
  exact AffineSpace.map_comp i a.f ▸ Session3.Open.birational (lineMap (i ≫ a.f))

theorem lineSquare (hb : b.f = lineMap a.f) :
    proj Y ≫ a.f = b.f ≫ proj X := by rw [hb,line_comm]

theorem linePoint (hb : b.f = lineMap a.f) (x : (line Y).S) :
    proj X (b.f x) = a.f (proj Y x) :=
  congrArg (fun f : (line Y).S ⟶ X.S => f x) (lineSquare hb).symm

theorem pull_square (hb : b.f = lineMap a.f) (z : X.F) :
    b.pull (dominantFunctionFieldMap (proj X) z) =
      dominantFunctionFieldMap (proj Y) (a.pull z) :=
  Session3.Open.pull_square b a _ _ (lineSquare hb) z

theorem pushes_proj (hy : IsNormal Y.S) (hb : b.f = lineMap a.f) (h : PushesTo a F D) :
    PushesTo b (pullLinear F) (pullLinear D) := by
  intro P E he
  have hp : proj X P.val = a.f (proj Y E.val) := by rw [← he,linePoint hb]
  change pull F E = pull D P
  rcases primeOrGeneric E with hc|hc
  · let Q : Prime Y := ⟨_,hc⟩
    have hQ : proj Y E.val = Q.val := rfl
    rw [pull_prime _ hQ]
    have hc' := (primeOrGeneric P).resolve_right
      (fun hg => notGeneric a hy Q (hp.symm.trans hg))
    let R : Prime X := ⟨_,hc'⟩
    have hR : proj X P.val = R.val := rfl
    rw [pull_prime _ hR]
    exact h _ _ hp.symm
  rw [pull_generic _ hc,pull_generic _ (hp.trans (by rw [hc,mapGeneric]))]

theorem zeroChart (D : Divisor X) :
    ∃ V : X.S.Opens, genericPoint X.S ∈ V ∧ ∀ P : Prime X, P.val ∈ V → D P = 0 := by
  have hc : IsClosed (support D) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨⟨_,hc.isOpen_compl⟩,?_,fun P h => ?_⟩
  · intro hg
    obtain ⟨P,_,hp⟩ := Set.mem_iUnion₂.mp hg
    exact primeNotGeneric P ((specializes_iff_mem_closure.mpr hp).antisymm
      (genericPoint_specializes _)).eq
  · exact Finsupp.notMem_support_iff.mp fun hp => h
      (Set.mem_iUnion₂.mpr ⟨P,hp,subset_closure (Set.mem_singleton _)⟩)


theorem pulls_proj [IsNormal (line X).S] [IsNormal (line Y).S] (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (hb : b.f = lineMap a.f) (h : PullsTo a D F) :
    PullsTo b (pullLinear D) (pullLinear F) := by
  intro E
  change PullbackCoeff b (pull D) E (pull F E)
  rcases primeOrGeneric E with hc|hc
  · let Q : Prime Y := ⟨_,hc⟩
    have hQ : proj Y E.val = Q.val := rfl
    obtain ⟨V,r,c,f,hv,hf,he,hh⟩ := h Q
    refine ⟨proj X ⁻¹ᵁ V,r,c,fun i => dominantFunctionFieldMap (proj X) (f i),?_,
      fun i => (map_ne_zero _).mpr (hf i),fun P hp => ?_,?_⟩
    · change proj X (b.f E.val) ∈ V
      rw [linePoint hb,hQ]
      exact hv
    · rcases primeOrGeneric P with hp'|hp'
      · let R : Prime X := ⟨_,hp'⟩
        have hR : proj X P.val = R.val := rfl
        simp only [pull_prime _ hR,order_prime hx hR]
        exact he R hp
      simp [pull_generic _ hp',order_generic hx hp']
    · simp only [pull_prime _ hQ,pull_square hb,order_prime hy hQ]
      exact hh
  obtain ⟨V,hv,he⟩ := zeroChart D
  refine ⟨proj X ⁻¹ᵁ V,0,Fin.elim0,Fin.elim0,?_,fun i => Fin.elim0 i,
    fun P hp => ?_,by simp [pull_generic _ hc]⟩
  · change proj X (b.f E.val) ∈ V
    rw [linePoint hb,hc,mapGeneric]
    exact hv
  · simp only [Finset.univ_eq_empty,Finset.sum_empty]
    rcases primeOrGeneric P with hp'|hp'
    · let R : Prime X := ⟨_,hp'⟩
      have hR : proj X P.val = R.val := rfl
      rw [pull_prime _ hR]
      exact he R hp
    exact pull_generic _ hp'

end BCHM.Bounded.Incidence
end
