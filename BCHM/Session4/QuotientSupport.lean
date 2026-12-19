module

public import BCHM.Session4.GeneratedQuotient
public import BCHM.Session4.PullLine
public import BCHM.Session4.ConnectedDescent
public import BCHM.Session4.StageLineCompare
public import BCHM.Session4.DirRank
public import BCHM.Session4.FibreDimensions
public import BCHM.BasePointFreeStages
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W U : Variety k} {p : ℕ} [CharP k p]
    {π : X.S ⟶ U.S} {v : Y.S ⟶ U.S} {L : Divisor X} {P : Divisor Y} {M : Divisor W}

theorem connectedReduction {S T B : Scheme.{u}} (j : T ⟶ S) [IsClosedImmersion j]
    (hj : Function.Surjective j) {f : S ⟶ B} (hc : ConnectedOver f Set.univ) :
    ConnectedOver (j ≫ f) Set.univ := by
  have h : ConnectedOver j Set.univ := by
    intro K _ _ t
    have : Subsingleton (↥(pullback j t)) :=
      (pullback.snd j t).isClosedEmbedding.injective.subsingleton
    apply Set.Subsingleton.isPreconnected
    exact Set.subsingleton_of_subsingleton
  apply ConnectedOver.backward (g := j) (h := 𝟙 S) (v := f) (G := Set.univ)
    inferInstance isClosed_univ _ h
  · rwa [Category.id_comp]
  · rw [Set.image_univ,Set.image_univ,Set.range_eq_univ.mpr hj,
      Set.range_eq_univ.mpr (show Function.Surjective (𝟙 S : S ⟶ S) from fun x => ⟨x,rfl⟩)]

private theorem presentsIndex {A : Line X.S} {D : Divisor X} (h : Presents A D) :
    Cartier D := by
  obtain ⟨t,ht,_⟩ := h
  intro x
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup A.V from A.cover.symm ▸ (Opens.mem_top _))
  exact ⟨A.V i,t i,hi,ht i⟩

set_option backward.isDefEq.respectTransparency false in
/-- A generated power on the old support gives one on the reduced
inverse image of the new support. The two weights are compared on the
common model before restricting to that inverse image. -/
theorem quotientSupport (hp : p.Prime) (hu : IsAffine U.S)
    (hx : IsNormal X.S) (hw : IsNormal W.S) (μ : Modification W X)
    (g : W.S ⟶ Y.S) (hc : Contraction g)
    (hl : PullsTo μ L M) (hg : QPull g M P)
    (F : Set X.S) (E : Set Y.S) (he : IsClosed E)
    (hsub : g ⁻¹' E ⊆ μ.f ⁻¹' F) (hgen : SemiOn π L F) :
    SemiOn v P E := by
  obtain ⟨r,A,Z,u,hr,hA,hi,_,hrange,hs⟩ := hgen
  obtain ⟨n,hn,hAgen⟩ := (semiPullAffine π).mp hs
  obtain ⟨m,hm,hm'⟩ := hg.exact
  obtain ⟨B,hB⟩ := lineOfCartier hc.2.1 hm'.1
  have hA' : Presents (A.pull μ.f) (r • M) := by
    have hL' : PullsTo μ (r • L) (r • M) := by
      simpa only [Nat.cast_smul_eq_nsmul ℝ] using pullsSmul μ hl (r : ℝ)
    exact hA.pull hx (Resolution.surjective μ)
      (Directed.restrict_pull μ hw hx (presentsIndex hA) hL')
  have hB' := hB.pull hc.2.1 hc.2.2.1 hm'
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨E,he⟩ : Closeds Y.S)
  let i := I.subschemeι
  have hiE : Set.range i = E := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal ⟨E,he⟩
  refine ⟨m,B,I.subscheme,i,hm,hB,inferInstance,inferInstance,hiE,(semiPullAffine v).mpr ?_⟩
  let S := pullback g i
  let J := Scheme.IdealSheafData.vanishingIdeal (⊤ : Closeds S)
  let j := J.subschemeι
  have hj : Function.Surjective j := Set.range_eq_univ.mp
    (Scheme.IdealSheafData.range_subschemeι_vanishingIdeal ⊤)
  let b := j ≫ pullback.fst g i
  let q := j ≫ pullback.snd g i
  have hcomm : b ≫ g = q ≫ i := by unfold b q; rw [Category.assoc,pullback.condition,Category.assoc]
  have hmap : Set.range (b ≫ μ.f) ⊆ Set.range u := by
    rw [hrange]
    rintro _ ⟨z,rfl⟩
    apply hsub
    change (b ≫ g) z ∈ E
    rw [hcomm,← hiE]
    exact ⟨q z,rfl⟩
  obtain ⟨a,ha⟩ := liftReduced u _ hmap
  have hgenA : Generates (A.pull μ.f) b n ⊤ := by
    rw [generatesPull,← ha]
    exact hAgen.pullTop a
  have hgenB := generatesAcrossPresentations hw hA' hB' hgenA
  rw [generatesPull,hcomm] at hgenB
  have : Surjective g := ⟨hc.2.2.1⟩
  have : IsProper g := isProper_of_isProjectiveMorphism _ hc.1.1
  have : IsProper q := by unfold q; infer_instance
  have := finiteTypeStructure Y
  have := LocallyOfFiniteType.isLocallyNoetherian Y.toSpec
  have := LocallyOfFiniteType.isLocallyNoetherian i
  have := Y.compact
  have := QuasiCompact.compactSpace_of_compactSpace i
  have hchar : (p : Γ(I.subscheme,⊤)) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (i ≫ Y.toSpec).appTop) (CharP.cast_eq_zero k p)
  have hconn : ConnectedOver (pullback.snd g i) Set.univ :=
    (contractionConnected hw hc).baseChange (IsPullback.of_hasPullback g i)
  have hq : ConnectedOver q Set.univ := connectedReduction j hj hconn
  have hsur : Function.Surjective q := by
    intro y
    obtain ⟨x,hx⟩ := (pullback.snd g i).surjective y
    obtain ⟨z,rfl⟩ := hj x
    exact ⟨z,hx⟩
  exact hq.descendPower hp hchar hsur
    (Nat.mul_pos hr hn) hgenB

end BCHM.BPF
end
end
