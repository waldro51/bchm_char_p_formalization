module

public import BCHM.Session4.QuotientSupport
public import BCHM.Session4.LocalSemi
public import BCHM.Session4.PullLine
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k} {p : ℕ} [CharP k p]
    {π : X.S ⟶ U.S} {v : Y.S ⟶ U.S} {L : Divisor X} {P : Divisor Y}

set_option backward.isDefEq.respectTransparency false in
/-- Semiampleness on a closed set descends to a closed set whose full
inverse image is contained in it. Use the reduced fibre product to pass
between the two closed embeddings. -/
theorem semiOnDescends (hp : p.Prime) (hx : IsNormal X.S) (hv : ProjectiveOver v)
    (g : X.S ⟶ Y.S) (hc : Contraction g) (hover : g ≫ v = π) (hg : QPull g L P)
    (F : Set X.S) (E : Set Y.S) (he : IsClosed E)
    (hsub : g ⁻¹' E ⊆ F) (hgen : SemiOn π L F) : SemiOn v P E := by
  obtain ⟨r,A,Z,u,hr,hA,hi,_,hrange,n,hn,hgen⟩ := hgen
  obtain ⟨m,hm,hm'⟩ := hg.exact
  obtain ⟨B,hB⟩ := lineOfCartier hc.2.1 hm'.1
  have hB' := hB.pull hc.2.1 hc.2.2.1 hm'
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨E,he⟩ : Closeds Y.S)
  let i := I.subschemeι
  have hiE : Set.range i = E := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal ⟨E,he⟩
  refine ⟨m,B,I.subscheme,i,hm,hB,inferInstance,inferInstance,hiE,?_⟩
  let S := pullback g i
  let J := Scheme.IdealSheafData.vanishingIdeal (⊤ : Closeds S)
  let j := J.subschemeι
  have hj : Function.Surjective j := Set.range_eq_univ.mp
    (Scheme.IdealSheafData.range_subschemeι_vanishingIdeal ⊤)
  let b := j ≫ pullback.fst g i
  let q := j ≫ pullback.snd g i
  have hcomm : b ≫ g = q ≫ i := by unfold b q; rw [Category.assoc,pullback.condition,Category.assoc]
  have hmap : Set.range b ⊆ Set.range u := by
    rw [hrange]
    rintro _ ⟨z,rfl⟩
    apply hsub
    change (b ≫ g) z ∈ E
    rw [hcomm,← hiE]
    exact ⟨q z,rfl⟩
  obtain ⟨a,ha⟩ := liftReduced u _ hmap
  have hgenB : SemiPull (i ≫ v) (B.pull i) q := by
    refine ⟨r*n,Nat.mul_pos hr hn,fun V => ?_⟩
    have hA' := (hgen V).pullOpen a
    rw [← Scheme.Hom.comp_preimage,← Category.assoc,ha,← hover,← Category.assoc,hcomm,
      Category.assoc] at hA'
    have hB'' := generatesAcrossPresentations hx hA hB' hA'
    rw [generatesPull,hcomm] at hB''
    exact (generatesPull B i q _ _).mpr hB''
  have : Surjective g := ⟨hc.2.2.1⟩
  have : IsProper g := isProper_of_isProjectiveMorphism _ hc.1.1
  have : IsProper v := isProper_of_isProjectiveMorphism _ hv.1
  have : IsProper q := by unfold q; infer_instance
  have hconn : ConnectedOver (pullback.snd g i) Set.univ :=
    (contractionConnected hx hc).baseChange (IsPullback.of_hasPullback g i)
  have hq : ConnectedOver q Set.univ := connectedReduction j hj hconn
  have hsur : Function.Surjective q := by
    intro y
    obtain ⟨x,hx'⟩ := (pullback.snd g i).surjective y
    obtain ⟨z,rfl⟩ := hj x
    exact ⟨z,hx'⟩
  obtain ⟨d,hd,h⟩ := connectedDescentCompact hp U.toSpec (finiteTypeStructure U) U.compact
    (i ≫ v) inferInstance q inferInstance hsur hq _ hgenB
  refine ⟨d,hd,fun V => ?_⟩
  simpa only [generatesPull,Category.id_comp] using h V

end BCHM.BPF
end
