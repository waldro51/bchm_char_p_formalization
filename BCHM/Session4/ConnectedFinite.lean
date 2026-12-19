module

public import BCHM.Session4.Connected
public import BCHM.Session2.FoundationsPowers
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Topology.Connected.TotallyDisconnected

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {X Y Z : Scheme.{u}}

/-- A surjective factorization sends each connected geometric fibre
onto the corresponding geometric fibre of the second morphism. -/
theorem ConnectedOver.forward {g : X ⟶ Y} {v : Y ⟶ Z}
    (hc : ConnectedOver (g ≫ v) Set.univ) (hs : Function.Surjective g) :
    ConnectedOver v Set.univ := by
  intro K _ _ a
  let b := pullback.lift (pullback.fst (g ≫ v) a ≫ g) (pullback.snd (g ≫ v) a)
    (show _ ≫ v = _ ≫ a by rw [Category.assoc,pullback.condition])
  have hb : IsPullback (pullback.fst (g ≫ v) a) b g (pullback.fst v a) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback v a)
    dsimp only [b]
    rw [pullback.lift_snd]
    exact IsPullback.of_hasPullback _ _
  have hi := (hc K a).image b b.continuous.continuousOn
  rwa [Scheme.image_preimage_eq_of_isPullback hb,Set.image_univ,Set.range_eq_univ.mpr hs] at hi

open Scheme.IdealSheafData in
theorem liftReduced [IsReduced X] (i : Y ⟶ Z) [IsClosedImmersion i]
    (f : X ⟶ Z) (h : Set.range f ⊆ Set.range i) : ∃ q : X ⟶ Y, q ≫ i = f := by
  have he : i.ker ≤ f.ker := by
    rw [← map_bot f,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,map_vanishingIdeal,
      ← le_support_iff_le_vanishingIdeal,Closeds.closure_le,Closeds.coe_top,Set.image_univ]
    exact h.trans i.range_subset_ker_support
  exact ⟨_,IsClosedImmersion.lift_fac i f he⟩

/-- Finite maps with connected geometric fibres are radicial.
Use the closed images of two sections after extension to a field. -/
theorem ConnectedOver.radicial {v : Y ⟶ Z} [AlgebraicGeometry.IsFinite v]
    (hc : ConnectedOver v Set.univ) : UniversallyInjective v := by
  apply ((tfae_universallyInjective v).out 2 1).mp
  intro K _ a b he
  let t := a ≫ v
  let q := pullback.snd v t
  let i := pullback.lift a (𝟙 _) (show a ≫ v = 𝟙 _ ≫ t by simp [t])
  let j := pullback.lift b (𝟙 _) (show b ≫ v = 𝟙 _ ≫ t by rw [Category.id_comp];exact he.symm)
  have hi : i ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have hj : j ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have : IsLocallyArtinian (pullback v t) := IsLocallyArtinian.of_locallyQuasiFinite q
  have hp : _root_.IsPreconnected (Set.univ : Set ↥(pullback v t)) := by
    let z : Spec (.of K) := IsLocalRing.closedPoint K
    have hq : ConnectedOver q Set.univ := hc.baseChange (IsPullback.of_hasPullback v t)
    have heq : ({z} : Set (Spec (.of K))) = Set.univ :=
      Set.eq_univ_of_forall (fun _ => Subsingleton.elim _ _)
    simpa [heq] using hq.fibre z
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id q i hi
  have hsub : Set.range j ⊆ Set.range i := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x,hp.subsingleton trivial trivial⟩
  obtain ⟨m,hm⟩ := liftReduced i j hsub
  have hm' : m = 𝟙 _ := by
    rw [← hm,Category.assoc,hi,Category.comp_id] at hj
    exact hj
  rw [hm',Category.id_comp] at hm
  exact (pullback.lift_fst _ _ _).symm.trans
    ((congrArg (fun r => r ≫ pullback.fst v t) hm).trans (pullback.lift_fst _ _ _))

theorem ConnectedOver.finiteHomeomorphism {v : Y ⟶ Z} [AlgebraicGeometry.IsFinite v]
    (hc : ConnectedOver v Set.univ) (hs : Function.Surjective v) : UniversalHomeomorphism v :=
  (universalHomeomorphism_iff_integral_universallyInjective_surjective v).mpr
    ⟨inferInstance,hc.radicial,⟨hs⟩⟩

end BCHM.BPF
end
end
