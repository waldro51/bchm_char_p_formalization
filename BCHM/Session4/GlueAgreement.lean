module
public import BCHM.Session4.GlueRigid
public import BCHM.Session4.GlueLift
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Patch
open Session3.Open
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S} {L : Divisor X}
    {R : Quotient π L} {A : LocalStart R}

set_option maxHeartbeats 1200000 in
theorem agreement (T : LocalReplacement A) : A.i ≫ π = A.f ≫ A.j ≫ R.v := by
  have := A.openBase.1
  have := A.openBase.2.2
  have := A.openSource.1
  let D := A.j.opensRange
  have hd : (D : Set R.Y.S).Nonempty := ⟨A.j A.z,Set.mem_range_self _⟩
  have hw : ((R.b ⁻¹ᵁ D) : Set R.W.S).Nonempty := by
    obtain ⟨w,hw⟩ := R.contraction.2.2.1 (A.j A.z)
    exact ⟨w,by change R.b w ∈ D; rw [hw]; exact Set.mem_range_self _⟩
  let l := (R.b ⁻¹ᵁ D).ι
  let s := l ≫ R.a.f
  have : IsOpenImmersion s := by
    let B := R.b ⁻¹ᵁ R.O
    have hB : R.b ⁻¹ᵁ D ≤ B := R.b.preimage_mono A.sub
    have : IsOpenImmersion (B.ι ≫ R.a.f) := by
      change IsOpenImmersion ((R.b ⁻¹ᵁ R.O).ι ≫ R.a.f)
      rw [← R.openGraph.2,← morphismRestrict_ι]
      have := R.openGraph.1
      infer_instance
    change IsOpenImmersion ((R.b ⁻¹ᵁ D).ι ≫ R.a.f)
    rw [← Scheme.homOfLE_ι R.W.S hB,Category.assoc]
    infer_instance
  have hr : Set.range s = Set.range A.i := by
    rw [A.image]
    change Set.range (R.a.f ∘ l) = _
    rw [Set.range_comp,(R.b ⁻¹ᵁ D).range_ι]
    rfl
  let e := IsOpenImmersion.isoOfRangeEq s A.i hr
  have he : e.hom ≫ A.i = s := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let u := IsOpenImmersion.isoOfRangeEq D.ι A.j (D.range_ι)
  let r := R.b ∣_ D
  have hu : u.hom ≫ A.j = D.ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hb : (r ≫ u.hom) ≫ A.j = l ≫ R.b := by rw [Category.assoc,hu]; exact morphismRestrict_ι _ _
  have heq (x : (R.b ⁻¹ᵁ D).toScheme) : (e.hom ≫ A.f) x = (r ≫ u.hom) x := by
    apply A.j.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply (r ≫ u.hom),hb,Scheme.Hom.comp_apply]
    exact (A.original.2 (l x) (e.hom x) (by rw [← Scheme.Hom.comp_apply e.hom,he]; rfl)).symm
  have hα : IsIso A.f.appTop := A.original.1.2.2.2 ⊤
  have hβ : IsIso r.appTop := (contractionOpen R.contraction D hd hw).2.2.2 ⊤
  have heo : IsIso e.hom.appTop := inferInstanceAs (IsIso (e.hom.app ⊤))
  have huo : IsIso u.hom.appTop := inferInstanceAs (IsIso (u.hom.app ⊤))
  have : IsIso (e.hom ≫ A.f).appTop := by rw [Scheme.Hom.comp_appTop]; infer_instance
  have : IsIso (r ≫ u.hom).appTop := by rw [Scheme.Hom.comp_appTop]; infer_instance
  have hsur : Function.Surjective (e.hom ≫ A.f) :=
    A.original.1.2.2.1.comp e.hom.surjective
  obtain ⟨x⟩ := (inferInstance : Nonempty T.O.S)
  have hne : A.f (T.i x) ≠ A.z := by
    have h : T.i x ∈ (A.f ⁻¹' {A.z})ᶜ := T.puncture.2.2.2.1 ▸ Set.mem_range_self x
    exact h
  have hz : IsClosed ({A.z} : Set A.U.S) := by
    have hz' : A.j ⁻¹' {R.z} = {A.z} := by
      rw [← A.centre]
      ext x
      exact A.j.isOpenEmbedding.injective.eq_iff
    exact hz' ▸ R.closed.preimage A.j.continuous
  let y := genericPoint U.S
  have := Session4.pointSubsingleton R.point
  have hy : IsClosed ({y} : Set U.S) := by
    rw [show ({y} : Set U.S) = Set.univ from Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _]
    exact isClosed_univ
  let m := U.S.fromSpecResidueField y
  have : IsClosedImmersion m := isClosed_singleton_iff_isClosedImmersion.mp hy
  have : Surjective m := ⟨Function.surjective_to_subsingleton m⟩
  letI hm : IsIso m := isIso_of_isClosedImmersion_of_surjective m
  let a := (asIso m).inv
  have : IsIso a := by unfold a; infer_instance
  have := isProper_of_isProjectiveMorphism _ R.projective.1
  have hpa : IsProper (R.v ≫ a) := by infer_instance
  have hh := affineMaps (K := U.S.residueField y) (R.v ≫ a) hpa R.contraction.2.1 A.j A.z _ hz hne
    (e.hom ≫ A.f) (r ≫ u.hom) hsur heq
  rw [← cancel_epi e.hom,← Category.assoc,he,← Category.assoc e.hom,hh,
    ← Category.assoc,hb,Category.assoc]
  exact (Category.assoc _ _ _).trans (congrArg (l ≫ ·) R.comm)

end BCHM.BPF.Patch
end
