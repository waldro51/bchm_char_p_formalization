module

public import BCHM.Session4.PatchGluing
public import BCHM.Session4.PatchPosition

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {k : Type u} [Field k] {X Y U W : Variety k}
    {π : X.S ⟶ U.S} {L : Divisor X} {R : Quotient π L} {A : LocalStart R}
    {F : Type u} [Field F]

def genericMap (X : Variety k) (e : X.F ≃+* F) : Spec (.of F) ⟶ X.S :=
  Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.S.fromSpecStalk (genericPoint X.S)

theorem genericMap_refl (X : Variety k) :
    genericMap X (RingEquiv.refl X.F) = X.S.fromSpecStalk (genericPoint X.S) := by
  change Spec.map (𝟙 X.S.functionField) ≫ _ = _
  rw [Spec.map_id,Category.id_comp]

theorem genericMap_stalk (X : Variety k) (x : X.S) :
    genericInclusion (X.S.presheaf.stalk x) X.F ≫ X.S.fromSpecStalk x =
      genericMap X (RingEquiv.refl X.F) := by
  rw [genericMap_refl]
  exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x)

theorem genericMap_comp (i : X.S ⟶ Y.S) (a : Y.F ≃+* X.F)
    (ha : X.S.fromSpecStalk (genericPoint X.S) ≫ i = genericMap Y a)
    (e : X.F ≃+* F) (b : Y.F ≃+* F) (hb : ∀ t, e (a t) = b t) :
    genericMap X e ≫ i = genericMap Y b := by
  have he : CommRingCat.ofHom a.toRingHom ≫ CommRingCat.ofHom e.toRingHom =
      CommRingCat.ofHom b.toRingHom := by
    ext t
    exact hb t
  unfold genericMap at *
  rw [Category.assoc,ha,← Category.assoc,← Spec.map_comp,he]

theorem genericMap_open (i : X.S ⟶ Y.S) [IsOpenImmersion i] (e : X.F ≃+* F)
    (b : Y.F ≃+* F) (hb : ∀ t, e (fieldPull i t) = b t) :
    genericMap X e ≫ i = genericMap Y b :=
  genericMap_comp i (fieldPull i) (fieldIso_spec i) e b hb

def localField (A : LocalStart R) (e : X.F ≃+* F) : A.X₀.F ≃+* F := by
  have := A.openSource.1
  exact (fieldPull A.i).symm.trans e

theorem genericSource (A : LocalStart R) (e : X.F ≃+* F) :
    genericMap A.X₀ (localField A e) ≫ A.i = genericMap X e := by
  have := A.openSource.1
  exact genericMap_open A.i _ _ (fun t => congrArg e ((fieldPull A.i).symm_apply_apply t))

theorem genericOverlap (T : LocalReplacement A) (e : X.F ≃+* F) :
    genericMap A.X₀ (localField A e) ≫ A.f =
      genericMap T.T ((identify T).symm.trans e) ≫ T.v := by
  have := T.puncture.1
  have := T.puncture.2.1
  have := A.openSource.1
  let a := (fieldPull (T.i ≫ A.i)).symm.trans e
  have hi : genericMap T.O a ≫ T.i = genericMap A.X₀ (localField A e) := by
    apply genericMap_open
    intro t
    change e ((fieldPull (T.i ≫ A.i)).symm (fieldPull T.i t)) =
      e ((fieldPull A.i).symm t)
    apply congrArg e
    apply (fieldPull (T.i ≫ A.i)).injective
    rw [RingEquiv.apply_symm_apply,fieldPull_comp,RingEquiv.apply_symm_apply]
  have hj : genericMap T.O a ≫ T.j = genericMap T.T ((identify T).symm.trans e) := by
    apply genericMap_open
    intro t
    rfl
  rw [← hi,← hj,Category.assoc,Category.assoc,T.puncture.2.2.1]

def across (T : LocalReplacement A) (r : Modification W X) : T.T.F ≃+* W.F :=
  (identify T).symm.trans r.pull

theorem across_inverse (T : LocalReplacement A) (r : Modification W X) (s : X.F) :
    (across T r).symm (r.pull s) = identify T s := by
  change identify T (r.pull.symm (r.pull s)) = _
  rw [RingEquiv.symm_apply_apply]

theorem liftLocal {O : Variety k} {D : CommRingCat.{u}} [IsLocalRing D]
    (i : O.S ⟶ X.S) [IsOpenImmersion i] (a : Spec D ⟶ X.S)
    (h : a (IsLocalRing.closedPoint D) ∈ Set.range i) : ∃ b, b ≫ i = a := by
  have hr : Set.range a ⊆ Set.range i := by
    rintro _ ⟨x,rfl⟩
    have hs : x ⤳ IsLocalRing.closedPoint D := (PrimeSpectrum.le_iff_specializes _ _).mp
      (IsLocalRing.le_maximalIdeal x.isPrime.ne_top)
    exact (hs.map a.continuous).mem_open i.isOpenEmbedding.isOpen_range h
  exact ⟨_,IsOpenImmersion.lift_fac i a hr⟩

end BCHM.BPF.Patch
end
