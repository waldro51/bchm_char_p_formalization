module

public import BCHM.Types.BasePointFree
public import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical TensorProduct
universe u
namespace BCHM.BPF
namespace ScalarChange

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X Y : Scheme.{u}} {f : Y ⟶ X}
variable {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of K)}

private def scalarMap {F : Type u} [Field F] {S : Scheme.{u}}
    (a : S ⟶ Spec (CommRingCat.of F)) (V : S.Opens) : CommRingCat.of F ⟶ Γ(S,V) :=
  (Scheme.ΓSpecIso _).inv ≫
    a.appLE ⊤ V (le_of_le_of_eq le_top (Scheme.Hom.preimage_top a).symm)

private theorem scalarMap_restrict {F : Type u} [Field F] {S : Scheme.{u}}
    (a : S ⟶ Spec (CommRingCat.of F)) {V W : S.Opens} (h : W ≤ V) :
    scalarMap a V ≫ S.presheaf.map (homOfLE h).op = scalarMap a W := by
  have he := a.appLE_map (U := ⊤) (V := V) (V' := W)
    (le_of_le_of_eq le_top (Scheme.Hom.preimage_top a).symm) (homOfLE h).op
  exact (Category.assoc _ _ _).trans (congrArg (fun t => (Scheme.ΓSpecIso _).inv ≫ t) he)

private abbrev sectionAlgebra (p : X ⟶ Spec (CommRingCat.of k)) (V : X.Opens) :
    Algebra k Γ(X,V) := (scalarMap p V).hom.toAlgebra

variable (H : IsPullback f q p (Spec.map (CommRingCat.ofHom (algebraMap k K))))

include H in
private theorem scalarPushout (V : X.affineOpens) :
    IsPushout (scalarMap p V.1) (CommRingCat.ofHom (algebraMap k K))
      (f.app V.1) (scalarMap q (f ⁻¹ᵁ V.1)) := by
  have h := isPushout_appLE_of_isPullback H (isAffineOpen_top _) V.2
      (le_of_le_of_eq le_top (Scheme.Hom.preimage_top p).symm)
      (isAffineOpen_top _) (le_of_le_of_eq le_top
        (Scheme.Hom.preimage_top (Spec.map (CommRingCat.ofHom (algebraMap k K)))).symm)
      (show f ⁻¹ᵁ V.1 = f ⁻¹ᵁ V.1 ⊓ q ⁻¹ᵁ ⊤ by simp)
  refine h.of_iso (Scheme.ΓSpecIso _) (Iso.refl _) (Scheme.ΓSpecIso _) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · simp [scalarMap]
  · change (Spec.map (CommRingCat.ofHom (algebraMap k K))).appTop ≫ (Scheme.ΓSpecIso _).hom =
      (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (algebraMap k K)
    exact Scheme.ΓSpecIso_naturality _
  · simp [Scheme.Hom.appLE_eq_app]
  · simp [scalarMap]

private def affineTensor (V : X.affineOpens) :
    letI := sectionAlgebra p V.1
    CommRingCat.of (Γ(X,V.1) ⊗[k] K) ≅ Γ(Y,f ⁻¹ᵁ V.1) :=
  letI := sectionAlgebra p V.1
  (CommRingCat.isPushout_tensorProduct k Γ(X,V.1) K).isoIsPushout _ _ (scalarPushout H V)

private theorem affineTensor_tmul (V : X.affineOpens) (a : Γ(X,V.1)) (b : K) :
    letI := sectionAlgebra p V.1
    (affineTensor H V).hom (a ⊗ₜ[k] b) = f.app V.1 a * scalarMap q (f ⁻¹ᵁ V.1) b := by
  letI := sectionAlgebra p V.1
  let h := CommRingCat.isPushout_tensorProduct k Γ(X,V.1) K
  have el := IsPushout.inl_isoIsPushout_hom _ _ h (scalarPushout H V)
  have er := IsPushout.inr_isoIsPushout_hom _ _ h (scalarPushout H V)
  rw [show a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : K)) * ((1 : Γ(X,V.1)) ⊗ₜ[k] b) by simp, map_mul]
  exact congrArg₂ (· * ·)
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom el) a)
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom er) b)

variable {ι : Type u} (b : Module.Basis ι k K)

private def affineCoefficient (V : X.affineOpens) (i : ι) :
    Γ(Y,f ⁻¹ᵁ V.1) →+ Γ(X,V.1) :=
  letI := sectionAlgebra p V.1
  ((Finsupp.lapply i : (ι →₀ Γ(X,V.1)) →ₗ[k] Γ(X,V.1)).toAddMonoidHom.comp
    (TensorProduct.equivFinsuppOfBasisRight b).toLinearMap.toAddMonoidHom).comp
      (affineTensor H V).inv.hom.toAddMonoidHom

private theorem affineCoefficient_pure (V : X.affineOpens) (i : ι)
    (a : Γ(X,V.1)) (c : K) :
    affineCoefficient H b V i (f.app V.1 a * scalarMap q (f ⁻¹ᵁ V.1) c) =
      scalarMap p V.1 (b.repr c i) * a := by
  letI := sectionAlgebra p V.1
  rw [← affineTensor_tmul H V]
  change (TensorProduct.equivFinsuppOfBasisRight b
    ((affineTensor H V).inv ((affineTensor H V).hom (a ⊗ₜ[k] c)))) i = _
  rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply,
    TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, Algebra.smul_def] <;> rfl

include H in
private theorem affine_induction (V : X.affineOpens) {F : Γ(Y,f ⁻¹ᵁ V.1) → Prop}
    (hp : ∀ a c, F (f.app V.1 a * scalarMap q (f ⁻¹ᵁ V.1) c))
    (ha : ∀ x y, F x → F y → F (x+y)) (x : Γ(Y,f ⁻¹ᵁ V.1)) : F x := by
  letI := sectionAlgebra p V.1
  have h : ∀ t : Γ(X,V.1) ⊗[k] K, F ((affineTensor H V).hom t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a c => exact (affineTensor_tmul H V a c).symm ▸ hp a c
    | add a c ha' hc' => simpa only [map_add] using ha _ _ ha' hc'
  have hx := h ((affineTensor H V).inv x)
  rwa [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply] at hx

private theorem affineCoefficient_restrict (V W : X.affineOpens) (h : W.1 ≤ V.1)
    (i : ι) (x : Γ(Y,f ⁻¹ᵁ V.1)) :
    affineCoefficient H b W i
      (Y.presheaf.map (homOfLE (f.preimage_mono h)).op x) =
    X.presheaf.map (homOfLE h).op (affineCoefficient H b V i x) := by
  apply affine_induction H V (x := x)
  · intro a c
    have hm : f.app V.1 ≫ Y.presheaf.map (homOfLE (f.preimage_mono h)).op =
        X.presheaf.map (homOfLE h).op ≫ f.app W.1 := by
      rw [f.app_eq_appLE, f.app_eq_appLE, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
    have hf := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hm) a
    have hq := DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (scalarMap_restrict q (f.preimage_mono h))) c
    have hA := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (scalarMap_restrict p h))
      (b.repr c i)
    change Y.presheaf.map (homOfLE (f.preimage_mono h)).op (f.app V.1 a) =
      f.app W.1 (X.presheaf.map (homOfLE h).op a) at hf
    rw [map_mul,hf,show Y.presheaf.map (homOfLE (f.preimage_mono h)).op
      (scalarMap q (f ⁻¹ᵁ V.1) c) = scalarMap q (f ⁻¹ᵁ W.1) c from hq,
      affineCoefficient_pure,affineCoefficient_pure,map_mul]
    exact congrArg (· * X.presheaf.map (homOfLE h).op a) hA.symm
  · intros
    simp_all only [map_add]

private theorem affineCoefficient_mul (V : X.affineOpens) (i : ι)
    (a : Γ(X,V.1)) (x : Γ(Y,f ⁻¹ᵁ V.1)) :
    affineCoefficient H b V i (f.app V.1 a * x) = a * affineCoefficient H b V i x := by
  apply affine_induction H V (x := x)
  · intro d c
    rw [← mul_assoc, ← map_mul, affineCoefficient_pure, affineCoefficient_pure]
    ac_rfl
  · intros
    simp_all only [mul_add, map_add]

private theorem affineCover (V : X.Opens) :
    V ≤ ⨆ W : {W : X.affineOpens // W.1 ≤ V}, W.val.1 := by
  intro x hx
  obtain ⟨W,hW,hxW,hWV⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  exact Opens.mem_iSup.mpr ⟨⟨⟨W,hW⟩,hWV⟩,hxW⟩

private def pullRestrict (f : Y ⟶ X) (V W : X.Opens) (h : W ≤ V) :
    Γ(Y,f ⁻¹ᵁ V) ⟶ Γ(Y,f ⁻¹ᵁ W) :=
  Y.presheaf.map (homOfLE (f.preimage_mono h)).op

private theorem pullRestrict_trans {V W Z : X.Opens} (h : W ≤ V) (g : Z ≤ W) :
    pullRestrict f V W h ≫ pullRestrict f W Z g = pullRestrict f V Z (g.trans h) := by
  unfold pullRestrict
  rw [← Functor.map_comp]
  rfl

private theorem restrict_trans {V W Z : X.Opens} (h : W ≤ V) (g : Z ≤ W) :
    X.presheaf.map (homOfLE h).op ≫ X.presheaf.map (homOfLE g).op =
      X.presheaf.map (homOfLE (g.trans h)).op := by
  rw [← Functor.map_comp] <;> rfl

private theorem restrict_pull (V W : X.Opens) (h : W ≤ V) (a : Γ(X,V)) :
    pullRestrict f V W h (f.app V a) =
      f.app W (X.presheaf.map (homOfLE h).op a) := by
  have he : f.app V ≫ pullRestrict f V W h =
      X.presheaf.map (homOfLE h).op ≫ f.app W := by
    rw [pullRestrict, f.app_eq_appLE, f.app_eq_appLE, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) a

private theorem coefficientExists (V : X.Opens) (i : ι) (x : Γ(Y,f ⁻¹ᵁ V)) :
    ∃ c : Γ(X,V), ∀ (W : X.affineOpens) (h : W.1 ≤ V),
      X.presheaf.map (homOfLE h).op c = affineCoefficient H b W i (pullRestrict f V W.1 h x) := by
  let I := {W : X.affineOpens // W.1 ≤ V}
  let A : I → X.Opens := fun W => W.val.1
  let s (W : I) : Γ(X,A W) := affineCoefficient H b W.val i (pullRestrict f V (A W) W.property x)
  have hc : ∀ W Z : I, X.presheaf.map (homOfLE (inf_le_left : A W ⊓ A Z ≤ A W)).op (s W) =
      X.presheaf.map (homOfLE (inf_le_right : A W ⊓ A Z ≤ A Z)).op (s Z) := by
    intro W Z
    let B := A W ⊓ A Z
    apply X.sheaf.eq_of_locally_eq'
      (fun T : {T : X.affineOpens // T.1 ≤ B} => T.val.1) B
      (fun T => homOfLE T.property) (affineCover B)
    intro T
    have hw : T.val.1 ≤ A W := T.property.trans inf_le_left
    have hz : T.val.1 ≤ A Z := T.property.trans inf_le_right
    change X.presheaf.map (homOfLE T.property).op
        (X.presheaf.map (homOfLE (inf_le_left : B ≤ A W)).op (s W)) =
      X.presheaf.map (homOfLE T.property).op
        (X.presheaf.map (homOfLE (inf_le_right : B ≤ A Z)).op (s Z))
    rw [← CommRingCat.comp_apply, restrict_trans, ← CommRingCat.comp_apply, restrict_trans]
    change X.presheaf.map (homOfLE hw).op (s W) = X.presheaf.map (homOfLE hz).op (s Z)
    change X.presheaf.map (homOfLE hw).op
        (affineCoefficient H b W.val i (pullRestrict f V (A W) W.property x)) =
      X.presheaf.map (homOfLE hz).op
        (affineCoefficient H b Z.val i (pullRestrict f V (A Z) Z.property x))
    rw [← affineCoefficient_restrict H b W.val T.val hw,
      ← affineCoefficient_restrict H b Z.val T.val hz]
    change affineCoefficient H b T.val i
        (pullRestrict f (A W) T.val.1 hw (pullRestrict f V (A W) W.property x)) =
      affineCoefficient H b T.val i
        (pullRestrict f (A Z) T.val.1 hz (pullRestrict f V (A Z) Z.property x))
    rw [← CommRingCat.comp_apply, pullRestrict_trans, ← CommRingCat.comp_apply, pullRestrict_trans]
  obtain ⟨c,hc',_⟩ := X.sheaf.existsUnique_gluing' A V (fun W => homOfLE W.property)
    (affineCover V) s hc
  exact ⟨c,fun W h => hc' ⟨W,h⟩⟩

private def coefficient (V : X.Opens) (i : ι) (x : Γ(Y,f ⁻¹ᵁ V)) : Γ(X,V) :=
  (coefficientExists H b V i x).choose

private theorem coefficient_affineRestrict (V : X.Opens) (W : X.affineOpens)
    (h : W.1 ≤ V) (i : ι) (x : Γ(Y,f ⁻¹ᵁ V)) :
    X.presheaf.map (homOfLE h).op (coefficient H b V i x) =
      affineCoefficient H b W i (pullRestrict f V W.1 h x) :=
  (coefficientExists H b V i x).choose_spec W h

private theorem coefficient_restrict {V W : X.Opens} (h : W ≤ V)
    (i : ι) (x : Γ(Y,f ⁻¹ᵁ V)) :
    X.presheaf.map (homOfLE h).op (coefficient H b V i x) =
      coefficient H b W i (pullRestrict f V W h x) := by
  apply X.sheaf.eq_of_locally_eq'
    (fun T : {T : X.affineOpens // T.1 ≤ W} => T.val.1) W
    (fun T => homOfLE T.property) (affineCover W)
  intro T
  change X.presheaf.map (homOfLE T.property).op
      (X.presheaf.map (homOfLE h).op (coefficient H b V i x)) =
    X.presheaf.map (homOfLE T.property).op (coefficient H b W i (pullRestrict f V W h x))
  rw [← CommRingCat.comp_apply, restrict_trans, coefficient_affineRestrict, coefficient_affineRestrict]
  rw [← CommRingCat.comp_apply, pullRestrict_trans]

private theorem coefficient_mul (V : X.Opens) (i : ι)
    (a : Γ(X,V)) (x : Γ(Y,f ⁻¹ᵁ V)) :
    coefficient H b V i (f.app V a * x) = a * coefficient H b V i x := by
  apply X.sheaf.eq_of_locally_eq'
    (fun T : {T : X.affineOpens // T.1 ≤ V} => T.val.1) V
    (fun T => homOfLE T.property) (affineCover V)
  intro T
  change X.presheaf.map (homOfLE T.property).op (coefficient H b V i (f.app V a * x)) =
    X.presheaf.map (homOfLE T.property).op (a * coefficient H b V i x)
  rw [map_mul, coefficient_affineRestrict, coefficient_affineRestrict, map_mul,
    restrict_pull, affineCoefficient_mul]

private theorem affineCoefficient_decompose (V : X.affineOpens) (x : Γ(Y,f ⁻¹ᵁ V.1)) :
    ∃ J : Finset ι, x = ∑ i ∈ J, f.app V.1 (affineCoefficient H b V i x) *
        scalarMap q (f ⁻¹ᵁ V.1) (b i) := by
  letI := sectionAlgebra p V.1
  let z := (affineTensor H V).inv x
  let v := (TensorProduct.equivFinsuppOfBasisRight b) z
  refine ⟨v.support, ?_⟩
  have h := (TensorProduct.equivFinsuppOfBasisRight b).symm_apply_apply z
  rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply] at h
  calc
    x = (affineTensor H V).hom z := by
      change x = (affineTensor H V).hom ((affineTensor H V).inv x)
      rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
    _ = (affineTensor H V).hom (v.sum fun i m => m ⊗ₜ[k] b i) :=
      congrArg (fun t : Γ(X,V.1) ⊗[k] K => (affineTensor H V).hom t) h.symm
    _ = ∑ i ∈ v.support, f.app V.1 (affineCoefficient H b V i x) *
          scalarMap q (f ⁻¹ᵁ V.1) (b i) := by
      rw [Finsupp.sum,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact affineTensor_tmul H V (v i) (b i)

private theorem exists_unit_coefficient (V : X.Opens) (s : Γ(Y,f ⁻¹ᵁ V))
    {y : Y} (hy : y ∈ f ⁻¹ᵁ V)
    (hu : IsUnit (Y.presheaf.germ _ y hy s)) :
    ∃ i, IsUnit (X.presheaf.germ V (f y) hy (coefficient H b V i s)) := by
  by_contra h
  push Not at h
  obtain ⟨W,hW,hyW,hWV⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show f y ∈ V from hy)
  let A : X.affineOpens := ⟨W,hW⟩
  let z := pullRestrict f V W hWV s
  let m := IsLocalRing.maximalIdeal (Y.presheaf.stalk y)
  have hn (i : ι) : Y.presheaf.germ (f ⁻¹ᵁ W) y hyW
      (f.app W (affineCoefficient H b A i z)) ∈ m := by
    change _ ∈ IsLocalRing.maximalIdeal _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Scheme.Hom.germ_stalkMap_apply]
    change ¬ IsUnit ((f.stalkMap y).hom _)
    rw [isUnit_map_iff]
    have he := congrArg (X.presheaf.germ W (f y) hyW)
      (coefficient_affineRestrict H b V A hWV i s)
    rw [TopCat.Presheaf.germ_res_apply] at he
    exact he ▸ h i
  obtain ⟨J,hJ⟩ := affineCoefficient_decompose H b A z
  have hm : Y.presheaf.germ (f ⁻¹ᵁ W) y hyW z ∈ m := by
    rw [hJ,map_sum]
    apply m.sum_mem
    intro i _
    rw [map_mul]
    exact m.mul_mem_right _ (hn i)
  let hy' : y ∈ f ⁻¹ᵁ W := hyW
  have hres := TopCat.Presheaf.germ_res_apply Y.presheaf
    (homOfLE (f.preimage_mono hWV)) y hy' s
  have hmem : Y.presheaf.germ (f ⁻¹ᵁ V) y hy s ∈ m := hres ▸ hm
  exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hmem)) hu

theorem surjective (H : IsPullback f q p (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    Surjective f :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback H.flip inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- Generation of a prescribed power descends under scalar extension on any open. -/
theorem generates (H : IsPullback f q p (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (P : Line X) (n : ℕ) (O : X.Opens) (hg : Generates P f n (f ⁻¹ᵁ O)) :
    Generates P (𝟙 X) n O := by
  have : Surjective f := surjective H
  let b := Module.Free.chooseBasis k K
  intro x hx
  obtain ⟨y,rfl⟩ := f.surjective x
  obtain ⟨s,hs,j,hj,hunit⟩ := hg y hx
  let A := fun i => O ⊓ P.V i
  let z (i : P.I) : Γ(Y,f ⁻¹ᵁ A i) := s i
  have huz : IsUnit (Y.presheaf.germ (f ⁻¹ᵁ A j) y hj (z j)) := by
    simpa only [z,A,Scheme.Hom.preimage_inf] using hunit
  obtain ⟨e,he⟩ := exists_unit_coefficient H b (A j) (z j) hj huz
  let a := fun i => coefficient H b (A i) e (z i)
  refine ⟨a,?_ ,j,hj,he⟩
  intro i l x hx hi hl
  let W := A i ⊓ A l
  have hWi : W ≤ A i := inf_le_left
  have hWl : W ≤ A l := inf_le_right
  have hW : W ≤ P.V i ⊓ P.V l :=
    le_inf (hWi.trans inf_le_right) (hWl.trans inf_le_right)
  let c := (X.presheaf.map (homOfLE hW).op (P.u i l).val)^n
  have hsec : pullRestrict f (A i) W hWi (z i) =
      f.app W c * pullRestrict f (A l) W hWl (z l) := by
    apply TopCat.Presheaf.section_ext Y.sheaf
    intro t ht
    change Y.presheaf.germ (f ⁻¹ᵁ W) t ht _ = Y.presheaf.germ (f ⁻¹ᵁ W) t ht _
    rw [map_mul]
    unfold pullRestrict
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply,
      ← Scheme.Hom.germ_stalkMap_apply]
    dsimp [c]
    rw [map_pow, map_pow, TopCat.Presheaf.germ_res_apply]
    simpa only [z,A,Scheme.Hom.preimage_inf] using hs i l t ht.1.1 ht.1.2 ht.2.2
  have heq : X.presheaf.map (homOfLE hWi).op (a i) =
      c * X.presheaf.map (homOfLE hWl).op (a l) := by
    change X.presheaf.map (homOfLE hWi).op (coefficient H b _ e _) =
      c * X.presheaf.map (homOfLE hWl).op (coefficient H b _ e _)
    rw [coefficient_restrict, coefficient_restrict, hsec, coefficient_mul]
  have h := congrArg (X.presheaf.germ W x ⟨⟨hx,hi⟩,⟨hx,hl⟩⟩) heq
  rw [map_mul, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at h
  dsimp [c] at h
  rw [map_pow, TopCat.Presheaf.germ_res_apply] at h
  erw [Scheme.Hom.stalkMap_id,CommRingCat.id_apply]
  exact h

end ScalarChange

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X Y : Scheme.{u}} {f : Y ⟶ X}

/-- A relative affine cover may be pulled back along the scalar extension. -/
theorem fieldGenerationProof
    {U : Scheme.{u}} {π : X ⟶ U} {pU : U ⟶ Spec (CommRingCat.of k)}
    {T : Scheme.{u}} {g : T ⟶ U} {v : Y ⟶ T} {t : T ⟶ Spec (CommRingCat.of K)}
    (ht : IsPullback g t pU (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (hs : IsPullback f v π g) (P : Line X) (n : ℕ)
    (h : ∀ V : T.affineOpens, Generates P f n (v ⁻¹ᵁ V.1)) :
    ∀ V : U.affineOpens, Generates P (𝟙 X) n (π ⁻¹ᵁ V.1) := by
  have : IsAffineHom g :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback ht.flip inferInstance
  intro V
  have he : f ⁻¹ᵁ (π ⁻¹ᵁ V.1) = v ⁻¹ᵁ (g ⁻¹ᵁ V.1) := by
    ext x
    change π (f x) ∈ V.1 ↔ g (v x) ∈ V.1
    rw [← Scheme.Hom.comp_apply, hs.w, Scheme.Hom.comp_apply]
  have h' := h ⟨g ⁻¹ᵁ V.1,V.2.preimage g⟩
  rw [← he] at h'
  exact ScalarChange.generates (hs.paste_vert ht) P n _ h'

end BCHM.BPF
end
