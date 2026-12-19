module

public import BCHM.Session5.MovFieldChain
public import BCHM.Session5.MovPoint
public import BCHM.Session1.LayerPoint
public import BCHM.Session5.MovFieldModel
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Specialization of a countable field of rational functions at a
very general closed point, together with its lift to the stalk. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical TensorProduct
universe u
namespace BCHM.NV.FieldJet
open Session1.Loss
variable {k : Type u} [Field k] {X : Variety k}
attribute [local instance] Variety.scalars stalkScalar residueScalar
variable {K : Subfield k} {L : IntermediateField K X.F}

lemma closedSpecialization [IsAlgClosed k] (hp : IsHProjective X.toSpec)
    {x : X.S} (hx : IsClosed ({x} : Set X.S)) :
    Function.Bijective (algebraMap k (X.S.residueField x)) := by
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  let f := X.S.fromSpecResidueField x ≫ X.toSpec
  have eq : f.appTop ≫ (Scheme.ΓSpecIso (X.S.residueField x)).hom =
      X.toSpec.appTop ≫ X.S.Γevaluation x := by
    unfold f
    rw [← X.toSpec.SpecMap_residueFieldMap_fromSpecResidueField x]
    simp only [Scheme.fromSpecResidueField, Spec.fromSpecStalk_eq, ← Spec.map_comp,
      Scheme.ΓSpecIso_naturality, ← Scheme.Γevaluation_naturality, Category.assoc,
      Iso.hom_inv_id_assoc]
    rfl
  change Function.Bijective (((Scheme.ΓSpecIso (.of k)).inv ≫
    X.toSpec.appTop ≫ X.S.Γevaluation x).hom : k →+* _)
  rw [← eq]
  apply IsAlgClosed.ringHom_bijective_of_isIntegral
  apply RingHom.isIntegral_respectsIso.2
    (e := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv)
  apply RingHom.isIntegral_respectsIso.1
    (e := (Scheme.ΓSpecIso (X.S.residueField x)).commRingCatIsoToRingEquiv)
  exact isIntegral_appTop_of_universallyClosed f

structure At (L : IntermediateField K X.F) (x : X.S) where
  lift : L →ₐ[K] X.S.presheaf.stalk x
  spec : X.S.presheaf.stalk x →ₐ[k] k
  image : ∀ t : L, incl X x (lift t) = t.val
  ker : ∀ a, spec a = 0 ↔ a ∈ IsLocalRing.maximalIdeal _

namespace At
variable {x : X.S}

def value (A : At L x) : L →ₐ[K] k :=
  (A.spec.restrictScalars K).comp A.lift

lemma exists_at [IsAlgClosed k] (hp : IsHProjective X.toSpec)
    (hx : IsClosed ({x} : Set X.S))
    (h : ∀ a : L, ∃ b, incl X x b = a.val) : Nonempty (At L x) := by
  choose t ht using h
  have hi : Function.Injective (incl X x) :=
    IsFractionRing.injective (X.S.presheaf.stalk x) X.S.functionField
  let g : L →ₐ[K] X.S.presheaf.stalk x := {
    toFun := t
    map_one' := hi (by rw [ht,map_one]; rfl)
    map_zero' := hi (by rw [ht,map_zero]; rfl)
    map_mul' a b := hi (by rw [ht,map_mul,ht,ht]; rfl)
    map_add' a b := hi (by rw [ht,map_add,ht,ht]; rfl)
    commutes' c := hi (by
      rw [ht,IsScalarTower.algebraMap_apply K k (X.S.presheaf.stalk x),(incl X x).commutes]
      rfl) }
  let e : k ≃ₐ[k] X.S.residueField x :=
    AlgEquiv.ofBijective (Algebra.ofId k _) (closedSpecialization hp hx)
  refine ⟨g,e.symm.toAlgHom.comp (reduce X x),ht,fun a => ?_⟩
  change e.symm (IsLocalRing.residue _ a) = 0 ↔ _
  rw [← IsLocalRing.residue_eq_zero_iff]
  exact ⟨fun h => e.symm.injective (h.trans (map_zero _).symm),fun h => by rw [h]; exact map_zero e.symm⟩

lemma unique (A B : At L x) (t : L) : A.value t = B.value t := by
  have hi : Function.Injective (incl X x) :=
    IsFractionRing.injective (X.S.presheaf.stalk x) X.S.functionField
  have ht := hi ((A.image t).trans (B.image t).symm)
  have h := (A.ker (A.lift t - algebraMap k _ (A.value t))).mp (by
    rw [map_sub,A.spec.commutes]; exact sub_self _)
  have h' := (B.ker _).mpr h
  rw [map_sub,B.spec.commutes,ht] at h'
  exact (sub_eq_zero.mp h').symm

lemma general [IsAlgClosed k] [Countable L] (hp : IsHProjective X.toSpec) :
    VeryGeneral X (fun x => Nonempty (At L x)) := by
  have h (a : L) : VeryGeneral X (fun x => ∃ b, incl X x b = a.val) := by
    obtain ⟨U,hU,s,hs⟩ := X.S.presheaf.exists_germ_eq (x := genericPoint X.S) a.val
    have : Nonempty U := ⟨⟨_,hU⟩⟩
    exact (VeryGeneral.ofOpen U ⟨_,hU⟩).imp fun x hx =>
      ⟨X.S.presheaf.germ _ _ hx s,(X.S.algebraMap_germ_eq_germToFunctionField hx s).trans hs⟩
  obtain ⟨Z,hZ,h'⟩ := VeryGeneral.ofCountable _ h
  exact ⟨Z,hZ,fun x hx hx' => exists_at hp hx (h' x hx hx')⟩

lemma evaluate {ι : Type u} [Fintype ι] (A : At L x)
    (c : ι → k) (v : ι → L) :
    incl X x (∑ i, c i • A.lift (v i)) = ∑ i, c i • (v i).val := by
  simp only [map_sum,map_smul,A.image]

lemma evaluate_spec {ι : Type u} [Fintype ι] (A : At L x) (c : ι → k) (v : ι → L) :
    A.spec (∑ i, c i • A.lift (v i)) = ∑ i, c i * A.value (v i) := by
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

lemma high {ι : Type u} [Fintype ι] (A : At L x) (c : ι → k) (v : ι → L) {m : ℕ}
    (h : (∑ i, c i ⊗ₜ[K] v i) ∈ ideal A.value ^ m) :
    ∑ i, c i • A.lift (v i) ∈ IsLocalRing.maximalIdeal (X.S.presheaf.stalk x) ^ m := by
  let g : k ⊗[K] L →ₐ[k] X.S.presheaf.stalk x :=
    Algebra.TensorProduct.lift (Algebra.ofId k _) A.lift (fun _ _ => Commute.all _ _)
  have he (a : k) (b : L) : g (a ⊗ₜ[K] b) = a • A.lift b := (Algebra.smul_def a _).symm
  have hg : (ideal A.value).map g ≤ IsLocalRing.maximalIdeal _ := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro u hu
    exact (A.ker _).mp (show A.spec (g u) = 0 from by
      suffices A.spec (g u) = augment A.value u from this.trans hu
      clear hu
      induction u using TensorProduct.inductionOn with
      | tmul a b => rw [he,map_smul,smul_eq_mul,aug_tmul]; rfl
      | add _ _ hi hj => simp only [map_add,hi,hj])
  have h' := Ideal.mem_map_of_mem g h
  rw [Ideal.map_pow] at h'
  simp only [map_sum,he] at h'
  exact Ideal.pow_right_mono hg m h'

end At
end BCHM.NV.FieldJet
end

