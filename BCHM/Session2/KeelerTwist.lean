module

public import BCHM.Session2.KeelerNegative
public import StacksFrontier.AlgebraicGeometry.AmpleGlobalGeneration.Twist
public import StacksFrontier.AlgebraicGeometry.AmplePositivePower.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.TensorPower
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Move the negative twist across the map. Tensoring by an invertible
module preserves cokernels and does not enlarge their support. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.Ample Stacks.RelativeVeryAmple Stacks.Frobenius Stacks.Algebraization
open Stacks.ModuleStalkSpecialization
open Stacks.AlgebraicGeometry.HigherRankIrreducibleDevissage
open scoped Classical TensorProduct
universe u
namespace BCHM.Comparison.Keeler

attribute [local implicit_reducible] TopCat.Presheaf.stalk TopCat.Presheaf.stalkFunctor


variable {X : Scheme.{u}}

theorem tensorSupport (P T : X.Modules) :
    SheafOfModules.supp (tensorModules X P T) ⊆ SheafOfModules.supp P := by
  intro x hx
  by_contra h
  have : Subsingleton (P.presheaf.stalk x) := not_nontrivial_iff_subsingleton.mp
    (fun h' => h ((SheafOfModules.mem_supp_iff_nontrivial_stalk P x).mpr h'))
  letI := stalkModule P x
  letI := stalkModule T x
  let e := tensorStalkEquiv (X := X) P T x
  have z (v : P.presheaf.stalk x ⊗[X.presheaf.stalk x] T.presheaf.stalk x) : v = 0 := by
    induction v using TensorProduct.induction_on with
    | zero => rfl
    | tmul u t => rw [Subsingleton.elim u 0,TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha,hb,add_zero]
  obtain ⟨a,ha⟩ := hx
  exact ha (e.injective ((z _).trans (map_zero _).symm))

theorem suppIso {U V : X.Modules} (e : U ≅ V) : SheafOfModules.supp V ⊆ SheafOfModules.supp U :=
  supp_of_epi e.hom

theorem suppCoker {U V : X.Modules} (g : U ⟶ V) :
    SheafOfModules.supp (cokernel g) ⊆ SheafOfModules.supp V :=
  by
    have h : Epi (cokernel.π g) := by infer_instance
    exact @supp_of_epi X V (cokernel g) (cokernel.π g) h

theorem changeCokernel {P Q U V : X.Modules} (u : U ≅ P) (v : Q ≅ V)
    (g : P ⟶ Q) :
    SheafOfModules.supp (cokernel (u.hom ≫ g ≫ v.hom)) ⊆
      SheafOfModules.supp (cokernel g) :=
  by
    have he : g ≫ v.hom = u.symm.hom ≫ (u.hom ≫ g ≫ v.hom) := (u.inv_hom_id_assoc _).symm
    let e := cokernel.mapIso (C := X.Modules) g _ u.symm v he
    exact suppIso (X := X) e


theorem moveTwist (L : X.Modules) [IsInvertibleModule X L] (P Q : X.Modules)
    (d : ℤ) (g : tensorModules X P (tensorPowModule X L (-d)) ⟶ Q) :
    ∃ f : P ⟶ tensorModules X Q (tensorPowModule X L d),
      SheafOfModules.supp (cokernel f) ⊆ SheafOfModules.supp (cokernel g) := by
  let T := tensorPowModule X L d
  let G : X.Modules ⥤ X.Modules := (Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).flip.obj T
  have : G.IsEquivalence := isEquivalence_tensorRightFunctor_of_isInvertibleModule X T
  let e : tensorModules X (tensorPowModule X L (-d)) T ≅ unitModule X :=
    tensorPowModuleAddIso X L (-d) d ≪≫ tensorPowModuleCongr X L (neg_add_cancel d) ≪≫
      tensorPowModuleZeroIso X L
  let u : P ≅ G.obj (tensorModules X P (tensorPowModule X L (-d))) :=
    (Stacks.SheafOfModules.Invertible.tensorProductAssociator X.presheaf
        X.ringCatSheaf.property P (tensorPowModule X L (-d)) T ≪≫
      tensorModulesMapIso X (Iso.refl P) e ≪≫
      Stacks.SheafOfModules.Invertible.tensorProductRightUnitor X.presheaf
        X.ringCatSheaf.property P).symm
  let v := Iso.refl (tensorModules X Q (tensorPowModule X L d))
  refine ⟨u.hom ≫ G.map g ≫ v.hom,(changeCokernel u v (G.map g)).trans ?_⟩
  exact (supp_of_epi (PreservesCokernel.iso G g).hom).trans
    (tensorSupport _ (tensorPowModule X L d))

theorem twistedMap [IsNoetherian X] (L : X.Modules) [IsInvertibleModule X L]
    (ha : Stacks.Ample.IsAmple X L) (P Q : X.Modules) [P.IsCoherent] [Q.IsCoherent]
    (x : X) (hx : x ∈ SheafOfModules.supp P)
    (hs : letI := stalkModule Q x
          IsSimpleModule (X.presheaf.stalk x) (Q.presheaf.stalk x))
    (k : ℕ) (hk : 0 < k) :
    ∃ (a : ℕ) (f : P ⟶ tensorModules X Q (tensorPowModule X L (a:ℤ))),
      k ∣ a ∧ SheafOfModules.supp (cokernel f) ⊂ SheafOfModules.supp Q := by
  let W := tensorPowModule X L (k:ℤ)
  have hW := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple L k hk ha
  obtain ⟨d,hd,g,hg⟩ := negativeMap W hW P Q x hx hs
  obtain ⟨f,hf⟩ := moveTwist W P Q d g
  let b := d.toNat
  have he : (b:ℤ) = d := Int.toNat_of_nonneg hd
  let e := tensorPowModuleCongr X W he.symm ≪≫
    tensorPowModulePowIso X L (k:ℤ) b ≪≫ tensorPowModuleCongr X L (Nat.cast_mul k b).symm
  let v := tensorModulesMapIso X (Iso.refl Q) e
  have hQ : x ∈ SheafOfModules.supp Q :=
    (SheafOfModules.mem_supp_iff_nontrivial_stalk Q x).mpr (by
      letI := stalkModule Q x
      have : IsSimpleModule (X.presheaf.stalk x) (Q.presheaf.stalk x) := hs
      exact @IsSimpleModule.nontrivial (X.presheaf.stalk x) _ (Q.presheaf.stalk x) _ (stalkModule Q x) hs)
  have hsub := (changeCokernel (Iso.refl P) v f).trans hf
  exact ⟨k*b,(Iso.refl P).hom ≫ f ≫ v.hom,dvd_mul_right _ _,
    hsub.trans (suppCoker (X := X) g),fun h => hg (hsub (h hQ))⟩

end BCHM.Comparison.Keeler
end
