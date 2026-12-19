module

public import BCHM.Session4.EtSNC
import BCHM.Session3.ValEtale
import BCHM.Session5.FieldParameters
import BCHM.Session3.Exterior
import BCHM.Session3.ParameterForms

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u

namespace BCHM.Session4.EtaleChange

open BCHM.NV.ScalarExtension BCHM.Graphs BCHM.Comparison
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}
attribute [local instance] Variety.scalars

private theorem fieldScalars (f : Y.S ⟶ X.S) (hf : f ≫ X.toSpec = Y.toSpec)
    {τ : X.F →+* Y.F} (hτ : InducedField f τ)
    (y : Y.S) (c : k) : τ (algebraMap k X.F c) = algebraMap k Y.F c := by
  let := X.stalkScalars (f y)
  let := Y.stalkScalars y
  have hg := hτ.stalk y (algebraMap k (X.S.presheaf.stalk (f y)) c)
  rw [Expansion.stalk_base f hf y c] at hg
  unfold germ at hg
  have hX : algebraMap (X.S.presheaf.stalk (f y)) X.S.functionField
      (algebraMap k (X.S.presheaf.stalk (f y)) c) = algebraMap k X.F c :=
    X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _
  have hY : algebraMap (Y.S.presheaf.stalk y) Y.S.functionField
      (algebraMap k (Y.S.presheaf.stalk y) c) = algebraMap k Y.F c :=
    Y.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _
  exact (congrArg τ hX.symm).trans (hg.symm.trans hY)

/-- The local differential frames of a canonical divisor on a regular
variety pull back to local differential frames under an étale map. -/
theorem canonicalPull (f : Y.S ⟶ X.S) [Etale f] (hf : f ≫ X.toSpec = Y.toSpec)
    (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hdim : topologicalKrullDim Y.S = topologicalKrullDim X.S)
    {B K : Divisor X} (hSnc : ∀ x, SNCAt B x) (hK : IsCanonical K)
    {τ : X.F →+* Y.F} (hτ : InducedField f τ)
    {L : Divisor Y} (he : ExtendsEquation f τ K L) : IsCanonical L := by
  obtain ⟨n,hn,ω,hω,hωK⟩ := hK
  have hn' := hdim.trans hn
  obtain ⟨g,hsm,hwed⟩ := exteriorPull (k := k) (L := k) τ
    (fun c => by simpa only [Algebra.algebraMap_self,RingHom.id_apply] using fieldScalars f hf hτ (genericPoint Y.S) c) n
  have hframe (y : Y.S) :
      ∃ (r : X.F) (u : Fin n → Y.S.presheaf.stalk y), r ≠ 0 ∧
        LocalEquation K (f y) r⁻¹ ∧
        (letI := Y.stalkScalars y
         Submodule.span (Y.S.presheaf.stalk y) (Set.range fun i => D k _ (u i)) = ⊤) ∧
        exteriorPower.ιMulti Y.F n
          (fun i => D k Y.F (algebraMap (Y.S.presheaf.stalk y) Y.S.functionField (u i))) =
        τ r • g ω := by
    obtain ⟨_,m,t,hm,ht,_⟩ := hSnc (f y)
    obtain ⟨s,_,_,hs⟩ := X.parameters (f y) hn t hm ht
    let a := algebraMap (X.S.presheaf.stalk (f y)) X.S.functionField
    obtain ⟨r,hr⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn) hω
      (exteriorPower.ιMulti X.F n (fun i => D k X.F (a (s i))))
    have hr₀ : r ≠ 0 := fun hz =>
      nonzeroFrame _ hn s hs (hr.symm.trans (by rw [hz,zero_smul]))
    have hcoords : EtaleCoordinates X (f y) (a ∘ s) := ⟨s,rfl,hs⟩
    obtain ⟨u,hu',hu⟩ := hcoords.etale hτ hf y rfl
    have hcoe (i : Fin n) : algebraMap (Y.S.presheaf.stalk y) Y.S.functionField (u i) =
        τ (a (s i)) := (congrFun hu' i).symm
    refine ⟨r,u,hr₀,canonicalParameterEquation hx _ s hs ω hω hωK hr₀ hr.symm,hu,?_⟩
    simp only [hcoe]
    exact (hwed (a ∘ s)).symm.trans ((congrArg g hr.symm).trans (hsm r ω))
  have hg : g ω ≠ 0 := by
    obtain ⟨r,u,_,_,hu,hew⟩ := hframe (genericPoint Y.S)
    intro hz
    exact nonzeroFrame _ hn' u hu (hew.trans (by rw [hz,smul_zero]))
  refine ⟨n,hn',g ω,hg,fun Q => ?_⟩
  obtain ⟨r,u,hr,hK',hu,hg'⟩ := hframe Q.val
  refine ⟨-ord Q (τ r),?_,?_⟩
  · rw [he Q _ hK',map_inv₀,ord,ord,Scheme.ord_inv]
  rw [neg_neg]
  exact parameter_frame_order hy _ u hu _ hg ((map_ne_zero_iff _ τ.injective).mpr hr)
    hg' Q (specializes_refl _)

end BCHM.Session4.EtaleChange
end
