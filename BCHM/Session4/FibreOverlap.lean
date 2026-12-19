module

public import BCHM.Session4.FibreDiagram
import Mathlib.AlgebraicGeometry.Gluing

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4.Fibre
variable {S B T : Scheme.{u}} {π : S ⟶ B} {p : T ⟶ S}
  {U : B.Opens} {A W : S.Opens} {F : Type u} [Field F]

def chartMap (p : T ⟶ S) (hA : IsAffineOpen A) (s : Γ(S,A) ⟶ Γ(T,p ⁻¹ᵁ A)) :
    (p ⁻¹ᵁ A).toScheme ⟶ S :=
  (p ⁻¹ᵁ A).toSpecΓ ≫ Spec.map s ≫ hA.fromSpec

theorem chartMap_base (q : T ⟶ Spec (.of F)) (g : Γ(B,U) ⟶ CommRingCat.of F)
    (hU : IsAffineOpen U) (hA : IsAffineOpen A) (le : A ≤ π ⁻¹ᵁ U)
    (s : Γ(S,A) ⟶ Γ(T,p ⁻¹ᵁ A)) (hs : π.appLE U A le ≫ s = send q g (p ⁻¹ᵁ A)) :
    chartMap p hA s ≫ π = (p ⁻¹ᵁ A).ι ≫ q ≫ Spec.map g ≫ hU.fromSpec := by
  unfold chartMap
  rw [Category.assoc,Category.assoc,← IsAffineOpen.SpecMap_appLE_fromSpec π hU hA le,
    ← Category.assoc (Spec.map s),← Spec.map_comp,hs,← Category.assoc,send_spec]
  simp only [Category.assoc]

theorem chartMap_res (hW : IsAffineOpen W) (hA : IsAffineOpen A) (hw : W ≤ A)
    (s : Γ(S,A) ⟶ Γ(T,p ⁻¹ᵁ A)) (t : Γ(S,W) ⟶ Γ(T,p ⁻¹ᵁ W))
    (h : s ≫ T.presheaf.map (homOfLE (show p ⁻¹ᵁ W ≤ p ⁻¹ᵁ A from fun _ hx => hw hx)).op =
      S.presheaf.map (homOfLE hw).op ≫ t) :
    T.homOfLE (show p ⁻¹ᵁ W ≤ p ⁻¹ᵁ A from fun _ hx => hw hx) ≫ chartMap p hA s =
    chartMap p hW t := by
  unfold chartMap
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc,← Spec.map_comp_assoc,h,
    Spec.map_comp,Category.assoc,IsAffineOpen.map_fromSpec]

theorem chartMap_overlap (q : T ⟶ Spec (.of F)) (g : Γ(B,U) ⟶ CommRingCat.of F)
    (hW : IsAffineOpen W) (hA : IsAffineOpen A) (le : A ≤ π ⁻¹ᵁ U)
    (le' : W ≤ π ⁻¹ᵁ U) (hw : W ≤ A)
    (G : Set Γ(S,A)) (hG : ∀ {R : CommRingCat.{u}} (f g : Γ(S,A) ⟶ R),
      π.appLE U A le ≫ f = π.appLE U A le ≫ g → (∀ r ∈ G, f r = g r) → f = g)
    {s : Γ(S,A) ⟶ Γ(T,p ⁻¹ᵁ A)} {t : Γ(S,W) ⟶ Γ(T,p ⁻¹ᵁ W)}
    (hs : π.appLE U A le ≫ s = send q g (p ⁻¹ᵁ A)) (ht : π.appLE U W le' ≫ t = send q g (p ⁻¹ᵁ W))
    (hs' : ∀ r ∈ G, s r = p.app A r)
    (ht' : ∀ r ∈ G, t (S.presheaf.map (homOfLE hw).op r) = p.app W (S.presheaf.map (homOfLE hw).op r)) :
    T.homOfLE (show p ⁻¹ᵁ W ≤ p ⁻¹ᵁ A from fun _ hx => hw hx) ≫ chartMap p hA s =
    chartMap p hW t := by
  apply chartMap_res hW hA hw
  apply hG
  · rw [← Category.assoc,hs,send_res,← Category.assoc,Scheme.Hom.appLE_map,ht]
  · intro r hr
    rw [CommRingCat.comp_apply,CommRingCat.comp_apply,hs' _ hr,ht' _ hr]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (p.naturality (homOfLE hw).op).symm) r

theorem chartMap_app {f : T ⟶ S} (hA : IsAffineOpen A)
    {s : Γ(S,A) ⟶ Γ(T,p ⁻¹ᵁ A)}
    (he : (p ⁻¹ᵁ A).ι ≫ f = chartMap p hA s) :
    ∃ h : p ⁻¹ᵁ A ≤ f ⁻¹ᵁ A, f.appLE A (p ⁻¹ᵁ A) h = s := by
  have h : p ⁻¹ᵁ A ≤ f ⁻¹ᵁ A := by
    intro x hx
    let y : p ⁻¹ᵁ A := ⟨x,hx⟩
    change ((p ⁻¹ᵁ A).ι ≫ f) y ∈ A
    rw [he]
    exact hA.range_fromSpec.le ⟨_,rfl⟩
  refine ⟨h,section_ext _ _ ?_⟩
  apply (cancel_mono hA.fromSpec).mp
  rw [Scheme.Opens.toSpecΓ_SpecMap_appLE,Category.assoc,hA.toSpecΓ_fromSpec,
    Scheme.Hom.resLE_comp_ι,he,Category.assoc]
  rfl

theorem glueMaps {ι : Type u} (V : ι → T.Opens) (hv : iSup V = ⊤)
    (b : T ⟶ B) (f : ∀ i, (V i).toScheme ⟶ S)
    (hf : ∀ i, f i ≫ π = (V i).ι ≫ b)
    (he : ∀ i j, T.homOfLE (inf_le_left (a:=V i) (b:=V j)) ≫ f i =
      T.homOfLE (inf_le_right (a:=V i) (b:=V j)) ≫ f j) :
    ∃ g : T ⟶ S, g ≫ π = b ∧ ∀ i, (V i).ι ≫ g = f i := by
  let A := T.openCoverOfIsOpenCover V hv
  have hh (i j : A.I₀) : pullback.fst (A.f i) (A.f j) ≫ f i =
      pullback.snd (A.f i) (A.f j) ≫ f j := by
    refine (cancel_epi (isPullback_opens_inf (V i) (V j)).isoPullback.hom).mp ?_
    erw [IsPullback.isoPullback_hom_fst_assoc,IsPullback.isoPullback_hom_snd_assoc]
    exact he i j
  refine ⟨A.glueMorphisms f hh,?_,fun i => A.ι_glueMorphisms f hh i⟩
  apply A.hom_ext
  intro i
  rw [← Category.assoc]
  exact (congrArg (fun g => g ≫ π) (A.ι_glueMorphisms f hh i)).trans (hf i)

end BCHM.Session4.Fibre
end
