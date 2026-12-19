module

public import BCHM.Session4.StageClosedGlueRing
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {X : Scheme.{u}}
open Scheme.IdealSheafData

/-- Restriction of a section along inclusion of closed subschemes over
the same open of the ambient scheme. -/
def quotientSection {I J : X.IdealSheafData} (h : I ≤ J) (O : X.Opens) :
    Γ(I.subscheme,I.subschemeι ⁻¹ᵁ O) ⟶ Γ(J.subscheme,J.subschemeι ⁻¹ᵁ O) :=
  (inclusion h).appLE _ _ (by rw [← Scheme.Hom.comp_preimage,inclusion_subschemeι h])

@[reassoc (attr := simp)]
theorem appQuotientSection {I J : X.IdealSheafData} (h : I ≤ J) (O : X.Opens) :
    I.subschemeι.app O ≫ quotientSection h O = J.subschemeι.app O := by
  unfold quotientSection
  have congr {Y : Scheme.{u}} (a b : Y ⟶ X) (e : a = b) :
      ∀ he, a.appLE O (b ⁻¹ᵁ O) he = b.app O := by
    subst a
    intro he
    exact b.appLE_eq_app
  erw [← Scheme.Hom.comp_appLE]
  exact congr _ _ (inclusion_subschemeι h) _

theorem affineGlueClosedSections (I J : X.IdealSheafData) (O : X.affineOpens)
    (x : Γ(I.subscheme,I.subschemeι ⁻¹ᵁ O.1)) (y : Γ(J.subscheme,J.subschemeι ⁻¹ᵁ O.1))
    (h : quotientSection (le_sup_left : I ≤ I ⊔ J) O.1 x =
         quotientSection (le_sup_right : J ≤ I ⊔ J) O.1 y) :
    ∃! z : Γ((I ⊓ J).subscheme,(I ⊓ J).subschemeι ⁻¹ᵁ O.1),
      quotientSection (inf_le_left : I ⊓ J ≤ I) O.1 z = x ∧
      quotientSection (inf_le_right : I ⊓ J ≤ J) O.1 z = y := by
  let g := (I ⊓ J).subschemeι.app O
  let a := I.subschemeι.app O
  let b := J.subschemeι.app O
  let u := quotientSection (le_sup_left : I ≤ I ⊔ J) O.1
  let v := quotientSection (le_sup_right : J ≤ I ⊔ J) O.1
  let a' := quotientSection (inf_le_left : I ⊓ J ≤ I) O.1
  let b' := quotientSection (inf_le_right : I ⊓ J ≤ J) O.1
  refine affineClosedGlue g.hom a.hom b.hom u.hom v.hom a'.hom b'.hom
    (subschemeι_app_surjective _ O) (subschemeι_app_surjective _ O)
    (subschemeι_app_surjective _ O) ?_ ?_ ?_ ?_ ?_ x y h
  · change (g ≫ a').hom = a.hom
    simp [g,a',a]
  · change (g ≫ b').hom = b.hom
    simp [g,b',b]
  · change (a ≫ u).hom = (b ≫ v).hom
    simp [a,u,b,v]
  · change RingHom.ker (a ≫ u).hom = RingHom.ker a.hom ⊔ RingHom.ker b.hom
    simp [a,u,b,ker_subschemeι_app,ideal_sup]
  · simp [g,a,b,ker_subschemeι_app,ideal_inf]

private def closedRes (I : X.IdealSheafData) {U V : X.Opens} (h : U ≤ V) :
    Γ(I.subscheme,I.subschemeι ⁻¹ᵁ V) ⟶ Γ(I.subscheme,I.subschemeι ⁻¹ᵁ U) :=
  I.subscheme.presheaf.map (homOfLE (I.subschemeι.preimage_mono h)).op

private theorem closedRes_comp (I : X.IdealSheafData) {U V W : X.Opens}
    (h : U ≤ V) (g : V ≤ W) : closedRes I g ≫ closedRes I h = closedRes I (h.trans g) := by
  rw [closedRes,closedRes,closedRes,← Functor.map_comp]
  rfl

@[reassoc]
private theorem quotientSection_naturality {I J : X.IdealSheafData} (h : I ≤ J)
    {U V : X.Opens} (hUV : U ≤ V) :
    quotientSection h V ≫ closedRes J hUV = closedRes I hUV ≫ quotientSection h U := by
  simp only [quotientSection,closedRes,Scheme.Hom.map_appLE,Scheme.Hom.appLE_map]

private theorem affinePreimageCover (I : X.IdealSheafData) (V : X.Opens) :
    I.subschemeι ⁻¹ᵁ V ≤ ⨆ U : {U : X.affineOpens // U.val ≤ V}, I.subschemeι ⁻¹ᵁ U.val.val := by
  intro x hx
  obtain ⟨O,⟨U,hU,rfl⟩,hxO,hOV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show I.subschemeι x ∈ V from hx) V.isOpen
  exact Opens.mem_iSup.mpr ⟨⟨⟨U,hU⟩,hOV⟩,hxO⟩

private theorem closedRestrictionsSeparate (I : X.IdealSheafData) (V : X.Opens)
    (a b : Γ(I.subscheme,I.subschemeι ⁻¹ᵁ V))
    (h : ∀ U : X.affineOpens, ∀ hl : U.val ≤ V, closedRes I hl a = closedRes I hl b) : a = b := by
  exact I.subscheme.sheaf.eq_of_locally_eq' (fun U : {U : X.affineOpens // U.val ≤ V} =>
    I.subschemeι ⁻¹ᵁ U.val.val) _ (fun U => homOfLE (I.subschemeι.preimage_mono U.property))
      (affinePreimageCover I V) a b (fun U => h U.val U.property)

/-- Closed-union gluing on arbitrary opens, obtained from the affine
equalizer and the structure sheaf condition. -/
theorem glueClosedSections (I J : X.IdealSheafData) (V : X.Opens)
    (x : Γ(I.subscheme,I.subschemeι ⁻¹ᵁ V)) (y : Γ(J.subscheme,J.subschemeι ⁻¹ᵁ V))
    (h : quotientSection (le_sup_left : I ≤ I ⊔ J) V x =
         quotientSection (le_sup_right : J ≤ I ⊔ J) V y) :
    ∃! z : Γ((I ⊓ J).subscheme,(I ⊓ J).subschemeι ⁻¹ᵁ V),
      quotientSection (inf_le_left : I ⊓ J ≤ I) V z = x ∧
      quotientSection (inf_le_right : I ⊓ J ≤ J) V z = y := by
  let A := I ⊓ J
  let T := {U : X.affineOpens // U.val ≤ V}
  let U (O : T) := A.subschemeι ⁻¹ᵁ O.val.val
  have hlocal (O : T) := affineGlueClosedSections I J O.val
    (closedRes I O.property x) (closedRes J O.property y) (by
      rw [← CommRingCat.comp_apply,← CommRingCat.comp_apply,
        ← quotientSection_naturality,← quotientSection_naturality,CommRingCat.comp_apply,
        CommRingCat.comp_apply,h])
  choose s hs huniq using hlocal
  have hmatch (O : T) (W : X.affineOpens) (hW : W.val ≤ O.val.val) :
      closedRes A hW (s O) = s ⟨W,hW.trans O.property⟩ := by
    apply huniq ⟨W,hW.trans O.property⟩
    constructor
    · rw [← CommRingCat.comp_apply,← quotientSection_naturality,CommRingCat.comp_apply,
        (hs O).1,← CommRingCat.comp_apply,closedRes_comp]
    · rw [← CommRingCat.comp_apply,← quotientSection_naturality,CommRingCat.comp_apply,
        (hs O).2,← CommRingCat.comp_apply,closedRes_comp]
  have hc : TopCat.Presheaf.IsCompatible A.subscheme.presheaf U s := by
    intro O P
    let W := O.val.val ⊓ P.val.val
    change closedRes A (V := O.val.val) (U := W) inf_le_left (s O) =
      closedRes A (V := P.val.val) (U := W) inf_le_right (s P)
    apply closedRestrictionsSeparate
    intro R hR
    rw [← CommRingCat.comp_apply,← CommRingCat.comp_apply,closedRes_comp,closedRes_comp]
    exact (hmatch O R (hR.trans inf_le_left)).trans (hmatch P R (hR.trans inf_le_right)).symm
  obtain ⟨z,hz,hzu⟩ := A.subscheme.sheaf.existsUnique_gluing' U _
    (fun O => homOfLE (A.subschemeι.preimage_mono O.property)) (affinePreimageCover A V) s hc
  refine ⟨z,⟨?_,?_⟩,?_⟩
  · apply closedRestrictionsSeparate
    intro R hR
    rw [← CommRingCat.comp_apply,quotientSection_naturality,CommRingCat.comp_apply]
    exact (congrArg _ (hz ⟨R,hR⟩)).trans (hs ⟨R,hR⟩).1
  · apply closedRestrictionsSeparate
    intro R hR
    rw [← CommRingCat.comp_apply,quotientSection_naturality,CommRingCat.comp_apply]
    exact (congrArg _ (hz ⟨R,hR⟩)).trans (hs ⟨R,hR⟩).2
  intro v hv
  apply hzu
  intro O
  change closedRes A O.property v = s O
  apply huniq O
  constructor
  · rw [← CommRingCat.comp_apply,← quotientSection_naturality,CommRingCat.comp_apply,hv.1]
  · rw [← CommRingCat.comp_apply,← quotientSection_naturality,CommRingCat.comp_apply,hv.2]

end BCHM.BPF
end
