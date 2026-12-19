module

public import BCHM.Session4.StageClosedGlue
public import BCHM.Session4.PowerGlue
public import BCHM.Session4.StageOverlapPower
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Frobenius
open scoped Classical
universe u
namespace BCHM.BPF
open Scheme.IdealSheafData
variable {X : Scheme.{u}} {n : ℕ} {L : Line X}

abbrev Line.ambient (L : Line X) (W : X.Opens) (i : L.I) := W ⊓ L.V i

variable {W : X.Opens}

def Line.MatchesOn (L : Line X) {Y : Scheme.{u}} (g : Y ⟶ X) (W : X.Opens) (n : ℕ)
    (s : ∀ i, Γ(Y,g ⁻¹ᵁ L.ambient W i)) : Prop :=
  ∀ i j y, ∀ hy : g y ∈ W, ∀ hi : g y ∈ L.V i, ∀ hj : g y ∈ L.V j,
    Y.presheaf.germ (g ⁻¹ᵁ L.ambient W i) y ⟨hy,hi⟩ (s i) =
    g.stalkMap y (X.presheaf.germ (L.V i ⊓ L.V j) (g y) ⟨hi,hj⟩ (L.u i j).val)^n *
    Y.presheaf.germ (g ⁻¹ᵁ L.ambient W j) y ⟨hy,hj⟩ (s j)

private def transitionRestriction (L : Line X) (W : X.Opens) (i j : L.I) :
    Γ(X,L.ambient W i ⊓ L.ambient W j) :=
  X.presheaf.map (homOfLE (show L.ambient W i ⊓ L.ambient W j ≤ L.V i ⊓ L.V j from
    fun _ h => ⟨h.1.2,h.2.2⟩)).op (L.u i j).val

private def lineRes (I : X.IdealSheafData) {U V : X.Opens} (h : U ≤ V) :
    Γ(I.subscheme,I.subschemeι ⁻¹ᵁ V) ⟶ Γ(I.subscheme,I.subschemeι ⁻¹ᵁ U) :=
  I.subscheme.presheaf.map (homOfLE (I.subschemeι.preimage_mono h)).op

private theorem lineQuotientComm {I J : X.IdealSheafData} (h : I ≤ J)
    {U V : X.Opens} (hUV : U ≤ V) :
    quotientSection h V ≫ lineRes J hUV = lineRes I hUV ≫ quotientSection h U := by
  simp only [quotientSection,lineRes,Scheme.Hom.map_appLE,Scheme.Hom.appLE_map]

private theorem lineQuotientRes {I J : X.IdealSheafData} (h : I ≤ J)
    {U V : X.Opens} (hUV : U ≤ V) (s : Γ(I.subscheme,I.subschemeι ⁻¹ᵁ V)) :
    quotientSection h U (lineRes I hUV s) = lineRes J hUV (quotientSection h V s) := by
  rw [← CommRingCat.comp_apply,← lineQuotientComm,CommRingCat.comp_apply]

private theorem lineQuotientCoefficient {I J : X.IdealSheafData} (h : I ≤ J)
    (U : X.Opens) (s : Γ(X,U)) :
    quotientSection h U (I.subschemeι.app U s) = J.subschemeι.app U s := by
  rw [← CommRingCat.comp_apply,appQuotientSection]

set_option backward.isDefEq.respectTransparency false in
private theorem matchClosedIff (I : X.IdealSheafData)
    (s : ∀ i, Γ(I.subscheme,I.subschemeι ⁻¹ᵁ L.ambient W i)) :
    L.MatchesOn I.subschemeι W n s ↔ ∀ i j,
      lineRes I (U := L.ambient W i ⊓ L.ambient W j) inf_le_left (s i) =
        I.subschemeι.app _ (transitionRestriction L W i j)^n *
        lineRes I inf_le_right (s j) := by
  constructor
  · intro h i j
    apply TopCat.Presheaf.section_ext I.subscheme.sheaf
    intro y hy
    unfold lineRes transitionRestriction
    erw [TopCat.Presheaf.germ_res_apply,map_mul,map_pow,← Scheme.Hom.germ_stalkMap_apply,
      TopCat.Presheaf.germ_res_apply,TopCat.Presheaf.germ_res_apply]
    exact h i j y hy.1.1 hy.1.2 hy.2.2
  · intro h i j y hw hi hj
    have hy : y ∈ I.subschemeι ⁻¹ᵁ (L.ambient W i ⊓ L.ambient W j) :=
      ⟨⟨hw,hi⟩,⟨hw,hj⟩⟩
    have he := congrArg (I.subscheme.presheaf.germ _ y hy) (h i j)
    unfold lineRes transitionRestriction at he
    erw [TopCat.Presheaf.germ_res_apply,map_mul,map_pow,← Scheme.Hom.germ_stalkMap_apply,
      TopCat.Presheaf.germ_res_apply,TopCat.Presheaf.germ_res_apply] at he
    exact he

private theorem closedUnionJointlyInjective (I J : X.IdealSheafData) (U : X.Opens)
    (a b : Γ((I ⊓ J).subscheme,(I ⊓ J).subschemeι ⁻¹ᵁ U))
    (hI : quotientSection (inf_le_left : I ⊓ J ≤ I) U a =
      quotientSection inf_le_left U b)
    (hJ : quotientSection (inf_le_right : I ⊓ J ≤ J) U a =
      quotientSection inf_le_right U b) : a = b := by
  have comm : quotientSection (inf_le_left : I ⊓ J ≤ I) U ≫ quotientSection
      (le_sup_left : I ≤ I ⊔ J) U = quotientSection (inf_le_right : I ⊓ J ≤ J) U ≫
        quotientSection (le_sup_right : J ≤ I ⊔ J) U := by
    simp only [quotientSection,Scheme.Hom.appLE_comp_appLE,inclusion_comp]
  have e := congrArg (fun f => f a) comm
  simp only [CommRingCat.comp_apply] at e
  exact (glueClosedSections I J U _ _ e).unique ⟨rfl,rfl⟩ ⟨hI.symm,hJ.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- Sections of a fixed tensor power on two closed pieces glue if the
coefficients agree on their scheme-theoretic intersection. -/
theorem glueLineSections (I J : X.IdealSheafData)
    (s : ∀ i, Γ(I.subscheme,I.subschemeι ⁻¹ᵁ L.ambient W i))
    (t : ∀ i, Γ(J.subscheme,J.subschemeι ⁻¹ᵁ L.ambient W i))
    (hs : L.MatchesOn I.subschemeι W n s) (ht : L.MatchesOn J.subschemeι W n t)
    (h : ∀ i, quotientSection (le_sup_left : I ≤ I ⊔ J) _ (s i) =
        quotientSection (le_sup_right : J ≤ I ⊔ J) _ (t i)) :
    ∃ z : ∀ i, Γ((I ⊓ J).subscheme,(I ⊓ J).subschemeι ⁻¹ᵁ L.ambient W i),
      L.MatchesOn (I ⊓ J).subschemeι W n z ∧
      (∀ i, quotientSection (inf_le_left : I ⊓ J ≤ I) _ (z i) = s i) ∧
      (∀ i, quotientSection (inf_le_right : I ⊓ J ≤ J) _ (z i) = t i) := by
  choose z hz using fun i => (glueClosedSections I J (L.ambient W i) (s i) (t i) (h i)).exists
  have hs' (i) := (hz i).1
  have ht' (i) := (hz i).2
  refine ⟨z,(matchClosedIff _ _).mpr ?_,hs',ht'⟩
  intro i j
  apply closedUnionJointlyInjective I J
  · rw [lineQuotientRes,map_mul,map_pow,lineQuotientCoefficient,lineQuotientRes,hs',hs']
    exact (matchClosedIff _ _).mp hs i j
  · rw [lineQuotientRes,map_mul,map_pow,lineQuotientCoefficient,lineQuotientRes,ht',ht']
    exact (matchClosedIff _ _).mp ht i j

set_option backward.isDefEq.respectTransparency false in
/-- For matching only after reduction of the overlap, take one common
Frobenius iterate on both sides before gluing. -/
theorem glueLineAfterPower (I J : X.IdealSheafData)
    [IsLocallyNoetherian (I ⊔ J).subscheme] [CompactSpace (I ⊔ J).subscheme]
    {p : ℕ} [Fact p.Prime] (hp : IsInCharacteristic (I ⊔ J).subscheme p)
    {T : Scheme.{u}} (a : T ⟶ (I ⊔ J).subscheme) [QuasiCompact a] (ha : Function.Surjective a)
    (s : ∀ i, Γ(I.subscheme,I.subschemeι ⁻¹ᵁ L.ambient W i))
    (t : ∀ i, Γ(J.subscheme,J.subschemeι ⁻¹ᵁ L.ambient W i))
    (hs : L.MatchesOn I.subschemeι W n s) (ht : L.MatchesOn J.subschemeι W n t)
    (h : ∀ i, a.app _ (quotientSection (le_sup_left : I ≤ I ⊔ J) _ (s i)) =
        a.app _ (quotientSection (le_sup_right : J ≤ I ⊔ J) _ (t i))) :
    ∃ (e : ℕ) (z : ∀ i, Γ((I ⊓ J).subscheme,(I ⊓ J).subschemeι ⁻¹ᵁ L.ambient W i)),
      L.MatchesOn (I ⊓ J).subschemeι W (n*p^e) z ∧
      (∀ i, quotientSection (inf_le_left : I ⊓ J ≤ I) _ (z i) = (s i)^(p^e)) ∧
      (∀ i, quotientSection (inf_le_right : I ⊓ J ≤ J) _ (z i) = (t i)^(p^e)) := by
  obtain ⟨e,he⟩ := equalityPower hp a ha
  refine ⟨e,glueLineSections I J (fun i => (s i)^(p^e)) (fun i => (t i)^(p^e)) ?_ ?_ ?_⟩
  · intro i j y hw hi hj
    rw [map_pow,hs i j y hw hi hj,mul_pow,pow_mul,map_pow]
  · intro i j y hw hi hj
    rw [map_pow,ht i j y hw hi hj,mul_pow,pow_mul,map_pow]
  · intro i
    rw [map_pow,map_pow]
    exact he _ _ _ (h i)

end BCHM.BPF
end
