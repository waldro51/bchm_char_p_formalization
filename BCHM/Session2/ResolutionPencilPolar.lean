module

import BCHM.Session2.RestrictedOrders
public import BCHM.Session2.PencilLocal
public import BCHM.Session2.BundlePositive
import BCHM.Session2.ResolutionComposite
import BCHM.Session2.ResolutionPolar
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Relative ampleness over the normalized graph of the pencil.
Choose a nonvanishing chart on the cut, and a principal open on
the base lying in one of the two pencil regions. Pulling back their
intersection gives an affine generation locus. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn

variable {k : Type u} [Field k] {X W V S : Variety k}

private theorem restrict_chart (π : X.S ⟶ V.S) (hn : IsNormal X.S)
    (M : Divisor X) {m : ℕ} (hm : 0 < m) {s : X.F} (hs : IsSection M ⊤ m s)
    {x : X.S} {U : V.S.Opens} {A : X.S.Opens} (hx : x ∈ A) (ha : IsAffineOpen A)
    (hgen : ∀ y, y ∈ A ↔ π y ∈ U ∧ GeneratesAt M m s y)
    (T : V.S.affineOpens) (ht : π x ∈ T.val) :
    ∃ (n : ℕ) (f : X.F) (O : X.S.Opens), 0 < n ∧ IsSection M (π ⁻¹ᵁ T.val) n f ∧
      x ∈ O ∧ IsAffineOpen O ∧ ∀ y, y ∈ O ↔ π y ∈ T.val ∧ GeneratesAt M n f y := by
  obtain ⟨hu,hs0,_⟩ := (hgen _).mp hx
  obtain ⟨b,hb,hxb⟩ := T.property.exists_basicOpen_le (V := U) ⟨π x,hu⟩ ht
  let r := π.app T.val b
  have hr : X.S.basicOpen r = π ⁻¹ᵁ V.S.basicOpen b := (π.preimage_basicOpen b).symm
  have hxr : x ∈ X.S.basicOpen r := by rw [hr];exact hxb
  have hr0 : r ≠ 0 := by
    intro he
    rw [he,Scheme.basicOpen_zero] at hxr
    exact hxr.elim
  have : Nonempty (π ⁻¹ᵁ T.val) := ⟨⟨x,ht⟩⟩
  have hsec : IsSection M (X.S.basicOpen r) m s :=
    hs.imp_right fun h P _ => h P trivial
  obtain ⟨t,ht,hg⟩ := Resolution.extend_basic hn M M _ r hr0 m s s hs0 hs0 hsec
    (fun _ _ => rfl)
  refine ⟨m,t,A ⊓ X.S.basicOpen r,hm,ht,⟨hx,hxr⟩,?_,fun y => ?_⟩
  · have : IsAffine A := ha
    have := V.quasiProjective.isSeparated
    have : IsAffineHom (A.ι ≫ π) := IsAffineHom.of_comp _ V.toSpec
    have hh : IsAffineOpen (A.ι ⁻¹ᵁ π ⁻¹ᵁ V.S.basicOpen b) :=
      (T.property.basicOpen b).preimage (A.ι ≫ π)
    rw [← A.ι.isAffineOpen_iff_of_isOpenImmersion,A.ι.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι] at hh
    rw [hr]
    exact hh
  constructor
  · rintro ⟨ha,hb⟩
    have hT := X.S.basicOpen_le r hb
    exact ⟨hT,(hg _ hT).mpr ⟨hb,((hgen _).mp ha).2⟩⟩
  rintro ⟨hT,hy⟩
  obtain ⟨hy',hg'⟩ := (hg y hT).mp hy
  have hyb : y ∈ π ⁻¹ᵁ V.S.basicOpen b := hr ▸ hy'
  exact ⟨(hgen y).mpr ⟨hb hyb,hg'⟩,hy'⟩

private theorem polar_cartier {N M : Divisor S} (R : Bundle N)
    (π : R.T.S ⟶ V.S) {f : S.S ⟶ W.S} [IsAffine W.S]
    (hn : IsNormal S.S) (hM : AmpleCartier f M)
    {H : Divisor R.T} (h : Restriction R.π M H) (hH : Cartier H)
    {U U' : V.S.Opens} (h₀ : R.U₀ = π ⁻¹ᵁ U) (hᵢ : R.Uᵢ = π ⁻¹ᵁ U') :
    AmpleCartier π H := by
  refine ⟨hH,fun T x hx => ?_⟩
  obtain ⟨m,s,L,hm,hs,hx',hL,hg⟩ := hM.2 ⟨⊤,isAffineOpen_top _⟩ (R.π x) trivial
  have hs0 := ((hg _).mp hx').2.1
  have hl (y : S.S) : Local (m • M) y s := sectionOn.mp hs y trivial
  have hs' : IsSection H ⊤ m (R.ι s) :=
    sectionOn.mpr fun y _ => R.pullLocal hn (restrictionNat h m) (hl _)
  have he (P : V.S.Opens) (y : R.T.S) :
      y ∈ (π ⁻¹ᵁ P) ⊓ R.π ⁻¹ᵁ L ↔ π y ∈ P ∧ GeneratesAt H m (R.ι s) y := by
    change π y ∈ P ∧ R.π y ∈ L ↔ _
    rw [hg,R.pullGenerator hn h hM.1 hs0 (hl _)]
    exact and_congr_right fun _ => and_iff_right trivial
  have hxU : x ∈ R.U₀ ⊔ R.Uᵢ := by rw [R.cover];exact trivial
  have hL' : Nonempty L := ⟨⟨_,hx'⟩⟩
  rcases hxU with h0|hi
  · exact restrict_chart π R.normal H hm hs' (A := R.U₀ ⊓ R.π ⁻¹ᵁ L)
      ⟨h0,hx'⟩ (R.plus ⟨L,hL⟩ hL').1 (by rw [h₀];exact he U) T hx
  exact restrict_chart π R.normal H hm hs' (A := R.Uᵢ ⊓ R.π ⁻¹ᵁ L)
    ⟨hi,hx'⟩ (R.minus ⟨L,hL⟩ hL').1 (by rw [hᵢ];exact he U') T hx

variable {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}

theorem polar (G : Cut C) (hg : G.Valid) (B : Pencil J)
    (R : Bundle (Pencil.twist G J)) (π : R.T.S ⟶ B.V.S)
    (h₀ : R.U₀ = π ⁻¹ᵁ PencilExpansion.region B true)
    (hᵢ : R.Uᵢ = π ⁻¹ᵁ PencilExpansion.region B false)
    {H : Divisor R.T} (hH : Restriction R.π G.H H) : Ample π H := by
  have := D.affine
  have := isProper_of_isProjectiveMorphism _ G.projective.1
  obtain ⟨m,hm,hM,hH',_⟩ := id hH
  have ha : Ample G.π (m • G.H) := by
    obtain ⟨n,c,A,hc,he⟩ := hg.2.2.1
    refine ⟨n,fun i => (m : ℝ)*c i,A,fun i =>
      ⟨mul_pos (Nat.cast_pos.mpr hm) (hc i).1,(hc i).2⟩,?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ,he,Finset.smul_sum]
    simp only [smul_smul]
  have h := polar_cartier R π G.normal (Resolution.ample_cartier _ hM ha)
    (restrictionNat hH m) hH' h₀ hᵢ
  refine ⟨0,fun _ => (m:ℝ)⁻¹,fun _ => m • H,fun _ =>
    ⟨inv_pos.mpr (Nat.cast_pos.mpr hm),h⟩,?_⟩
  simp [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne' : (m:ℝ) ≠ 0)]

end BCHM.Comparison.PencilReturn
end

