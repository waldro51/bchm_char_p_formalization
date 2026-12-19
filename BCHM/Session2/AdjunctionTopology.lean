module
public import BCHM.Session2.AdjunctionCrossing
import Mathlib.Topology.Irreducible

/-! Topological transport of strata through a finite homeomorphism onto
a prime. Over any one ambient component, the components in the inverse
image must be pairwise disjoint. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X} {f : Y.S ⟶ X.S}
    {B : Divisor X} {Θ : Divisor Y}

private theorem stratumCriterion {Z : Set X.S} : Stratum B Z ↔
    (∃ Q : Prime X, B Q = 1 ∧ Z ⊆ Q.locus) ∧ IsIrreducible Z ∧
    ∀ T : Set X.S, IsIrreducible T → Z ⊆ T →
      (∀ Q : Prime X, B Q = 1 → Z ⊆ Q.locus → T ⊆ Q.locus) → T ⊆ Z := by
  constructor
  · rintro ⟨J,⟨Q,hQ⟩,hJ,hZ,hZ',hm⟩
    exact ⟨⟨Q,hJ Q hQ,hZ' Q hQ⟩,hZ,fun T ht hz h =>
      hm T ht (fun R hR => h R (hJ R hR) (hZ' R hR)) hz⟩
  rintro ⟨⟨Q,hQ,hq⟩,hZ,hm⟩
  let J := B.support.filter (fun R => B R = 1 ∧ Z ⊆ R.locus)
  have hj (R : Prime X) : R ∈ J ↔ B R = 1 ∧ Z ⊆ R.locus := by
    unfold J
    rw [Finset.mem_filter,Finsupp.mem_support_iff]
    exact and_iff_right_of_imp fun h => h.1.trans_ne one_ne_zero
  exact ⟨J,⟨Q,(hj Q).mpr ⟨hQ,hq⟩⟩,fun R hR => ((hj R).mp hR).1,hZ,
    fun R hR => ((hj R).mp hR).2,fun T ht h hz =>
      hm T ht hz (fun R hR hR' => h R ((hj R).mpr ⟨hR,hR'⟩))⟩

private theorem irreducibleOfImage (hi : Function.Injective f) (hc : IsClosedMap f)
    {Z : Set Y.S} (hz : IsIrreducible (f '' Z)) : IsIrreducible Z := by
  apply isIrreducible_iff_sUnion_isClosed.mpr
  intro T ht hZ
  let S := T.image (fun V => f '' V)
  have hs (A) (ha : A ∈ S) : IsClosed A := by
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp ha
    exact hc _ (ht V hV)
  have hs' : f '' Z ⊆ ⋃₀ (S : Set (Set X.S)) := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨V,hV,h⟩ := Set.mem_sUnion.mp (hZ hz)
    exact Set.mem_sUnion.mpr ⟨f '' V,Finset.mem_image.mpr ⟨V,hV,rfl⟩,z,h,rfl⟩
  obtain ⟨A,hA,h⟩ := isIrreducible_iff_sUnion_isClosed.mp hz S hs hs'
  obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hA
  exact ⟨V,hV,(Set.image_subset_image_iff hi).mp h⟩

structure BranchIncidence (f : Y.S ⟶ X.S) (P : Prime X) (B : Divisor X)
    (Θ : Divisor Y) : Prop where
  injective : Function.Injective f
  closed : IsClosedMap f
  image : Set.range f = P.locus
  coeff : B P = 0
  down : ∀ Q : Prime Y, Θ Q = 1 → ∃ R : Prime X, B R = 1 ∧ f Q.val ∈ R.locus
  up : ∀ R : Prime X, B R = 1 → ∀ y : Y.S, f y ∈ R.locus →
    ∃ Q : Prime Y, Θ Q = 1 ∧ f Q.val ∈ R.locus ∧ y ∈ Q.locus
  separate : ∀ R : Prime X, B R = 1 → ∀ Q Q' : Prime Y,
    f Q.val ∈ R.locus → f Q'.val ∈ R.locus → ∀ y : Y.S, y ∈ Q.locus → y ∈ Q'.locus → Q = Q'

theorem BranchIncidence.floor (h : BranchIncidence f P B Θ) :
    FloorLocus Θ = f ⁻¹' FloorLocus B := by
  ext y
  constructor
  · intro hy
    obtain ⟨Q,hQ,hq⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨R,hR,hr⟩ := h.down Q hQ
    exact Set.mem_iUnion₂.mpr ⟨R,hR,
      ((specializes_iff_mem_closure.mpr hq).map f.continuous).mem_closed isClosed_closure hr⟩
  intro hy
  obtain ⟨R,hR,hr⟩ := Set.mem_iUnion₂.mp (show f y ∈ FloorLocus B from hy)
  obtain ⟨Q,hQ,_,hq⟩ := h.up R hR y hr
  exact Set.mem_iUnion₂.mpr ⟨Q,hQ,hq⟩

private theorem BranchIncidence.cover (h : BranchIncidence f P B Θ) (R : Prime X)
    (hR : B R = 1) (T : Set Y.S) (ht : IsIrreducible T) (hT : f '' T ⊆ R.locus) :
    ∃ Q : Prime Y, Θ Q = 1 ∧ f Q.val ∈ R.locus ∧ T ⊆ Q.locus := by
  let S := Θ.support.filter (fun Q => Θ Q = 1 ∧ f Q.val ∈ R.locus)
  let J := S.image Prime.locus
  have hj (A) (ha : A ∈ J) : IsClosed A := by
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp ha
    exact isClosed_closure
  have hj' : T ⊆ ⋃₀ (J : Set (Set Y.S)) := by
    intro y hy
    obtain ⟨Q,hQ,hr,hq⟩ := h.up R hR y (hT ⟨y,hy,rfl⟩)
    have hS : Q ∈ S := Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr (hQ.trans_ne one_ne_zero),hQ,hr⟩
    exact Set.mem_sUnion.mpr ⟨Q.locus,Finset.mem_image.mpr ⟨Q,hS,rfl⟩,hq⟩
  obtain ⟨A,hA,ha⟩ := isIrreducible_iff_sUnion_isClosed.mp ht J hj hj'
  obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨_,hQ,hr⟩ := Finset.mem_filter.mp hQ
  exact ⟨Q,hQ,hr,ha⟩

private theorem imageInside {Q : Prime Y} {R : Prime X} (hr : f Q.val ∈ R.locus)
    {Z : Set Y.S} (hz : Z ⊆ Q.locus) : f '' Z ⊆ R.locus := by
  rintro _ ⟨z,hz',rfl⟩
  exact ((specializes_iff_mem_closure.mpr (hz hz')).map f.continuous).mem_closed isClosed_closure hr

theorem BranchIncidence.strata (h : BranchIncidence f P B Θ) (Z : Set Y.S) :
    Stratum Θ Z ↔ Stratum (P.divisor+B) (f '' Z) ∧ f '' Z ⊂ P.locus := by
  have hp : (P.divisor+B) P = 1 := by simp [Prime.divisor,h.coeff]
  have him : f '' Z ⊆ P.locus := h.image ▸ Set.image_subset_range _ _
  rw [stratumCriterion,stratumCriterion]
  constructor
  · rintro ⟨⟨Q,hQ,hq⟩,hz,hm⟩
    refine ⟨⟨⟨P,hp,him⟩,hz.image _ f.continuous.continuousOn,?_⟩,him,?_⟩
    · intro T ht ht' hT
      have he : f '' (f ⁻¹' T) = T :=
        Set.image_preimage_eq_of_subset (h.image.symm ▸ hT P hp him)
      have hi : IsIrreducible (f ⁻¹' T) := irreducibleOfImage h.injective h.closed (by rwa [he])
      have hs : Z ⊆ f ⁻¹' T := fun z hz => ht' ⟨z,hz,rfl⟩
      have hv : f ⁻¹' T ⊆ Z := by
        apply hm _ hi hs
        intro Q hQ hq
        obtain ⟨R,hR,hr⟩ := h.down Q hQ
        have hne : P ≠ R := by rintro rfl; exact one_ne_zero (hR.symm.trans h.coeff)
        have hsub : f '' (f ⁻¹' T) ⊆ R.locus := by
          rw [he]
          exact hT R (by simp [Prime.divisor,hne,hR]) (imageInside hr hq)
        obtain ⟨Q',_,hr',hq'⟩ := h.cover R hR _ hi hsub
        obtain ⟨y,hy⟩ := hz.nonempty
        rw [h.separate R hR Q Q' hr hr' y (hq hy) (hq' (hs hy))]
        exact hq'
      exact he ▸ Set.image_mono hv
    · intro he
      obtain ⟨R,hR,hr⟩ := h.down Q hQ
      have hrp : R = P := samePrime (imageInside hr hq (he (subset_closure rfl)))
      exact one_ne_zero (hR.symm.trans (hrp.symm ▸ h.coeff))
  rintro ⟨⟨_,hz,hm⟩,hsub,hn⟩
  have hi := irreducibleOfImage h.injective h.closed hz
  refine ⟨?_,hi,?_⟩
  · by_contra hnone
    apply hn
    refine hm P.locus isIrreducible_singleton.closure hsub ?_
    intro R hR hr
    by_cases hne : P = R
    · subst R; exact Set.Subset.rfl
    have hRB : B R = 1 := by simpa [Prime.divisor,hne] using hR
    obtain ⟨Q,hQ,_,hq⟩ := h.cover R hRB Z hi hr
    exact (hnone ⟨Q,hQ,hq⟩).elim
  intro T ht ht' hT
  apply (Set.image_subset_image_iff h.injective).mp
  refine hm _ (ht.image _ f.continuous.continuousOn) (Set.image_mono ht') ?_
  intro R hR hr
  by_cases hne : P = R
  · subst R
    exact h.image ▸ Set.image_subset_range _ _
  have hRB : B R = 1 := by simpa [Prime.divisor,hne] using hR
  obtain ⟨Q,hQ,hR',hq⟩ := h.cover R hRB Z hi hr
  exact imageInside hR' (hT Q hQ hq)

end BCHM.Adjunction
end
