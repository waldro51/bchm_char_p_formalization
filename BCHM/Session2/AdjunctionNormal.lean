module
public import BCHM.Session2.AdjunctionIndex
public import BCHM.Session2.Lower
public import BCHM.Session2.AdjunctionBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Normality along the branch from surjectivity of the residue image.
An integral element pulls back to a regular element at every point
of the finite normalization. Lifting it in the residue image produces
an element of the original local ring. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
open Comparison
variable {k : Type u} [Field k] {X Y W : Variety k} {P : Prime X} {p n : ℕ}

theorem primeAt (a : Modification W Y) (ha : AlgebraicGeometry.IsFinite a.f)
    (Q : Prime Y) : ∃ R : Prime W, a.f R.val = Q.val := by
  obtain ⟨y,hy⟩ := Resolution.surjective a Q.val
  have hm : StrictMono a.f := by
    intro s t h
    have hs := Scheme.le_iff_specializes.mp h.le
    refine lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr (hs.map a.f.continuous),?_⟩
    intro hge
    have he := ((Scheme.le_iff_specializes.mp hge).antisymm (hs.map a.f.continuous)).eq
    let F := a.f ⁻¹' ({a.f t} : Set Y.S)
    have : DiscreteTopology F := isDiscrete_iff_discreteTopology.mp
      (a.f.isDiscrete_preimage_singleton (a.f t))
    have ht : (⟨t,rfl⟩ : F) ⤳ ⟨s,he⟩ := Topology.IsInducing.subtypeVal.specializes_iff.mp hs
    exact h.ne' (congrArg Subtype.val ht.eq)
  have hle := Order.coheight_le_coheight_apply_of_strictMono _ hm y
  rw [hy,Q.property] at hle
  have hne : Order.coheight y ≠ 0 := by
    intro he
    have hmax := Order.coheight_eq_zero.mp he
    have hgen : y = genericPoint W.S :=
      (Specializes.antisymm (Scheme.le_iff_specializes.mp
        (hmax (Scheme.le_iff_specializes.mpr (genericPoint_specializes _))))
        (genericPoint_specializes _)).eq
    rw [hgen,mapGeneric] at hy
    have := Q.property
    rw [← hy,show Order.coheight (genericPoint Y.S) = 0 from Order.coheight_top _] at this
    exact zero_ne_one this
  exact ⟨⟨y,le_antisymm hle (Order.one_le_iff_ne_zero.mpr hne)⟩,hy⟩

theorem normalOfLift (hx : IsNormal X.S) (hw : IsNormal W.S)
    (a : Modification W Y) (ha : AlgebraicGeometry.IsFinite a.f)
    (i : Y.S ⟶ X.S) (hi : IsClosedImmersion i)
    (ν : Normalization P W) (hν : ν.ι = a.f ≫ i) (x : Y.S)
    (hl : ∀ t : W.F, t ≠ 0 → (∀ Q : Prime W, ν.ι Q.val = i x → 0 ≤ ord Q t) →
        t ∈ LocalImage ν 0 (i x)) :
    ∃ U : Y.S.Opens, x ∈ U ∧ IsIso (a.f ∣_ U) := by
  have hc : IsIntegrallyClosed (Y.S.presheaf.stalk x) := by
    apply (isIntegrallyClosed_iff Y.S.functionField).mpr
    intro t ht
    by_cases hn : t = 0
    · exact ⟨0,by rw [map_zero,hn]⟩
    have hreg (Q : Prime W) (hQ : ν.ι Q.val = i x) : 0 ≤ ord Q (a.pull t) := by
      rw [hν,Scheme.Hom.comp_apply] at hQ
      have he := i.isClosedEmbedding.injective hQ
      have ht' : IsIntegral (Y.S.presheaf.stalk (a.f Q.val)) t := by
        rw [he]; exact ht
      have h' : IsIntegral (W.S.presheaf.stalk Q.val) (a.pull t) :=
        IsIntegral.map_of_comp_eq (a.f.stalkMap Q.val).hom a.pull.toRingHom
          (RingHom.ext (a.pull_stalk Q.val)) ht'
      have := primeStalkDVR hw Q
      obtain ⟨v,hv⟩ := (isIntegrallyClosed_iff W.S.functionField).mp inferInstance h'
      exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp ⟨v,hv⟩
    obtain ⟨s,hs,hr⟩ := hl (a.pull t) ((map_ne_zero a.pull).mpr hn) hreg
    obtain ⟨u,hu⟩ := regOfLocal hx hs
    have h := restrictionAlong a (Session1.restrict_germ i x u)
    rw [hu,← hν] at h
    exact ⟨_,a.pull.injective (restrictUnique h hr)⟩
  have := Y.compact
  have : AlgebraicGeometry.IsNoetherian Y.S := ⟨⟩
  exact exists_isIso_restrict_of_finite_fiber_of_normal a.f a.birational x
    (a.f.finite_preimage_singleton x)

theorem regularFromStrict [IsAlgClosed k] (p : ℕ) [CharP k p] [Fact p.Prime]
    (ν : Normalization P Y) (hn : IsNormal X.S)
    (K : Frame X (n+1)) (R : Frame Y n) (hr : Residue ν K R)
    (Q : Prime Y) (Θ : Divisor Y)
    (h : LocalRestriction ν (ν.ι Q.val) (K.K+P.divisor+0) (R.K+Θ))
    (hΘ : ∀ T, Θ T < 1) :
    ∀ t : Y.F, t ≠ 0 → (∀ T : Prime Y, ν.ι T.val = ν.ι Q.val → 0 ≤ ord T t) →
      t ∈ LocalImage ν 0 (ν.ι Q.val) := by
  obtain ⟨hc,hP⟩ := codimensionOfPrime ν K R Q
  have hz : LocalRestriction ν (ν.ι Q.val) 0 0 :=
    ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,
      fun _ _ => by simp,fun _ _ => by simp⟩
  intro t _ ht
  refine surfaceLift p ν hn K R hr _ hc (specializes_iff_mem_closure.mpr hP) 0 0 _ (hz.sub h)
    (fun _ => by simp) t (fun T hT => ?_) rfl
  simp only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.zero_apply]
  linarith only [hΘ T,show (0:ℝ) ≤ ord T t by exact_mod_cast ht T hT]

end BCHM.Adjunction
end
