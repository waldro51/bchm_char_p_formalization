module

import BCHM.Session3.GStepsSupport
public import BCHM.Session2.ResolutionPencilPole
public import BCHM.Session2.FiniteCover
import BCHM.Session2.ResolutionComposite
public import BCHM.Session1.BBAffine
import BCHM.Session1.BBSections
import BCHM.Session1.BBValuation
import BCHM.Session5.Centre
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The normalized graph is affine over either coordinate chart.
Adapt the valuative criterion for the affine opens of an ample system
to a proper morphism over an affine base. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn
open Session1
variable {k : Type u} [Field k] {X W : Variety k} {M : Divisor X}

theorem amplePower {π : X.S ⟶ W.S} [IsAffine W.S] (ha : AmpleCartier π M) :
    BB.WithAffinePower M := by
  have hx (x : X.S) : ∃ (m : ℕ) (f : X.F) (U : X.S.Opens), 0 < m ∧ f ≠ 0 ∧
      IsSection M ⊤ m f ∧ x ∈ U ∧ IsAffineOpen U ∧ ∀ y : X.S, y ∈ U ↔ GeneratesAt M m f y := by
    obtain ⟨m,f,U,hm,hf,hx,hU,h⟩ := ha.2 ⟨⊤,isAffineOpen_top _⟩ x trivial
    exact ⟨m,f,U,hm,((h x).mp hx).2.1,hf,hx,hU,fun y =>
      ⟨fun hy => ((h y).mp hy).2, fun hg => (h y).mpr ⟨trivial,hg⟩⟩⟩
  choose m f U hm hn hf hx hU hg using hx
  have := X.compact
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (U x : Set X.S)) (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let d := ∏ x ∈ S, m x
  have hd : 0 < d := Finset.prod_pos fun x _ => hm x
  refine ⟨d, hd, ?_, fun x => ?_⟩
  · intro x
    obtain ⟨W, u, hW, hu, he⟩ := ha.1 x
    refine ⟨W, u ^ d, hW, pow_ne_zero _ hu, fun P hP => ?_⟩
    simp [ord, he P hP, nsmul_eq_mul]
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
  obtain ⟨n, he⟩ := (show m y ∣ d from Finset.dvd_prod_of_mem m hy)
  have hn' : 0 < n := Nat.pos_of_ne_zero fun h => hd.ne' (by rw [he, h, Nat.mul_zero])
  rw [he, Nat.mul_comm]
  exact ⟨_, _, hxy, BB.powerChart hn' (hn y) (hf y) (hU y) (hg y)⟩


private theorem ratio_basic (hx : IsNormal X.S) {s u : X.F} (hs : s ≠ 0) (hu : u ≠ 0)
    {U V : X.S.Opens} [Nonempty U] (hU : ∀ x : X.S, x ∈ U ↔ GeneratesAt M 1 s x)
    (hV : ∀ x : X.S, x ∈ V ↔ GeneratesAt M 1 u x)
    (t : Γ(X.S,U)) (ht : X.S.germToFunctionField U t = u/s) : X.S.basicOpen t = U ⊓ V := by
  ext x
  constructor
  · intro hx'
    have hxU := X.S.basicOpen_le _ hx'
    obtain ⟨_, B, hv, he⟩ := (hU x).mp hxU
    refine ⟨hxU,(hV x).mpr ⟨hu, B ⊓ X.S.basicOpen t, ⟨hv, hx'⟩, fun P hP => ?_⟩⟩
    obtain ⟨hP', hz⟩ := (X.S.mem_basicOpen'' t P.val).mp hP.2
    have h := Scheme.ord_algebraMap_eq_zero_of_isUnit hz
    rw [X.S.algebraMap_germ_eq_germToFunctionField hP', ht, Scheme.ord_div _ hu hs] at h
    rw [ord, sub_eq_zero.mp h]
    exact he P hP.1
  · rintro ⟨hxu,hxv⟩
    obtain ⟨_, B, hb, he⟩ := (hV x).mp hxv
    obtain ⟨_, A, ha, hq⟩ := (hU x).mp hxu
    obtain ⟨v, hv', hv⟩ := germ_unit_of_order_zero hx (V := B ⊓ A) ⟨hb,ha⟩ _
      (div_ne_zero hu hs) (fun P hP => by
        rw [ord, Scheme.ord_div _ hu hs, sub_eq_zero]
        change ord P u = ord P s
        exact Int.cast_injective (α := ℝ) (by linarith [he P hP.1, hq P hP.2]))
    have hh := FaithfulSMul.algebraMap_injective _ _ (hv.trans
      ((X.S.algebraMap_germ_eq_germToFunctionField hxu t).trans ht).symm)
    exact (X.S.mem_basicOpen t x hxu).mpr (hh ▸ hv')

private theorem ratio_section (hx : IsNormal X.S) {s u : X.F} (hs : s ≠ 0) (hu : u ≠ 0)
    (hu' : IsSection M ⊤ 1 u) {U : X.S.Opens} [Nonempty U]
    (hU : ∀ x : X.S, x ∈ U ↔ GeneratesAt M 1 s x) :
    ∃ t : Γ(X.S,U), X.S.germToFunctionField U t = u/s := by
  obtain ⟨t,ht,_⟩ := regularInCodimensionOne hx U (u/s) (fun P hP => by
    obtain ⟨_,_,hV,he⟩ := (hU P.val).mp hP
    exact BB.ratioOrder hs hu hu' P (he P hV))
  exact ⟨t,ht⟩

set_option maxHeartbeats 800000 in
theorem affine_of_system (hx : IsNormal X.S) (π : X.S ⟶ W.S) [UniversallyClosed π] [IsAffine W.S]
    (hsys : BB.AffineSystem M) {s : X.F} (hs : s ≠ 0) (hs' : IsSection M ⊤ 1 s)
    {U : X.S.Opens} [Nonempty U] (hU : ∀ x : X.S, x ∈ U ↔ GeneratesAt M 1 s x) :
    IsAffineOpen U := by
  choose f V hv hf using hsys.2
  choose t ht using fun x => ratio_section hx hs (hf x).1 (hf x).2.1 hU
  apply isAffineOpen_of_isAffineOpen_basicOpen U (Set.range t)
  · let g := (X.S.germToFunctionField U).hom
    let e := RingEquiv.ofLeftInverse (f := g)
      (Function.leftInverse_invFun (X.S.germToFunctionField_injective U))
    let I := Ideal.span (Set.range t)
    by_contra hn
    have hne : I.comap e.symm.toRingHom ≠ ⊤ :=
      fun h => hn (Ideal.comap_eq_top_iff.mp h)
    obtain ⟨A,hA,hW⟩ := Ideal.image_subset_nonunits_valuationSubring (I.comap e.symm.toRingHom) hne
    let O : W.S.affineOpens := ⟨⊤,isAffineOpen_top _⟩
    have : Nonempty (π ⁻¹ᵁ O.1) := ⟨⟨genericPoint X.S,trivial⟩⟩
    obtain ⟨x,_,hx'⟩ := Residues.centre π O (RingHom.id X.S.functionField) A (by
      intro c
      apply hA
      let a := π.app O.1 c
      exact ⟨X.S.presheaf.map (homOfLE (show U ≤ π ⁻¹ᵁ O.1 from le_top)).op a,
        TopCat.Presheaf.germ_res_apply _ _ _ _ _⟩)
    obtain ⟨hn,_,hV,he⟩ := ((hf x).2.2.2 x).mp (hv x)
    obtain ⟨r,hr⟩ := germ_of_order_nonneg hx hV (s/f x)
      (fun P hP => BB.ratioOrder hn hs hs' P (he P hP))
    have hnu : f x / s ∈ A.nonunits := by
      refine hW ⟨e (t x),?_,ht x⟩
      change e.symm (e (t x)) ∈ I
      rw [RingEquiv.symm_apply_apply]
      exact Ideal.subset_span (Set.mem_range_self x)
    have hi := hx' r
    rw [hr] at hi
    exact (A.inv_mem_nonunits_iff.mp (by rw [inv_div]; exact hnu)).elim
      (div_ne_zero hs hn) (fun h => h hi)
  · rintro _ ⟨x,rfl⟩
    have : Nonempty (V x) := ⟨⟨_,hv x⟩⟩
    obtain ⟨r,hr⟩ := ratio_section hx (hf x).1 hs hs' (hf x).2.2.2
    rw [ratio_basic hx hs (hf x).1 hU (hf x).2.2.2 _ (ht x),inf_comm,
      ← ratio_basic hx (hf x).1 hs (hf x).2.2.2 hU r hr]
    exact (hf x).2.2.1.basicOpen r



theorem graphChartAffine [IsAlgClosed k] [IsAffine W.S] (a : Modification X W) {z : W.F}
    (hz : z ≠ 0) (ha : GraphOf z a) :
    IsAffineOpen (⟨{x | Reg x (a.pull z)},FiniteCover.regOpen _⟩ : X.S.Opens) := by
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have hz' := (map_ne_zero_iff _ a.pull.injective).mpr hz
  obtain ⟨H,h⟩ := poleExists hz'
  have hc := (h.generated ha.1 hz' ha.2.1 a.f).1
  obtain ⟨n,hn,hA⟩ := amplePower (Resolution.ample_cartier H hc (graphAmple a hz ha h))
  let U : X.S.Opens := ⟨{x | Reg x (a.pull z)},FiniteCover.regOpen _⟩
  have : Nonempty U := by
    refine ⟨⟨genericPoint X.S,?_⟩⟩
    refine ⟨a.pull z,?_⟩
    change X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S))
      (a.pull z) = a.pull z
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  have hs : IsSection (n • H) ⊤ 1 1 := by
    apply (unroundedSectionTest _ _ _ _ one_ne_zero).mpr
    intro P _
    simpa [ord] using (show 0 ≤ (n • H) P from nsmul_nonneg h.nonneg n P)
  apply affine_of_system ha.1 a.f hA (U := U) one_ne_zero hs
  intro x
  change Reg x (a.pull z) ↔ _
  rw [h.away ha.1 hz']
  constructor
  · intro hx
    refine ⟨one_ne_zero,⟨(support H)ᶜ,(Graphs.support_closed _).isOpen_compl⟩,hx,fun P hP => ?_⟩
    have he : H P = 0 := by_contra fun hh =>
      hP (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hh,subset_closure rfl⟩)
    simp [ord,he]
  rintro ⟨_,V,hV,he⟩ hx
  obtain ⟨P,hP,hx'⟩ := Set.mem_iUnion₂.mp hx
  have hv := he P ((specializes_iff_mem_closure.mpr hx').mem_open V.isOpen hV)
  exact Finsupp.mem_support_iff.mp hP (by simpa [ord,nsmul_eq_mul,hn.ne'] using hv)

theorem torusAffine [IsAlgClosed k] [IsAffine W.S] (a : Modification X W) {z : W.F}
    (hz : z ≠ 0) (ha : GraphOf z a) :
    IsAffineOpen (⟨{x | Reg x (a.pull z) ∧ Reg x (a.pull z)⁻¹},
      (FiniteCover.regOpen _).inter (FiniteCover.regOpen _)⟩ : X.S.Opens) := by
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have hi : GraphOf z⁻¹ a := by
    refine ⟨ha.1,?_,fun Y hy b hb => ha.2.2 Y hy b ?_⟩
    · intro x
      simpa only [map_inv₀,inv_inv] using (ha.2.1 x).symm
    intro x
    simpa only [map_inv₀,inv_inv] using (hb x).symm
  have hi' := graphChartAffine a (inv_ne_zero hz) hi
  simp only [map_inv₀] at hi'
  exact (isAffineHom_diagonal_iff (f := a.f)).mp (by infer_instance)
    ⊤ (isAffineOpen_top _) _ (by simp) _ (by simp) (graphChartAffine a hz ha) hi'

end BCHM.Comparison.PencilReturn
end
end

