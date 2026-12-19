module

public import BCHM.Session3.GStepsPolarization
public import BCHM.Session3.ValOrder
import Mathlib.RingTheory.Localization.Integer
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtension

/-! One simultaneous resolution makes prescribed functions of weight zero
into units at the lifted centre and monomializes one more function. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical nonZeroDivisors
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y : Variety k} {v : X.F → ℝ} {p : ℕ}

/-- Push an ideal of the local ring onto the scheme and recover the given
ideal at the point. This is the localization calculation of
Session2.ResolutionPlace at the identity modification. -/
private lemma extend_stalk_ideal (x : X.S) (A : Ideal (X.S.presheaf.stalk x)) :
    ∃ I : X.S.IdealSheafData, IdealSheafData.stalk I x = A := by
  let R := X.S.presheaf.stalk x
  let f := X.S.fromSpecStalk x
  let J : (Spec R).IdealSheafData := Scheme.IdealSheafData.ofIdealTop
    (A.map (Scheme.ΓSpecIso R).inv.hom)
  obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let U : X.S.affineOpens := ⟨V,hV⟩
  have he : f ⁻¹ᵁ U.val = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem f (by
    unfold f
    erw [Scheme.fromSpecStalk_closedPoint]
    exact hx)
  have ha : IsAffineOpen (f ⁻¹ᵁ U.val) := by rw [he]; exact isAffineOpen_top _
  let _ : Algebra Γ(X.S,U.val) R := X.S.presheaf.algebra_section_stalk ⟨_,hx⟩
  let P := U.property.primeIdealOf ⟨x,hx⟩
  have : IsLocalization.AtPrime R P.asIdeal := U.property.isLocalization_stalk ⟨_,hx⟩
  have hr : (J.ideal ⟨f ⁻¹ᵁ U.val, ha⟩).comap
      ((Spec R).presheaf.map (homOfLE le_top).op).hom = J.ideal ⟨⊤, isAffineOpen_top _⟩ := by
    generalize f ⁻¹ᵁ U.val = W at he ha ⊢
    subst W
    simp
  have hc : (J.map f).ideal U =
      (((J.ideal ⟨f ⁻¹ᵁ U.val,ha⟩).comap
        ((Spec R).presheaf.map (homOfLE le_top).op).hom).comap
          (Scheme.ΓSpecIso R).inv.hom).comap (X.S.presheaf.germ _ x hx).hom := by
    rw [Scheme.IdealSheafData.ideal_map J f U ha]
    unfold f
    erw [Scheme.fromSpecStalk_app (x := x) (show x ∈ U.val from hx)]
    rfl
  have hJ : J.ideal ⟨⊤, isAffineOpen_top _⟩ = A.map (Scheme.ΓSpecIso R).inv.hom := by simp [J]
  refine ⟨J.map f, ?_⟩
  rw [IdealSheafData.stalk_eq_map_germ _ _ U hx, hc, hr, hJ,
    Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv)]
  exact IsLocalization.map_under P.asIdeal.primeCompl R _

private lemma stalk_span_principal (a : Modification Y X) (I : X.S.IdealSheafData)
    (y : Y.S) (hi : InvertibleAt (I.comap a.f) y) :
    ∃ t : Y.S.presheaf.stalk y,
      (IdealSheafData.stalk I (a.f y)).map (a.f.stalkMap y).hom = Ideal.span {t} := by
  obtain ⟨V,hv,t,_,he⟩ := hi
  refine ⟨Y.S.presheaf.germ V.val y hv t,?_⟩
  rw [← stalk_comap, IdealSheafData.stalk_eq_map_germ _ _ V hv, he,
    Ideal.map_span, Set.image_singleton] <;> rfl

private lemma weight_zero_regular {ι : Type u} {v' : Y.F → ℝ} (h : Weight Y v')
    {y : Y.S} (hc : Center Y v' y)
    (s : ι → Y.F) (h1 : ∃ i, s i = 1) (hz : ∀ i, v' (s i) = 0)
    (q : Y.F) (hq : q ≠ 0) (t : ι → Y.S.presheaf.stalk y)
    (ht : ∀ i, germ Y y (t i) = q * s i)
    (b : Y.S.presheaf.stalk y) (hb : Ideal.span (Set.range t) = Ideal.span {b}) :
    ∀ i, ∃ z : Y.S.presheaf.stalk y, germ Y y z = s i := by
  obtain ⟨j,hj⟩ := h1
  have hb0 : b ≠ 0 := by
    intro h0
    have hj' : t j ∈ Ideal.span {b} := by rw [← hb]; exact Ideal.mem_span_range_self
    have ht0 : t j = 0 := by simpa [h0] using hj'
    have he := ht j
    rw [ht0,map_zero,hj,mul_one] at he
    exact hq he.symm
  obtain ⟨i,hi,hd⟩ := graph_local_member t hb0 hb
  have hn : s i ≠ 0 := fun he => Scheme.algebraMap_functionField_ne_zero hi
    ((ht i).trans (by rw [he,mul_zero]))
  have hd' (l) : ∃ z : Y.S.presheaf.stalk y, s l = s i * germ Y y z := by
    obtain ⟨z,hz'⟩ := hd l
    have he := ht l
    rw [hz',map_mul,ht,mul_assoc] at he
    exact ⟨z,mul_left_cancel₀ hq he.symm⟩
  obtain ⟨z,hzj⟩ := hd' j
  rw [hj] at hzj
  have hnz : germ Y y z ≠ 0 := right_ne_zero_of_mul
    (show s i * germ Y y z ≠ 0 from hzj ▸ one_ne_zero)
  have hz0 : z ≠ 0 := fun e => hnz (by rw [e,map_zero])
  have hu : IsUnit z := by
    by_contra hnu
    have hpos := (hc z hz0).2.mpr hnu
    have he := congrArg v' hzj
    rw [h.one,h.2.2.1 _ _ hn hnz,hz i,zero_add] at he
    exact hpos.ne he
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp hu
  have he : germ Y y u = s i := by
    calc
      _ = 1 * germ Y y u := (one_mul _).symm
      _ = _ := by rw [hzj,mul_assoc,← map_mul,hu,map_one,mul_one]
  intro l
  obtain ⟨w,hw⟩ := hd' l
  exact ⟨u*w, by rw [map_mul,he,← hw]⟩

private lemma marked_zero_ideal {x : X.S} (h : Weight X v) (F : Finset X.F)
    (h1 : 1 ∈ F) (hz : ∀ s ∈ F, v s = 0) :
    ∃ I : X.S.IdealSheafData, I.support ≠ ⊤ ∧
      ∀ (Y : Variety k) (a : Modification Y X) (y : Y.S), a.f y = x →
        Center Y (v ∘ a.pull.symm) y → InvertibleAt (I.comap a.f) y →
        ∀ s ∈ F, ∃ z : Y.S.presheaf.stalk y, germ Y y z = a.pull s := by
  let R := X.S.presheaf.stalk x
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    (fun i : F => i.val)
  let q := germ X x d.val
  have hq : q ≠ 0 := Scheme.algebraMap_functionField_ne_zero (nonZeroDivisors.ne_zero d.property)
  have hr (i : F) : ∃ t : R, germ X x t = q * i.val := by
    obtain ⟨t,ht⟩ := hd i
    rw [Algebra.smul_def] at ht
    exact ⟨t,ht⟩
  choose t ht using hr
  obtain ⟨I,hI⟩ := extend_stalk_ideal (X := X) x (Ideal.span (Set.range t))
  refine ⟨I, ?_, ?_⟩
  · intro htop
    have hi : t ⟨1,h1⟩ ∈ IdealSheafData.stalk I x := by rw [hI]; exact Ideal.mem_span_range_self
    obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨U,hU⟩ hx,
      Scheme.IdealSheafData.support_eq_top_iff.mp htop] at hi
    have hz : t ⟨1,h1⟩ = 0 := by simpa using hi
    have hh := ht ⟨1,h1⟩
    rw [hz,map_zero] at hh
    exact hq (by simpa using hh.symm)
  · intro Y a y hy hc hi s hs
    subst x
    obtain ⟨b,hb⟩ := stalk_span_principal a I y hi
    rw [hI,Ideal.map_span,← Set.range_comp] at hb
    have H := weight_zero_regular (h.pull a) hc (fun i : F => a.pull i.val)
      ⟨⟨1,h1⟩,map_one a.pull⟩ (fun i => by simp [hz i.val i.property])
      (a.pull q) ((map_ne_zero_iff _ a.pull.injective).mpr hq)
      (fun i => a.f.stalkMap y (t i)) (fun i => by
        rw [germ,a.pull_stalk,show algebraMap _ _ _ = _ from ht i,map_mul]) b hb
    exact H ⟨s,hs⟩

lemma resolve_units [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hn : IsNormal X.S) (h : Centered X v) (F : Finset X.F) (hz : ∀ s ∈ F, v s = 0)
    (g : X.F) (hg : g ≠ 0) :
    ∃ (Y : Variety k) (a : Modification Y X) (y : Y.S) (D : Divisor Y), Regular Y ∧
      Center Y (v ∘ a.pull.symm) y ∧ Principal D (a.pull g) ∧ SNCAt D y ∧
      ∀ s ∈ F, ∃ z : Y.S.presheaf.stalk y, germ Y y z = a.pull s := by
  obtain ⟨x,hx⟩ := h.2
  obtain ⟨I,hI,hw⟩ := marked_zero_ideal (x := x) h.1 (insert 1 F)
    (Finset.mem_insert_self _ _) (by
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl|hf
      · exact h.1.one
      · exact hz f hf)
  obtain ⟨A,hA,_⟩ := principalExists g hg
  let Z : Closeds X.S := ⟨support A, Session3.supportClosed A⟩
  have hZ : Z ≠ ⊤ := by
    intro he
    exact Session3.genericOutside A (show genericPoint X.S ∈ Z by rw [he]; trivial)
  let M : Markings X := ⟨{Z},fun z h => (Finset.mem_singleton.mp h).symm ▸ hZ,
    {I},fun i h => (Finset.mem_singleton.mp h).symm ▸ hI,∅,∅,by simp⟩
  have hM : M.GoodOn ⊥ := by simp [M,Markings.GoodOn]
  have : Fact p.Prime := ⟨hp⟩
  have hf : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  obtain ⟨Y,a,_,hy,_,_,hInv,⟨B,hB,hbad,hs⟩,_⟩ := simultaneousResolution hf hn M ⊥ hM
  obtain ⟨y,hc⟩ := (h.pull a).2
  have hu := hw Y a y (h.1.center_unique (hc.downstairs a) hx) hc
    (hInv I (Finset.mem_singleton_self _) y)
  obtain ⟨D,hD,_⟩ := principalExists (a.pull g) ((map_ne_zero_iff _ a.pull.injective).mpr hg)
  refine ⟨Y,a,y,D,fun z => (hs z).1,hc,hD,?_,fun s h => hu s (Finset.mem_insert_of_mem h)⟩
  refine Session3.sncAtOfStrictAt finiteOrderSupport hy B D ?_ y (hs y)
  simp only [support,Set.iUnion_subset_iff]
  intro Q hQ
  apply closure_minimal _ B.isClosed
  rw [Set.singleton_subset_iff]
  by_contra hQB
  obtain ⟨V,hV,hiso⟩ : IsoAt a.f (a.f Q.val) :=
    Classical.not_not.mp (fun h => hQB (hbad Q.val h))
  let Q₀ : (a.f ⁻¹ᵁ V).toScheme := ⟨Q.val,hV⟩
  have hcoheight : Order.coheight (a.f Q.val) = 1 := by
    calc
      _ = Order.coheight ((a.f ∣_ V) Q₀) := by
        rw [← morphismRestrict_base_coe a.f V Q₀]
        exact coheight_eq_of_isOpenImmersion V.ι
      _ = Order.coheight Q₀ := coheight_eq_of_isOpenImmersion (a.f ∣_ V)
      _ = Order.coheight Q.val := (coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ V).ι).symm
      _ = 1 := Q.property
  let P : Prime X := ⟨a.f Q.val,hcoheight⟩
  have hP : A P ≠ 0 := by
    rw [hA.2]
    exact fun h => Finsupp.mem_support_iff.mp hQ (by
      rw [hD.2,a.ord_pull hn hy Q P rfl,h])
  apply hQB
  apply hB
  have hle : Z ≤ M.closedUnion := by simp [M, Markings.closedUnion]
  exact hle (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hP,
    subset_closure (Set.mem_singleton _)⟩)

end BCHM.Graphs
end
