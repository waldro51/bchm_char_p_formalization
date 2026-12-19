module

public import BCHM.Session3.CoordinateGraph
public import BCHM.Session3.CharacterCharts
public import BCHM.Session1.BBValuation
import BCHM.Session2.ResolutionStalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! A point over a complement character on the affine coordinate chart of the graph. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical

universe u
namespace BCHM.Graphs.CoordinateGraph
open Session3.Descent
variable {k : Type u} [Field k] {X W T : Variety k}

theorem centre [IsAffine W.S] (b : Modification X W) (V : ValuationSubring X.F)
    (hr : ∀ t : Γ(W.S,⊤), b.pull (algebraMap _ W.S.functionField t) ∈ V) :
    ∃ x : X.S, ∀ t : X.S.presheaf.stalk x,
      germ X x t ∈ V ∧ (germ X x t ∈ V.nonunits ↔ ¬IsUnit t) := by
  let α := (b.pull.toRingHom.comp (algebraMap Γ(W.S,⊤) W.S.functionField)).codRestrict
    V.toSubring hr
  let i : Spec (.of X.F) ⟶ X.S := X.S.fromSpecStalk (genericPoint X.S)
  let j := Spec.map (CommRingCat.ofHom α) ≫ W.S.isoSpec.inv
  let u := CommRingCat.ofHom (algebraMap V X.F)
  have h : CommSq i (Spec.map u) b.f j := by
    constructor
    apply (cancel_mono W.S.isoSpec.hom).mp
    unfold i j
    rw [b.generic,Category.assoc,Category.assoc,Category.assoc,Iso.inv_hom_id,
      Category.comp_id,show W.S.isoSpec.hom = W.S.toSpecΓ from rfl,
      Scheme.fromSpecStalk_toSpecΓ,← Spec.map_comp,← Spec.map_comp]
    rfl
  have hp : IsProper b.f := isProper_of_isProjectiveMorphism b.f b.projective.1
  have hc : UniversallyClosed b.f := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  obtain ⟨⟨⟨φ,hφ,_⟩⟩⟩ := hc.1 ⟨V,X.F,i,j,h⟩
  let x := φ (closedPoint V)
  have he : Scheme.stalkClosedPointTo φ ≫ u =
      X.S.presheaf.stalkSpecializes ((genericPoint_spec X.S).specializes (Set.mem_univ x)) := by
    apply Spec.map_injective
    rw [← cancel_mono (X.S.fromSpecStalk x), Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact hφ
  refine ⟨x,fun t => ?_⟩
  have ht : germ X x t = ((Scheme.stalkClosedPointTo φ t : V) : X.F) := by
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he.symm) t
  rw [ht,V.coe_mem_nonunits_iff,IsLocalRing.mem_maximalIdeal]
  exact ⟨(Scheme.stalkClosedPointTo φ t).property,
    not_congr (isUnit_map_iff (Scheme.stalkClosedPointTo φ).hom t)⟩

variable {Z : Chart T} {F : Finset Z.Y.F} (G : CoordinateGraph Z.a Z.D F)

def fieldMap : T.F ≃+* G.Z.F := (Z.ι.trans Z.a.pull.symm).trans G.b.pull

theorem coordinate_centre {χ : T.F → k} (h : Character T Z.C χ) :
    ∃ (V : ValuationSubring G.Z.F) (x : G.Z.S),
      (∀ t : G.Z.S.presheaf.stalk x,
        germ G.Z x t ∈ V ∧ (germ G.Z x t ∈ V.nonunits ↔ ¬IsUnit t)) ∧
      (∀ f ∈ Z.C, G.fieldMap f ∈ V ∧ G.fieldMap (f-scalar T (χ f)) ∈ V.nonunits) ∧
      (∀ f ∈ Z.C, G.fieldMap f ∈ V.nonunits ↔ χ f = 0) := by
  have := Z.affine
  let j := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ T.toSpec.appTop ≫ T.S.germToFunctionField ⊤
  let e := Z.a.pull.trans Z.ι.symm
  have hj (t : k) : e (scalar Z.W t) = j.hom t := by
    exact Z.ι.symm_apply_eq.mpr ((Z.a.pull_constants t).trans (Z.const t).symm)
  have hw : IsNormal Z.W.S := Z.data.2.2.2.2.2.2.1.2.1
  obtain ⟨C,hC,hchart,_⟩ := complement_charts hw e j.hom hj Z.D
  have he : (C : Set T.F) = Z.C := by
    rw [hC]
    ext f
    change (f = 0 ∨ _) ↔ (Z.ι f = 0 ∨ _)
    rw [map_eq_zero_iff _ Z.ι.injective]
    rfl
  rw [← he] at h
  have hχ : ∀ c, χ (j.hom c) = c := h.1
  let ψ : C →+* k := {
    toFun := fun t => χ t
    map_zero' := by change χ 0 = 0;rw [← j.hom.map_zero,hχ]
    map_one' := by change χ 1 = 1;rw [← j.hom.map_one,hχ]
    map_mul' := fun t u => (h.2 _ t.property _ u.property).2
    map_add' := fun t u => (h.2 _ t.property _ u.property).1 }
  have hc (a : k) : scalar T a ∈ C :=
    hchart.contains ⟨baseMap Z.W a,hj a⟩
  let R := C.map G.fieldMap.toRingHom
  let i : C ≃+* R := G.fieldMap.subringMap
  obtain ⟨V,hR,hV⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker
    (ψ.comp i.symm.toRingHom)) (RingHom.ker_ne_top _)
  have hcod (f : C) : G.fieldMap f.val ∈ V := hR (i f).property
  have hzero (f : C) (hf : ψ f = 0) : G.fieldMap f.val ∈ V.nonunits :=
    hV ⟨i f,RingHom.mem_ker.mpr (by change ψ (i.symm (i f)) = 0; rwa [i.symm_apply_apply]),rfl⟩
  obtain ⟨x,hx⟩ := centre G.b V (fun t => by
    have ht : coord e t ∈ C := hchart.contains ⟨t,rfl⟩
    have h' := hcod ⟨coord e t,ht⟩
    change G.b.pull (Z.a.pull.symm (Z.ι (Z.ι.symm
      (Z.a.pull (algebraMap Γ(Z.W.S,⊤) Z.W.S.functionField t))))) ∈ V at h'
    simpa using h')
  refine ⟨V,x,hx,?_,?_⟩
  · intro f hf
    rw [← he] at hf
    let u : C := ⟨f,hf⟩
    let a : C := ⟨scalar T (χ f),hc _⟩
    refine ⟨hcod u,hzero (u-a) ?_⟩
    rw [map_sub,show ψ a = χ f from h.1 _,sub_eq_zero]
    rfl
  · intro f hf
    rw [← he] at hf
    refine ⟨fun hn => ?_,hzero ⟨f,hf⟩⟩
    let u : C := ⟨f,hf⟩
    let a : C := ⟨scalar T (χ f),hc _⟩
    have ha : G.fieldMap a.val ∈ V.nonunits := by
      have hz := hzero (u-a) (by rw [map_sub,show ψ a = χ f from h.1 _,sub_eq_zero];rfl)
      change G.fieldMap (f-a.val) ∈ V.nonunits at hz
      rw [map_sub] at hz
      simpa using V.nonunits.sub_mem hn hz
    by_contra hne
    rcases V.mem_nonunits_iff_or.mp ha with h0|hi
    · have h0' : j.hom (χ f) = 0 := (map_eq_zero_iff _ G.fieldMap.injective).mp h0
      exact hne ((map_eq_zero_iff _ j.hom.injective).mp h0')
    exact hi (by
      have h' := hcod ⟨j.hom (χ f)⁻¹,hc _⟩
      change G.fieldMap (j.hom (χ f)⁻¹) ∈ V at h'
      rw [map_inv₀,map_inv₀] at h'
      exact h')

private theorem coordinate_effective : 0 ≤ G.H := by
  have hs := G.sections 1 G.one
  rw [map_one,map_one] at hs
  intro P
  have h := (unroundedSectionTest _ _ _ _ one_ne_zero).mp hs P trivial
  simpa [ord] using h

theorem coordinate_open {V : ValuationSubring G.Z.F} {x : G.Z.S}
    (hx : ∀ t : G.Z.S.presheaf.stalk x,
        germ G.Z x t ∈ V ∧ (germ G.Z x t ∈ V.nonunits ↔ ¬IsUnit t))
    (hv : ∀ f ∈ Z.C, G.fieldMap f ∈ V) :
    ∃ U : G.Z.S.Opens, x ∈ U ∧ ∀ P : Prime G.Z, P.val ∈ U → G.H P = 0 := by
  obtain ⟨f,hf,h0,O,hxO,ho⟩ := G.covers x
  let g := G.b.pull (Z.a.pull.symm f)
  have hg : g ∈ V := by
    have hc : Z.ι.symm f ∈ Z.C := by
      change Z.ι (Z.ι.symm f) ∈ Complement Z.a Z.D
      rw [Z.ι.apply_symm_apply]
      exact G.good hf
    have h' := hv _ hc
    change G.b.pull (Z.a.pull.symm (Z.ι (Z.ι.symm f))) ∈ V at h'
    rwa [Z.ι.apply_symm_apply] at h'
  have hh (P : Prime G.Z) (h : P.val ∈ O) : (ord P g⁻¹ : ℝ) = G.H P := by
    have he : (ord P g:ℝ) + G.H P = 0 := by simpa using ho P h
    rw [ord,Scheme.ord_inv,Int.cast_neg]
    unfold ord at he
    linarith
  have : Nonempty O := ⟨⟨x,hxO⟩⟩
  obtain ⟨s,hs,_⟩ := regularInCodimensionOne G.normal O g⁻¹ (fun P hp =>
    (Int.cast_nonneg_iff (R := ℝ)).mp ((G.coordinate_effective P).trans_eq (hh P hp).symm))
  have hu : IsUnit (G.Z.S.presheaf.germ O x hxO s) := by
    by_contra hn
    have h := (hx _).2.mpr hn
    change algebraMap _ G.Z.S.functionField _ ∈ V.nonunits at h
    rw [G.Z.S.algebraMap_germ_eq_germToFunctionField,hs] at h
    exact (V.inv_mem_nonunits_iff.mp h).elim h0 (fun h => h hg)
  refine ⟨G.Z.S.basicOpen s,(G.Z.S.mem_basicOpen s x hxO).mpr hu,fun P hp => ?_⟩
  have hP := G.Z.S.basicOpen_le s hp
  rw [← hh P hP,← hs,ord,← G.Z.S.algebraMap_germ_eq_germToFunctionField hP,
    Scheme.ord_algebraMap_eq_zero_of_isUnit ((G.Z.S.mem_basicOpen s P.val hP).mp hp),
    Int.cast_zero]

/-- A closed specialization in the first coordinate chart. All vanishing
conditions are inherited under specialization, and the non-vanishing of
a regular function at z forces its character value to be nonzero. -/
theorem lifting_character {χ : T.F → k} (h : Character T Z.C χ) :
    ∃ (z : G.Z.S) (U : G.Z.S.Opens),
      IsClosed ({z} : Set G.Z.S) ∧ z ∈ U ∧
      (∀ P : Prime G.Z, P.val ∈ U → G.H P = 0) ∧
      (∀ f ∈ Z.C, χ f = 0 → ∀ t : G.Z.S.presheaf.stalk z,
        germ G.Z z t = G.fieldMap f → ¬IsUnit t) ∧
      (∀ f ∈ Z.C, ∀ t : G.Z.S.presheaf.stalk z,
        germ G.Z z t = G.fieldMap (f - scalar T (χ f)) → ¬IsUnit t) := by
  obtain ⟨V,x,hx,hv,hχ⟩ := G.coordinate_centre h
  obtain ⟨U,hU,hh⟩ := G.coordinate_open hx fun f hf => (hv f hf).1
  have := G.Z.locallyFiniteType
  have := LocallyOfFiniteType.jacobsonSpace G.Z.toSpec
  obtain ⟨z,⟨hU',hz⟩,hc⟩ := jacobsonSpace_iff_locallyClosed.mp
    (inferInstance : JacobsonSpace G.Z.S)
    ((U : Set G.Z.S) ∩ closure {x}) ⟨x,hU,subset_closure rfl⟩
    (U.isOpen.isLocallyClosed.inter isClosed_closure.isLocallyClosed)
  have hs : x ⤳ z := specializes_iff_mem_closure.mpr hz
  have hn (g : G.Z.F) (hg : g ∈ V.nonunits)
      (t : G.Z.S.presheaf.stalk z) (he : germ G.Z z t = g) : ¬IsUnit t := by
    let i := G.Z.S.presheaf.stalkSpecializes hs
    have ht : germ G.Z x (i t) = germ G.Z z t := DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (G.Z.S.presheaf.stalkSpecializes_comp
        (genericPoint_specializes x) hs)) t
    exact fun h => ((hx _).2.mp ((ht.trans he).symm ▸ hg)) (h.map i.hom)
  exact ⟨z,U,hc,hU',hh,fun f hf h => hn _ ((hχ f hf).mpr h),
    fun f hf => hn _ (hv f hf).2⟩

private theorem prime_generate {D : Divisor X} {u : X.F} (hu : u ≠ 0) (m : ℕ)
    (P : Prime X) (hp : D P = 0) (hu' : ord P u = 0) :
    GeneratesAt D m u P.val := by
  let S := Function.support (fun Q : Prime X => ord Q u) ∪ (D.support : Set (Prime X))
  have hs : S.Finite := (finiteOrderSupport u).union D.support.finite_toSet
  let U : X.S.Opens := ⟨(⋃ Q ∈ S, Q.locus)ᶜ,(hs.isClosed_biUnion
    (fun _ _ => isClosed_closure)).isOpen_compl⟩
  refine ⟨hu,U,?_,fun Q hQ => ?_⟩
  · intro hm
    obtain ⟨Q,hQ,hs⟩ := Set.mem_iUnion₂.mp hm
    have hne : P ≠ Q := by rintro rfl;simpa [S,hu',hp] using hQ
    have hle := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hs)
    have hlt := lt_of_le_not_ge hle (fun hge => hne (Subtype.ext
      ((Scheme.le_iff_specializes.mp hle).antisymm (Scheme.le_iff_specializes.mp hge)).eq.symm))
    have := Order.coheight_add_one_le hlt
    rw [P.property,Q.property] at this
    norm_num at this
  · have hh : Q ∉ S := fun h => hQ (Set.mem_iUnion₂.mpr ⟨Q,h,subset_closure rfl⟩)
    simp [S] at hh
    rw [hh.1,hh.2,Int.cast_zero,mul_zero,add_zero]

open Resolution in
theorem graph_order (P : Prime G.Z) (Q : Prime Z.W) (he : G.b.f P.val = Q.val)
    (f : T.F) : ord P (G.fieldMap f) = ord Q (Z.a.pull.symm (Z.ι f)) := by
  have hw : IsNormal Z.W.S := Z.data.2.2.2.2.2.2.1.2.1
  change ord P (G.b.pull (Z.a.pull.symm (Z.ι f))) = _
  rw [ord,ord,Resolution.ord_pull G.b hw _ (by rw [he,Q.property]),he]

theorem old_prime (P : Prime G.Z) (Q : Prime Z.W) (he : G.b.f P.val = Q.val)
    (hne : Q ≠ Z.D) : G.H P = 0 := by
  obtain ⟨f,hf,h0,U,hu,h⟩ := G.covers P.val
  have hnon : 0 ≤ ord Q (Z.a.pull.symm f) := by
    rcases G.good hf with h|h
    · simp [h,ord]
    exact h _ hne
  have heq := G.graph_order P Q he (Z.ι.symm f)
  change ord P (G.b.pull (Z.a.pull.symm (Z.ι (Z.ι.symm f)))) = _ at heq
  rw [Z.ι.apply_symm_apply] at heq
  have he' := h P hu
  rw [heq,Nat.cast_one,one_mul] at he'
  exact le_antisymm (by linarith [(Int.cast_nonneg_iff (R := ℝ)).mpr hnon]) (G.coordinate_effective P)

theorem coordinate_section {m : ℕ} {f : T.F} (hs : IsSection G.H ⊤ m (G.fieldMap f)) :
    f ∈ Z.C := by
  by_cases h0 : f = 0
  · exact .inl (by rw [h0,map_zero])
  refine .inr fun Q hne => ?_
  have hw : IsNormal Z.W.S := Z.data.2.2.2.2.2.2.1.2.1
  obtain ⟨z,hz⟩ := Resolution.surjective G.b Q.val
  let P : Prime G.Z := ⟨z,Resolution.coheight_one G.b hw z (by rw [hz,Q.property])⟩
  have h := (unroundedSectionTest _ _ _ _ ((map_ne_zero _).mpr h0)).mp hs P trivial
  rw [G.old_prime P Q hz hne,G.graph_order P Q hz,mul_zero,add_zero] at h
  exact_mod_cast h

/-- An affine neighbourhood in the first coordinate chart obtained by
inverting one more complement function. This function has nonzero
character value whenever the given point lies above the character. -/
theorem affine_coordinate (z : G.Z.S) (U : G.Z.S.Opens) (hz : z ∈ U)
    (hU : ∀ P : Prime G.Z, P.val ∈ U → G.H P = 0) :
    ∃ (u : T.F) (V : G.Z.S.Opens), u ∈ Z.C ∧ u ≠ 0 ∧ IsAffineOpen V ∧ z ∈ V ∧
      (∀ P : Prime G.Z, P.val ∈ V ↔ G.H P = 0 ∧ ord P (G.fieldMap u) = 0) ∧
      ∃ t : G.Z.S.presheaf.stalk z, IsUnit t ∧ germ G.Z z t = G.fieldMap u := by
  have := Z.affine
  obtain ⟨m,f,A,hm,hf,hzA,hA,ha⟩ := G.ample.2 ⟨⊤,isAffineOpen_top _⟩ z trivial
  obtain ⟨h0,O,hzO,hO⟩ := ((ha z).mp hzA).2
  have hFA (P : Prime G.Z) (hP : P.val ∈ A) :
      (ord P f:ℝ) + m * G.H P = 0 := by
    obtain ⟨_,_,V,hV,e⟩ := (ha P.val).mp hP
    exact e P hV
  have : Nonempty A := ⟨⟨z,hzA⟩⟩
  obtain ⟨s,hs⟩ := exists_regular_section G.normal A f⁻¹ (fun P hP => by
    rw [ord,Scheme.ord_inv,neg_nonneg]
    have h := hFA P hP
    unfold ord at h
    exact (Int.cast_nonpos (R := ℝ)).mp (by
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (G.coordinate_effective P)]))
  have hv (P : Prime G.Z) (hP : P.val ∈ A) :
      P.val ∈ G.Z.S.basicOpen s ↔ ord P f = 0 := by
    have hD := primeStalkDVR G.normal P
    have hs0 : s ≠ 0 := fun e => inv_ne_zero h0 (hs.symm.trans (by rw [e,map_zero]))
    constructor
    · intro h
      have he := Scheme.ord_eq_zero_of_mem_basicOpen (U := A) ⟨P.val,hP⟩ h
      change G.Z.S.ord (G.Z.S.germToFunctionField A s) P.val = 0 at he
      rw [hs,Scheme.ord_inv] at he
      exact neg_eq_zero.mp he
    · intro h
      by_contra hn
      have he := (Scheme.one_le_ord_iff_notMem_basicOpen (U := A) ⟨P.val,hP⟩ hs0).mpr hn
      change 1 ≤ G.Z.S.ord (G.Z.S.germToFunctionField A s) P.val at he
      rw [hs,Scheme.ord_inv,show G.Z.S.ord f P.val = 0 from h] at he
      norm_num at he
  have hg : ∃ t : G.Z.S.presheaf.stalk z, germ G.Z z t = f := by
    apply Session1.germ_of_order_nonneg G.normal (show z ∈ U ⊓ O from ⟨hz,hzO⟩)
    intro P hp
    have h := hO P hp.2
    rw [hU P hp.1,mul_zero,add_zero] at h
    exact (Int.cast_eq_zero.mp h).ge
  obtain ⟨t,ht⟩ := hg
  let r := G.Z.S.presheaf.germ A z hzA s
  have hr : germ G.Z z r = f⁻¹ := (G.Z.S.algebraMap_germ_eq_germToFunctionField hzA s).trans hs
  have htr : t*r = 1 := by
    apply IsFractionRing.injective (G.Z.S.presheaf.stalk z) G.Z.S.functionField
    change germ G.Z z (t*r) = germ G.Z z 1
    unfold germ at *
    rw [map_mul,map_one,ht,hr,mul_inv_cancel₀ h0]
  obtain ⟨u,rfl⟩ := G.fieldMap.surjective f
  refine ⟨u,G.Z.S.basicOpen s,G.coordinate_section (m:=m) hf,(map_ne_zero _).mp h0,
    hA.basicOpen s,(G.Z.S.mem_basicOpen _ _ hzA).mpr (isUnit_iff_exists_inv.mpr
      ⟨t,(mul_comm _ _).trans htr⟩),?_,t,isUnit_iff_exists_inv.mpr ⟨r,htr⟩,ht⟩
  intro P
  constructor
  · intro hp
    have hp' := G.Z.S.basicOpen_le s hp
    have hh := (hv P hp').mp hp
    have h := hFA P hp'
    rw [hh,Int.cast_zero,zero_add] at h
    exact ⟨(mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hm.ne'),hh⟩
  · rintro ⟨h,h'⟩
    exact (hv P ((ha P.val).mpr ⟨trivial,prime_generate h0 m P h h'⟩)).mpr h'

/-- Only primes over old primes enter the divisorial algebra on the
complement. The exceptional orders may have either sign. -/
def Matches (V : G.Z.S.Opens) (u : T.F) : Prop :=
  ∀ P : Prime G.Z, Order.coheight (G.b.f P.val) = 1 →
    (P.val ∈ V ↔ G.H P = 0 ∧ ord P (G.fieldMap u) = 0)

private theorem base_order (P : Prime Z.W) (Q : Prime G.Z) (he : G.b.f Q.val = P.val)
    {u : T.F} (hu : u ∈ Z.C) (hp : P ≠ Z.D) : 0 ≤ ord Q (G.fieldMap u) := by
  rw [G.graph_order _ _ he]
  rcases hu with h|h
  · simp [h,ord]
  exact h P hp

theorem prime_localization (V : G.Z.S.Opens) (u : T.F)
    (hu : u ∈ Z.C) (hu0 : u ≠ 0) (hV : G.Matches V u) (f : T.F) :
    f ∈ Invert Z.C u ↔
      ∀ P : Prime G.Z, P.val ∈ V → Order.coheight (G.b.f P.val) = 1 →
        0 ≤ ord P (G.fieldMap f) := by
  by_cases hf : f = 0
  · subst f
    exact iff_of_true ⟨0,.inl (by simp)⟩ (fun P _ _ => by simp [ord])
  constructor
  · rintro ⟨m,hm⟩ P hP hp
    let Q : Prime Z.W := ⟨_,hp⟩
    obtain ⟨hH,hv⟩ := (hV P hp).mp hP
    have hne : Q ≠ Z.D := fun h => (G.pole P (congrArg Subtype.val h)).ne' hH
    have h := G.base_order Q P rfl hm hne
    rw [map_mul,map_pow,ord,Scheme.ord_mul (pow_ne_zero _
      ((map_ne_zero _).mpr hu0)) ((map_ne_zero _).mpr hf),Scheme.ord_pow,
      show G.Z.S.ord (G.fieldMap u) P.val = 0 from hv,mul_zero,zero_add] at h
    exact h
  · intro h
    let e := Z.ι.trans Z.a.pull.symm
    let S := (finiteOrderSupport (e f)).toFinset
    let m := S.sup (fun P => (-ord P (e f)).toNat)
    refine ⟨m,.inr fun Q hQ => ?_⟩
    change 0 ≤ ord Q (e (u^m*f))
    rw [map_mul,map_pow,ord,Scheme.ord_mul (pow_ne_zero _ ((map_ne_zero _).mpr hu0))
      ((map_ne_zero _).mpr hf),Scheme.ord_pow]
    change 0 ≤ (m:ℤ) * ord Q (e u) + ord Q (e f)
    obtain ⟨z,hz⟩ := Resolution.surjective G.b Q.val
    have hw : IsNormal Z.W.S := Z.data.2.2.2.2.2.2.1.2.1
    let P : Prime G.Z := ⟨z,Resolution.coheight_one G.b hw z (by rw [hz,Q.property])⟩
    have hv : 0 ≤ ord Q (e u) := (G.base_order Q P hz hu hQ).trans_eq (G.graph_order _ _ hz _)
    rcases le_or_gt 0 (ord Q (e f)) with he|he
    · exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) hv) he
    have hS : Q ∈ S := (finiteOrderSupport (e f)).mem_toFinset.mpr he.ne
    have h₁ : 1 ≤ ord Q (e u) := by
      suffices hpos : 0 < ord Q (e u) from hpos
      apply lt_of_le_of_ne hv
      intro hn
      have hd : Order.coheight (G.b.f P.val) = 1 := by rw [hz,Q.property]
      have hp : P.val ∈ V :=
        (hV P hd).mpr ⟨G.old_prime P Q hz hQ,(G.graph_order _ _ hz _).trans hn.symm⟩
      exact he.not_ge ((h _ hp hd).trans_eq (G.graph_order _ _ hz _))
    have h₂ : (-ord Q (e f)).toNat ≤ m :=
      Finset.le_sup (f := fun P => (-ord P (e f)).toNat) hS
    have h₃ := mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg m)
    omega

/-- Restricting farther by a principal open preserves the description
using one element of C. Multiplying by an extra power prevents cancellation
at primes removed by the earlier localization. -/
theorem principal_coordinate (V : G.Z.S.Opens) (u : T.F) (hu : u ∈ Z.C)
    (hu0 : u ≠ 0) (hV : G.Matches V u) (z : G.Z.S) (hz : z ∈ V)
    (t : G.Z.S.presheaf.stalk z) (ht : IsUnit t) (hte : germ G.Z z t = G.fieldMap u)
    (s : Γ(G.Z.S,V)) (hs : z ∈ G.Z.S.basicOpen s) :
    ∃ a : T.F, a ∈ Z.C ∧ a ≠ 0 ∧ G.Matches (G.Z.S.basicOpen s) a ∧
      ∃ b : G.Z.S.presheaf.stalk z, IsUnit b ∧ germ G.Z z b = G.fieldMap a := by
  have : Nonempty V := ⟨⟨z,hz⟩⟩
  obtain ⟨f,hf⟩ := G.fieldMap.surjective (G.Z.S.germToFunctionField V s)
  have hs0 : s ≠ 0 := by rintro rfl;simpa using hs
  have hf0 : f ≠ 0 := fun h => hs0 (G.Z.S.germToFunctionField_injective V
    (hf.symm.trans (by rw [h,map_zero,map_zero])))
  have hnon (P : Prime G.Z) (hP : P.val ∈ V) : 0 ≤ ord P (G.fieldMap f) := by
    rw [hf]
    exact Scheme.ord_algebraMap_section_nonneg (U := V) ⟨P.val,hP⟩ hs0
  obtain ⟨m,hm⟩ := (G.prime_localization V u hu hu0 hV f).mpr fun P hp _ => hnon _ hp
  let g := u^m*f
  have hg : g ≠ 0 := mul_ne_zero (pow_ne_zero _ hu0) hf0
  let r := G.Z.S.presheaf.germ V z hz s
  have hr : germ G.Z z r = G.fieldMap f :=
    (G.Z.S.algebraMap_germ_eq_germToFunctionField hz s).trans hf.symm
  refine ⟨u*g,?_,mul_ne_zero hu0 hg,?_,t*(t^m*r),
    ht.mul ((ht.pow _).mul ((G.Z.S.mem_basicOpen s z hz).mp hs)),?_⟩
  · let e := Z.ι.trans Z.a.pull.symm
    refine .inr fun Q hQ => ?_
    change 0 ≤ ord Q (e (u*g))
    rw [map_mul,ord,Scheme.ord_mul ((map_ne_zero _).mpr hu0) ((map_ne_zero _).mpr hg)]
    exact add_nonneg ((hu.resolve_left ((map_ne_zero _).mpr hu0)) _ hQ)
      ((hm.resolve_left ((map_ne_zero _).mpr hg)) _ hQ)
  · intro P hp
    have he : ord P (G.fieldMap (u*g)) = ord P (G.fieldMap u) + ord P (G.fieldMap g) := by
      rw [map_mul,ord,Scheme.ord_mul ((map_ne_zero _).mpr hu0) ((map_ne_zero _).mpr hg)]
      rfl
    have he' : ord P (G.fieldMap g) = (m:ℤ)*ord P (G.fieldMap u) + ord P (G.fieldMap f) := by
      unfold g
      rw [map_mul,map_pow,ord,Scheme.ord_mul (pow_ne_zero _
        ((map_ne_zero _).mpr hu0)) ((map_ne_zero _).mpr hf0),Scheme.ord_pow]
      rfl
    constructor
    · intro hP
      have hp' := G.Z.S.basicOpen_le s hP
      obtain ⟨hH,hv⟩ := (hV P hp).mp hp'
      have hs' : ord P (G.fieldMap f) = 0 := by
        rw [hf]
        exact Scheme.ord_eq_zero_of_mem_basicOpen (U := V) ⟨P.val,hp'⟩ hP
      exact ⟨hH,by rw [he,he',hv,hs',mul_zero,zero_add,zero_add]⟩
    · rintro ⟨hH,h0⟩
      let Q : Prime Z.W := ⟨_,hp⟩
      have hne : Q ≠ Z.D := fun h => (G.pole P (congrArg Subtype.val h)).ne' hH
      have hz' : ord P (G.fieldMap u) = 0 :=
        le_antisymm (by linarith [G.base_order Q P rfl (u:=g) hm hne]) (G.base_order Q P rfl hu hne)
      have hp' := (hV P hp).mpr ⟨hH,hz'⟩
      rw [he,he',hz',mul_zero,zero_add,zero_add,hf] at h0
      have := primeStalkDVR G.normal P
      by_contra h
      have hn := (Scheme.one_le_ord_iff_notMem_basicOpen (U := V) ⟨P.val,hp'⟩ hs0).mpr h
      exact (show (1:ℤ) ≤ 0 from hn.trans_eq h0).not_gt zero_lt_one
  · rw [map_mul,map_mul,map_pow,hte,hr,map_mul,show g = u^m*f from rfl,map_mul,map_pow]

/-- A marked graph chart is an affine open of the first coordinate
domain. No principal neighbourhood of z in it has a finitely generated
algebra of sections allowing arbitrary exceptional poles. -/
structure MarkedOpen (χ : T.F → k) where
  z : G.Z.S
  closed : IsClosed ({z} : Set G.Z.S)
  V : G.Z.S.Opens
  affine : IsAffineOpen V
  mem : z ∈ V
  noPole : ∀ P : Prime G.Z, P.val ∈ V → G.H P = 0
  regular : ∀ f : T.F, Z.ι f ∈ G.G → IsSection 0 V 1 (G.fieldMap f)
  values : ∀ f ∈ Z.C, ∀ t : G.Z.S.presheaf.stalk z,
    germ G.Z z t = G.fieldMap (f - scalar T (χ f)) → ¬IsUnit t
  obstruct : ∀ s : Γ(G.Z.S,V), z ∈ G.Z.S.basicOpen s →
    ¬FiniteType T {f | ∀ P : Prime G.Z, P.val ∈ G.Z.S.basicOpen s →
      Order.coheight (G.b.f P.val) = 1 → 0 ≤ ord P (G.fieldMap f)}

theorem marked_open {χ : T.F → k} (hc : BadCharacter Z χ) :
    Nonempty (G.MarkedOpen χ) := by
  obtain ⟨z,U,hz,hu,hH,hzero,hval⟩ := G.lifting_character hc.1
  obtain ⟨u,V,hc',hu',hV,hzV,hgen,t,ht,hte⟩ := G.affine_coordinate z U hu hH
  refine ⟨⟨z,hz,V,hV,hzV,fun P hp => ((hgen P).mp hp).1,?_,hval,?_⟩⟩
  · intro f hf
    rcases G.sections _ hf with h|h
    · exact .inl h
    refine .inr fun P hp => ?_
    have h' := h P trivial
    rw [((hgen P).mp hp).1] at h'
    exact h'
  · intro s hs
    obtain ⟨a,ha,ha0,hm,b,hb,he⟩ :=
      G.principal_coordinate V u hc' hu' (fun P _ => hgen P) z hzV t ht hte s hs
    have hχ : χ a ≠ 0 := fun e => hzero a ha e b he hb
    have h := hc.2.2 a ha hχ
    rw [show Invert Z.C a = {f | ∀ P : Prime G.Z, P.val ∈ G.Z.S.basicOpen s →
        Order.coheight (G.b.f P.val) = 1 → 0 ≤ ord P (G.fieldMap f)} from
      Set.ext (G.prime_localization _ _ ha ha0 hm)] at h
    exact h

variable {G} {χ : T.F → k}
  (D : G.MarkedOpen χ)

/-- The image of the chosen graph point is the original point. -/
theorem MarkedOpen.image (h : BadCharacter Z χ) : G.b.f D.z = Z.w := by
  have := Z.affine
  let U := isAffineOpen_top Z.W.S
  let w := U.primeIdealOf ⟨Z.w,trivial⟩
  let x := U.primeIdealOf ⟨G.b.f D.z,trivial⟩
  have hle : w ≤ x := by
    intro t ht
    have hw : Z.w ∉ Z.W.S.basicOpen t :=
      fun hm => ((U.mem_basicOpen_iff_notMem_primeIdealOf ⟨Z.w,trivial⟩ t).mp hm) ht
    let g := Z.W.S.germToFunctionField ⊤ t
    let f := Z.ι.symm (Z.a.pull g)
    have he : Z.a.pull.symm (Z.ι f) = g := by simp [f]
    have hA : f ∈ Z.A := by
      change IsSection (0 : Divisor Z.W) ⊤ 1 (Z.a.pull.symm (Z.ι f))
      rw [he]
      by_cases ht : t = 0
      · exact .inl (by simp [g,ht])
      exact .inr fun P _ => by
        simp only [Finsupp.zero_apply,mul_zero,Int.floor_zero,add_zero]
        exact Scheme.ord_algebraMap_section_nonneg (U := ⊤)
          (X := Z.W.S) ⟨P.val,trivial⟩ ht
    have hf : χ f = 0 := by
      apply (h.2.1 _ hA).mpr
      refine ⟨hA,Z.W.S.presheaf.germ ⊤ Z.w trivial t,
        fun e => hw ((Z.W.S.mem_basicOpen _ _ trivial).mpr e),?_⟩
      exact (Z.W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top Z.w) t).trans he.symm
    have hc : f ∈ Z.C := by
      refine .inr fun P _ => ?_
      rcases hA with e|hl
      · simp [e,ord]
      simpa using hl P trivial
    by_contra hn
    have hb := (U.mem_basicOpen_iff_notMem_primeIdealOf ⟨G.b.f D.z,trivial⟩ t).mpr hn
    let r := Z.W.S.presheaf.germ ⊤ (G.b.f D.z) trivial t
    have hr : IsUnit r := (Z.W.S.mem_basicOpen _ _ trivial).mp hb
    apply D.values f hc (G.b.f.stalkMap D.z r) _ (hr.map (G.b.f.stalkMap D.z).hom)
    have hzero : scalar T (χ f) = 0 := by rw [hf];unfold scalar;simp
    rw [hzero,sub_zero,fieldMap,RingEquiv.trans_apply,RingEquiv.trans_apply,he]
    exact (G.b.pull_stalk D.z r).trans (congrArg G.b.pull
      (Z.W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) t))
  have hs : Z.w ⤳ G.b.f D.z := by
    have hh := ((PrimeSpectrum.le_iff_specializes w x).mp hle).map U.fromSpec.continuous
    rwa [show U.fromSpec w = Z.w from U.fromSpec_primeIdealOf ⟨_,trivial⟩,
      show U.fromSpec x = G.b.f D.z from U.fromSpec_primeIdealOf ⟨_,trivial⟩] at hh
  exact hs.mem_closed Z.closed rfl

theorem MarkedOpen.over_higher_codimension (h : BadCharacter Z χ) :
    Order.coheight (G.b.f D.z) ≠ 1 := by
  intro he
  have hw : IsNormal Z.W.S := Z.data.2.2.2.2.2.2.1.2.1
  let P : Prime G.Z := ⟨D.z,Resolution.coheight_one G.b hw _ he⟩
  have he' : G.b.f D.z = Z.D.val := by
    rw [D.image h] at he ⊢
    have hle := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr Z.onFloor)
    by_contra hn
    have hlt := lt_of_le_not_ge hle (fun hge => hn
      ((Scheme.le_iff_specializes.mp hle).antisymm (Scheme.le_iff_specializes.mp hge)).eq.symm)
    have := Order.coheight_add_one_le hlt
    rw [he,Z.D.property] at this
    norm_num at this
  exact (G.pole P he').ne' (D.noPole P D.mem)

def MarkedOpen.ideal : G.Z.S.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨{D.z},D.closed⟩

theorem MarkedOpen.ideal_support (h : BadCharacter Z χ) : D.ideal.support ≠ ⊤ := by
  intro he
  have hn : genericPoint G.Z.S ∈ D.ideal.support := by rw [he];trivial
  change genericPoint G.Z.S ∈ (D.ideal.support : Set G.Z.S) at hn
  rw [ideal,Scheme.IdealSheafData.coe_support_vanishingIdeal] at hn
  have hd : G.b.f D.z ∈ Z.D.locus := by rw [D.image h];exact Z.onFloor
  have hgen := ((tfae_isDominant_of_isIntegral G.b.f).out 1 2).mp G.b.birational.isDominant
  rw [← show genericPoint G.Z.S = D.z from hn,hgen] at hd
  have hh := ((specializes_iff_mem_closure.mpr hd).antisymm
    (genericPoint_specializes Z.D.val)).eq
  have hh' := Z.D.property
  rw [hh,show Order.coheight (genericPoint Z.W.S) = 0 from Order.coheight_top _] at hh'
  exact zero_ne_one hh'

end BCHM.Graphs.CoordinateGraph
end
