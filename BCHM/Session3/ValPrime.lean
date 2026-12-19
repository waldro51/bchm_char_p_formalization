module

public import BCHM.ValuationsSteps
public import BCHM.Session3.ValOrder
public import BCHM.Session3.ValDiscrete
public import BCHM.Session3.ValCanonical
public import BCHM.Session3.ValShift
public import BCHM.Session1.BBTraceOperator
import BCHM.Session3.GStepsCenter
import BCHM.Session1.Restriction
import StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSpecialization
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import BCHM.Session3.GStepsLate
import BCHM.Session3.Frames
import StacksFrontier.AlgebraicGeometry.IdealSheafFiniteType.Basic
import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.ChartMembership
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import Mathlib.RingTheory.Localization.Integer
import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwoStandardClasses
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Centres and values of positive multiples of prime orders. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k}

lemma center_modified_prime (a : Modification W X) (hn : IsNormal W.S)
    (P : Prime W) {v : X.F → ℝ} {r : ℝ} (hr : 0 < r)
    (hv : ∀ f, v f = r * (ord P (a.pull f) : ℝ)) : Center X v (a.f P.val) := by
  have h := center_of_prime_order hn P hr (v := fun f => r * (ord P f : ℝ)) (fun _ => rfl)
  intro x hx
  have hnn : a.f.stalkMap P.val x ≠ 0 := by
    intro he
    have hh := a.pull_stalk P.val x
    rw [he,map_zero] at hh
    exact (map_ne_zero a.pull).mpr (Scheme.algebraMap_functionField_ne_zero hx) hh.symm
  have hh := h _ hnn
  unfold germ at *
  rw [a.pull_stalk, isUnit_map_iff (a.f.stalkMap P.val).hom] at hh
  rw [hv]; exact hh

lemma Divisorial.value_unique {v : X.F → ℝ} (hv : Divisorial X v)
    (hn : IsNormal X.S) {D : Divisor X} {x y : ℝ}
    (hx : Value v D x) (hy : Value v D y) : x = y := by
  obtain ⟨T,hT,a,P,r,hr,hr'⟩ := hv
  have hv : Divisorial X v := ⟨T,hT,a,P,r,hr,hr'⟩
  have hp {d} (h : Value v D d) : PullbackCoeff a D P (d/r) := by
    obtain ⟨u,V,n,c,f,hc,hu,hf,hD,hd⟩ := h
    have he := hv.center_unique hc (center_modified_prime a hT P hr hr')
    rw [he] at hu
    refine ⟨V,n,c,f,hu,hf,hD,?_⟩
    rw [div_eq_iff hr.ne',hd,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hr']; ring
  exact (div_left_inj₀ hr.ne').mp ((hp hx).unique (hp hy) hn)

lemma Value.center_mem {v : X.F → ℝ} {j : ℝ} {J : Prime X}
    (h : Value v J.divisor j) (hx : IsNormal X.S) (hv : Divisorial X v) (hj : 0 < j)
    {x : X.S} (hc : Center X v x) : x ∈ J.locus := by
  by_contra hn
  have hz : Value v J.divisor 0 := by
    let V : X.S.Opens := ⟨J.locusᶜ, isClosed_closure.isOpen_compl⟩
    refine ⟨x,V,0,Fin.elim0,Fin.elim0,hc,hn,fun i => Fin.elim0 i,?_,by simp⟩
    intro P hP
    have hne : J ≠ P := by rintro rfl; exact hP (subset_closure (Set.mem_singleton _))
    simp [Prime.divisor,hne]
  exact hj.ne (hv.value_unique hx hz h)

end BCHM.Graphs
end
end

/-! Comparison with the restriction to the section of a tube. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y W : Variety k}

lemma InducedField.stalk {φ : W.S ⟶ X.S} {a : X.F →+* W.F} (h : InducedField φ a)
    (x : W.S) (t : X.S.presheaf.stalk (φ x)) :
    germ W x (φ.stalkMap x t) = a (germ X (φ x) t) := by
  have hx : genericPoint W.S ⤳ x := genericPoint_specializes _
  have hy : genericPoint X.S ⤳ φ x := genericPoint_specializes _
  have he (g : X.S.presheaf.stalk (genericPoint X.S) ⟶ W.S.presheaf.stalk (genericPoint W.S))
      (e : W.S.fromSpecStalk (genericPoint W.S) ≫ φ =
        Spec.map g ≫ X.S.fromSpecStalk (genericPoint X.S)) :
      φ.stalkMap x ≫ W.S.presheaf.stalkSpecializes hx =
        X.S.presheaf.stalkSpecializes hy ≫ g := by
    apply Spec.map_injective
    rw [← cancel_mono (X.S.fromSpecStalk (φ x))]
    simp only [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, e]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (he _ h)) t

lemma InducedField.generic {φ : W.S ⟶ X.S} {a : X.F →+* W.F} (h : InducedField φ a) :
    φ (genericPoint W.S) = genericPoint X.S := by
  let f := CommRingCat.ofHom a
  have : IsLocalHom f.hom := by infer_instance
  have he := congrArg (fun g : Spec (CommRingCat.of W.F) ⟶ X.S =>
    g (IsLocalRing.closedPoint W.F)) h
  dsimp only at he
  erw [Scheme.Hom.comp_apply,Scheme.fromSpecStalk_closedPoint,Scheme.Hom.comp_apply,
    Spec_closedPoint,Scheme.fromSpecStalk_closedPoint] at he
  exact he

lemma InducedField.restrict {φ : W.S ⟶ X.S} {a : X.F →+* W.F} (h : InducedField φ a)
    {i : Y.S ⟶ W.S} {f : X.F} {r : Y.F}
    (hf : RestrictsFunction (i ≫ φ) f r) : RestrictsFunction i (a f) r := by
  obtain ⟨s,rfl,he⟩ := hf
  refine ⟨_,h.stalk _ s,?_⟩
  rw [Scheme.Hom.stalkMap_comp] at he
  exact he

lemma InducedField.center {φ : W.S ⟶ X.S} {a : X.F →+* W.F} (h : InducedField φ a)
    {w : W.F → ℝ} {x : W.S} (hc : Center W w x) : Center X (w ∘ a) (φ x) := by
  intro t ht
  have hn : φ.stalkMap x t ≠ 0 := by
    intro e
    have hh := h.stalk x t
    rw [e,map_zero] at hh
    exact (map_ne_zero a).mpr (Scheme.algebraMap_functionField_ne_zero ht) hh.symm
  have hh := hc _ hn
  rw [h.stalk,isUnit_map_iff (φ.stalkMap x).hom] at hh
  exact hh

lemma InducedField.weight {φ : W.S ⟶ X.S} {a : X.F →+* W.F} (h : InducedField φ a)
    (he : φ ≫ X.toSpec = W.toSpec)
    {w : W.F → ℝ} (hw : Weight W w) : Weight X (w ∘ a) := by
  refine ⟨by simp [hw.1],?_,?_,?_⟩
  · intro c
    let s := X.toSpec.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)
    let x := genericPoint W.S
    have ht : φ x ∈ (⊤ : X.S.Opens) := trivial
    have : Nonempty (φ ⁻¹ᵁ (⊤ : X.S.Opens)) := ⟨⟨x,ht⟩⟩
    have h' := h.stalk x (X.S.presheaf.germ ⊤ (φ x) ht s)
    unfold germ at h'
    erw [φ.germ_stalkMap_apply ⊤ x ht,X.S.algebraMap_germ_eq_germToFunctionField ht,
      W.S.algebraMap_germ_eq_germToFunctionField] at h'
    have hc : a (letI := X.scalars; algebraMap k X.F c) =
        (letI := W.scalars; algebraMap k W.F c) := by
      unfold Variety.scalars
      rw [← he,Scheme.Hom.comp_appTop]
      exact h'.symm
    rw [Function.comp_apply,hc]
    exact hw.2.1 _
  · intro f g hf hg
    simp only [Function.comp_apply,map_mul]
    exact hw.2.2.1 _ _ ((map_ne_zero a).mpr hf) ((map_ne_zero a).mpr hg)
  · intro f g hf hg hfg
    simp only [Function.comp_apply,map_add]
    exact hw.2.2.2 _ _ ((map_ne_zero a).mpr hf) ((map_ne_zero a).mpr hg)
      (by rw [← map_add]; exact (map_ne_zero a).mpr hfg)

namespace Tube
variable {J : Prime X} {U : PrimeChart J}

abbrev AtPoint (X : Variety k) (x : X.S) (f : X.F) : Prop :=
  ∃ s, germ X x s = f

lemma atPoint_open (x : X.S) (f : X.F) (h : AtPoint X x f) :
    ∃ V : X.S.Opens, x ∈ V ∧ ∀ y ∈ V, AtPoint X y f := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨V,hv,s,rfl⟩ := X.S.presheaf.exists_germ_eq a
  have : Nonempty V := ⟨_,hv⟩
  exact ⟨V,hv,fun y hy => ⟨X.S.presheaf.germ V y hy s,
    (X.S.algebraMap_germ_eq_germToFunctionField hy s).trans
      (X.S.algebraMap_germ_eq_germToFunctionField hv s).symm⟩⟩

lemma atPoint_of_generizations (hx : IsNormal X.S) (x : X.S) (f : X.F)
    (h : ∀ P : Prime X, P.val ⤳ x → 0 ≤ ord P f) : AtPoint X x f := by
  let S := (finiteOrderSupport f).toFinset.filter (fun P => ord P f < 0)
  let V : X.S.Opens := ⟨⋂ P ∈ S, P.locusᶜ,
    isOpen_biInter_finset (fun P _ => isClosed_closure.isOpen_compl)⟩
  have hv : x ∈ V := Set.mem_iInter₂.mpr fun P hP hp =>
    not_lt_of_ge (h P (specializes_iff_mem_closure.mpr hp)) (Finset.mem_filter.mp hP).2
  apply Session1.germ_of_order_nonneg hx hv
  intro P hp
  by_contra! hn
  have hS : P ∈ S := Finset.mem_filter.mpr ⟨(finiteOrderSupport f).mem_toFinset.mpr hn.ne,hn⟩
  exact Set.mem_iInter₂.mp hp P hS (subset_closure (Set.mem_singleton _))

lemma eq_section (A : Tube U) (E : Prime A.M)
    (h : A.φ E.val ∈ J.locus) : E.val = A.j (genericPoint U.S.S) := by
  obtain ⟨s,hs⟩ := (show E.val ∈ Set.range A.j by rw [A.image];exact h)
  let z := A.j (genericPoint U.S.S)
  have hsp : z ⤳ E.val := hs ▸ (genericPoint_specializes s).map A.j.continuous
  have hne : z ≠ genericPoint A.M.S := by
    intro he
    have him : z ∈ Set.range A.j := Set.mem_range_self _
    rw [A.image,he] at him
    change A.φ (genericPoint A.M.S) ∈ J.locus at him
    rw [A.fa.generic] at him
    have hJ : J.val = genericPoint X.S :=
      ((specializes_iff_mem_closure.mpr him).antisymm (genericPoint_specializes _)).eq
    have := J.property
    rw [hJ,show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at this
    exact zero_ne_one this
  have hlt : z < genericPoint A.M.S := lt_of_le_not_ge
    (Scheme.le_iff_specializes.mpr (genericPoint_specializes z))
    (fun hz => hne ((Scheme.le_iff_specializes.mp hz).antisymm (genericPoint_specializes _)).eq)
  by_contra h'
  have hlt' : E.val < z := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hsp)
    (fun h => h' ((Scheme.le_iff_specializes.mp h).antisymm hsp).eq)
  have h₁ := Order.coheight_add_one_le hlt
  have h₂ := Order.coheight_add_one_le hlt'
  rw [show Order.coheight (genericPoint A.M.S) = 0 from Order.coheight_top _,zero_add] at h₁
  rw [E.property] at h₂
  have := (add_le_add_left h₁ 1).trans h₂
  norm_num at this

lemma regular_power (A : Tube U) (hx : Regular X) (x : U.S.S) (f : A.M.F)
    (hf : AtPoint A.M (A.j x) f) (hz : RestrictsFunction A.j f 0) :
    ∃ n : ℕ, 0 < n ∧ AtPoint A.M (A.j x) (f ^ n / A.a U.t) := by
  let t := A.a U.t
  have ht : t ≠ 0 := (map_ne_zero A.a).mpr U.cuts.1
  let e := A.M.S.ord t (A.j (genericPoint U.S.S))
  let n := e.natAbs + 1
  refine ⟨n,Nat.succ_pos _,atPoint_of_generizations A.regular.normal _ _ ?_⟩
  intro E he
  by_cases hf0 : f = 0
  · simp [hf0,n,ord]
  have := primeStalkDVR A.regular.normal E
  have hfE : 0 ≤ ord E f := by
    obtain ⟨V,hV,h⟩ := atPoint_open _ _ hf
    exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp (h _ (he.mem_open V.isOpen hV))
  rw [ord,Scheme.ord_div _ (pow_ne_zero _ hf0) ht,Scheme.ord_pow,sub_nonneg]
  by_cases hn : A.φ E.val ∈ J.locus
  · have heq := A.eq_section E hn
    have ho : (1:ℤ) ≤ ord E f := by
      obtain ⟨a,ha,h0⟩ := hz
      have hnu : ¬IsUnit a := fun hu => (hu.map (A.j.stalkMap _).hom).ne_zero h0
      have ha0 : a ≠ 0 := fun h => hf0 (ha.symm.trans (by rw [h,map_zero]))
      unfold ord
      rw [heq,← ha]
      have : IsDiscreteValuationRing (A.M.S.presheaf.stalk (A.j (genericPoint U.S.S))) :=
        heq ▸ primeStalkDVR A.regular.normal E
      exact (Scheme.mem_maximalIdeal_iff_one_le_ord ha0).mp hnu
    have ht' : ord E t = e := congrArg (A.M.S.ord t) heq
    exact (show ord E t ≤ n by rw [ht'];unfold n;omega).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) ho)
  have hV : A.φ E.val ∈ U.V := by
    have h : A.φ (A.j x) = U.i x := by rw [← Scheme.Hom.comp_apply,A.lifts]
    exact (he.map A.φ.continuous).mem_open U.V.isOpen (h.symm ▸
      (show U.i x ∈ J.locus ∩ (U.V : Set X.S) by rw [← U.image];exact Set.mem_range_self _).2)
  let V : X.S.Opens := U.V ⊓ ⟨J.locusᶜ,isClosed_closure.isOpen_compl⟩
  have hunit : AtPoint X (A.φ E.val) U.t⁻¹ := by
    apply Session1.germ_of_order_nonneg hx.normal (show A.φ E.val ∈ V from ⟨hV,hn⟩)
    intro P hP
    have hJ : J ≠ P := by rintro rfl; exact hP.2 (subset_closure (Set.mem_singleton _))
    have he : ord P U.t = 0 := by
      exact_mod_cast (U.cuts.2 P hP.1).symm.trans (show J.divisor P = 0 by simp [Prime.divisor,hJ])
    rw [ord, Scheme.ord_inv,show X.S.ord U.t P.val = 0 from he,neg_zero]
  obtain ⟨s,hs⟩ := hunit
  have hh := A.fa.stalk E.val s
  rw [hs,map_inv₀] at hh
  have hn := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp ⟨_,hh⟩
  rw [Scheme.ord_inv, neg_nonneg] at hn
  exact hn.trans (mul_nonneg (Nat.cast_nonneg _) hfE)

lemma present_local (A : Tube U) (x : U.S.S) (f : A.M.F) (r : U.S.F)
    (hr : RestrictsFunction A.j f r) :
    ∃ (g : A.M.F) (b : U.S.F), g ≠ 0 ∧ b ≠ 0 ∧ AtPoint A.M (A.j x) g ∧
      AtPoint A.M (A.j x) (f*g) ∧ RestrictsFunction A.j g b := by
  let η := genericPoint U.S.S
  let R := A.M.S.presheaf.stalk (A.j x)
  let S := A.M.S.presheaf.stalk (A.j η)
  have h : A.j η ⤳ A.j x := (genericPoint_specializes x).map A.j.continuous
  let : Algebra R S := (A.M.S.presheaf.stalkSpecializes h).hom.toAlgebra
  let p := (IsLocalRing.maximalIdeal S).under R
  have : p.IsPrime := Ideal.comap_isPrime _ _
  have : IsLocalization.AtPrime S p :=
    Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes h
  have he (a : R) : germ A.M (A.j η) (algebraMap R S a) = germ A.M (A.j x) a := by
    have hη : genericPoint A.M.S ⤳ A.j η := genericPoint_specializes _
    exact congrArg (fun g => (g : R ⟶ A.M.S.functionField) a)
      (A.M.S.presheaf.stalkSpecializes_comp hη h)
  obtain ⟨s,hs,_⟩ := hr
  obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj p.primeCompl (s : S)
  have hu := IsLocalization.map_units S b
  have hb : germ A.M (A.j x) b.val ≠ 0 := by
    rw [← he]
    exact (hu.map (germ A.M (A.j η))).ne_zero
  refine ⟨_,_,hb,(hu.map (A.j.stalkMap η).hom).ne_zero,⟨_,rfl⟩,⟨a,?_⟩,
    ⟨_,he b.val,rfl⟩⟩
  rw [← he,← he,← hab,map_mul,hs]

lemma restrict_b (A : Tube U) (r : U.S.F) : RestrictsFunction A.j (A.b r) r := by
  apply A.fb.restrict
  rw [A.sectionMap]
  refine ⟨r,?_,?_⟩
  · change U.S.S.presheaf.stalkSpecializes (specializes_refl (genericPoint U.S.S)) r = r
    rw [TopCat.Presheaf.stalkSpecializes_refl];rfl
  · rw [Scheme.Hom.stalkMap_id];rfl

lemma value_parameter (A : Tube U) (hx : Regular X)
    {x : U.S.S} {w : A.M.F → ℝ} {j : ℝ} (hw : Weight A.M w) (hc : Center A.M w (A.j x))
    (hv : Value (w ∘ A.a) J.divisor j) : w (A.a U.t) = j := by
  have hx' : Center X (w ∘ A.a) (U.i x) := by
    have := A.fa.center hc
    rwa [← Scheme.Hom.comp_apply,A.lifts] at this
  have hV : U.i x ∈ U.V :=
    (show U.i x ∈ J.locus ∩ (U.V : Set X.S) by rw [← U.image]; exact Set.mem_range_self _).2
  exact Value.unique (A.fa.weight A.overK hw) hx.normal
    ⟨U.i x,U.V,1,fun _ => 1,fun _ => U.t,hx',hV,fun _ => U.cuts.1,
      fun P hP => by simpa using U.cuts.2 P hP,by simp⟩ hv

end Tube
end BCHM.Graphs
end
end

/-! Restricting the retraction to a smaller affine open on the prime. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k} {J : Prime X} {U : PrimeChart J}

abbrev openPart (X : Variety k) (V : X.S.Opens) [Nonempty V] : Variety k where
  S := V.toScheme
  toSpec := V.ι ≫ X.toSpec
  integral := by infer_instance
  noetherian := by infer_instance
  quasiProjective := by
    have := X.compact
    have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
    obtain ⟨n,i,hi,hq,he⟩ := X.quasiProjective
    exact ⟨n,V.ι ≫ i,inferInstance,inferInstance,by rw [Category.assoc,he]⟩

lemma openPart_regular (hX : Regular X) (V : X.S.Opens) [Nonempty V] :
    Regular (openPart X V) := by
  change ∀ x : V.toScheme, IsRegularLocalRing (V.toScheme.presheaf.stalk x)
  intro x
  have := hX (V.ι x)
  exact IsRegularLocalRing.of_ringEquiv
    ((asIso (V.ι.stalkMap x)).commRingCatIsoToRingEquiv)

lemma induced_generic (f : W.S ⟶ X.S) (hf : f (genericPoint W.S) = genericPoint X.S) :
    ∃ a : X.F →+* W.F, InducedField f a := by
  let h := specializes_of_eq hf
  let a := X.S.presheaf.stalkSpecializes h ≫ f.stalkMap (genericPoint W.S)
  refine ⟨a.hom,?_⟩
  change _ = Spec.map a ≫ _
  unfold a
  rw [Spec.map_comp,Category.assoc,Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

lemma induced_open (V : W.S.Opens) [h : Nonempty V] :
    ∃ a : W.F →+* (openPart W V).F, InducedField (Y := openPart W V) V.ι a := by
  apply induced_generic
  have hv : genericPoint W.S ∈ V := ((genericPoint_spec W.S).mem_open_set_iff V.isOpen).mpr
    (by simpa using h)
  have hs : genericPoint V.toScheme ⤳ (⟨genericPoint W.S,hv⟩ : V.toScheme) :=
    (genericPoint_spec _).specializes trivial
  exact ((hs.map V.ι.continuous).antisymm (genericPoint_specializes _)).eq

lemma Tube.restrict (A : Tube U) (S : U.S.S.Opens) [hs : Nonempty S]
    (hs' : IsAffineOpen S) (V : X.S.Opens) (hV : V ≤ U.V)
    (he : ∀ x : U.S.S, U.i x ∈ V ↔ x ∈ S) :
    ∃ U' : PrimeChart J, U'.V = V ∧ Nonempty (Tube U') := by
  let Y := openPart U.S S
  let M := A.π ⁻¹ᵁ S
  have hπ (x : U.S.S) : A.π (A.j x) = x := by
    rw [← Scheme.Hom.comp_apply,A.sectionMap]
    rfl
  have hM (x : U.S.S) (hx : x ∈ S) : A.j x ∈ M := by
    change A.π (A.j x) ∈ S
    rw [hπ]
    exact hx
  have : Nonempty M := ⟨⟨A.j hs.some.val,hM _ hs.some.property⟩⟩
  let Z := openPart A.M M
  have hi := U.immersion
  let i : S.toScheme ⟶ X.S := S.ι ≫ U.i
  have hImage : Set.range i = J.locus ∩ (V : Set X.S) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      have hx : U.i y.val ∈ J.locus ∩ (U.V : Set X.S) := by rw [← U.image]; exact Set.mem_range_self _
      exact ⟨hx.1,(he _).mpr y.property⟩
    · rintro ⟨hx,hv⟩
      obtain ⟨y,rfl⟩ := (show x ∈ Set.range U.i by rw [U.image];exact ⟨hx,hV hv⟩)
      exact ⟨⟨y,(he _).mp hv⟩,rfl⟩
  let U' : PrimeChart J := {
    S := Y
    regular := openPart_regular U.regular S
    affine := hs'
    i := i
    immersion := by unfold i; infer_instance
    overK := by unfold i; rw [Category.assoc,U.overK]
    V := V
    image := hImage
    t := U.t
    cuts := ⟨U.cuts.1,fun P hp => U.cuts.2 P (hV hp)⟩ }
  let sq := isPullback_morphismRestrict A.π S
  let j : S.toScheme ⟶ M.toScheme := sq.lift (𝟙 _) (S.ι ≫ A.j) (by rw [Category.assoc,A.sectionMap];simp)
  have hj : j ≫ M.ι = S.ι ≫ A.j := sq.lift_snd _ _ _
  have hsec : j ≫ (A.π ∣_ S) = 𝟙 S.toScheme := sq.lift_fst _ _ _
  obtain ⟨b,hb⟩ := induced_generic (W := Z) (X := Y) (A.π ∣_ S) (by
    have h : genericPoint M.toScheme ⤳ j (genericPoint S.toScheme) := genericPoint_specializes _
    have h' := h.map (A.π ∣_ S).continuous
    rw [← Scheme.Hom.comp_apply,hsec] at h'
    exact (h'.antisymm (genericPoint_specializes _)).eq)
  obtain ⟨a,hA⟩ := induced_open (W := A.M) M
  have := A.etale
  have := A.smooth
  refine ⟨U',rfl,⟨⟨Z,openPart_regular A.regular M,M.ι ≫ A.φ,?_,inferInstance,
    A.π ∣_ S,inferInstance,?_,j,hsec,?_,?_,a.comp A.a,b,?_,hb⟩⟩⟩
  · rw [Category.assoc,A.overK]
  · change (A.π ∣_ S) ≫ (S.ι ≫ U.S.toSpec) = M.ι ≫ A.M.toSpec
    rw [← Category.assoc,morphismRestrict_ι,Category.assoc,A.base]
  · rw [← Category.assoc,hj,Category.assoc,A.lifts]
  · ext z
    change z ∈ Set.range j ↔ A.φ (M.ι z) ∈ J.locus
    have hje (s : S.toScheme) : M.ι (j s) = A.j (S.ι s) := by rw [← Scheme.Hom.comp_apply,hj]; rfl
    constructor
    · rintro ⟨s,rfl⟩
      rw [hje]
      exact (show A.j (S.ι s) ∈ A.φ ⁻¹' J.locus by rw [← A.image];exact Set.mem_range_self _)
    · intro hz
      obtain ⟨s,hz⟩ := (show M.ι z ∈ Set.range A.j by rw [A.image]; exact hz)
      have hs : s ∈ S := by
        rw [← hπ s,hz]
        exact z.property
      exact ⟨⟨s,hs⟩,M.ι.isOpenEmbedding.injective ((hje _).trans hz)⟩
  · unfold InducedField at *
    rw [← Category.assoc,hA,Category.assoc,A.fa,← Spec.map_comp_assoc]
    rfl

end BCHM.Graphs
end
end

/-! Comparison of tests with the discrepancy of a displayed prime. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W Y T : Variety k}

lemma ord_scalar_zero (P : Prime X) (c : k) :
    ord P (letI := X.scalars; algebraMap k X.F c) = 0 := by
  by_cases hc : c = 0
  · simp [hc,ord]
  let t := (Scheme.ΓSpecIso (CommRingCat.of k)).inv c
  change Scheme.ord (X.S.germToFunctionField ⊤ (X.toSpec.appTop t)) P.val = 0
  rw [← X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top P.val)]
  exact Scheme.ord_algebraMap_eq_zero_of_isUnit ((((isUnit_iff_ne_zero.mpr hc).map
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).map X.toSpec.appTop.hom).map
      (X.S.presheaf.germ ⊤ P.val (Opens.mem_top P.val)).hom)

lemma centered_prime (a : Modification W X) (hw : IsNormal W.S) (P : Prime W) :
    Centered X (fun f => (ord P (a.pull f) : ℝ)) := by
  have := primeStalkDVR hw P
  let := X.scalars
  let := W.scalars
  refine ⟨⟨by simp [ord],?_,?_,?_⟩,a.f P.val,center_modified_prime a hw P one_pos (fun _ => by simp)⟩
  · intro c
    dsimp only
    rw [a.pull_constants,ord_scalar_zero,Int.cast_zero]
  · intro f g hf hg
    dsimp only [ord]
    rw [map_mul,Scheme.ord_mul ((map_ne_zero a.pull).mpr hf) ((map_ne_zero a.pull).mpr hg),
      Int.cast_add]
  · intro f g _ _ hfg
    dsimp only [ord]
    rw [map_add]
    exact_mod_cast Scheme.ord_add (x := P.val)
      (show a.pull f + a.pull g ≠ 0 by rw [← map_add]; exact (map_ne_zero _).mpr hfg)

lemma PullbackCoeff_above {a : Modification W X} {P : Prime W} {D : Divisor X} {d : ℝ}
    (hd : PullbackCoeff a D P d) (hW : IsNormal W.S) (hY : IsNormal Y.S)
    (b : Modification Y W) (Q : Prime Y) (hb : b.f Q.val = P.val) :
    PullbackCoeff (Resolution.compose a b) D Q d := by
  obtain ⟨V,n,c,f,hV,hf,hD,h⟩ := hd
  refine ⟨V,n,c,f,?_,hf,hD,?_⟩
  · change a.f (b.f Q.val) ∈ V
    rwa [hb]
  · change d = ∑ i, c i * (ord Q (b.pull (a.pull (f i))) : ℝ)
    simpa only [b.ord_pull hW hY Q P hb] using h

lemma weight_above (a : Modification W X) (hW : IsNormal W.S) (hY : IsNormal Y.S)
    (b : Modification Y W) (P : Prime W) (Q : Prime Y) (hb : b.f Q.val = P.val)
    (u : Modification T X) (c : Modification Y T) (he : c.f ≫ u.f = b.f ≫ a.f) :
    ∀ f, ((fun g => (ord P (a.pull g) : ℝ)) ∘ u.pull.symm) f =
      1 * (ord Q (c.pull f) : ℝ) := by
  intro f
  have he' := u.pull_comp c (Resolution.compose a b) he (u.pull.symm f)
  rw [RingEquiv.apply_symm_apply] at he'
  rw [Function.comp_apply,one_mul,he']
  exact congrArg Int.cast (b.ord_pull hW hY Q P hb _).symm

lemma test_of_regular_prime (a : Modification W X) (hW : Regular W) (hX : IsNormal X.S)
    (K B : Divisor X) (L : Divisor W) (hL : IsCanonical L) (hk : PushesTo a L K)
    (hD : RCartier (K+B)) (P : Prime W) (d : ℝ) (hd : PullbackCoeff a (K+B) P d) :
    Test K B (fun f => (ord P (a.pull f) : ℝ)) (1 + L P - d) := by
  obtain ⟨G,hG,_,_⟩ := pullbackExists hX hW.normal a (K+B) hD
  have he := hd.unique (hG P) hX
  let v := fun f => (ord P (a.pull f) : ℝ)
  have hv : ∀ f, (v ∘ a.pull.symm) f = 1 * (ord P f : ℝ) := fun f => by simp [v]
  have hc := center_of_prime_order hW.normal P one_pos hv
  have := primeStalkDVR hW.normal P
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (W.S.presheaf.stalk P.val)
  obtain ⟨U,n,c,f,hU,hf,hD'⟩ := (hW.realCartier (L-G)).localData P.val
  have hval : Value (v ∘ a.pull.symm) (L-G) (L P-d) := by
    refine ⟨P.val,U,n,c,f,hc,hU,hf,hD',?_⟩
    simpa only [hv,one_mul,he,Finsupp.sub_apply] using hD' P hU
  refine ⟨W,hW,a,L,G,hL,hk,hG,P.val,1,fun _ => t,L P-d,hc,?_,?_,hval,?_⟩
  · simpa using IsDiscreteValuationRing.ringKrullDim_eq_one (W.S.presheaf.stalk P.val)
  · simpa only [Set.range_const] using ht.maximalIdeal_eq.symm
  · simp [ord,germ, Scheme.ord_algebraMap_irreducible ht]
    ring

lemma prime_test_lower [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (a : Modification W X) (hW : IsNormal W.S)
    (K B : Divisor X) (h : SubPair K B) (L : Divisor W) (hL : IsCanonical L)
    (hk : PushesTo a L K) (P : Prime W) (d : ℝ) (hd : PullbackCoeff a (K+B) P d) :
    Test K B (fun f => (ord P (a.pull f) : ℝ)) (1 + L P - d) := by
  have : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  obtain ⟨Y,b,_,hY,_⟩ := initialResolution hfrob hW
  have hr : Regular Y := hY
  obtain ⟨Q,hQ,_⟩ := b.primeOver hW P
  obtain ⟨M,⟨hM,hm⟩,_⟩ := canonicalLift b hW hr.normal L hL
  let c := Resolution.compose a b
  have hp' := test_of_regular_prime c hr h.1 K B M hM
    (PushesTo.compose (a := a) (b := b) (c := c) rfl h.1 hW hk hm)
    h.2.2 Q d (PullbackCoeff_above hd hW hr.normal b Q hQ)
  have he : (fun f => (ord Q (c.pull f) : ℝ)) = fun f => (ord P (a.pull f) : ℝ) :=
    funext fun f => congrArg Int.cast (b.ord_pull hW hr.normal Q P hQ (a.pull f))
  rw [he, hm P Q hQ] at hp'
  exact hp'

lemma prime_test_upper [IsAlgClosed k] (a : Modification W X) (hW : IsNormal W.S)
    (K B : Divisor X) (h : SubPair K B) (L : Divisor W) (hL : IsCanonical L)
    (hk : PushesTo a L K) (P : Prime W) (d : ℝ) (hd : PullbackCoeff a (K+B) P d)
    {r : ℝ} (ht : Test K B (fun f => (ord P (a.pull f) : ℝ)) r) :
    r ≤ 1 + L P - d := by
  obtain ⟨T,hT,u,J,G,hJ,hj,hG,x,n,t,β,hx,hdim,hspan,hval,hr⟩ := ht
  obtain ⟨Y,b,c,hY,hcomp⟩ := commonModel h.1 a u
  let m := Resolution.compose a b
  have hc : c.f ≫ u.f = m.f := hcomp.symm
  obtain ⟨Q,hQ,_⟩ := b.primeOver hW P
  have hEq := weight_above a hW hY b P Q hQ u c hc
  let w := (fun f => (ord P (a.pull f) : ℝ)) ∘ u.pull.symm
  have hw : Divisorial T w := ⟨Y,hY,c,Q,1,one_pos,hEq⟩
  have hcenter := center_modified_prime c hY Q one_pos hEq
  have hβ : PullbackCoeff c (J-G) Q β := by
    obtain ⟨z,V,k',v,f,hz,hV,hf,hD,he⟩ := hval
    rw [hw.center_unique hz hcenter] at hV
    exact ⟨V,k',v,f,hV,hf,hD,by simpa only [hEq,one_mul] using he⟩
  have hδ : PullbackCoeff c G Q d :=
    (pullCoeffComposite hc h.1 hT.normal h.2.2 hG Q d).mpr (PullbackCoeff_above hd hW hY b Q hQ)
  have hJ' : PullbackCoeff c J Q (β+d) := by simpa using hβ.add_smul hδ 1
  obtain ⟨M,⟨hM,hm⟩,_⟩ := canonicalLift c hT.normal hY J hJ
  obtain ⟨N,⟨hN,hn⟩,_⟩ := canonicalLift b hW hY L hL
  have hMN : M = N := (canonicalLift m h.1 hY K h.2.1).unique
    ⟨hM,PushesTo.compose hc h.1 hT.normal hj hm⟩
    ⟨hN,PushesTo.compose (b := b) (a := a) (c := m) rfl h.1 hW hk hn⟩
  have hbound := localParameterBound hT hY c J M hJ hM hm Q (β+d) hJ' x
    (specializes_of_eq (hw.center_unique hcenter hx)) n t hdim hspan
  rw [hMN,hn P Q hQ] at hbound
  have hh : r = β + ∑ i, (ord Q (c.pull (germ T x (t i))) : ℝ) := by
    change r = β + ∑ i, w (germ T x (t i)) at hr
    simpa only [w,hEq,one_mul] using hr
  linarith

lemma pair_discrepancy_prime [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (a : Modification W X) (hW : IsNormal W.S)
    (K B : Divisor X) (h : SubPair K B) (L : Divisor W) (hL : IsCanonical L)
    (hk : PushesTo a L K) (P : Prime W) (d : ℝ) (hd : PullbackCoeff a (K+B) P d) :
    PairDiscrepancy K B (fun f => (ord P (a.pull f) : ℝ)) (1 + L P - d) := by
  refine ⟨h,centered_prime a hW P,fun _ ht => prime_test_upper a hW K B h L hL hk P d hd ht,?_⟩
  exact fun _ hu => hu (prime_test_lower hp a hW K B h L hL hk P d hd)

end BCHM.Graphs
end
end

/-! A fixed test is dominated by the evaluation of one global real Cartier
divisor on a resolution, with equality at the chosen weight. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W Y T : Variety k} {v : X.F → ℝ}

lemma compatibility_of_pullbacks (v : X.F → ℝ) (a : Modification W X)
    (u : Modification T X) (b : Modification Y T) (c : Modification Y W)
    (he : b.f ≫ u.f = c.f ≫ a.f) :
    (v ∘ a.pull.symm) ∘ c.pull.symm = (v ∘ u.pull.symm) ∘ b.pull.symm := by
  funext z
  simp only [Function.comp_apply]
  apply congrArg v
  apply a.pull.injective
  apply c.pull.injective
  rw [RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]
  have h := u.pull_comp b (Resolution.compose a c) he (u.pull.symm (b.pull.symm z))
  rw [RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply] at h
  exact h

variable [IsAlgClosed k] {p : ℕ} [CharP k p]

lemma joint_resolution (hp : p.Prime) (hX : IsNormal X.S) (a : Modification W X)
    (hT : Regular T) (u : Modification T X) (L D : Divisor T) (hL : IsCanonical L) :
    ∃ (Y : Variety k) (b : Modification Y T) (c : Modification Y W) (M Δ : Divisor Y),
      Regular Y ∧ b.f ≫ u.f = c.f ≫ a.f ∧ IsCanonical M ∧ PushesTo b M L ∧
      PullsTo b (L+D) (M+Δ) ∧ ∀ y, SNCAt Δ y := by
  obtain ⟨Z,b₀,c₀,hZ,h₀⟩ := commonModel hX u a
  obtain ⟨N,⟨hN,hn⟩,_⟩ := canonicalLift b₀ hT.normal hZ L hL
  obtain ⟨G,hG,hg,_⟩ := pullbackExists hT.normal hZ b₀ (L+D) (hT.realCartier _)
  have hs : SubPair N (G-N) := ⟨hZ,hN,by simpa using hg⟩
  obtain ⟨Y,q,M,Δ,_,_,hm,hM,hΔ,_,hsnc⟩ := Session3.resolvePencil hp hs G hg
  have hsnc' : ∀ y, SNCAt Δ y := by simpa using hsnc 0
  let b := Resolution.compose b₀ q
  let c := Resolution.compose c₀ q
  refine ⟨Y,b,c,M,Δ,fun y => (hsnc' y).1,?_,hm,
    PushesTo.compose (a := b₀) (b := q) (c := b) rfl hT.normal hZ hn hM,?_,hsnc'⟩
  · change (q.f ≫ b₀.f) ≫ u.f = (q.f ≫ c₀.f) ≫ a.f
    rw [Category.assoc,h₀,Category.assoc]
  exact PullsTo.compose (a := b₀) (b := q) (c := b) rfl hT.normal hZ hG
    (by simpa using hΔ) (hT.realCartier _)

lemma boundary_at_center (hT : Regular T) (hY : Regular Y) (b : Modification Y T)
    (L D : Divisor T) (M Δ : Divisor Y)
    (hL : IsCanonical L) (hM : IsCanonical M) (hk : PushesTo b M L)
    (hd : PullsTo b (L+D) (M+Δ))
    {f : T.F} (hD : Principal D f) (x : T.S) (y : Y.S) (hy : b.f y = x)
    (n : ℕ) (t : Fin n → T.S.presheaf.stalk x)
    (hdim : ringKrullDim (T.S.presheaf.stalk x) = n)
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _)
    (hf : ∀ E : Prime Y, (ord E (b.pull f) : ℝ) = ∑ i, (ord E (b.pull (germ T x (t i))) : ℝ))
    (E : Prime Y) (hE : y ∈ E.locus) : Δ E ≤ 1 := by
  have hsp : b.f E.val ⤳ x :=
    ((specializes_iff_mem_closure.mpr hE).map b.f.continuous).trans (specializes_of_eq hy)
  obtain ⟨d,hq,_⟩ := pullbackCoeffUnique hT.normal hY.normal b E L (hT.realCartier _)
  have hp : PullbackCoeff b D E (ord E (b.pull f) : ℝ) :=
    ⟨⊤,1,fun _ => 1,fun _ => f,trivial,fun _ => hD.1,fun P _ => by simpa using hD.2 P,by simp⟩
  have he : PullbackCoeff b (L+D) E (d+(ord E (b.pull f) : ℝ)) :=
    by simpa using hq.add_smul hp 1
  have he' := he.unique (hd E) hT.normal
  rw [hf,Finsupp.add_apply] at he'
  linarith [localParameterBound hT hY.normal b L M hL hM hk E d hq x hsp n t hdim ht]

lemma Test.refine_on (hp : p.Prime) {K B : Divisor X} (hs : SubPair K B)
    (a : Modification W X) {J F : Divisor W} (hw : SubPair J F)
    (ha : PushesTo a J K) (ha' : PullsTo a (K+B) (J+F))
    (hv : Centered X v) {r : ℝ} (h : Test K B v r) :
    ∃ (Y : Variety k) (c : Modification Y W) (R : Divisor Y),
      Regular Y ∧ Value ((v ∘ a.pull.symm) ∘ c.pull.symm) R r ∧
      ∀ w, Centered W w → ∀ s, Value (w ∘ c.pull.symm) R s →
        ∃ z, Test J F w z ∧ s ≤ z := by
  obtain ⟨T,hT,u,L,G,hL,hk,hG,x,n,t,β,hx,hdim,hspan,hval,hr⟩ := h
  obtain ⟨f,hf,hvf,ho⟩ := principal_parameters (fun i => germ T x (t i))
  obtain ⟨D,hD,_⟩ := principalExists f hf
  obtain ⟨Y,b,c,M,Δ,hY,he,hM,hm,hΔ,hsnc⟩ := joint_resolution hp hs.1 a hT u L D hL
  let m := Resolution.compose a c
  have hem : b.f ≫ u.f = m.f := he
  have hem' : c.f ≫ a.f = m.f := rfl
  obtain ⟨N,⟨hN,hn⟩,_⟩ := canonicalLift c hw.1 hY.normal J hw.2.1
  have hMN : M = N := (canonicalLift m hs.1 hY.normal K hs.2.1).unique
    ⟨hM,PushesTo.compose hem hs.1 hT.normal hk hm⟩
    ⟨hN,PushesTo.compose hem' hs.1 hw.1 ha hn⟩
  obtain ⟨H,hH,_,_⟩ := pullbackExists hT.normal hY.normal b G (hT.realCartier _)
  have hcH : PullsTo c (J+F) H := by
    intro Q
    exact (pullCoeffComposite hem' hs.1 hw.1 hs.2.2 ha' Q _).mpr
      ((pullCoeffComposite hem hs.1 hT.normal hs.2.2 hG Q _).mp (hH Q))
  refine ⟨Y,c,M+clip Δ-H,hY,?_,fun w h s hval' => snc_test_lower c hY M H (clip Δ) hM
    (hMN.symm ▸ hn) hcH (fun y => clip_snc (hsnc y)) (fun _ => min_le_right _ _) h hval'⟩
  have hvt := hv.pull u
  have hD' : Value (v ∘ u.pull.symm) D ((v ∘ u.pull.symm) f) :=
    ⟨x,⊤,1,fun _ => 1,fun _ => f,hx,trivial,fun _ => hf,fun P _ => by simpa using hD.2 P,by simp⟩
  have hvT : Value (v ∘ u.pull.symm) (L+D-G) r := by
    rw [show L+D-G = L-G+D by abel,hr]
    rw [hvf _ hvt.1] at hD'
    exact hval.add hvt.1 hD'
  have hpull : PullsTo b (L+D-G) (M+Δ-H) := by
    simpa [sub_eq_add_neg] using pullbackLinear b _ _ _ _ hΔ hH (-1)
  rw [compatibility_of_pullbacks v a u b c he]
  obtain ⟨hvy,y,hy⟩ := hvt.pull b
  apply Value.replace (hvT.pull hvt.1 hT.normal b hpull) hvy hy
  intro E hE
  have hle := boundary_at_center hT hY b L D M Δ hL hM hm hΔ hD x y
    (hvt.1.center_unique (hy.downstairs b) hx) n t hdim hspan (ho Y b) E hE
  simp [clip,min_eq_left hle]

lemma Test.compose {K B : Divisor X} (hs : SubPair K B)
    (a : Modification W X) {J F : Divisor W} (hw : SubPair J F)
    (ha : PushesTo a J K) (ha' : PullsTo a (K+B) (J+F))
    {r : ℝ} (h : Test J F (v ∘ a.pull.symm) r) : Test K B v r := by
  obtain ⟨T,hT,b,L,G,hL,hk,hG,ht⟩ := h
  let c := Resolution.compose a b
  exact ⟨T,hT,c,L,G,hL,PushesTo.compose (a := a) (b := b) (c := c) rfl hs.1 hw.1 ha hk,
    PullsTo.compose (a := a) (b := b) (c := c) rfl hs.1 hw.1 ha' hG hs.2.2,ht⟩

lemma crepant_lub (hp : p.Prime) {K B : Divisor X} (hs : SubPair K B)
    (a : Modification W X) {J F : Divisor W} (hw : SubPair J F)
    (ha : PushesTo a J K) (ha' : PullsTo a (K+B) (J+F))
    (hv : Centered X v) (d : ℝ) :
    IsLUB {r | Test K B v r} d ↔ IsLUB {r | Test J F (v ∘ a.pull.symm) r} d := by
  have he : upperBounds {r | Test K B v r} = upperBounds {r | Test J F (v ∘ a.pull.symm) r} := by
    ext s
    constructor
    · exact fun h _ ht => h (Test.compose hs a hw ha ha' ht)
    intro h r ht
    obtain ⟨Y,c,R,_,hR,hle⟩ := Test.refine_on hp hs a hw ha ha' hv ht
    obtain ⟨z,hz,hr⟩ := hle _ (hv.pull a) r hR
    exact hr.trans (h hz)
  unfold IsLUB
  rw [he]

lemma centered_test_exists (hp : p.Prime) {K B : Divisor X} (hs : SubPair K B)
    (hv : Centered X v) : ∃ r, Test K B v r := by
  have : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  obtain ⟨W,a,_,hw,_⟩ := initialResolution hfrob hs.1
  have hr : Regular W := hw
  obtain ⟨L,⟨hL,hk⟩,_⟩ := canonicalLift a hs.1 hr.normal K hs.2.1
  obtain ⟨G,hG,_,_⟩ := pullbackExists hs.1 hr.normal a (K+B) hs.2.2
  obtain ⟨r,hV⟩ := RCartier.value_exists (L+0-G) (hr.realCartier _) (hv.pull a)
  obtain ⟨z,hz,_⟩ := snc_test_lower a hr L G 0 hL hk hG hr.snc_zero
    (fun _ => zero_le_one) hv hV
  exact ⟨z,hz⟩

lemma discrepancy_closed (hp : p.Prime) (a : Modification X W) (ha : IsAffine W.S)
    (K B : Divisor X) (hs : SubPair K B) (C : ℝ) :
    IsClosed {v : X.F → ℝ | ∃ d ≤ C, PairDiscrepancy K B v d} := by
  let U := {v : X.F → ℝ | ∃ d ≤ C, PairDiscrepancy K B v d}
  let V := {v : X.F → ℝ | Centered X v}
  have hV : IsClosed V := isClosed_centered a ha
  have hUV : U ⊆ V := fun _ ⟨_,_,h⟩ => h.2.1
  apply isClosed_of_closure_subset
  intro v hv
  have hc : Centered X v := closure_minimal hUV hV hv
  have hid : PullsTo (.identity X) (K+B) (K+B) := by
    intro P
    obtain ⟨U,n,c,f,hx,hf,hD⟩ := hs.2.2.localData P.val
    exact ⟨U,n,c,f,hx,hf,hD,hD _ hx⟩
  have hpush : PushesTo (.identity X) K K := by
    intro P Q he
    exact congrArg K (Subtype.ext he)
  let S := {r | Test K B v r}
  have hle : C ∈ upperBounds S := by
    intro r hr
    obtain ⟨Y,c,R,hY,hR,hsup⟩ := Test.refine_on hp hs (.identity X) hs hpush hid hc hr
    obtain ⟨e,he,he'⟩ := RCartier.continuous_value hY.normal R (hY.realCartier R)
    let f := fun w : X.F → ℝ => w ∘ c.pull.symm
    have hf : Continuous f := continuous_pi (fun _ => continuous_apply _)
    have hcont : ContinuousOn (e ∘ f) V := he.comp hf.continuousOn
      (fun _ h => Centered.pull h c)
    have hclos := hcont.preimage_isClosed_of_isClosed hV (isClosed_Iic (a := C))
    have hsub : U ⊆ V ∩ (e ∘ f) ⁻¹' Set.Iic C := by
      rintro w ⟨d,hd,hw⟩
      obtain ⟨s,hs',hle⟩ := hsup w hw.2.1 _ (he' _ (hw.2.1.pull c))
      exact ⟨hw.2.1,hle.trans ((hw.2.2.1 hs').trans hd)⟩
    have heq : r = (e ∘ f) v :=
      Value.unique (hc.pull c).1 hY.normal hR (he' _ (hc.pull c))
    exact heq.trans_le (closure_minimal hsub hclos hv).2
  have hne : S.Nonempty := centered_test_exists hp hs hc
  exact ⟨sSup S,csSup_le hne hle,hs,hc,isLUB_csSup hne ⟨_,hle⟩⟩

end BCHM.Graphs
end
end

/-! A finite list of elements of the valuation ring can be made regular
at a single lifted center. The residue dimension then detects prime divisors. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k} {v : X.F → ℝ}

private lemma principal_minimum {x : X.S} (hw : Weight X v) (hx : Center X v x)
    {ι : Type*} (f : ι → X.S.presheaf.stalk x) (d z : X.S.presheaf.stalk x)
    (hd : d ≠ 0) (h : Ideal.span (insert d (Set.range f)) = Ideal.span {z})
    (hl : ∀ i, f i ≠ 0 → v (germ X x d) ≤ v (germ X x (f i))) : ∀ i, d ∣ f i := by
  let S := insert d (Set.range f)
  have hdiv (y : X.S.presheaf.stalk x) (hy : y ∈ S) : z ∣ y :=
    Ideal.mem_span_singleton.mp (h ▸ Ideal.subset_span hy)
  obtain ⟨b,hb⟩ := hdiv d (Set.mem_insert _ _)
  have hzb : z*b ≠ 0 := hb ▸ hd
  have hz := left_ne_zero_of_mul hzb
  have hb0 := right_ne_zero_of_mul hzb
  have hu : IsUnit b := by
    by_contra hn
    have he : v (germ X x z) < v (germ X x d) := by
      rw [hb,map_mul,hw.2.2.1 _ _ (Scheme.algebraMap_functionField_ne_zero hz)
        (Scheme.algebraMap_functionField_ne_zero hb0)]
      exact lt_add_of_pos_right _ ((hx b hb0).2.mpr hn)
    have hs : Ideal.span S ≤ Ideal.span {z} * IsLocalRing.maximalIdeal _ := by
      apply Ideal.span_le.mpr
      intro a ha
      by_cases ha0 : a = 0
      · rw [ha0];exact Ideal.zero_mem _
      have hlt : v (germ X x z) < v (germ X x a) := by
        rcases ha with rfl|⟨i,rfl⟩
        · exact he
        · exact he.trans_le (hl _ ha0)
      obtain ⟨u,rfl⟩ := hdiv _ ha
      have hu := right_ne_zero_of_mul ha0
      rw [map_mul,hw.2.2.1 _ _ (Scheme.algebraMap_functionField_ne_zero hz)
        (Scheme.algebraMap_functionField_ne_zero hu)] at hlt
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self z)
        ((hx u hu).2.mp (by linarith only [hlt]))
    have hmem : z ∈ Ideal.span S := by unfold S;rw [h];exact Ideal.mem_span_singleton_self _
    obtain ⟨u,hu,he⟩ := Ideal.mem_span_singleton_mul.mp (hs hmem)
    have he' : u = 1 := mul_left_cancel₀ hz (he.trans (mul_one z).symm)
    exact (show ¬IsUnit u from hu) (he'.symm ▸ isUnit_one)
  intro i
  rw [hb]
  exact dvd_trans ((mul_dvd_left_iff_isUnit hz).mpr hu) (hdiv _ (Set.mem_insert_of_mem _ (Set.mem_range_self i)))

private lemma ideal_over_affine (V : X.S.affineOpens) (b : Ideal Γ(X.S,V.val)) :
    ∃ E : X.S.IdealSheafData, E.ideal V = b := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  have hqc : QuasiCompact V.val.ι := by infer_instance
  have H : IsAffineOpen (V.val.ι ⁻¹ᵁ V.val) := by
    have := V.property
    rw [Scheme.Opens.ι_preimage_self]
    exact isAffineOpen_top _
  refine ⟨(Scheme.IdealSheafData.ofIdealTop (Ideal.comap (V.val.topIso.hom).hom b)).map V.val.ι,?_⟩
  rw [Stacks.IdealSheafFiniteType.ideal_map_ofIdealTop_ι V _ hqc H,Ideal.comap_comap,
    show (V.val.topIso.hom).hom.comp (V.val.topIso.inv).hom = RingHom.id _ by
      rw [← CommRingCat.hom_comp,V.val.topIso.inv_hom_id]; rfl,
    Ideal.comap_id]

lemma centered_model [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (h : Centered X v) {ι : Type*} [Finite ι]
    (f : ι → X.F) (hf : ∀ i, 0 ≤ v (f i)) :
    ∃ (W : Variety k) (a : Modification W X) (y : W.S), IsNormal W.S ∧
      Center W (v ∘ a.pull.symm) y ∧
      ∀ i, ∃ s : W.S.presheaf.stalk y, germ W y s = a.pull (f i) := by
  obtain ⟨x,hc⟩ := h.2
  obtain ⟨U,hU,hxU,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let V : X.S.affineOpens := ⟨U,hU⟩
  have : Nonempty U := ⟨⟨x,hxU⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X.S U hU
  let g := algebraMap Γ(X.S,U) X.S.functionField
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors Γ(X.S,U)) f
  choose t ht using hd
  have he (i) : g (t i) = g d.val * f i := (ht i).trans (Algebra.smul_def _ _)
  have hd0 : g d.val ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero d.property)
  obtain ⟨I,hI⟩ := ideal_over_affine (X := X) V (Ideal.span (insert d.val (Set.range t)))
  have hn : I.support ≠ ⊤ := by
    intro he
    have hmem : d.val ∈ I.ideal V := by rw [hI]; exact Ideal.subset_span (Set.mem_insert _ _)
    rw [Scheme.IdealSheafData.support_eq_top_iff.mp he] at hmem
    exact nonZeroDivisors.ne_zero d.property hmem
  have : Fact p.Prime := ⟨hp⟩
  have hfin : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let M : Markings X := ⟨∅,by simp,{I},fun z hz => (Finset.mem_singleton.mp hz).symm ▸ hn,
    ∅,∅,by simp⟩
  have hm : M.GoodOn ⊥ := by simp [Markings.GoodOn,M]
  obtain ⟨W,a,_,hw,_,_,hinv,_⟩ := simultaneousResolution hfin hx M ⊥ hm
  obtain ⟨hv,y,hy⟩ := h.pull a
  have hyU : a.f y ∈ U := (h.1.center_unique (Center.downstairs a hy) hc).symm ▸ hxU
  let j := (a.f.stalkMap y).hom.comp (X.S.presheaf.germ U (a.f y) hyU).hom
  have hj (u : Γ(X.S,U)) : germ W y (j u) = a.pull (g u) := by
    unfold germ j
    rw [RingHom.comp_apply,a.pull_stalk,X.S.algebraMap_germ_eq_germToFunctionField hyU]
    rfl
  obtain ⟨B,hyB,z,_,hgen⟩ := hinv I (Finset.mem_singleton_self I) y
  have hspan : Ideal.span (insert (j d.val) (Set.range (j ∘ t))) =
      Ideal.span {W.S.presheaf.germ B.val y hyB z} := by
    have h' := idealStalk_comap_eq_map a.f I y
    rw [IdealSheafData.stalk_eq_map_germ _ _ B hyB, hgen,
      IdealSheafData.stalk_eq_map_germ _ _ V hyU,hI,Ideal.map_map,
      Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_insert_eq,← Set.range_comp] at h'
    exact h'.symm
  have hdj : j d.val ≠ 0 := by
    intro he
    exact (map_ne_zero a.pull).mpr hd0 (by rw [← hj,he,map_zero])
  have hlow (i) (hi : j (t i) ≠ 0) :
      (v ∘ a.pull.symm) (germ W y (j d.val)) ≤ (v ∘ a.pull.symm) (germ W y (j (t i))) := by
    have hi0 : f i ≠ 0 := by
      intro h0
      exact Scheme.algebraMap_functionField_ne_zero hi (by rw [hj,he,h0,mul_zero,map_zero])
    rw [Function.comp_apply,Function.comp_apply,hj,hj,he,RingEquiv.symm_apply_apply,
      RingEquiv.symm_apply_apply,h.1.2.2.1 _ _ hd0 hi0]
    exact le_add_of_nonneg_right (hf i)
  refine ⟨W,a,y,hw,hy,fun i => ?_⟩
  obtain ⟨s,hs⟩ := principal_minimum hv hy _ _ _ hdj hspan hlow i
  refine ⟨s,mul_left_cancel₀ ((map_ne_zero a.pull).mpr hd0) ?_⟩
  change j (t i) = j d.val * s at hs
  rw [← map_mul a.pull,← he,← hj (t i),hs,map_mul,hj]


private lemma coheight_lower (w : W.F → ℝ) (hw : Weight W w)
    (x : W.S) (hc : Center W w x) (t : W.S.presheaf.stalk x)
    (ht : 0 < w (germ W x t)) : 1 ≤ Order.coheight x := by
  have hne : x ≠ genericPoint W.S := by
    rintro rfl
    have ht0 : t ≠ 0 := fun h => ht.ne (by rw [h,map_zero,hw.1])
    have hu : IsUnit t := isUnit_iff_ne_zero.mpr (show (t : W.F) ≠ 0 from ht0)
    exact (hc t ht0).2.mp ht hu
  have hlt : x < genericPoint W.S := ⟨Scheme.le_iff_specializes.mpr (genericPoint_specializes x), fun h => hne
    ((Scheme.le_iff_specializes.mp h).antisymm (genericPoint_specializes x)).eq⟩
  have := Order.coheight_add_one_le hlt
  rw [show Order.coheight (genericPoint W.S) = 0 from Order.coheight_top _,zero_add] at this
  exact this

private lemma coheight_upper (y : W.S) (n : ℕ)
    (hd : topologicalKrullDim W.S = n+1)
    (h : letI : Algebra k (W.S.residueField y) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ W.toSpec.appTop ≫ W.S.Γevaluation y).hom.toAlgebra
      ∃ t : Fin n → W.S.residueField y, AlgebraicIndependent k t) : Order.coheight y ≤ 1 := by
  have := W.locallyFiniteType
  let : Algebra k (W.S.residueField y) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ W.toSpec.appTop ≫ W.S.Γevaluation y).hom.toAlgebra
  obtain ⟨t,ht⟩ := h
  have hle : (n : Cardinal.{u}) ≤ Algebra.trdeg k (W.S.residueField y) := by
    simpa using ht.lift_cardinalMk_le_trdeg
  have he : (n : ℕ∞) ≤ Cardinal.toENat (Algebra.trdeg k (W.S.residueField y)) := by
    simpa using (Cardinal.toENat_le_iff_of_le_aleph0 Cardinal.natCast_le_aleph0).mpr hle
  rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k W.S W.toSpec y,
    topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k W.S W.toSpec y,
    ringKrullDim_stalk_eq_coheight] at hd
  have ht : (n:ℕ∞) + Order.coheight y ≤ n + 1 := WithBot.coe_le_coe.mp
    (show (n : WithBot ℕ∞) + (Order.coheight y : WithBot ℕ∞) ≤ n+1 from
      (add_le_add (WithBot.coe_le_coe.mpr he) le_rfl).trans_eq hd)
  exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top n)).mp ht

lemma discrete_height_one [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (h : Centered X v) (R : DiscreteRing X v)
    (n : ℕ) (hd : topologicalKrullDim X.S = n+1)
    (c : k →+* R.V) (hc : ∀ t : k, (c t).val = (letI := X.scalars; algebraMap k X.F t))
    (ht : letI := (R.res.comp c).toAlgebra
          ∃ t : Fin n → R.κ, AlgebraicIndependent k t) : Divisorial X v := by
  let := X.scalars
  let := (R.res.comp c).toAlgebra
  obtain ⟨t,ht⟩ := ht
  choose z hz using fun i => R.surj (t i)
  let f : Option (Fin n) → R.V := fun i => Option.elim i R.t z
  obtain ⟨W,a,y,hW,hy,hf⟩ := centered_model hp hx h (fun i => (f i).val)
    (fun i => (R.mem _).mp (f i).property)
  let := W.scalars
  have heq : topologicalKrullDim W.S = n+1 := by
    let e : X.F ≃ₐ[k] W.F := AlgEquiv.ofCommutes a.pull a.pull_constants
    rw [W.genericDimension.2, ← e.trdeg_eq, ← X.genericDimension.2, hd]
  have hw := h.1.pull a
  have hl : 1 ≤ Order.coheight y := by
    obtain ⟨u,hu⟩ := hf none
    apply coheight_lower _ hw _ hy u
    rw [Function.comp_apply,hu,RingEquiv.symm_apply_apply]
    exact R.positive
  have hu : Order.coheight y ≤ 1 := by
    apply coheight_upper y n heq
    let : Algebra k (W.S.residueField y) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ W.toSpec.appTop ≫ W.S.Γevaluation y).hom.toAlgebra
    let g := (a.pull.symm.toRingHom.comp (germ W y)).codRestrict R.V
      (fun u => (R.mem _).mpr (hy.nonneg hw u))
    let q := R.res.comp g
    have : IsLocalHom q := by
      constructor
      intro b hb
      by_contra hn
      have hb0 : b ≠ 0 := fun h => hb.ne_zero (by rw [h,map_zero])
      exact hb.ne_zero ((R.kernel _).mpr (Or.inr ((hy b hb0).2.mpr hn)))
    let r : W.S.residueField y →ₐ[k] R.κ := {
      toRingHom := IsLocalRing.ResidueField.lift q
      commutes' := fun u => by
        change R.res (g (W.S.presheaf.germ ⊤ y (Opens.mem_top _)
          (W.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv u)))) = R.res (c u)
        congr 1
        apply Subtype.ext
        change a.pull.symm (germ W y (W.S.presheaf.germ ⊤ y (Opens.mem_top _)
          (W.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv u)))) = _
        rw [hc]
        unfold germ
        rw [W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _)]
        exact a.pull.symm_apply_eq.mpr (a.pull_constants u).symm }
    choose s hs using fun i => hf (some i)
    let e := fun i => IsLocalRing.residue _ (s i)
    refine ⟨e,AlgebraicIndependent.of_comp r ?_⟩
    have he : r ∘ e = t := by
      funext i
      change R.res (g (s i)) = t i
      have hm : g (s i) = z i := by
        apply Subtype.ext
        change a.pull.symm (germ W y (s i)) = _
        rw [hs,RingEquiv.symm_apply_apply]
        rfl
      rw [hm,hz]
    rwa [he]
  let J : Prime W := ⟨y,hu.antisymm hl⟩
  obtain ⟨b,hb,he⟩ := centered_proportional (J := J) (Θ := 0) hW (by simp) hw hy
  exact ⟨W,hW,a,J,b,hb,fun f => by simpa [primeWeight] using he (a.pull f)⟩

end BCHM.Graphs
end
end

/-! Represent a projection by a fixed multiple of rational trace, then
apply the local Cartier operator at the corresponding prime upstairs. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison
variable {k : Type u} [Field k] {X W : Variety k} {n p m : ℕ}

private lemma Projections.trace_pairing (hp : p.Prime) (b : Projections X p n)
    (T : X.F →+ X.F) (hT : ∀ a f : X.F, T (a^p*f) = a*T f)
    (hn : ∃ f, T f ≠ 0) (i : Fin (p^n)) :
    ∃ α : X.F, α ≠ 0 ∧ ∀ f, T (α*f) = b.coord i f := by
  let F := Fin (p^n) → X.F
  let L : F →ₗ[X.F] F := {
    toFun := fun u j => ∑ l, u l * T (b.basis l * b.basis j)
    map_add' := by
      intro u v
      ext j
      simp [F,add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intro a u
      ext j
      simp [F,Finset.mul_sum,mul_assoc] }
  let A := fun u : F => ∑ l, b.basis l * u l ^ p
  have he (u : F) (j : Fin (p^n)) : T (A u * b.basis j) = L u j := by
    unfold A
    rw [Finset.sum_mul,map_sum]
    change _ = ∑ l, u l * T (b.basis l * b.basis j)
    apply Finset.sum_congr rfl
    intro l _
    rw [mul_comm (b.basis l),mul_assoc,hT]
  have he' (u : F) (f : X.F) : T (A u * f) = ∑ j, b.coord j f * L u j := by
    conv_lhs => rw [b.expansion f]
    rw [Finset.mul_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc,mul_comm _ (b.coord j f ^ p),hT,he]
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro u hu
    have ha : A u = 0 := by
      by_contra h
      obtain ⟨f,hf⟩ := hn
      have := he' u (f/A u)
      rw [mul_div_cancel₀ _ h,hu] at this
      exact hf (by simpa [F] using this)
    funext l
    have h₁ := b.unique 0 u ha.symm l
    have h₂ := b.unique 0 (fun _ => 0) (by simp [zero_pow hp.ne_zero]) l
    exact h₁.symm.trans h₂
  obtain ⟨u,hu⟩ := LinearMap.injective_iff_surjective.mp hinj (fun j => if j = i then 1 else 0)
  refine ⟨A u,?_,fun f => by rw [he',hu];simp⟩
  intro h
  have := he u i
  simp [h,hu] at this

attribute [local instance] Variety.scalars
variable [IsAlgClosed k] [CharP k p]

private lemma trace_dvr (hp : p.Prime) (hX : IsNormal X.S)
    (K : Frame X m) (T : X.F →+ X.F) (ht : BB.Extracts K p T) (P : Prime X)
    (s : X.F) (hs : s ≠ 0) (hts : T s ≠ 0) :
    (ord P s : ℝ) - ((p:ℝ)-1)*(K.K P + 1) ≤ p*(ord P (T s) : ℝ) := by
  have := primeStalkDVR hX P
  have := X.locallyFiniteType
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  have hreg := (Scheme.isJ2_of_locallyOfFiniteType_over_field k X.toSpec).isOpen_regularLocus (𝟙 X.S)
  obtain ⟨x,⟨hspec,hxreg⟩,hcl⟩ := nonempty_inter_closedPoints
    (Z := closure {P.val} ∩ AlgebraicGeometry.regularLocus X.S)
    ⟨P.val,subset_closure rfl,show IsRegularLocalRing (X.S.presheaf.stalk P.val) from inferInstance⟩
    (isClosed_closure.isLocallyClosed.inter hreg.isLocallyClosed)
  have hpx : P.val ⤳ x := specializes_iff_mem_closure.mpr hspec
  have hchart := BB.chartAtRegular hX hp K 1 one_pos x hxreg hcl
  rw [pow_one] at hchart
  obtain ⟨a,w,hw,ha,U,hU,ha0,hK⟩ := hchart
  obtain ⟨v,hv,hv'⟩ := BB.localizedCoordinates hp.pos hw hpx
  rw [← hv'] at ha
  rw [hK P (hpx.mem_open U.isOpen hU)]
  have hle : ord P s - ((p:ℤ)-1)*(ord P a + 1) ≤ p*ord P (T s) := by
    by_contra! h
    obtain ⟨z,hz⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
    let u := T s * germ X P.val z
    have hu : u ≠ 0 := mul_ne_zero hts (Scheme.algebraMap_functionField_ne_zero hz.ne_zero)
    have ho : ord P u = ord P (T s) + 1 := by
      unfold ord u germ
      rw [Scheme.ord_mul hts (Scheme.algebraMap_functionField_ne_zero hz.ne_zero),
        Scheme.ord_algebraMap_irreducible hz]
    let d := u^p*a^(p-1)
    have hd : d ≠ 0 := mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ ha0)
    have hpos : 0 ≤ Scheme.ord (s/d) P.val := by
      unfold d
      rw [Scheme.ord_div _ hs hd, Scheme.ord_mul (pow_ne_zero _ hu) (pow_ne_zero _ ha0),
        Scheme.ord_pow, Scheme.ord_pow, Nat.cast_sub hp.pos, Nat.cast_one]
      unfold ord at ho h
      rw [ho]
      linarith
    obtain ⟨b,hb⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr hpos
    obtain ⟨c,hc⟩ := (ht.onStalk K hp.pos P.val v hv a ha).1 b
    have he : T s = u * germ X P.val c := by
      unfold germ
      rw [hc,hb,← ht.1,← mul_assoc,mul_div_cancel₀ _ hd]
    have hc0 : c ≠ 0 := fun h => hts (by rw [he,h,map_zero,mul_zero])
    have hnonneg : 0 ≤ ord P (germ X P.val c) := Scheme.ord_algebraMap_nonneg hc0
    have ht' : ord P (T s) = ord P u + ord P (germ X P.val c) := by
      rw [he]
      exact Scheme.ord_mul hu (Scheme.algebraMap_functionField_ne_zero hc0)
    omega
  exact_mod_cast hle

lemma trace_exists (hp : p.Prime) (hx : Regular X) (K : Frame X m) :
    ∃ T : X.F →+ X.F, BB.Extracts K p T ∧ ∃ f, T f ≠ 0 := by
  have := X.locallyFiniteType
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  obtain ⟨x,_,hc⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X.S))
    isClosed_univ.isLocallyClosed
  have h := BB.rationalOperator hp K 1 one_pos x (hx x) hc
  have hg := BB.chartAtRegular hx.normal hp K 1 one_pos x (hx x) hc
  rw [pow_one] at h hg
  obtain ⟨T,hT⟩ := h
  obtain ⟨a,w,hw,ha,_⟩ := hg
  obtain ⟨f,hf⟩ := (hT.onStalk K hp.pos x w hw a ha).2
  exact ⟨T,hT,_,hf.trans_ne one_ne_zero⟩

private lemma transfer_operator (hX : IsNormal X.S) (hW : IsNormal W.S)
    (a : Modification W X) (K : Frame X m) (T : X.F →+ X.F) (ht : BB.Extracts K p T) :
    ∃ (L : Frame W m) (S : W.F →+ W.F), PushesTo a L.K K.K ∧ BB.Extracts L p S ∧
      ∀ f, S (a.pull f) = a.pull (T f) := by
  obtain ⟨hd,ν,hν,hform,hcomp⟩ := a.liftFrame hX hW K.dim K.ω K.nz
  obtain ⟨M,hM⟩ := canonicalFromFrame hW hd ν hν
  let L : Frame W m := ⟨hd,ν,hν,M,hM⟩
  let S : W.F →+ W.F := a.pull.toRingHom.toAddMonoidHom.comp
    (T.comp a.pull.symm.toRingHom.toAddMonoidHom)
  have he (f) : S (a.pull f) = a.pull (T f) := by
    change a.pull (T (a.pull.symm (a.pull f))) = _
    rw [RingEquiv.symm_apply_apply]
  refine ⟨L,S,?_,⟨?_,?_⟩,he⟩
  · intro P E he
    obtain ⟨m,hm,hs⟩ := hM E
    obtain ⟨r,hr,ht⟩ := K.coeff P
    change IsLeast (frameOrders P K.ω) (-r) at ht
    rw [hcomp E P he] at hs
    exact hm.trans ((congrArg Int.cast (neg_inj.mp (hs.unique ht))).trans hr.symm)
  · intro u f
    obtain ⟨v,rfl⟩ := a.pull.surjective u
    obtain ⟨g,rfl⟩ := a.pull.surjective f
    rw [← map_pow,← map_mul,he,ht.1,map_mul,he]
  intro z b hb s c j hj hs
  let y := fun i => a.pull.symm (z i)
  obtain ⟨d,hd'⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine m K.dim) K.nz (wedge X y)
  have hw : wedge W z = a.pull d • L.ω := by
    change wedge W z = a.pull d • ν
    simpa only [y,wedge,RingEquiv.apply_symm_apply] using hform _ _ hd'.symm
  have hbd : b * a.pull d = 1 := by
    apply smul_left_injective W.F L.nz
    change (b * a.pull d) • L.ω = (1 : W.F) • L.ω
    rw [mul_smul,←hw,←hb,one_smul]
  have hy : K.ω = a.pull.symm b • wedge X y := by
    have h : a.pull.symm b * d = 1 :=
      a.pull.injective (by rw [map_mul,RingEquiv.apply_symm_apply,map_one,hbd])
    rw [←hd',←mul_smul,h,one_smul]
  have hs' := congrArg a.pull.symm hs
  simp only [map_mul,map_sum,map_pow,map_prod] at hs'
  have ht' := ht.2 y _ hy (a.pull.symm s) (fun i => a.pull.symm (c i)) j hj hs'
  change b * a.pull (T (a.pull.symm s)) = _
  simpa only [map_mul,RingEquiv.apply_symm_apply] using congrArg a.pull ht'

lemma trace_projection_on_prime (hp : p.Prime) (hx : Regular X)
    (a : Modification W X) (hw : IsNormal W.S) (P : Prime W)
    (K : Frame X m) (T : X.F →+ X.F) (ht : BB.Extracts K p T)
    {V : X.S.Opens} {g : X.F} (hg : EquationOn K.K V g) (hv : a.f P.val ∈ V)
    (r : ℝ) (hr : 0 < r) (w : X.F → ℝ)
    (he : ∀ f, w f = r * (ord P (a.pull f) : ℝ)) (d : ℝ) (hd : Discrepancy X w d)
    (α f : X.F) (hα : α ≠ 0) (hf : f ≠ 0) (hT : T (α*f) ≠ 0) :
    w f + w (α/g^(p-1)) - ((p:ℝ)-1)*d ≤ (p:ℝ)*w (T (α*f)) := by
  obtain ⟨L,S,hk,hs,hs'⟩ := transfer_operator hx.normal hw a K T ht
  have hK : IsCanonical K.K := ⟨m,K.dim,K.ω,K.nz,K.coeff⟩
  have hL : IsCanonical L.K := ⟨m,L.dim,L.ω,L.nz,L.coeff⟩
  have hsub : SubPair K.K 0 := ⟨hx.normal,hK,hx.realCartier _⟩
  have hG : PullbackCoeff a (K.K+0) P (ord P (a.pull g) : ℝ) :=
    ⟨V,1,fun _ => 1,fun _ => g,hv,fun _ => hg.1,fun Q hQ => by simp [hg.2 Q hQ],by simp⟩
  have htest := (prime_test_lower hp a hw K.K 0 hsub L.K hL hk P _ hG).rescale hr
  rw [show (fun f => r * (ord P (a.pull f) : ℝ)) = w from funext fun f => (he f).symm] at htest
  have h₁ := (hd.pair_zero hsub).2.2.1 htest
  have hn : (0:ℝ) ≤ (p:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hp.pos)
  have h₂ := trace_dvr hp hw L S hs P (a.pull (α*f))
    ((map_ne_zero a.pull).mpr (mul_ne_zero hα hf)) (by rw [hs'];exact (map_ne_zero _).mpr hT)
  rw [hs',map_mul,ord,Scheme.ord_mul ((map_ne_zero _).mpr hα) ((map_ne_zero _).mpr hf),
    Int.cast_add] at h₂
  rw [he,he,he,map_div₀,map_pow,ord,ord,Scheme.ord_div _ ((map_ne_zero _).mpr hα)
    (pow_ne_zero _ ((map_ne_zero _).mpr hg.1)),Scheme.ord_pow,Nat.cast_sub hp.pos,Nat.cast_one]
  unfold ord at h₁ h₂ ⊢
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h₁ hn,mul_le_mul_of_nonneg_left h₂ hr.le]

lemma projection_at_divisors (hp : p.Prime) (hx : Regular X) (x : X.S)
    (n : ℕ) (b : Projections X p n) (i : Fin (p^n)) :
    ∃ (c : X.F) (V : X.S.Opens), c ≠ 0 ∧ x ∈ V ∧
      ∀ w d, Divisorial X w → Discrepancy X w d → (∃ y ∈ V, Center X w y) →
      ∀ f : X.F, f ≠ 0 → b.coord i f ≠ 0 →
        w f + w c - ((p:ℝ)-1)*d ≤ (p:ℝ)*w (b.coord i f) := by
  obtain ⟨D,m,hd,ω,hω,hK⟩ := canonicalExists X hx.normal
  let K : Frame X m := ⟨hd,ω,hω,D,hK⟩
  have hD : IntegralDiv D := fun P =>
    let ⟨z,hz,_⟩ := hK P
    ⟨z,hz⟩
  obtain ⟨V,g,hxV,hg⟩ := hx.integralCartier D hD x
  obtain ⟨T,ht,hn⟩ := trace_exists hp hx K
  obtain ⟨α,hα,he⟩ := b.trace_pairing hp T ht.1 hn i
  refine ⟨α/g^(p-1),V,div_ne_zero hα (pow_ne_zero _ hg.1),hxV,?_⟩
  rintro w d hw hdisc ⟨y,hy,hc⟩ f hf hb
  obtain ⟨W,hW,a,P,r,hr,hr'⟩ := hw
  have hc' := center_modified_prime a hW P hr hr'
  have heq := hdisc.choose_spec.2.1.1.center_unique hc' hc
  rw [← he] at hb ⊢
  exact trace_projection_on_prime hp hx a hW P K T ht hg (heq.symm ▸ hy) r hr w hr' d
    hdisc α f hα hf hb

end BCHM.Graphs
end
end

/-! Summing the fixed prime estimates on a common crossing chart. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k} {v : X.F → ℝ}

lemma CrossingChart.principal_sum {x : W.S} {S : Divisor W} (C : CrossingChart W S x)
    (hw : Regular W) (a : Modification W X)
    (hv : Weight X v) (hx : Center W (v ∘ a.pull.symm) x)
    (f : X.F) (hf : ∀ E, S E = 0 → ord E (a.pull f) = 0) :
    let := indices S x
    v f = ∑ E : Indices S x, (ord E.val (a.pull f) : ℝ) * C.parameters (v ∘ a.pull.symm) (C.j E) := by
  let := indices S x
  by_cases hz : f = 0
  · simp [hz,hv.1,ord]
  obtain ⟨D,hD,_⟩ := principalExists _ ((map_ne_zero a.pull).mpr hz)
  have hs : ∀ E, S E = 0 → D E = 0 := fun E hE => by rw [hD.2,hf _ hE,Int.cast_zero]
  have he : Value (v ∘ a.pull.symm) D (v f) :=
    ⟨x,⊤,1,fun _ => 1,fun _ => a.pull f,hx,trivial,fun _ => hD.1,
      fun P _ => by simpa using hD.2 P,by simp⟩
  simpa only [evaluation,hD.2] using Value.unique (hv.pull a) hw.normal he (C.value D hs hx)

open CrossingChart in
lemma extend_projection [IsAlgClosed k] {p n : ℕ} [CharP k p] (hp : p.Prime)
    (hx : Regular X) (b : Projections X p n) (i : Fin (p^n))
    (x : X.S) {d : ℝ} (hd : Discrepancy X v d) (hc : Center X v x) :
    ∃ B : ℝ, ∀ f, f ≠ 0 → b.coord i f ≠ 0 → v f / p - B ≤ v (b.coord i f) := by
  obtain ⟨c,V,_,hxV,h⟩ := projection_at_divisors hp hx x n b i
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (0:ℝ) ≤ p - 1 := sub_nonneg.mpr (by exact_mod_cast hp.one_lt.le)
  refine ⟨(((p:ℝ)-1)*d - v c) / p,fun f hf hfi => ?_⟩
  rw [← sub_div,div_le_iff₀ hp0]
  obtain ⟨K,hK⟩ := hd
  let F : Finset X.F := {f,c,b.coord i f}
  obtain ⟨W,a,L,G,S,hw,hL,hk,hG,hs,hSupp⟩ := resolve_list hp hx hK.1 F
  obtain ⟨hv,y,hy⟩ := hK.2.1.pull a
  have hyx := hK.2.1.1.center_unique (hy.downstairs a) hc
  obtain ⟨C⟩ := CrossingChart.of_snc (hs y)
  let := indices S y
  let u := C.parameters (v ∘ a.pull.symm)
  have hu (j) : 0 ≤ u j := hy.nonneg hv _
  let w (E : Prime W) := fun g => (ord E (a.pull g) : ℝ)
  have hor (E : Indices S y) :
      w E.val f + w E.val c - ((p:ℝ)-1)*(1-G E.val) ≤ (p:ℝ)*w E.val (b.coord i f) := by
    have hsp : E.val.val ⤳ y := specializes_iff_mem_closure.mpr E.property.2
    have hV := (hsp.map a.f.continuous).mem_open V.isOpen (hyx.symm ▸ hxV)
    have hE : Discrepancy X (w E.val) (1-G E.val) := by
      have h' := pair_discrepancy_prime hp a hw.normal K 0 hK.1 L hL hk E.val _ (hG E.val)
      rw [Finsupp.add_apply,show (1:ℝ)+L E.val-(L E.val+G E.val) = 1-G E.val by ring] at h'
      exact ⟨K,h'⟩
    have hval : ∀ g, w E.val g = 1 * (ord E.val (a.pull g) : ℝ) := by simp [w]
    exact h _ _ ⟨W,hw.normal,a,E.val,1,one_pos,hval⟩ hE
      ⟨_,hV,center_modified_prime a hw.normal E.val one_pos hval⟩ f hf hfi
  have hval (g) (hg : g ∈ F) :
      v g = ∑ E : Indices S y, w E.val g * u (C.j E) := C.principal_sum hw a hK.2.1.1 hy g
        (fun E hE => (hSupp E hE).2 _ hg)
  have hsum : v f + v c - ((p:ℝ)-1)*((∑ E : Indices S y, u (C.j E)) - C.evaluation G u) ≤
      (p:ℝ) * v (b.coord i f) := by
    rw [hval f (by simp [F]),hval c (by simp [F]),hval (b.coord i f) (by simp [F])]
    unfold CrossingChart.evaluation
    rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun E _ => by
      linarith only [mul_le_mul_of_nonneg_right (hor E) (hu (C.j E))]
  have ht : (∑ E : Indices S y, u (C.j E)) - C.evaluation G u ≤ d := by
    apply le_trans _ (C.discrepancy_lower hK a hw L G hL hk hG (fun E hE => (hSupp E hE).1) hy)
    refine sub_le_sub ?_ le_rfl
    rw [← Finset.sum_image C.inj.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hu _
  linarith only [hsum,mul_le_mul_of_nonneg_left ht hp1]

end BCHM.Graphs
end
end
