module

public import BCHM.Session3.GenericGenerators
public import BCHM.Session3.ValAlgebraic
import BCHM.Session3.CharacterCharts
import BCHM.Session3.CharacterLocalization
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! # Marking the non-finite-type locus over a generic base

The residue field of a prime of the complement need not be the ground
field. Keep that field fixed while passing to principal neighbourhoods.
The point on an affine model is determined by the restriction to global
sections, independently of any auxiliary closed point on that model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open Session3.Descent
variable {k : Type u} [Field k] {T U : Variety k} {Ω : Type u} [Field Ω]

structure Bad (A : Subring T.F) (C : Set T.F) (χ : T.F → Ω) : Prop where
  ring : ∃ R : Subring T.F, (R : Set T.F) = C
  base : (A : Set T.F) ⊆ C
  zero : χ 0 = 0
  one : χ 1 = 1
  add : ∀ x ∈ C, ∀ y ∈ C, χ (x+y) = χ x + χ y
  mul : ∀ x ∈ C, ∀ y ∈ C, χ (x*y) = χ x * χ y
  avoid : ∀ x ∈ A, χ x = 0 → x = 0
  bad : ∀ s ∈ C, χ s ≠ 0 → ¬FiniteType T (Invert C s)

theorem exists_bad {A C : Subring T.F} (ha : Set.range (scalar T) ⊆ (A : Set T.F))
    (h : A ≤ C) (hn : ¬OverGeneric A (Localized C A)) :
    ∃ (Ω : Type u) (_ : Field Ω) (χ : T.F → Ω), Bad A C χ := by
  obtain ⟨P,hP,h0,hbad⟩ := prime_over_generic ha h hn
  let j := algebraMap C P.ResidueField
  let χ : T.F → P.ResidueField := fun x => if hx : x ∈ C then j ⟨x,hx⟩ else 0
  have he (x) (hx : x ∈ C) : χ x = j ⟨x,hx⟩ := dite_eq_left hx
  have hz (x) (hx : x ∈ C) : χ x = 0 ↔ (⟨x,hx⟩ : C) ∈ P := by
    rw [he x hx]
    exact Ideal.algebraMap_residueField_eq_zero
  refine ⟨P.ResidueField,inferInstance,χ,⟨C,rfl⟩,h,?_,?_,?_,?_,?_,?_⟩
  · exact (he 0 C.zero_mem).trans j.map_zero
  · exact (he 1 C.one_mem).trans j.map_one
  · intro x hx y hy
    rw [he x hx,he y hy,he _ (C.add_mem hx hy)]
    exact j.map_add ⟨x,hx⟩ ⟨y,hy⟩
  · intro x hx y hy
    rw [he x hx,he y hy,he _ (C.mul_mem hx hy)]
    exact j.map_mul ⟨x,hx⟩ ⟨y,hy⟩
  · intro x hx he'
    exact congrArg Subtype.val (h0 ⟨x,h hx⟩ hx ((hz _ (h hx)).mp he'))
  · intro s hs hne
    exact hbad ⟨s,hs⟩ (fun hm => hne ((hz _ hs).mpr hm))

private theorem double_invert {C : Subring T.F} {s t : T.F} (hs : s ∈ C)
    (n : ℕ) (ht : s^n*t ∈ C) :
    Invert (Invert C s) t = Invert C (s^(n+1)*t) := by
  ext x
  constructor
  · rintro ⟨j,m,hm⟩
    refine ⟨m+j,?_⟩
    have hh := C.mul_mem (C.pow_mem ht m)
      (C.mul_mem (C.pow_mem hs ((n+1)*j)) hm)
    rw [pow_add (s^(n+1)*t) m j,mul_pow,mul_pow,← pow_mul,← pow_mul,
      show (n+1)*m = n*m+m by ring,pow_add]
    rw [mul_pow,← pow_mul] at hh
    convert hh using 1
    ring_nf
    rfl
  · rintro ⟨m,hm⟩
    refine ⟨m,(n+1)*m,?_⟩
    rwa [mul_pow,← pow_mul,mul_assoc] at hm

variable {A : Subring T.F} {C : Set T.F} {χ : T.F → Ω}

theorem Bad.localize (h : Bad A C χ) (s : T.F) (hs : s ∈ C) (hz : χ s ≠ 0) :
    ∃ ψ : T.F → Ω, Bad A (Invert C s) ψ ∧ ∀ t ∈ C, ψ t = χ t := by
  obtain ⟨R,rfl⟩ := h.ring
  let ψ : T.F → Ω := fun x => if hx : ∃ m : ℕ, s^m*x ∈ R then
    χ (s^hx.choose*x)/(χ s)^hx.choose else 0
  have hp (n : ℕ) : χ (s^n) = χ s ^ n := by
    induction n with
    | zero => simp [h.one]
    | succ n ih => rw [pow_succ,h.mul _ (R.pow_mem hs _) _ hs,ih,pow_succ]
  have hd (n : ℕ) (x : T.F) (hx : s^n*x ∈ R) :
      ψ x * χ s^n = χ (s^n*x) := by
    have he : ∃ m : ℕ, s^m*x ∈ R := ⟨n,hx⟩
    unfold ψ
    rw [dite_eq_left he,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ hz)]
    rw [← hp,← hp,← h.mul _ he.choose_spec _ (R.pow_mem hs _),
      ← h.mul _ hx _ (R.pow_mem hs _)]
    congr 1
    ring
  have he (x) (hx : x ∈ R) : ψ x = χ x := by
    simpa using hd 0 x (by simpa using hx)
  refine ⟨ψ,⟨⟨invert R s hs,rfl⟩,fun x hx => ⟨0,by simpa using h.base hx⟩,
    (he _ R.zero_mem).trans h.zero,(he _ R.one_mem).trans h.one,?_,?_,?_,?_⟩,he⟩
  · rintro x ⟨m,hm⟩ y ⟨n,hn⟩
    have hx : s^(m+n)*x ∈ R := by
      rw [add_comm,pow_add,mul_assoc]
      exact R.mul_mem (R.pow_mem hs _) hm
    have hy : s^(m+n)*y ∈ R := by
      rw [pow_add,mul_assoc]
      exact R.mul_mem (R.pow_mem hs _) hn
    apply mul_right_cancel₀ (pow_ne_zero (m+n) hz)
    rw [add_mul,hd _ _ hx,hd _ _ hy,← h.add _ hx _ hy,← mul_add]
    exact hd _ _ (by rw [mul_add]; exact R.add_mem hx hy)
  · rintro x ⟨m,hm⟩ y ⟨n,hn⟩
    apply mul_right_cancel₀ (pow_ne_zero (m+n) hz)
    rw [hd _ _ (show s^(m+n)*(x*y) ∈ R by
      rw [pow_add,mul_mul_mul_comm]; exact R.mul_mem hm hn)]
    rw [pow_add,mul_mul_mul_comm,h.mul _ hm _ hn,← hd _ _ hm,← hd _ _ hn,
      pow_add,mul_mul_mul_comm]
  · intro x hx he'
    exact h.avoid x hx ((he _ (h.base hx)).symm.trans he')
  · rintro t ⟨n,hn⟩ ht
    rw [double_invert hs n hn,pow_succ,mul_right_comm (s^n) s t]
    exact h.bad _ (R.mul_mem hn hs) (by
      rw [h.mul _ hn _ hs,← hd _ _ hn]
      exact mul_ne_zero (mul_ne_zero ht (pow_ne_zero _ hz)) hz)

/-- The affine coordinates of a prime of the complement on a chart. -/
structure Mark (Z : Graphs.Chart T) (χ : T.F → Ω) (x : Z.W.S) : Prop where
  floor : x ∈ Z.D.locus
  basic : ∀ t : Γ(Z.W.S,⊤), χ (Z.ι.symm (Z.a.pull (Z.W.S.germToFunctionField ⊤ t))) = 0 ↔
    x ∉ Z.W.S.basicOpen t
  vanish : ∀ f ∈ Z.A, χ f = 0 ↔ ∃ t : Z.W.S.presheaf.stalk x,
    ¬ IsUnit t ∧ germ Z.W x t = Z.a.pull.symm (Z.ι f)

theorem Bad.point (Z : Graphs.Chart T) (H : Bad A Z.C χ) : ∃ x : Z.W.S, Mark Z χ x := by
  have := Z.affine
  have hw : IsNormal Z.W.S := Z.data.2.2.2.2.2.2.1.2.1
  let e := Z.a.pull.trans Z.ι.symm
  let j := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ T.toSpec.appTop ≫ T.S.germToFunctionField ⊤
  have hj (t : k) : e (scalar Z.W t) = j.hom t :=
    Z.ι.symm_apply_eq.mpr ((Z.a.pull_constants t).trans (Z.const t).symm)
  obtain ⟨C,hC,h,hcov⟩ := complement_charts hw e j.hom hj Z.D
  have he : (C : Set T.F) = Z.C := by
    rw [hC]
    ext x
    change (x = 0 ∨ _) ↔ (Z.ι x = 0 ∨ _)
    rw [map_eq_zero_iff _ Z.ι.injective]
    rfl
  rw [← he] at H
  let f := coord e
  have hf (t) : f t ∈ C := h.contains (show f t ∈ f.range from ⟨t,rfl⟩)
  let g : Γ(Z.W.S,⊤) →+* Ω := {
    toFun := fun t => χ (f t)
    map_zero' := by rw [map_zero,H.zero]
    map_one' := by rw [map_one,H.one]
    map_add' := fun t u => by rw [map_add]; exact H.add _ (hf t) _ (hf u)
    map_mul' := fun t u => by rw [map_mul]; exact H.mul _ (hf t) _ (hf u) }
  let P : PrimeSpectrum Γ(Z.W.S,⊤) := ⟨RingHom.ker g,RingHom.ker_isPrime g⟩
  let V := isAffineOpen_top Z.W.S
  let w := V.fromSpec P
  have hker (t) : g t = 0 ↔ w ∉ Z.W.S.basicOpen t := by
    have hp : V.primeIdealOf ⟨w,trivial⟩ = P :=
      V.fromSpec.isOpenEmbedding.injective (V.fromSpec_primeIdealOf ⟨w,trivial⟩)
    have hm := V.mem_basicOpen_iff_notMem_primeIdealOf ⟨w,trivial⟩ t
    rw [hp] at hm
    exact (RingHom.mem_ker (f := g) (r := t)).symm.trans (not_iff_not.mp
      (show ¬t ∈ P.asIdeal ↔ ¬w ∉ Z.W.S.basicOpen t by simpa using hm.symm))
  refine ⟨w,?_,hker,fun x hx => ?_⟩
  · by_contra ho
    obtain ⟨a,ha,hA⟩ := hcov w ho
    have hh : χ (f a) ≠ 0 := fun h => (hker a).mp h ha
    have hs : f a ≠ 0 := fun h => hh ((congrArg χ h).trans H.zero)
    exact H.bad _ (hf a) hh (finite_inverted h _ ⟨a,rfl⟩ hs hA)
  obtain ⟨t,ht,_⟩ := regularInCodimensionOne hw ⊤ (e.symm x) (by
    intro Q hq
    change IsSection (0 : Divisor Z.W) ⊤ 1 (e.symm x) at hx
    rcases hx with hx|hx
    · simp [hx,ord]
    · simpa using hx Q hq)
  have hfx : f t = x := e.toEquiv.eq_symm_apply.mp ht
  have hval : g t = χ x := congrArg χ hfx
  let u := Z.W.S.presheaf.germ ⊤ w (Opens.mem_top _) t
  have hu : germ Z.W w u = Z.a.pull.symm (Z.ι x) :=
    (Z.W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top w) t).trans ht
  rw [← hval,hker,Z.W.S.mem_basicOpen t w (Opens.mem_top w)]
  refine ⟨fun nh => ⟨u,nh,hu⟩,?_⟩
  rintro ⟨v,hv,hv'⟩
  have huv : u = v := IsFractionRing.injective (Z.W.S.presheaf.stalk w)
    Z.W.S.functionField (hu.trans hv'.symm)
  change ¬ IsUnit u
  rwa [huv]

theorem Mark.generic [IsAffine U.S] {Z : Graphs.Chart T} {x : Z.W.S}
    (hx : Mark Z χ x) (h : Bad A Z.C χ) (g : Z.W.S ⟶ U.S) (hg : DenseRange g)
    (hA : (A : Set T.F) = Set.range fun t : Γ(U.S,⊤) =>
      Z.ι.symm (Z.a.pull (Z.W.S.germToFunctionField ⊤ (g.appTop t)))) :
    g x = genericPoint U.S := by
  refine (Specializes.antisymm ?_ (genericPoint_specializes _)).eq
  rw [specializes_iff_forall_open]
  intro V hv hy
  obtain ⟨s,hs,hys⟩ := (isAffineOpen_top U.S).exists_basicOpen_le
    (V := ⟨V,hv⟩) ⟨genericPoint U.S,hy⟩ trivial
  apply hs
  change x ∈ g ⁻¹ᵁ (U.S.basicOpen s)
  rw [Scheme.preimage_basicOpen_top]
  by_contra hh
  have ha := h.avoid _ (show Z.ι.symm (Z.a.pull (Z.W.S.germToFunctionField ⊤
      (g.appTop s))) ∈ A by
    change _ ∈ (A : Set T.F)
    rw [hA]
    exact ⟨s,rfl⟩) ((hx.basic _).mpr hh)
  rw [map_eq_zero_iff _ Z.ι.symm.injective,map_eq_zero_iff _ Z.a.pull.injective,
    map_eq_zero_iff _ (Z.W.S.germToFunctionField_injective ⊤)] at ha
  obtain ⟨y,hy⟩ := hg.exists_mem_open (U.S.basicOpen s).isOpen ⟨_,hys⟩
  change y ∈ g ⁻¹ᵁ (U.S.basicOpen s) at hy
  rw [Scheme.preimage_basicOpen_top,ha] at hy
  simp at hy

theorem Bad.successor {Z Y : Graphs.Chart T} (h : Bad A Z.C χ) {s : T.F}
    (hs : s ∈ Z.C) (hz : χ s ≠ 0) (hy : Y.C = Invert Z.C s) :
    ∃ (ψ : T.F → Ω) (y : Y.W.S), Bad A Y.C ψ ∧ Mark Y ψ y ∧ ∀ t ∈ Z.C, ψ t = χ t := by
  obtain ⟨ψ,hψ,he⟩ := h.localize s hs hz
  rw [← hy] at hψ
  obtain ⟨y,hm⟩ := Bad.point Y hψ
  exact ⟨ψ,y,hψ,hm,he⟩

/-- Passing to the chart's copy of the function field transports both
the base denominators and the complement numerators. -/
theorem localized_image {Y : Variety k} (i : T.F ≃+* Y.F) :
    i.toRingHom '' Localized C A = Localized (i.toRingHom '' C) (A.map i.toRingHom) := by
  ext y
  constructor
  · rintro ⟨x,⟨d,hd,hd0,hx⟩,rfl⟩
    exact ⟨i d,⟨d,hd,rfl⟩,(map_ne_zero i).mpr hd0,d*x,hx,i.map_mul _ _⟩
  · rintro ⟨_,⟨d,hd,rfl⟩,hd0,x,hx,he⟩
    obtain ⟨z,rfl⟩ := i.surjective y
    have h : x = d*z := i.injective (he.trans (i.map_mul _ _).symm)
    exact ⟨z,⟨d,hd,(map_ne_zero i).mp hd0,h ▸ hx⟩,rfl⟩

theorem base_on_chart (Z : Graphs.Chart T) (g : Z.W.S ⟶ U.S)
    (hA : (A : Set T.F) = Set.range fun t : Γ(U.S,⊤) =>
      Z.ι.symm (Z.a.pull (Z.W.S.germToFunctionField ⊤ (g.appTop t)))) :
    BaseCoordinates Z.a g (A.map Z.ι.toRingHom) := by
  rw [BaseCoordinates,Subring.coe_map,hA,← Set.range_comp]
  exact congrArg Set.range (funext fun t => Z.ι.apply_symm_apply _)

theorem generic_on_chart (Z : Graphs.Chart T) (h : OverGeneric A (Localized Z.C A)) :
    OverGeneric (A.map Z.ι.toRingHom)
      (Localized (Complement Z.a Z.D) (A.map Z.ι.toRingHom)) := by
  obtain ⟨E,hE⟩ := h
  have hc : Z.ι.toRingHom '' Z.C = Complement Z.a Z.D :=
    Set.image_preimage_eq _ Z.ι.surjective
  have h' := localized_image (A := A) (C := Z.C) Z.ι
  rw [hc,hE,← Subring.coe_map,RingHom.map_closure,Set.image_union,localized_image,
    ← Subring.coe_map] at h'
  exact ⟨E.image Z.ι.toRingHom,by rw [Finset.coe_image]; exact h'.symm⟩

theorem exists_bad_on (Z : Graphs.Chart T) (g : Z.W.S ⟶ U.S)
    (hg : g ≫ U.toSpec = Z.W.toSpec)
    (hA : (A : Set T.F) = Set.range fun t : Γ(U.S,⊤) =>
      Z.ι.symm (Z.a.pull (Z.W.S.germToFunctionField ⊤ (g.appTop t))))
    (hn : ¬OverGeneric A (Localized Z.C A)) :
    ∃ (Ω : Type u) (_ : Field Ω) (χ : T.F → Ω) (x : Z.W.S), Bad A Z.C χ ∧ Mark Z χ x := by
  have := Z.affine
  have hw := Z.data.2.2.2.2.2.2.1.2.1
  let e := Z.a.pull.trans Z.ι.symm
  let j := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ T.toSpec.appTop ≫ T.S.germToFunctionField ⊤
  have hj (t : k) : e (scalar Z.W t) = j.hom t :=
    Z.ι.symm_apply_eq.mpr ((Z.a.pull_constants t).trans (Z.const t).symm)
  obtain ⟨R,hR,h,_⟩ := complement_charts hw e j.hom hj Z.D
  have he : (R : Set T.F) = Z.C := by
    rw [hR]
    ext x
    change (x = 0 ∨ _) ↔ (Z.ι x = 0 ∨ _)
    rw [map_eq_zero_iff _ Z.ι.injective]
    rfl
  have ha : Set.range (scalar T) ⊆ (A : Set T.F) := by
    rw [hA]
    rintro _ ⟨t,rfl⟩
    refine ⟨baseMap U t,?_⟩
    have hs : g.appTop (baseMap U t) = baseMap Z.W t := by
      unfold baseMap
      rw [← hg,Scheme.Hom.comp_appTop]
      rfl
    dsimp only
    rw [hs]
    exact hj t
  have hc : A ≤ R := by
    intro x hx
    change x ∈ (A : Set T.F) at hx
    rw [hA] at hx
    obtain ⟨t,rfl⟩ := hx
    exact h.contains ⟨g.appTop t,rfl⟩
  rw [← he] at hn
  obtain ⟨Ω,_,χ,hχ⟩ := exists_bad ha hc hn
  rw [he] at hχ
  obtain ⟨x,hx⟩ := Bad.point Z hχ
  exact ⟨Ω,inferInstance,χ,x,hχ,hx⟩

end BCHM.Graphs.Generic
end
