module

public import BCHM.ValuationsSteps
import BCHM.Session3.Frames
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! A common denominator for iterated Frobenius projections on a prime complement. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k} {p n : ℕ}

lemma Projections.coord_add [CharP k p] (hp : p.Prime) (b : Projections X p n)
    (i : Fin (p^n)) (f g : X.F) : b.coord i (f+g) = b.coord i f + b.coord i g := by
  have : Fact p.Prime := ⟨hp⟩
  let := X.scalars
  have : CharP X.F p := CharP.of_ringHom_of_ne_zero (algebraMap k X.F) p hp.ne_zero
  apply b.unique _ (fun i => b.coord i f + b.coord i g)
  simp only [add_pow_char, mul_add, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (b.expansion f) (b.expansion g)

private lemma clearCoordinate [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) {R K : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (e : k →+* R) (he : e.FiniteType)
    {ι : Type} [Finite ι] (c : ι → K → K)
    (hadd : ∀ i f g, c i (f+g) = c i f + c i g)
    (hmul : ∀ i f g, c i (f^p*g) = f*c i g) :
    ∃ d : R, d ≠ 0 ∧ ∀ i x, ∃ y, algebraMap R K y =
      algebraMap R K d * c i (algebraMap R K x) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : CharP R p := CharP.of_ringHom_of_ne_zero e p hp.ne_zero
  let S := (frobenius R p).range
  have hS (x : k) : e x ∈ S := by
    obtain ⟨y,rfl⟩ := IsAlgClosed.exists_pow_nat_eq x hp.pos
    exact ⟨e y, (map_pow e y p).symm⟩
  have : Algebra.FiniteType S R := by
    exact RingHom.FiniteType.of_comp_finiteType (f := e.codRestrict S hS) (g := S.subtype) he
  have : Algebra.IsIntegral S R :=
    ⟨fun x => IsIntegral.of_pow hp.pos (isIntegral_algebraMap (R := S) (A := R)
      (x := (⟨x^p, x, rfl⟩ : S)))⟩
  obtain ⟨s,hs⟩ := (Algebra.IsIntegral.finite (R := S) (A := R)).fg_top
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    (fun z : ι × s => c z.1 (algebraMap R K z.2))
  refine ⟨d, nonZeroDivisors.ne_zero d.property, ?_⟩
  intro i x
  have hx : x ∈ Submodule.span S (s : Set R) := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy⟩ := hd (i,⟨x,hx⟩)
    exact ⟨y, hy.trans (Algebra.smul_def _ _)⟩
  | zero =>
    refine ⟨0, ?_⟩
    have hc := hmul i 0 1
    simp [zero_pow hp.ne_zero] at hc
    simp [hc]
  | add a b _ _ ha hb =>
    obtain ⟨y,hy⟩ := ha
    obtain ⟨z,hz⟩ := hb
    exact ⟨y+z,by rw [map_add,map_add,hadd,mul_add,hy,hz]⟩
  | smul t a _ ha =>
    obtain ⟨y,hy⟩ := ha
    obtain ⟨u,hu⟩ := t.property
    change u^p = t.val at hu
    change ∃ z, algebraMap R K z = _ * c i (algebraMap R K (t.val*a))
    exact ⟨u*y,by rw [map_mul,hy,← hu,map_mul,map_pow,hmul,mul_left_comm]⟩

private lemma localRepresentative (hw : IsNormal W.S) (ha : IsAffine W.S)
    (P : Prime W) (f : W.F) (hf : 0 ≤ ord P f) :
    ∃ x y : Γ(W.S, ⊤), algebraMap Γ(W.S, ⊤) W.S.functionField x =
      algebraMap Γ(W.S, ⊤) W.S.functionField y * f ∧
      algebraMap Γ(W.S, ⊤) W.S.functionField y ≠ 0 ∧
      ord P (algebraMap Γ(W.S, ⊤) W.S.functionField y) = 0 := by
  let U := (⊤ : W.S.Opens)
  let z : U := ⟨P.val,trivial⟩
  have hU : IsAffineOpen U := isAffineOpen_top _
  have := hU.isLocalization_stalk z
  let _ := TopCat.Presheaf.algebra_section_stalk W.S.presheaf z
  have := functionField_isScalarTower W.S U z
  have := primeStalkDVR hw P
  obtain ⟨s,hs⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg f).mpr hf
  let M := (hU.primeIdealOf z).asIdeal.primeCompl
  obtain ⟨⟨x,y⟩,he⟩ := IsLocalization.surj M s
  have hy := (hU.mem_basicOpen_iff_notMem_primeIdealOf z y.val).mpr y.property
  have hyn : y.val ≠ 0 := fun h => y.property (h ▸ Ideal.zero_mem _)
  refine ⟨x,y.val,?_,(map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr hyn,
    Scheme.ord_eq_zero_of_mem_basicOpen z hy⟩
  rw [IsScalarTower.algebraMap_apply Γ(W.S, ⊤) (W.S.presheaf.stalk P.val) W.S.functionField,
    IsScalarTower.algebraMap_apply Γ(W.S, ⊤) (W.S.presheaf.stalk P.val) W.S.functionField,
    ← hs, mul_comm, ← map_mul]
  exact congrArg _ he.symm

private lemma reg_mul {a : Modification X W} {D : Prime W} {f g : X.F}
    (hf : ∀ P : Prime W, 0 ≤ ord P (a.pull.symm f)) (hg : g ∈ Complement a D) :
    f*g ∈ Complement a D := by
  by_cases h : f*g = 0
  · exact Or.inl h
  have hnf := left_ne_zero_of_mul h
  have hng := right_ne_zero_of_mul h
  right
  intro P hP
  rw [map_mul,ord, Scheme.ord_mul ((map_ne_zero a.pull.symm).mpr hnf)
    ((map_ne_zero a.pull.symm).mpr hng)]
  exact add_nonneg (hf P) (hg.resolve_left hng P hP)

lemma clearingProjection [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hw : IsNormal W.S) (ha : IsAffine W.S) (a : Modification X W) (D : Prime W)
    (b : Projections X p n) :
    ∃ d : X.F, d ≠ 0 ∧ IsSection (0 : Divisor W) ⊤ 1 (a.pull.symm d) ∧
      ∀ f ∈ Complement a D, ∀ digits : List (Fin (p^n)),
        d^2 * digits.foldl (fun z i => b.coord i z) f ∈ Complement a D := by
  have := W.locallyFiniteType
  let R := Γ(W.S, ⊤)
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  have he : e.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso e).2
  have ht : W.toSpec.appTop.hom.FiniteType := by
    have h := W.toSpec.finiteType_appLE (isAffineOpen_top _) (V := W.toSpec ⁻¹ᵁ ⊤)
      (isAffineOpen_top _) le_rfl
    rw [Scheme.Hom.appLE_eq_app] at h
    exact h
  have := functionField_isFractionRing_of_isAffineOpen W.S ⊤ (isAffineOpen_top W.S)
  let g := algebraMap R W.S.functionField
  let c := fun i f => a.pull.symm (b.coord i (a.pull f))
  obtain ⟨d,hd,hd'⟩ := clearCoordinate (K := W.F) hp _ (ht.comp he) c
    (fun i f g => by simp [c,b.coord_add hp])
    (fun i f g => by simp [c,b.coord_mul_pow])
  let d' := a.pull (g d)
  have hd0 : d' ≠ 0 := (map_ne_zero a.pull).mpr ((map_ne_zero_iff _
    (IsFractionRing.injective _ _)).mpr hd)
  have hreg (y : R) (P : Prime W) : 0 ≤ ord P (g y) := by
    by_cases hy : y = 0
    · simp [hy,ord]
    exact Scheme.ord_algebraMap_section_nonneg (U := ⊤) ⟨P.val,trivial⟩ hy
  have hdreg (j : ℕ) (P : Prime W) : 0 ≤ ord P (a.pull.symm (d'^j)) := by
    unfold d'
    rw [map_pow, RingEquiv.symm_apply_apply, ← map_pow]
    exact hreg _ _
  have first (i : Fin (p^n)) (f : X.F) (hf : f ∈ Complement a D) :
      d' * b.coord i f ∈ Complement a D := by
    by_cases hc : b.coord i f = 0
    · exact Or.inl (by rw [hc,mul_zero])
    have hf' : f ≠ 0 := by
      intro heq
      have h0 := b.coord_mul_pow i 0 1
      simp [zero_pow hp.ne_zero] at h0
      exact hc (heq ▸ h0)
    right
    intro P hP
    obtain ⟨x,y,hxy,hy,hord⟩ := localRepresentative hw ha P (a.pull.symm f)
      (hf.resolve_left hf' P hP)
    have heq : (g y)^p * a.pull.symm f = g (y^(p-1)*x) := by
      rw [map_mul,map_pow,hxy,← mul_assoc,← pow_succ,Nat.sub_add_cancel hp.pos]
    obtain ⟨z,hz⟩ := hd' i (y^(p-1)*x)
    change g z = g d * a.pull.symm (b.coord i (a.pull (g (y^(p-1)*x)))) at hz
    rw [← heq, map_mul, map_pow, RingEquiv.apply_symm_apply, b.coord_mul_pow, map_mul,
      RingEquiv.symm_apply_apply, mul_left_comm, ← RingEquiv.symm_apply_apply a.pull (g d),
      ← map_mul a.pull.symm] at hz
    have hlow := hreg z P
    have hn' := (map_ne_zero a.pull.symm).mpr (mul_ne_zero hd0 hc)
    change g z = g y * a.pull.symm (d' * b.coord i f) at hz
    rw [hz,ord, Scheme.ord_mul hy hn', show Scheme.ord (g y) P.val = 0 from hord, zero_add] at hlow
    exact hlow
  refine ⟨d',hd0,Or.inr (fun P _ => by simpa [d'] using hreg d P),?_⟩
  have step (f : X.F) (hf : d'^2*f ∈ Complement a D) (i : Fin (p^n)) :
      d'^2 * b.coord i f ∈ Complement a D := by
    have hmul := reg_mul (hdreg (p-2)) hf
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hp.two_le] at hmul
    simpa [b.coord_mul_pow, pow_two, mul_assoc] using first i _ hmul
  have steps (digits : List (Fin (p^n))) (f : X.F) (hf : d'^2*f ∈ Complement a D) :
      d'^2 * digits.foldl (fun z i => b.coord i z) f ∈ Complement a D := by
    induction digits generalizing f with
    | nil => exact hf
    | cons i ds ih => exact ih _ (step _ hf i)
  exact fun f hf digits => steps digits f (reg_mul (hdreg 2) hf)

end BCHM.Graphs
end
end
