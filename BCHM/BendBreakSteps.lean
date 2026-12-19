module

public import BCHM.Types.BendBreak
public import BCHM.Session1.BBRestriction
import BCHM.Session2.Sections
import BCHM.Session1.BBSections
import BCHM.Session1.BBGeneration
import BCHM.Session1.BBObstruction
import BCHM.Session1.BBTangent
public import BCHM.Session1.BBMarks
public import BCHM.Session1.BBProdAll
public import BCHM.Session1.BBHits
public import BCHM.Session1.BBPointStep
import Mathlib.Tactic.FinCases
import StacksFrontier.RingTheory.Smooth.RegularLocalRing.SeparableResidueRegular
import Mathlib.FieldTheory.TranscendentalSeparable
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import BCHM.Session1.BBParameter
import BCHM.Session1.BBPair
import BCHM.Session1.PrincipalDegree
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.RingTheory.Nakayama
import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Fixed-bundle equation count for quantitative bend and break

A point in the parameter affine space is a tuple of global sections of a
single line bundle. Equations are the coefficients of the homogeneous
equations of the target after substitution. Minimal equations are tested by
linear functionals annihilating the product of the maximal ideal with the
equation ideal. Normal sections are described by local Jacobian lifts.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB

attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {C : Curve X} {H : Divisor X}
variable {n N h b m : ℕ}

abbrev Params (N h : ℕ) := Fin N × Fin h
abbrev Forms (N : ℕ) (k : Type u) [Field k] := MvPolynomial (Fin N) k
abbrev CoeffRing (N h : ℕ) (k : Type u) [Field k] := MvPolynomial (Params N h) k

def Homogeneous (f : Forms N k) : Prop :=
  ∃ d : ℕ, ∀ e ∈ f.support, e.sum (fun _ a => a) = d

def imageIdeal (s : Fin N → X.F) : Ideal (Forms N k) :=
  Ideal.span {f | Homogeneous f ∧ MvPolynomial.aeval s f = 0}

def specializeTuple (C : Curve X) (u : Fin h → C.T.F) (z : Params N h → k) :
    Fin N → C.T.F := fun i => ∑ j, z (i,j) • u j

structure FixedBundle (H : Divisor X) (C : Curve X) (N h b : ℕ) where
  s : Fin N → X.F
  embedding : Bounded.Embedding H s
  eqns : Fin b → Forms N k
  homogeneous : ∀ i, Homogeneous (eqns i)
  equations : Ideal.span (Set.range eqns) = imageIdeal s
  D : Divisor C.T
  pull : RestrictsCartier C.f H D
  basis : Fin h → C.T.F
  independent : LinearIndependent k basis
  span : (Submodule.span k (Set.range basis) : Set C.T.F) = Bounded.complete D 1
  z : Params N h → k
  generates : ∀ y : C.T.S, ∃ i, GeneratesAt D 1 (specializeTuple C basis z i) y
  restrict : ∃ i, GeneratesAt H 1 (s i) (C.f (genericPoint C.T.S)) ∧
    specializeTuple C basis z i ≠ 0 ∧ ∀ j, RestrictsFunction C.f
      (s j / s i) (specializeTuple C basis z j / specializeTuple C basis z i)

variable (P : FixedBundle H C N h b)

def FixedBundle.x : Fin N → C.T.F := specializeTuple C P.basis P.z

def FixedBundle.universal (i : Fin N) : MvPolynomial (Params N h) C.T.F :=
  ∑ j, MvPolynomial.C (P.basis j) * MvPolynomial.X (i,j)

def FixedBundle.substituted (l : Fin b) : MvPolynomial (Params N h) C.T.F :=
  MvPolynomial.eval₂
    (MvPolynomial.C.comp (algebraMap k C.T.F)) P.universal (P.eqns l)

def FixedBundle.scalar (l : Fin b) (μ : C.T.F →ₗ[k] k) : CoeffRing N h k :=
  ∑ e ∈ (P.substituted l).support,
    MvPolynomial.monomial e (μ ((P.substituted l).coeff e))

def FixedBundle.I : Ideal (CoeffRing N h k) :=
  Ideal.span {g | ∃ l μ, g = P.scalar l μ}

def FixedBundle.jac (l : Fin b) (i : Fin N) : C.T.F :=
  MvPolynomial.aeval P.x (MvPolynomial.pderiv i (P.eqns l))

/-- Sections of the pulled-back normal bundle expressed in the chosen
homogeneous equations. Local lifts are sections of D in each coordinate. -/
def FixedBundle.normalSections : Set (Fin b → C.T.F) :=
  {v | ∀ y : C.T.S, ∃ (t : C.T.F) (w : Fin N → C.T.F),
    LocalEquation P.D y t ∧
    (∀ i, t*w i ∈ Set.range (algebraMap (C.T.S.presheaf.stalk y) C.T.S.functionField)) ∧
    ∀ l, v l = ∑ i, P.jac l i * w i}

def FixedBundle.normalDimension : ℕ :=
  Module.finrank k (Submodule.span k P.normalSections)

def FixedBundle.obstruction (μ : CoeffRing N h k →ₗ[k] k) (l : Fin b) : C.T.F :=
  ∑ e ∈ (P.substituted l).support,
    μ (MvPolynomial.monomial e 1) • (P.substituted l).coeff e

def maxAt (z : Params N h → k) := RingHom.ker (MvPolynomial.eval z)

def LocalCount (I : Ideal (CoeffRing N h k)) (z : Params N h → k) (r : ℕ) : Prop :=
  ∃ (g : CoeffRing N h k) (f : Fin r → CoeffRing N h k), MvPolynomial.eval z g ≠ 0 ∧
    (∀ i, f i ∈ I) ∧ ∀ a ∈ I, g*a ∈ Ideal.span (Set.range f)

open Session1 in
private theorem pullCoordinates {Y : Variety k} (hx : IsNormal X.S)
    {f : Y.S ⟶ X.S} {D : Divisor Y} (hd : RestrictsCartier f H D)
    (s : Fin N → X.F) (hs : ∀ i, s i ≠ 0 ∧ IsSection H ⊤ 1 (s i))
    (gen : ∀ x : X.S, ∃ i, GeneratesAt H 1 (s i) x) :
    ∃ w : Fin N → Y.F, (∀ j, IsSection D ⊤ 1 (w j)) ∧
      (∀ y, ∃ j, GeneratesAt D 1 (w j) y) ∧
      ∃ i, GeneratesAt H 1 (s i) (f (genericPoint Y.S)) ∧ w i ≠ 0 ∧
        ∀ j, RestrictsFunction f (s j / s i) (w j / w i) := by
  obtain ⟨_, _, t, r, ⟨V, hv, ht, he⟩, hr, hd⟩ := hd
  have reg (j : Fin N) (x : X.S) (a : X.F) (ha : LocalEquation H x a) :
      ∃ u : X.S.presheaf.stalk x,
        algebraMap (X.S.presheaf.stalk x) X.S.functionField u = s j*a := by
    obtain ⟨U, hu, ha, he⟩ := ha
    apply germ_of_order_nonneg hx hu
    intro Q hQ
    have hb := (unroundedSectionTest H ⊤ 1 _ (hs j).1).mp (hs j).2 Q trivial
    rw [Nat.cast_one, one_mul, he Q hQ, ← Int.cast_add] at hb
    rw [ord, Scheme.ord_mul (hs j).1 ha]
    exact_mod_cast hb
  have unit (j : Fin N) (x : X.S) (a : X.F) (ha : LocalEquation H x a)
      (hg : GeneratesAt H 1 (s j) x) : ∃ u : X.S.presheaf.stalk x,
      IsUnit u ∧ algebraMap (X.S.presheaf.stalk x) X.S.functionField u = s j*a := by
    obtain ⟨U, hu, ha, he⟩ := ha
    obtain ⟨_, W, hw, hg⟩ := hg
    apply germ_unit_of_order_zero hx (V := U ⊓ W) ⟨hu, hw⟩ _ (mul_ne_zero (hs j).1 ha)
    intro Q hQ
    have hb := hg Q hQ.2
    rw [Nat.cast_one, one_mul, he Q hQ.1, ← Int.cast_add] at hb
    rw [ord, Scheme.ord_mul (hs j).1 ha]
    exact_mod_cast hb
  let η := genericPoint Y.S
  choose u hu using fun j => reg j (f η) t ⟨V, hv, ht, he⟩
  let w := fun j => f.stalkMap η (u j) / r
  have hw (j) : RestrictsFunction f (s j*t) (w j*r) :=
    ⟨u j, hu j, (div_mul_cancel₀ _ hr).symm⟩
  have hnon (j) (hg : GeneratesAt H 1 (s j) (f η)) : w j ≠ 0 := by
    obtain ⟨v, hv', hv⟩ := unit j _ t ⟨V, hv, ht, he⟩ hg
    have heq := FaithfulSMul.algebraMap_injective _ _ ((hu j).trans hv.symm)
    exact div_ne_zero (((heq.symm ▸ hv' : IsUnit (u j)).map (f.stalkMap η).hom).ne_zero) hr
  have hcalc (j) (hne : w j ≠ 0) (P : Prime Y) (a : X.F) (b : Y.F)
      (hb : RestrictsFunction f (a/t) b) (hb0 : b ≠ 0) (hd' : D P = (ord P (r*b) : ℝ))
      (v : X.S.presheaf.stalk (f P.val))
      (hv' : algebraMap _ X.S.functionField v = s j*a) :
      (ord P (w j) : ℝ) + 1 * D P =
        (ord P (algebraMap _ Y.S.functionField (f.stalkMap P.val v)) : ℝ) := by
    have hh := restrict_mul (hw j) hb
    rw [mul_assoc, mul_assoc, mul_div_cancel₀ _ ht] at hh
    have hg := restrict_germ f P.val v
    rw [hv'] at hg
    rw [restrict_unique hg hh, one_mul, hd', ord, ord, ord, Scheme.ord_mul hne (mul_ne_zero hr hb0),
      Int.cast_add]
  refine ⟨w, ?_, ?_, ?_⟩
  · intro j
    by_cases hz : w j = 0
    · exact Or.inl hz
    apply (unroundedSectionTest D ⊤ 1 _ hz).mpr
    intro P _
    obtain ⟨a, b, ha, hb, hb0, hd⟩ := hd P
    obtain ⟨v, hv'⟩ := reg j _ _ ha
    rw [Nat.cast_one, hcalc j hz P a b hb hb0 hd v hv']
    by_cases hv0 : f.stalkMap P.val v = 0
    · simp [hv0, ord]
    exact_mod_cast Scheme.ord_algebraMap_nonneg (x := P.val) hv0
  · intro y
    obtain ⟨j, hj⟩ := gen (f y)
    obtain ⟨_, U, hy, hu⟩ := hj
    have hy' : f η ∈ U := ((genericPoint_spec Y.S).specializes
      (Set.mem_univ y)).mem_open (f ⁻¹ᵁ U).isOpen hy
    have hn := hnon j ⟨(hs j).1, U, hy', hu⟩
    refine ⟨j, hn, f ⁻¹ᵁ U, hy, fun P hP => ?_⟩
    obtain ⟨a, b, ha, hb, hb0, hd⟩ := hd P
    obtain ⟨v, hv0, hv'⟩ := unit j _ _ ha ⟨(hs j).1, U, hP, hu⟩
    rw [Nat.cast_one, hcalc j hn P a b hb hb0 hd v hv', ord,
      Scheme.ord_algebraMap_eq_zero_of_isUnit (hv0.map (f.stalkMap P.val).hom), Int.cast_zero]
  · obtain ⟨i, hi⟩ := gen (f η)
    refine ⟨i, hi, hnon _ hi, fun j => ?_⟩
    obtain ⟨v, hv, hv'⟩ := unit i _ t ⟨V, hv, ht, he⟩ hi
    obtain ⟨a, rfl⟩ := hv
    have heq := FaithfulSMul.algebraMap_injective _ _ ((hu i).trans hv'.symm)
    refine ⟨u j * (↑(a⁻¹) : X.S.presheaf.stalk (f η)), ?_, ?_⟩
    · have ha : algebraMap _ X.S.functionField (↑(a⁻¹) : X.S.presheaf.stalk (f η)) =
          ((algebraMap _ X.S.functionField) (↑a : X.S.presheaf.stalk (f η)))⁻¹ :=
        (inv_eq_of_mul_eq_one_right (by rw [← map_mul, Units.mul_inv, map_one])).symm
      rw [map_mul, hu, ha, hv', ← div_eq_mul_inv, mul_div_mul_right _ _ ht]
    · change (f.stalkMap η).hom _ = _
      unfold w
      rw [map_mul, heq, div_div_div_cancel_right₀ hr, div_eq_mul_inv]
      exact congrArg _ (inv_eq_of_mul_eq_one_right (by rw [← map_mul, Units.mul_inv, map_one])).symm

-- @supports bb:equations
-- @proof bb:bundle | 8833 | hard
/-- A very ample embedding, finitely many homogeneous equations, and a basis
of sections of its pullback give a fixed-bundle presentation of the original
map with h equal to the dimension of the complete space of sections. -/
theorem presentBundle [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (C : Curve X) (ha : NV.VeryAmple H) :
    ∃ (N h b : ℕ) (P : FixedBundle H C N h b), h = hZero P.D ∧
      sumDegree P.D = degree C H ∧ ∃ i, P.z i ≠ 0 := by
  obtain ⟨hH, N, s, hs, gen, cov⟩ := ha
  obtain ⟨D, hd⟩ := Session1.restrictCartier_exists hx C.f hH
  obtain ⟨w, hw, hwg, i, hi, hi0, hi'⟩ :=
    pullCoordinates hx hd s hs gen
  let W := sectionSpace C.normal D
  have : Module.Finite k W := sectionFinite C.normal C.proper C.dim D
  let h := Module.finrank k W
  let B := Module.finBasis k W
  let u : Fin h → C.T.F := W.subtype ∘ B
  let z : Params N h → k := fun p => B.repr ⟨w p.1, hw p.1⟩ p.2
  have hspec (j : Fin N) : specializeTuple C u z j = w j := by
    have hh := congrArg W.subtype (B.sum_repr ⟨w j, hw j⟩)
    rw [map_sum] at hh
    simp only [map_smul] at hh
    exact hh
  have hspan : Submodule.span k (Set.range u) = W := by
    rw [show u = W.subtype ∘ B from rfl, Set.range_comp, ← Submodule.map_span, B.span_eq,
      Submodule.map_subtype_top]
  let T := {f : Forms N k | Homogeneous f ∧ MvPolynomial.aeval s f = 0}
  obtain ⟨S, hS, hEq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := Forms N k) T).mp (imageIdeal s).fg_of_isNoetherianRing
  let f := fun j => (S.equivFin.symm j).val
  have hf : Set.range f = (S : Set (Forms N k)) := by
    ext a
    constructor
    · rintro ⟨j, rfl⟩
      exact (S.equivFin.symm j).property
    · intro ha
      exact ⟨S.equivFin ⟨a, ha⟩, by simp [f]⟩
  refine ⟨N, h, S.card,
    { s := s, embedding := ⟨hH, hs, gen, cov⟩
      eqns := f
      homogeneous := fun j => (hS (S.equivFin.symm j).property).1
      equations := by rw [hf]; exact hEq.symm
      D := D, pull := hd, basis := u
      independent := B.linearIndependent.map' W.subtype W.ker_subtype
      span := congrArg SetLike.coe hspan
      z := z
      generates := fun y => by simpa only [hspec] using hwg y
      restrict := ⟨i, hi, by rwa [hspec], fun j => by rw [hspec, hspec]; exact hi' j⟩ },
    ?_, ?_, ?_⟩
  · change h = Module.finrank k (Submodule.span k (W : Set C.T.F))
    rw [Submodule.span_eq]
  · exact ((degreeRestriction C H (Session1.realCartier hH) hx).2 D
      ⟨1, fun _ => 1, fun _ => H, fun _ => D, fun _ => hd, by simp, by simp⟩).symm
  · change ∃ j, z j ≠ 0
    by_contra! he
    exact hi0 (by rw [← hspec]; simp [specializeTuple, he])

/-- Scalar equations commute with evaluation at a coefficient tuple. -/
private theorem evalScalar (l : Fin b) (z : Params N h → k) (μ : C.T.F →ₗ[k] k) :
    MvPolynomial.eval z (P.scalar l μ) =
      μ (MvPolynomial.aeval (specializeTuple C P.basis z) (P.eqns l)) := by
  let z' := algebraMap k C.T.F ∘ z
  have he : MvPolynomial.eval z' (P.substituted l) =
      MvPolynomial.aeval (specializeTuple C P.basis z) (P.eqns l) := by
    rw [FixedBundle.substituted, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
    have hc : (MvPolynomial.eval z').comp (MvPolynomial.C.comp (algebraMap k C.T.F)) =
        algebraMap k C.T.F := by ext; simp
    have ht : MvPolynomial.eval z' ∘ P.universal = specializeTuple C P.basis z := by
      ext i
      simp [FixedBundle.universal, specializeTuple, z', Algebra.smul_def, mul_comm]
    rw [hc, ht]
  rw [← he, FixedBundle.scalar, map_sum, MvPolynomial.eval_eq, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.eval_monomial, mul_comm, mul_comm ((P.substituted l).coeff e)]
  simp only [Finsupp.prod, z', Function.comp_apply, ← map_pow, ← map_prod,
    ← Algebra.smul_def, map_smul, smul_eq_mul]

private theorem evalHomogeneous {L : Type u} [Field L] [Algebra k L]
    {d : ℕ} {f : Forms N k} (hf : ∀ e ∈ f.support, e.sum (fun _ a => a) = d)
    (u : L) (y : Fin N → L) :
    MvPolynomial.aeval (u • y) f = u^d * MvPolynomial.aeval y f := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [show (∑ i ∈ e.support, e i) = d from hf e he, mul_left_comm]

/-- A polynomial identity regular at the generic image restricts along the curve. -/
private theorem restrictPolynomial (C : Curve X) (s : Fin N → X.F) (x : Fin N → C.T.F)
    (h : ∀ j, RestrictsFunction C.f (s j) (x j))
    (f : Forms N k) (he : MvPolynomial.aeval s f = 0) :
    MvPolynomial.aeval x f = 0 := by
  let η := genericPoint C.T.S
  let R := X.S.presheaf.stalk (C.f η)
  let ι := algebraMap R X.S.functionField
  let ρ := (C.f.stalkMap η).hom
  let σ := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop ≫
    X.S.presheaf.germ ⊤ (C.f η) trivial).hom
  have hi : ι.comp σ = algebraMap k X.F := by
    ext a
    exact X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _
  have hr : ρ.comp σ = algebraMap k C.T.F := by
    ext a
    let t := (Scheme.ΓSpecIso (CommRingCat.of k)).inv a
    change C.f.stalkMap η (X.S.presheaf.germ ⊤ (C.f η) trivial (X.toSpec.appTop t)) =
      C.T.S.germToFunctionField ⊤ (C.T.toSpec.appTop t)
    refine (C.f.germ_stalkMap_apply ⊤ η (Opens.mem_top _) (X.toSpec.appTop t)).trans ?_
    rw [← C.overK, Scheme.Hom.comp_appTop]
    rfl
  choose y hy hy' using h
  have hzero : MvPolynomial.eval₂ σ y f = 0 := by
    apply IsFractionRing.injective R X.S.functionField
    change ι _ = ι _
    rw [map_zero, MvPolynomial.eval₂_comp_left, hi,
      show ι ∘ y = s from funext hy]
    exact he
  have h' := congrArg ρ hzero
  rw [map_zero, MvPolynomial.eval₂_comp_left, hr,
    show ρ ∘ y = x from funext hy'] at h'
  exact h'

-- @supports bb:equations bb:localCount
-- @proof bb:substitution | 8833 | standard
/-- The central tuple satisfies the substituted equations. Vanishing of
the scalar coefficient ideal at any other tuple is equivalent to vanishing
of every homogeneous equation after substitution in the function field. -/
theorem substitutedEquations :
    P.I ≤ maxAt P.z ∧ ∀ z : Params N h → k,
      P.I ≤ maxAt z ↔ ∀ l, MvPolynomial.aeval (specializeTuple C P.basis z) (P.eqns l) = 0 := by
  have iff' (z : Params N h → k) : P.I ≤ maxAt z ↔
      ∀ l, MvPolynomial.aeval (specializeTuple C P.basis z) (P.eqns l) = 0 := by
    rw [FixedBundle.I, Ideal.span_le]
    constructor
    · intro hs l
      apply (Module.forall_dual_apply_eq_zero_iff k _).mp
      intro μ
      rw [← evalScalar P l z μ]
      exact RingHom.mem_ker.mp (hs (show P.scalar l μ ∈ {g | ∃ l μ, g = P.scalar l μ} from
        ⟨l, μ, rfl⟩))
    · rintro hs f ⟨l, μ, rfl⟩
      rw [SetLike.mem_coe, maxAt, RingHom.mem_ker, evalScalar, hs, map_zero]
  refine ⟨(iff' _).mpr ?_, iff'⟩
  intro l
  have he : MvPolynomial.aeval P.s (P.eqns l) = 0 := by
    have h : imageIdeal P.s ≤ RingHom.ker (MvPolynomial.aeval P.s).toRingHom :=
      Ideal.span_le.mpr fun _ hf => RingHom.mem_ker.mpr hf.2
    rw [← P.equations] at h
    exact RingHom.mem_ker.mp (h (Ideal.subset_span (Set.mem_range_self l)))
  obtain ⟨i, hi, hxi, hres⟩ := P.restrict
  obtain ⟨d, hh⟩ := P.homogeneous l
  have hz : MvPolynomial.aeval ((P.s i)⁻¹ • P.s) (P.eqns l) = 0 := by
    rw [evalHomogeneous hh, he, mul_zero]
  have h := restrictPolynomial C ((P.s i)⁻¹ • P.s) ((P.x i)⁻¹ • P.x)
    (fun j => by simpa [FixedBundle.x, div_eq_inv_mul] using hres j) (P.eqns l) hz
  rw [evalHomogeneous hh] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero d (inv_ne_zero hxi))

-- @supports bb:localCount
-- @proof bb:syzygies | 8833 | research
set_option maxHeartbeats 1200000 in
/-- A functional killing the maximal ideal times the equations yields a
normal section. The local Jacobian lifts use smoothness of the target at
every point of the image of the original curve. -/
theorem normalObstruction [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hs : ∀ y, IsRegularLocalRing (X.S.presheaf.stalk (C.f y)))
    (μ : CoeffRing N h k →ₗ[k] k) (hm : ∀ f ∈ maxAt P.z * P.I, μ f = 0) :
    P.obstruction μ ∈ P.normalSections := by
  intro y
  obtain ⟨l,hl,W,hW,he⟩ := P.generates y
  change P.x l ≠ 0 at hl
  let A := C.T.S.presheaf.stalk y
  let α := ((Scheme.ΓSpecIso (.of k)).inv ≫ C.T.toSpec.appTop ≫
    C.T.S.presheaf.germ ⊤ y trivial).hom
  let := α.toAlgebra
  let ι : A →ₐ[k] C.T.F :=
    { algebraMap A C.T.S.functionField with
      commutes' := fun c => C.T.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _ }
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  have hB (j : Fin h) : IsSection P.D ⊤ 1 (P.basis j) := by
    change P.basis j ∈ Bounded.complete P.D 1
    rw [← P.span]
    exact Submodule.subset_span (Set.mem_range_self j)
  have hg (j : Fin h) : ∃ b : A, ι b = P.basis j / P.x l := by
    by_cases h : P.basis j = 0
    · exact ⟨0,by simp [h]⟩
    exact Session1.germ_of_order_nonneg C.normal hW _
      (fun Q hQ => ratioOrder hl h (hB j) Q (he Q hQ))
  choose b hb using hg
  let v (i : Fin N) : MvPolynomial (Params N h) A :=
    ∑ j, MvPolynomial.C (b j) * MvPolynomial.X (i,j)
  have hv (j : Fin N) : MvPolynomial.map ι.toRingHom (v j) =
      MvPolynomial.C ((P.x l)⁻¹) * P.universal j := by
    unfold v FixedBundle.universal
    rw [map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul,MvPolynomial.map_C,MvPolynomial.map_X,← mul_assoc,← map_mul]
    change MvPolynomial.C (ι (b r)) * _ = _
    rw [hb,div_eq_inv_mul]
  have hU (j : Fin N) : MvPolynomial.eval (algebraMap k C.T.F ∘ P.z) (P.universal j) =
      P.x j := by
    simp [FixedBundle.universal,FixedBundle.x,specializeTuple,Algebra.smul_def,mul_comm]
  let x := C.f y
  obtain ⟨i,hi⟩ := P.embedding.2.2.1 x
  obtain ⟨U,hne,haf,hgen,hcoord⟩ := P.embedding.2.2.2 i
  let z : U := ⟨x,(hgen x).mpr hi⟩
  let R := Γ(X.S,U)
  let τ := ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appLE ⊤ U (by simp)).hom
  let := τ.toAlgebra
  let s : R →ₐ[k] X.F :=
    { (X.S.germToFunctionField U).hom with
      commutes' := fun c => by
        change (X.S.germToFunctionField U).hom (algebraMap k Γ(X.S,U) c) = _
        exact TopCat.Presheaf.germ_res_apply _ _ _ _ _ }
  have hs' : Function.Injective s := X.S.germToFunctionField_injective U
  obtain ⟨w,hw,hws⟩ := chartCoordinates (s := P.s) i U hcoord
  have hsi := (P.embedding.2.1 i).1
  have hwi : w i = 1 := by
    apply hs'
    rw [map_one]
    exact (hw i).trans (div_self hsi)
  let R' := X.S.presheaf.stalk x
  let γ := (X.S.presheaf.germ U x z.property).hom
  let f := (C.f.stalkMap y).hom
  have hγ (a : R) : RestrictsFunction C.f (s a) (ι (f (γ a))) := by
    have hh := Session1.restrict_germ C.f y (γ a)
    rw [X.S.algebraMap_germ_eq_germToFunctionField z.property] at hh
    exact hh

  have hlin (c : k) : f (γ (τ c)) = α c := by
    have hres : RestrictsFunction C.f (algebraMap k X.F c) (algebraMap k C.T.F c) := by
      let η := genericPoint C.T.S
      let t := (Scheme.ΓSpecIso (.of k)).inv c
      refine ⟨X.S.presheaf.germ ⊤ (C.f η) trivial (X.toSpec.appTop t),
        X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _,?_⟩
      refine (C.f.germ_stalkMap_apply ⊤ η (Opens.mem_top _) (X.toSpec.appTop t)).trans ?_
      change _ = C.T.S.germToFunctionField ⊤ (C.T.toSpec.appTop t)
      rw [← C.overK,Scheme.Hom.comp_appTop]
      rfl
    have htc := hγ (τ c)
    rw [show s (τ c) = _ from s.commutes c] at htc
    exact hinj ((Session1.restrict_unique htc hres).trans (ι.commutes c).symm)
  let g : R →ₐ[k] A := { f.comp γ with commutes' := hlin }
  have hw' (j : Fin N) : P.x j = ι (g (w j)) * P.x i := by
    obtain ⟨a,ha,ha',hres⟩ := P.restrict
    have ht := Session1.restrict_mul (hγ (w j)) (hres i)
    rw [show s (w j) = _ from hw j,div_mul_div_cancel₀ hsi] at ht
    have eq := Session1.restrict_unique (hres j) ht
    rw [← mul_div_assoc] at eq
    exact (div_left_inj₀ ha').mp eq
  let := X.S.presheaf.algebra_section_stalk z
  have := haf.isLocalization_stalk z
  let p := (haf.primeIdealOf z).asIdeal
  have : Algebra.FiniteType k R := Algebra.FiniteType.of_surjective _ hws
  have : Algebra.IsSmoothAt k p :=
    (Algebra.isSmoothAt_iff_isRegularLocalRing p R').mpr (hs y)
  have hg' (a : p.primeCompl) : IsUnit (g a) := (IsLocalization.map_units R' a).map f
  have hzero (q : Forms N k) (hq : Homogeneous q) : MvPolynomial.aeval w q = 0 ↔
      MvPolynomial.aeval P.s q = 0 := by
    obtain ⟨d,hd⟩ := hq
    rw [← hs'.eq_iff,map_zero,transportEval]
    have hh : s ∘ w = (P.s i)⁻¹ • P.s := by
      funext j
      rw [Function.comp_apply,show s (w j) = _ from hw j,div_eq_inv_mul]
      rfl
    rw [hh,scaleEquation hd,mul_eq_zero]
    simp [hsi]
  have hker : imageIdeal P.s ≤ (scalarIdeal P.I).comap
      (MvPolynomial.aeval (R := k) P.universal).toRingHom := by
    rw [← P.equations,Ideal.span_le]
    rintro _ ⟨j,rfl⟩
    intro ν
    exact Ideal.subset_span ⟨j,ν,rfl⟩
  have hI (q : Forms N k) (hq : Homogeneous q) (h : MvPolynomial.aeval w q = 0) :
      MvPolynomial.aeval P.universal q ∈ scalarIdeal P.I :=
    hker (Ideal.subset_span ⟨hq,(hzero q hq).mp h⟩)
  obtain ⟨t,ht,ht'⟩ := obstructionCoefficients P.z P.I (substitutedEquations P).1 μ hm
    ι hinj p w hws i l hwi g hg' P.x hl hw' v P.universal hv hU hI
  refine ⟨(P.x l)⁻¹,fun j => P.x l*t j,?_,?_,?_⟩
  · refine ⟨W,hW,inv_ne_zero hl,fun Q hQ => ?_⟩
    have h := he Q hQ
    rw [Nat.cast_one,one_mul] at h
    rw [ord,Scheme.ord_inv,Int.cast_neg]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm];exact h)
  · intro j
    rw [inv_mul_cancel_left₀ hl]
    exact ht j
  intro j
  have hh : imageIdeal P.s ≤ RingHom.ker (MvPolynomial.aeval P.s).toRingHom :=
    Ideal.span_le.mpr fun _ h => RingHom.mem_ker.mpr h.2
  rw [← P.equations] at hh
  exact ht' (P.eqns j) (P.homogeneous j)
    ((hzero _ (P.homogeneous j)).mpr (RingHom.mem_ker.mp (hh (Ideal.subset_span (Set.mem_range_self j)))))

-- @supports bb:localCount
-- @proof bb:injective | 8833 | standard
/-- If all obstruction coordinates vanish, the functional annihilates the
whole equation ideal. Hence the dual of the local minimal equation space
injects into the space of normal sections. -/
theorem detectEquations (μ : CoeffRing N h k →ₗ[k] k)
    (hm : ∀ f ∈ maxAt P.z * P.I, μ f = 0)
    (hz : P.obstruction μ = 0) : ∀ f ∈ P.I, μ f = 0 := by
  have hs (l : Fin b) (ν : C.T.F →ₗ[k] k) : μ (P.scalar l ν) = 0 := by
    have hh : ν (P.obstruction μ l) = 0 := by rw [hz, Pi.zero_apply, map_zero]
    unfold FixedBundle.obstruction at hh
    rw [map_sum] at hh
    unfold FixedBundle.scalar
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) hh
    intro e _
    have hmono (c : k) : MvPolynomial.monomial e c =
        c • (MvPolynomial.monomial e 1 : CoeffRing N h k) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmono, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  intro f hf
  unfold FixedBundle.I at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, ν, rfl⟩ := hx
    exact hs l ν
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, zero_add]
  | smul a x hx ih =>
    let c := MvPolynomial.eval P.z a
    have h : a - MvPolynomial.C c ∈ maxAt P.z := by
      rw [maxAt, RingHom.mem_ker, map_sub, MvPolynomial.eval_C, sub_self]
    have he := hm _ (Ideal.mul_mem_mul h (show x ∈ P.I from hx))
    rw [sub_mul, map_sub, ← MvPolynomial.smul_eq_C_mul, map_smul, ih, smul_zero, sub_zero] at he
    exact he

-- @supports bb:localCount
-- @proof bb:nakayama | 8833 | hard
/-- If any r+1 functionals annihilating the maximal ideal times I become
dependent on I, then r polynomials generate I in a neighbourhood of z. -/
theorem countByDual (z : Params N h → k) (I : Ideal (CoeffRing N h k)) (r : ℕ)
    (hi : I ≤ maxAt z)
    (hd : ∀ μ : Fin (r+1) → CoeffRing N h k →ₗ[k] k,
      (∀ i, ∀ f ∈ maxAt z * I, μ i f = 0) →
      ∃ c : Fin (r+1) → k, c ≠ 0 ∧ ∀ f ∈ I, ∑ i, c i * μ i f = 0) :
    LocalCount I z r := by
  let M := (maxAt z * I).restrictScalars k
  let V := (I.restrictScalars k).map M.mkQ
  let ι := Module.Free.ChooseBasisIndex k V
  let v : Module.Basis ι k V := Module.Free.chooseBasis k V
  have hlift (i : ι) : ∃ a ∈ I, M.mkQ a = (v i).val := (v i).property
  choose a ha he using hlift
  have hno (e : Fin (r+1) ↪ ι) : False := by
    choose f hf using fun i => (v.coord (e i)).exists_extend
    let μ := fun i => (f i).comp M.mkQ
    have hμ (i : Fin (r+1)) (g : CoeffRing N h k) (hg : g ∈ maxAt z * I) :
        μ i g = 0 := by
      rw [show μ i g = f i (M.mkQ g) from rfl, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero M).mpr hg, map_zero]
    obtain ⟨c, hc, hsum⟩ := hd μ hμ
    apply hc
    ext j
    have heval (i : Fin (r+1)) : μ i (a (e j)) = if j = i then 1 else 0 := by
      change f i (M.mkQ _) = _
      rw [he, ← V.subtype_apply, ← LinearMap.comp_apply, hf, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply]
      simp
    simpa [heval] using hsum _ (ha (e j))
  have : Finite ι := by
    by_contra! hi
    exact hno ((Fin.valEmbedding (n := r+1)).trans (Infinite.natEmbedding ι))
  let := Fintype.ofFinite ι
  have hb : Fintype.card ι ≤ r := by
    by_contra! h
    exact hno (Function.Embedding.nonempty_of_card_le (by simpa using h)).some
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin r) by simpa)
  let b : Fin r → CoeffRing N h k := Function.extend e a 0
  have hb' (j : Fin r) : b j ∈ I := by
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h
      rw [show b (e i) = a i from e.injective.extend_apply a 0 i]
      exact ha i
    · rw [show b j = 0 from Function.extend_apply' a (fun _ : Fin r => 0) j h]
      exact I.zero_mem
  let J := Ideal.span (Set.range b)
  have hspan : V ≤ (J.restrictScalars k).map M.mkQ := by
    intro x hx
    let y : V := ⟨x, hx⟩
    have htop : y ∈ Submodule.span k (Set.range v) := by rw [v.span_eq]; exact Submodule.mem_top
    have hsub : Submodule.span k (Set.range v) ≤
        ((J.restrictScalars k).map M.mkQ).comap V.subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      refine ⟨a i, ?_, he i⟩
      exact Ideal.subset_span ⟨e i, e.injective.extend_apply a 0 i⟩
    exact hsub htop
  have hle : I ≤ J ⊔ maxAt z • I := by
    intro x hx
    obtain ⟨y, hy, he⟩ := hspan (show M.mkQ x ∈ V from ⟨x, hx, rfl⟩)
    exact Submodule.mem_sup.mpr ⟨y, hy, x-y, (Submodule.Quotient.eq M).mp he.symm,
      add_sub_cancel _ _⟩
  obtain ⟨g, hg, hmul⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    I.fg_of_isNoetherianRing le_rfl hle
  refine ⟨g, b, ?_, hb', fun x hx => hmul (Submodule.smul_mem_pointwise_smul x g I hx)⟩
  rw [maxAt, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hg
  exact hg.trans_ne one_ne_zero

/-- The local Jacobian lifts have a common pole bound because there are
only finitely many entries in the Jacobian. -/
private theorem finiteNormal [IsAlgClosed k] : Module.Finite k (Submodule.span k P.normalSections) := by
  have pole (f : C.T.F) : ∃ A : Divisor C.T, ∀ Q, -(ord Q f : ℝ) ≤ A Q := by
    by_cases h : f = 0
    · exact ⟨0, fun Q => by simp [h, ord]⟩
    obtain ⟨A, ha, _⟩ := principalExists f h
    exact ⟨-A, fun Q => by simp [ha.2]⟩
  choose B hb using fun u : Fin b × Fin N => pole (P.jac u.1 u.2)
  obtain ⟨A, hA⟩ := (Set.finite_range B).bddAbove
  let W := sectionSpace C.normal (A + P.D)
  have : Module.Finite k W := sectionFinite C.normal C.proper C.dim _
  have hv (v) (h : v ∈ P.normalSections) (l : Fin b) : v l ∈ W := by
    by_cases hz : v l = 0
    · rw [hz]; exact zero_mem _
    apply (unroundedSectionTest (A+P.D) ⊤ 1 _ hz).mpr
    intro Q _
    obtain ⟨t, w, ⟨U, hU, ht, ht'⟩, hw, hsum⟩ := h Q.val
    have hterm (i : Fin N) (hi : P.jac l i * w i ≠ 0) :
        0 ≤ (ord Q (P.jac l i * w i) : ℝ) + (A + P.D) Q := by
      obtain ⟨a, ha⟩ := hw i
      have hwi := right_ne_zero_of_mul hi
      have ha0 : a ≠ 0 := fun h => mul_ne_zero ht hwi (by rw [← ha, h, map_zero])
      have he := Scheme.ord_algebraMap_nonneg (x := Q.val) ha0
      rw [ha, Scheme.ord_mul ht hwi] at he
      have hJ := (hb (l, i) Q).trans (hA (Set.mem_range_self (l,i)) Q)
      rw [Finsupp.add_apply, ht' _ hU, ord, Scheme.ord_mul (left_ne_zero_of_mul hi) hwi, Int.cast_add]
      change -(ord Q (P.jac l i) : ℝ) ≤ A Q at hJ
      unfold ord at *
      linarith [show (0 : ℝ) ≤ (Scheme.ord t Q.val : ℝ) + Scheme.ord (w i) Q.val
        by exact_mod_cast he]
    have hsum' (S : Finset (Fin N)) : (∑ i ∈ S, P.jac l i * w i) ≠ 0 →
        0 ≤ (ord Q (∑ i ∈ S, P.jac l i * w i) : ℝ) + (A+P.D) Q := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S hi ih =>
        rw [Finset.sum_insert hi]
        by_cases h0 : P.jac l i * w i = 0
        · rwa [h0, zero_add]
        by_cases h1 : ∑ j ∈ S, P.jac l j * w j = 0
        · rw [h1, add_zero]; exact hterm _
        intro hne
        have := Comparison.primeDVR C.normal Q
        have hmin := Scheme.ord_add (x := Q.val) hne
        have hlo := (le_min (neg_le_iff_add_nonneg.mpr (hterm i h0))
          (neg_le_iff_add_nonneg.mpr (ih h1)))
        apply neg_le_iff_add_nonneg.mp
        exact hlo.trans (by exact_mod_cast hmin)
    rw [Nat.cast_one, one_mul, hsum l]
    exact hsum' _ ((hsum l).symm ▸ hz)
  let V := Submodule.span k P.normalSections
  have hle (l : Fin b) : V ≤ W.comap (LinearMap.proj l) :=
    Submodule.span_le.mpr fun v h => hv v h l
  let φ : V →ₗ[k] (Fin b → W) :=
    { toFun := fun v l => ⟨v.val l, hle l v.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective φ fun _ _ h =>
    Subtype.ext (funext fun l => congrArg Subtype.val (congrFun h l))

-- @supports bb:equations
-- @proof bb:localCount | 8833 | hard
/-- The homogeneous target equations require at most the dimension of
the normal section space many local scalar equations at the original map. -/
theorem countLocalEquations [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hs : ∀ y, IsRegularLocalRing (X.S.presheaf.stalk (C.f y))) :
    LocalCount P.I P.z P.normalDimension := by
  apply countByDual _ _ _ (substitutedEquations P).1
  intro μ hm
  let V := Submodule.span k P.normalSections
  have : Module.Finite k V := finiteNormal P
  let v : Fin (P.normalDimension+1) → V := fun i =>
    ⟨_, Submodule.subset_span (normalObstruction P hx hp hs (μ i) (hm i))⟩
  have hn : ¬ LinearIndependent k v := by
    intro h
    have hle := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    exact not_le_of_gt (Nat.lt_succ_self P.normalDimension) hle
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  let ν := ∑ j, c j • μ j
  refine ⟨c, fun h => hi (congrFun h i), ?_⟩
  have hν (a) (ha : a ∈ maxAt P.z * P.I) : ν a = 0 := by
    simp [ν, LinearMap.sum_apply, fun j => hm j a ha]
  have hz : P.obstruction ν = 0 := by
    ext l
    have hh := congrArg V.subtype hc
    rw [map_sum, map_zero] at hh
    simp only [map_smul, Submodule.subtype_apply] at hh
    have h' := congrFun hh l
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, v,
      FixedBundle.obstruction, Finset.smul_sum, smul_smul] at h'
    simp only [FixedBundle.obstruction, ν, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, Finset.sum_smul, Pi.zero_apply]
    rw [Finset.sum_comm]
    exact h'
  intro a ha
  simpa [ν, LinearMap.sum_apply] using detectEquations P ν hν hz a ha

section
open Session1 MvPolynomial KaehlerDifferential

private theorem genericCone {i : Fin N} (hi : GeneratesAt H 1 (P.s i) (C.f (genericPoint C.T.S)))
    (hxi : P.x i ≠ 0)
    (hres : ∀ l, RestrictsFunction C.f (P.s l / P.s i) (P.x l / P.x i))
    (s : Fin n → X.S.presheaf.stalk (C.f (genericPoint C.T.S)))
    (e : letI := X.stalkScalars (C.f (genericPoint C.T.S))
         Module.Basis (Fin n) (X.S.presheaf.stalk (C.f (genericPoint C.T.S)))
           (KaehlerDifferential k (X.S.presheaf.stalk (C.f (genericPoint C.T.S)))))
    (he : letI := X.stalkScalars (C.f (genericPoint C.T.S)); ∀ l, e l = D k _ (s l)) :
    letI := X.stalkScalars (C.f (genericPoint C.T.S))
    let A := (Matrix.of P.jac).mulVecLin
    ∃ z : Fin N → X.S.presheaf.stalk (C.f (genericPoint C.T.S)),
      (∀ j, algebraMap _ X.S.functionField (z j) = P.s j / P.s i) ∧
      (∀ j, P.x j = chartStalk C (z j) * P.x i) ∧
      let g := coneCoordinates P.x i ((differentialMatrix e z).map (chartStalk C).toRingHom)
      Function.Injective g ∧ (∀ u, A (g u) = 0) ∧ (∀ v, A v = 0 → ∃ u, g u = v) := by
  let x := C.f (genericPoint C.T.S)
  obtain ⟨U,hne,haf,hgen,hcoord⟩ := P.embedding.2.2.2 i
  let y : U := ⟨x,(hgen x).mpr hi⟩
  let R := Γ(X.S,U)
  let τ := ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appLE ⊤ U (by simp)).hom
  let := τ.toAlgebra
  let ι : R →ₐ[k] X.F :=
    { (X.S.germToFunctionField U).hom with
      commutes' := fun c => by
        change (X.S.germToFunctionField U).hom (algebraMap k Γ(X.S,U) c) = _
        exact TopCat.Presheaf.germ_res_apply _ _ _ _ _ }
  have hinj : Function.Injective ι := X.S.germToFunctionField_injective U
  obtain ⟨w,hw,hws⟩ := chartCoordinates (s := P.s) i U hcoord
  have hsi := (P.embedding.2.1 i).1
  have hwi : w i = 1 := hinj (by rw [map_one];exact (hw i).trans (div_self hsi))
  let S := X.S.presheaf.stalk x
  letI := X.stalkScalars x
  letI := X.S.presheaf.algebra_section_stalk y
  haveI := haf.isLocalization_stalk y
  haveI : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun c => by
    change (algebraMap k S) c = X.S.presheaf.germ U x y.property (algebraMap k R c)
    symm
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  let z := fun j => algebraMap R S (w j)
  have hz (j) : algebraMap S X.S.functionField (z j) = P.s j / P.s i :=
    (X.S.algebraMap_germ_eq_germToFunctionField y.property _).trans (hw j)
  have hx (j) : P.x j = chartStalk C (z j) * P.x i :=
    (div_eq_iff hxi).mp (restrict_unique (hres j) ⟨z j,hz j,rfl⟩)
  obtain ⟨hin,hn,he'⟩ := coneChart (haf.primeIdealOf y).asIdeal w hws i hwi
    (chartStalk C) P.x hxi hx e s he
  have hzero (q : Forms N k) (hq : Homogeneous q) : aeval w q = 0 ↔ aeval P.s q = 0 := by
    obtain ⟨d,hd⟩ := hq
    rw [← hinj.eq_iff,map_zero,transportEval]
    have hh : ι ∘ w = (P.s i)⁻¹ • P.s := by
      funext j
      rw [Function.comp_apply,show ι (w j) = _ from hw j,div_eq_inv_mul]
      rfl
    rw [hh,scaleEquation hd,mul_eq_zero]
    simp [hsi]
  refine ⟨z,hz,hx,hin,?_,?_⟩
  · have hh : imageIdeal P.s ≤ RingHom.ker (aeval (R := k) P.s).toRingHom :=
      Ideal.span_le.mpr fun _ h => RingHom.mem_ker.mpr h.2
    rw [← P.equations] at hh
    intro u
    funext l
    have hv := hn u (P.eqns l) (P.homogeneous l)
      ((hzero _ (P.homogeneous l)).mpr (RingHom.mem_ker.mp (hh (Ideal.subset_span (Set.mem_range_self l)))))
    exact ((jacobianCriterion _ _ _).mp hv).2
  · intro v hv
    let φ := aeval (R := k) (fun j => dualPair (P.x j) (v j))
    have hφ : imageIdeal P.s ≤ RingHom.ker φ.toRingHom := by
      rw [← P.equations,Ideal.span_le]
      rintro _ ⟨l,rfl⟩
      exact RingHom.mem_ker.mpr ((jacobianCriterion P.x v (P.eqns l)).mpr
        ⟨((substitutedEquations P).2 P.z).mp (substitutedEquations P).1 l,congrFun hv l⟩)
    exact he' v (fun q hq h => RingHom.mem_ker.mp (hφ
      (Ideal.subset_span ⟨hq,(hzero q hq).mp h⟩)))

end

private theorem imageChart (y : C.T.S) : ∃ j : Fin N, P.x j ≠ 0 ∧
    ∃ w : Fin N → X.S.presheaf.stalk (C.f y),
      ∀ l, algebraMap _ X.S.functionField (w l) = P.s l / P.s j := by
  obtain ⟨j,hj⟩ := P.embedding.2.2.1 (C.f y)
  obtain ⟨U,hne,haf,hgen,hcoord⟩ := P.embedding.2.2.2 j
  have hv := (hgen _).mpr hj
  obtain ⟨z,hz,_⟩ := chartCoordinates (s := P.s) j U hcoord
  let w := fun l => X.S.presheaf.germ U _ hv (z l)
  have hw (l) : algebraMap _ X.S.functionField (w l) = P.s l / P.s j :=
    (X.S.algebraMap_germ_eq_germToFunctionField hv _).trans (hz l)
  refine ⟨j,?_,w,hw⟩
  obtain ⟨i,_,hi,hres⟩ := P.restrict
  have h := Session1.restrict_germ C.f y (w i)
  have h' := Session1.restrict_mul h (hres j)
  rw [hw,div_mul_div_cancel₀ (P.embedding.2.1 j).1] at h'
  have he := Session1.restrict_unique (hres i) h'
  intro h0
  unfold FixedBundle.x at h0
  rw [div_self hi,h0,zero_div,mul_zero] at he
  exact one_ne_zero he

-- @supports bb:equations
-- @proof bb:normalRR | 8833 | research
set_option maxHeartbeats 1800000 in
/-- Riemann–Roch for the quotient of N copies of the fixed bundle by the
affine cone tangent bundle leaves at least d + (n+1)(1−g) parameters.
The cone tangent bundle includes the common scalar direction. -/
theorem normalSectionBound [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = n) (K : Divisor X) (d : ℝ)
    (hk : CanonicalDegree C K (-d)) (J : Divisor C.T) (hj : IsCanonical J) :
    d + ((n : ℝ)+1)*(1-(hZero J : ℝ)) + P.normalDimension ≤ (N : ℝ)*h := by
  let A := (Matrix.of P.jac).mulVecLin.restrictScalars k
  have hV (y) (hy : y ∈ P.normalSections) (Q : Prime C.T) :
      ∃ w, A w = y ∧ ∀ i, w i ∈ sectionAt C Q P.D := by
    obtain ⟨f,w,⟨U,hu,hf,he⟩,hw,hy'⟩ := hy Q.val
    refine ⟨w,(funext hy').symm,fun i => ?_⟩
    by_cases hz : w i = 0
    · exact Or.inl hz
    obtain ⟨a,ha⟩ := hw i
    have h0 : a ≠ 0 := fun h => mul_ne_zero hf hz (by rw [← ha,h,map_zero])
    have ho := Scheme.ord_algebraMap_nonneg (x := Q.val) h0
    rw [ha,Scheme.ord_mul hf hz] at ho
    refine Or.inr ?_
    rw [he Q hu,add_comm,ord,ord]
    exact_mod_cast ho
  have hV' (y) (hy : y ∈ P.normalSections) : ∃ w, A w = y := by
    obtain ⟨_,w,_,_,h⟩ := hy (genericPoint C.T.S)
    exact ⟨w,(funext h).symm⟩
  have hx' (i : Fin N) : P.x i ∈ sectionSpace C.normal P.D := by
    change specializeTuple C P.basis P.z i ∈ Bounded.complete P.D 1
    rw [← P.span]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  obtain ⟨i,hi,hxi,hres⟩ := P.restrict
  obtain ⟨r,hr,ω,hω,hK⟩ := hk.1
  obtain rfl : r = n := by exact_mod_cast hr.symm.trans hd
  let η := genericPoint C.T.S
  letI := X.stalkScalars (C.f η)
  obtain ⟨s,e,a,he,ha,hA,hframe⟩ := parameterBasis hx hd _ (hk.2.1 η) ω hω hK
  obtain ⟨L,hL,hL'⟩ := canonicalDet hx C hk hA
  obtain ⟨z,hz,hz',hin,hker,hsurj⟩ := genericCone P hi hxi hres s e he
  let g := coneCoordinates P.x i ((differentialMatrix e z).map (chartStalk C).toRingHom)
  have hh : hZero P.D = h := by
    unfold hZero
    rw [show {t | IsSection P.D ⊤ 1 t} = Bounded.complete P.D 1 from rfl,← P.span,
      Submodule.span_eq,finrank_span_eq_card P.independent,Fintype.card_fin]
  rw [← hL,show (N : ℝ)*h = N*(hZero P.D : ℝ) by rw [hh],
    show (r : ℝ)+1 = ((r+1 : ℕ) : ℝ) by simp]
  refine quotientBound C P.D J L hj A g hin hker hsurj P.normalSections
    (finiteNormal P) hV hV' (fun Q => ?_)
  obtain ⟨j,hj',w,hw⟩ := imageChart P Q.val
  letI := X.stalkScalars (C.f Q.val)
  obtain ⟨t,d',b,hd',hb,hB,hframe'⟩ := parameterBasis hx hd _ (hk.2.1 Q.val) ω hω hK
  have heq (l) : algebraMap _ X.S.functionField (z l) =
      algebraMap _ X.S.functionField (w l) * algebraMap _ X.S.functionField (z j) := by
    rw [hz,hw,hz,div_mul_div_cancel₀ (P.embedding.2.1 j).1]
  obtain ⟨T,hT,hlocal⟩ := tangentAt C P.D P.x hx' i z hz' ω hω s e he ha hframe Q j w heq
    hj' t d' hd' hb hframe'
  have hdet := hL' Q _ hB _ hT
  exact ⟨T,hdet.1,hdet.2,hlocal⟩


/-! ## Marked values and cutting a parameter curve -/

/-- Agreement at a mark is vanishing of each two-by-two minor as a section
of twice the fixed bundle. This expression allows individual zero coordinates. -/
def FixedBundle.agrees (Q : Prime C.T) (z : Params N h → k) : Prop :=
  ∀ i j : Fin N, let y := specializeTuple C P.basis z
    let a := y i * P.x j - y j * P.x i
    a = 0 ∨ 0 < (ord Q a : ℝ) + 2 * P.D Q

def MarkedSlice (S : Fin m ↪ Prime C.T) (a : Params N h)
    (I : Ideal (CoeffRing N h k)) : Prop :=
  P.I ≤ I ∧ I ≤ maxAt P.z ∧
    ∃ g : CoeffRing N h k, MvPolynomial.eval P.z g ≠ 0 ∧
      ∀ z, I ≤ maxAt z → MvPolynomial.eval z g ≠ 0 →
        z a = P.z a ∧ (∀ y, ∃ i, GeneratesAt P.D 1 (specializeTuple C P.basis z i) y) ∧
        ∀ j, P.agrees (S j) z

section
open Session1 MvPolynomial IsLocalRing

private theorem chartKernel (i : Fin N) {T R : Type u} [CommRing T] [Algebra k T] [CommRing R]
    (s : T →+* X.F) (hs : s.comp (algebraMap k T) = algebraMap k X.F)
    (w : Fin N → T) (hw : ∀ j, s (w j) = P.s j / P.s i)
    (a : k →+* R) (ρ : R →+* C.T.F) (ha : ρ.comp a = algebraMap k C.T.F)
    (hρ : Function.Injective ρ) (β : R →+* k) (hb : β.comp a = RingHom.id k)
    (u : Fin N → R) (hi : β (u i) ≠ 0)
    (z : Params N h → k) (hz : P.I ≤ maxAt z)
    (r : C.T.F) (hu : ∀ j, ρ (u j) = specializeTuple C P.basis z j / r) :
    RingHom.ker (aeval (R := k) w).toRingHom ≤
      RingHom.ker (aeval (R := k) (fun j => β (u j) / β (u i))).toRingHom := by
  intro p hp
  obtain ⟨q,d,hq,ht⟩ := homogeneousAt i p
  have h₀ : aeval w p = 0 := RingHom.mem_ker.mp hp
  have he : aeval ((P.s i)⁻¹ • P.s) p = 0 := by
    have h := congrArg s h₀
    rw [map_zero,aeval_def,eval₂_comp_left,hs,show s ∘ w = _ from funext hw] at h
    simpa only [aeval_def,div_eq_inv_mul,Pi.smul_def,smul_eq_mul] using h
  have hsi := (P.embedding.2.1 i).1
  have he' := ht X.F ((P.s i)⁻¹ • P.s) (by simp [hsi])
  rw [evalHomogeneous hq,he] at he'
  have hq0 : aeval P.s q = 0 :=
    (mul_eq_zero.mp he').resolve_left (pow_ne_zero _ (inv_ne_zero hsi))
  let x := specializeTuple C P.basis z
  have hzero : aeval x q = 0 := by
    have hle : imageIdeal P.s ≤ RingHom.ker (aeval (R := k) x).toRingHom := by
      rw [← P.equations,Ideal.span_le]
      rintro _ ⟨l,rfl⟩
      exact RingHom.mem_ker.mpr (((substitutedEquations P).2 z).mp hz l)
    exact RingHom.mem_ker.mp (hle (Ideal.subset_span ⟨⟨d,hq⟩,hq0⟩))
  have hval : eval₂ a u q = 0 := by
    apply hρ
    have hu' : ρ ∘ u = r⁻¹ • x := by
      ext j
      simp [x,hu,div_eq_inv_mul]
    rw [map_zero,eval₂_comp_left,ha,hu']
    change aeval (r⁻¹ • x) q = 0
    rw [evalHomogeneous hq,hzero,mul_zero]
  have hh : aeval (β ∘ u) q = 0 := by
    have h := congrArg β hval
    rw [map_zero,eval₂_comp_left,hb] at h
    exact h
  have hh' := ht k ((β (u i))⁻¹ • (β ∘ u)) (by simp [hi])
  rw [evalHomogeneous hq,hh,mul_zero] at hh'
  apply RingHom.mem_ker.mpr
  have hv : (fun j => β (u j) / β (u i)) = (β (u i))⁻¹ • (β ∘ u) := by
    ext j
    simp [div_eq_inv_mul]
  rw [hv]
  exact hh'.symm


set_option maxHeartbeats 900000 in
private theorem imposeOne [IsAlgClosed k] (hd : topologicalKrullDim X.S = n)
    (hs : ∀ y, IsRegularLocalRing (X.S.presheaf.stalk (C.f y))) (Q : Prime C.T) :
    ∃ (p : Fin n → CoeffRing N h k) (d : CoeffRing N h k), eval P.z d ≠ 0 ∧
      (∀ l, eval P.z (p l) = 0) ∧
      ∀ z : Params N h → k, P.I ≤ maxAt z → eval z d ≠ 0 → (∀ l, eval z (p l) = 0) →
        P.agrees Q z := by
  have := isProper_of_isProjectiveMorphism C.T.toSpec C.proper
  have := Comparison.primeDVR C.normal Q
  let A := C.T.S.presheaf.stalk Q.val
  let ι := algebraMap A C.T.S.functionField
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  obtain ⟨α,β,hα,hβ,hβ'⟩ := evaluationAtClosed Q.val (curve_prime_closed C Q)
  obtain ⟨l,hl,W,hW,he⟩ := P.generates Q.val
  change P.x l ≠ 0 at hl
  let r := P.x l
  have he' : (ord Q r : ℝ) + P.D Q = 0 := by simpa [r,FixedBundle.x] using he Q hW
  have hB (j : Fin h) : IsSection P.D ⊤ 1 (P.basis j) := by
    change P.basis j ∈ Bounded.complete P.D 1
    rw [← P.span]
    exact Submodule.subset_span (Set.mem_range_self j)
  have hg (j : Fin h) : ∃ b : A, ι b = P.basis j / r := by
    by_cases h : P.basis j = 0
    · exact ⟨0,by simp [h]⟩
    exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr (ratioOrder hl h (hB j) Q (he Q hW))
  choose b hb using hg
  let u (z : Params N h → k) (i : Fin N) := ∑ j, α (z (i,j)) * b j
  let v (i : Fin N) : CoeffRing N h k := ∑ j, MvPolynomial.X (i,j) * MvPolynomial.C (β (b j))
  have hu (z : Params N h → k) (i : Fin N) :
      ι (u z i) = specializeTuple C P.basis z i / r := by
    simp only [u,map_sum,map_mul,hb,specializeTuple,Finset.sum_div,Algebra.smul_def,mul_div_assoc]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (· * (P.basis j / r)) (hα _)
  have hv (z : Params N h → k) (i : Fin N) : eval z (v i) = β (u z i) := by
    simp [v,u,hβ]
  let x := C.f Q.val
  obtain ⟨i,hi⟩ := P.embedding.2.2.1 x
  obtain ⟨U,hU,haf,hgen,hcoord⟩ := P.embedding.2.2.2 i
  let y : U := ⟨x,(hgen x).mpr hi⟩
  let T := Γ(X.S,U)
  let τ := ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appLE ⊤ U (by simp)).hom
  let := τ.toAlgebra
  let s := (X.S.germToFunctionField U).hom
  have hs' : s.comp (algebraMap k T) = algebraMap k X.F := by
    ext c
    change s (algebraMap k Γ(X.S,U) c) = _
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  obtain ⟨w,hw,hws⟩ := chartCoordinates (s := P.s) i U hcoord
  let R := X.S.presheaf.stalk x
  let γ := (X.S.presheaf.germ U x y.property).hom
  let f := (C.f.stalkMap Q.val).hom
  let δ := (β.comp f).comp γ
  have hγ (a : T) : RestrictsFunction C.f (s a) (ι (f (γ a))) := by
    have hh := restrict_germ C.f Q.val (γ a)
    rw [X.S.algebraMap_germ_eq_germToFunctionField y.property] at hh
    exact hh
  have hd' (c : k) : δ (τ c) = c := by
    have hres : RestrictsFunction C.f (algebraMap k X.F c) (algebraMap k C.T.F c) := by
      let η := genericPoint C.T.S
      let t := (Scheme.ΓSpecIso (.of k)).inv c
      refine ⟨X.S.presheaf.germ ⊤ (C.f η) trivial (X.toSpec.appTop t),
        X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _,?_⟩
      refine (C.f.germ_stalkMap_apply ⊤ η (Opens.mem_top _) (X.toSpec.appTop t)).trans ?_
      change _ = C.T.S.germToFunctionField ⊤ (C.T.toSpec.appTop t)
      rw [← C.overK,Scheme.Hom.comp_appTop]
      rfl
    have htc := hγ (τ c)
    rw [show s (τ c) = _ from DFunLike.congr_fun hs' c] at htc
    have h' : f (γ (τ c)) = α c := hι ((restrict_unique htc hres).trans (hα c).symm)
    exact (congrArg β h').trans (hβ c)

  let δ' : T →ₐ[k] k := { δ with commutes' := hd' }
  have hv' (j) : eval P.z (v j) = δ' (w j) * eval P.z (v i) := by
    have hu' : u P.z j = f (γ (w j)) * u P.z i := by
      apply hι
      rw [map_mul,hu,hu]
      obtain ⟨a,ha,ha',hres⟩ := P.restrict
      have ht := restrict_mul (hγ (w j)) (hres i)
      have hsi := (P.embedding.2.1 i).1
      rw [show s (w j) = _ from hw j, div_mul_div_cancel₀ hsi] at ht
      have eq := restrict_unique (hres j) ht
      rw [← mul_div_assoc] at eq
      have hj : P.x j = ι (f (γ (w j))) * P.x i := (div_left_inj₀ ha').mp eq
      change P.x j / r = _ * (P.x i / r)
      rw [hj,mul_div_assoc]
    rw [hv,hv,hu',map_mul]
    rfl
  have hvi : eval P.z (v i) ≠ 0 := by
    have h₁ : u P.z l = 1 := hι (by rw [hu,map_one]; exact div_self hl)
    have hvl := hv' l
    intro he
    rw [he,mul_zero,hv,h₁,map_one] at hvl
    exact one_ne_zero hvl
  let := X.S.presheaf.algebra_section_stalk y
  have := haf.isLocalization_stalk y
  have := hs Q.val
  have hdR : ringKrullDim R ≤ n := by
    rw [ringKrullDim_stalk_eq_coheight,← hd,topologicalKrullDim,
      Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
    exact Order.coheight_le_krullDim _
  have hδ (t : T) : δ' t = 0 ↔ algebraMap T R t ∈ maximalIdeal R := by
    rw [← maximalIdeal_comap f,Ideal.mem_comap]
    exact hβ' _
  obtain ⟨p,g,hg,hp,ht⟩ := markEquations (haf.primeIdealOf y).asIdeal.primeCompl
    δ' hδ hdR w hws v i P.z hvi hv'
  refine ⟨p,g * v i,by rw [map_mul]; exact mul_ne_zero hg hvi,hp,?_⟩
  intro z hz hne hpz
  rw [map_mul] at hne
  have hker := chartKernel P i s hs' w hw α ι (RingHom.ext hα) hι β (RingHom.ext hβ)
    (u z) (by rw [← hv]; exact right_ne_zero_of_mul hne) z hz r (hu z)
  simp only [← hv] at hker
  have heq := ht z (left_ne_zero_of_mul hne) hpz (fun _ => hker)
  intro c d
  let a := specializeTuple C P.basis z c * P.x d - specializeTuple C P.basis z d * P.x c
  change a = 0 ∨ 0 < (ord Q a : ℝ) + 2 * P.D Q
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  let g := u z c * u P.z d - u z d * u P.z c
  have hzero : β g = 0 := by
    unfold g
    rw [map_sub,map_mul,map_mul,← hv,← hv,← hv,← hv,heq c,hv' d,heq d,hv' c]
    ring
  have hg : ι g = a/r^2 := by
    unfold g
    rw [map_sub,map_mul,map_mul,hu,hu,hu,hu,div_mul_div_comm,div_mul_div_comm,← sub_div,← sq]
    rfl
  have hg0 : g ≠ 0 := fun h => div_ne_zero ha (pow_ne_zero _ hl) (by rw [← hg,h,map_zero])
  have ho := (Scheme.mem_maximalIdeal_iff_one_le_ord hg0).mp ((hβ' g).mp hzero)
  change 1 ≤ Scheme.ord (ι g) Q.val at ho
  rw [hg,Scheme.ord_div _ ha (pow_ne_zero _ hl),Scheme.ord_pow] at ho
  have h' : (1:ℝ) ≤ (ord Q a:ℝ) - 2 * (ord Q r:ℝ) := by
    unfold ord
    exact_mod_cast ho
  linarith


private theorem LocalCount.addForms {I : Ideal (CoeffRing N h k)} {z : Params N h → k}
    {r s : ℕ} (hr : LocalCount I z r) (p : Fin s → CoeffRing N h k) :
    LocalCount (I ⊔ Ideal.span (Set.range p)) z (r+s) := by
  obtain ⟨g,f,hg,hf,he⟩ := hr
  let F := Fin.append f p
  have h₁ : Ideal.span (Set.range f) ≤ Ideal.span (Set.range F) :=
    Ideal.span_mono (by
      rintro _ ⟨j,rfl⟩
      exact ⟨Fin.castAdd s j,Fin.append_left ..⟩)
  have h₂ : Ideal.span (Set.range p) ≤ Ideal.span (Set.range F) :=
    Ideal.span_mono (by
      rintro _ ⟨j,rfl⟩
      exact ⟨Fin.natAdd r j,Fin.append_right ..⟩)
  refine ⟨g,F,hg,?_,?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [show F _ = _ from Fin.append_left f p j]
      exact Submodule.mem_sup_left (hf j)
    intro j
    rw [show F _ = _ from Fin.append_right f p j]
    exact Submodule.mem_sup_right (Ideal.subset_span (Set.mem_range_self _))
  intro a ha
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp ha
  rw [mul_add]
  exact add_mem (h₁ (he x hx)) (Ideal.mul_mem_left _ _ (h₂ hy))

-- @supports bb:equations
-- @proof bb:fixedValues | 8833 | hard
/-- At smooth image points, fixing m marked values requires at most nm
additional local equations. Fixing one nonzero coefficient removes the scalar
direction, and generation persists on a neighbourhood of the original tuple. -/
theorem imposeMarks [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = n) (hs : ∀ y, IsRegularLocalRing (X.S.presheaf.stalk (C.f y)))
    (S : Fin m ↪ Prime C.T) (a : Params N h) (ha : P.z a ≠ 0)
    (r : ℕ) (hr : LocalCount P.I P.z r) :
    ∃ I, MarkedSlice P S a I ∧ LocalCount I P.z (r+n*m+1) := by
  choose p d hd' hp' hforce using fun i => imposeOne P hd hs (S i)
  let F : Fin (n*m) → CoeffRing N h k := fun l =>
    p (finProdFinEquiv.symm l).2 (finProdFinEquiv.symm l).1
  let G : Fin 1 → CoeffRing N h k := fun _ => MvPolynomial.X a - MvPolynomial.C (P.z a)
  let I := P.I ⊔ Ideal.span (Set.range F) ⊔ Ideal.span (Set.range G)
  obtain ⟨g,hg,hgen⟩ := persistsGeneration C.normal C.proper P.D P.basis
    (SetLike.coe_injective P.span) P.z P.generates
  have hI : P.I ≤ I := le_sup_left.trans le_sup_left
  refine ⟨I,⟨hI,?_,g * ∏ i, d i,?_,?_⟩,(hr.addForms F).addForms G⟩
  · refine sup_le (sup_le (substitutedEquations P).1 (Ideal.span_le.mpr ?_)) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨l,rfl⟩
      exact RingHom.mem_ker.mpr (hp' _ _)
    rintro _ ⟨l,rfl⟩
    simp [G,maxAt,RingHom.mem_ker]
  · rw [map_mul,map_prod]
    exact mul_ne_zero hg (Finset.prod_ne_zero_iff.mpr fun i _ => hd' i)
  intro z hz hne
  rw [map_mul,map_prod] at hne
  refine ⟨?_,hgen z (left_ne_zero_of_mul hne),fun j => ?_⟩
  · have h : G 0 ∈ I := Submodule.mem_sup_right (Ideal.subset_span (Set.mem_range_self 0))
    simpa [G,maxAt,RingHom.mem_ker,sub_eq_zero] using hz h
  refine hforce j z (hI.trans hz)
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hne) j (Finset.mem_univ _)) (fun i => ?_)
  have h : F (finProdFinEquiv (i,j)) ∈ I :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_range_self _)))
  rw [show F (finProdFinEquiv (i,j)) = p j i from by unfold F; rw [Equiv.symm_apply_apply]] at h
  exact RingHom.mem_ker.mp (hz h)

end

-- @supports bb:equations
-- @proof bb:count | 8833 | routine
/-- Subtracting the marked equations and the scalar normalization from the
fixed-bundle lower bound leaves a positive-dimensional parameter germ under
the stated numerical inequality. -/
theorem countParameters (d : ℝ) (g r : ℕ)
    (hn : d + ((n : ℝ)+1)*(1-(g : ℝ)) + r ≤ (N : ℝ)*h)
    (hm : (n : ℝ)*m + g < d + n*(1-(g : ℝ))) : r+n*m+1 < N*h := by
  suffices (r : ℝ) + (n : ℝ)*m + 1 < (N : ℝ)*h by exact_mod_cast this
  linarith

structure ParameterCurve (I : Ideal (CoeffRing N h k)) (z : Params N h → k) where
  T : Variety k
  normal : IsNormal T.S
  proj : IsHProjective T.toSpec
  dim : topologicalKrullDim T.S = 1
  x : Prime T
  t : Params N h → T.F
  specializes : ∀ i, t i = algebraMap k T.F (z i) ∨ 0 < ord x (t i - algebraMap k T.F (z i))
  equations : ∀ F ∈ I, MvPolynomial.aeval t F = 0
  variation : ∃ i, t i ∉ Set.range (algebraMap k T.F)

-- @supports bb:equations
-- @proof bb:parameterCurve | 8833 | hard
/-- An ideal with fewer local generators than affine coordinates has a
nonconstant curve through the point. On its projective normalization the
coordinate functions still satisfy the ideal and specialize to the point. -/
theorem cutParameterCurve [IsAlgClosed k] (z : Params N h → k)
    (I : Ideal (CoeffRing N h k)) (hi : I ≤ maxAt z) (r : ℕ)
    (hl : LocalCount I z r) (hr : r < N*h) :
    Nonempty (ParameterCurve I z) := by
  obtain ⟨g,f,hg,hf,ha⟩ := hl
  obtain ⟨P,hp,hi',hlt⟩ := primeOfLocalEquations z I hi
    (show r < Fintype.card (Params N h) by simpa [Params] using hr) g f hg hf ha
  obtain ⟨Y,C,Q,t,hs,he,hv⟩ := parameterPrime z I P hp hi' hlt
  exact ⟨⟨C.T,C.normal,C.proper,C.dim,Q,t,hs,he,hv⟩⟩

section
open Products MvPolynomial

set_option maxHeartbeats 800000 in
private theorem parameterImage {I : Ideal (CoeffRing N h k)} (T : ParameterCurve I P.z)
    [IsAlgClosed k] (W : Variety k) (D : Products.Product C.T T.T W)
    (hi : P.I ≤ I) : OnImage P.s (family D.i D.flip.i P.basis T.t) := by
  let x := family D.i D.flip.i P.basis T.t
  have he (l) : aeval x (P.eqns l) = 0 := by
    have hv := scalarEval D.i (P.substituted l) (D.flip.i ∘ T.t) (fun μ => by
      have h := T.equations (P.scalar l μ) (hi (Ideal.subset_span ⟨l,μ,rfl⟩))
      have h' := congrArg D.flip.i h
      rw [map_zero] at h'
      change aeval (D.flip.i ∘ T.t) (P.scalar l μ) = 0
      simpa only [aeval_def,eval₂_eq,Function.comp_apply,map_sum,map_mul,map_prod,map_pow,
        AlgHom.commutes] using h')
    change eval₂Hom D.i.toRingHom (D.flip.i ∘ T.t) (P.substituted l) = 0 at hv
    rw [FixedBundle.substituted,eval₂_comp_left] at hv
    have h₁ : (eval₂Hom D.i.toRingHom (D.flip.i ∘ T.t)).comp
        (MvPolynomial.C.comp (algebraMap k C.T.F)) = algebraMap k W.F := by
      ext a
      simp
    have h₂ : eval₂Hom D.i.toRingHom (D.flip.i ∘ T.t) ∘ P.universal = x := by
      ext i
      simp only [Function.comp_apply,FixedBundle.universal,x,family,tensor,map_sum,map_mul,
        eval₂Hom_C,eval₂Hom_X']
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm] <;> rfl
    rw [h₁,h₂] at hv
    exact hv
  intro i hi p hp
  obtain ⟨q,d,hq,ht⟩ := homogeneousAt i p
  have hsi := (P.embedding.2.1 i).1
  have he' := ht X.F ((P.s i)⁻¹ • P.s) (by simp [hsi])
  rw [evalHomogeneous hq] at he'
  have hz : aeval ((P.s i)⁻¹ • P.s) p = 0 := by
    simpa only [div_eq_inv_mul,Pi.smul_def,smul_eq_mul] using hp
  rw [hz] at he'
  have hq0 : aeval P.s q = 0 :=
    (mul_eq_zero.mp he').resolve_left (pow_ne_zero _ (inv_ne_zero hsi))
  have hle : imageIdeal P.s ≤ RingHom.ker (aeval (R := k) x).toRingHom := by
    rw [← P.equations,Ideal.span_le]
    rintro _ ⟨l,rfl⟩
    exact RingHom.mem_ker.mpr (he l)
  have hzero : aeval x q = 0 :=
    RingHom.mem_ker.mp (hle (Ideal.subset_span ⟨⟨d,hq⟩,hq0⟩))
  have hxi : x i ≠ 0 := hi
  have hf := ht W.F ((x i)⁻¹ • x) (by simp [hxi])
  rw [evalHomogeneous hq,hzero,mul_zero] at hf
  simpa only [x,div_eq_inv_mul,Pi.smul_def,smul_eq_mul] using hf.symm

private theorem parameterBase [IsAlgClosed k] {I : Ideal (CoeffRing N h k)}
    (T : ParameterCurve I P.z) (a : Params N h) (ha : P.z a ≠ 0)
    (g : CoeffRing N h k) (hg : eval P.z g ≠ 0)
    (hs : ∀ z, I ≤ maxAt z → eval z g ≠ 0 → z a = P.z a) :
    ∃ B : Divisor T.T, Cartier B ∧ 0 < sumDegree B ∧ LocalEquation B T.x.val 1 ∧
      (∀ j, IsSection B ⊤ 1 (T.t j)) ∧
      ∀ R : Prime T.T, ∃ t, LocalEquation B R.val t ∧ ∃ j, t * T.t j = 1 := by
  have hv := valid T.normal T.dim T.x T.t P.z T.specializes I T.equations g hg
    (MvPolynomial.X a - MvPolynomial.C (P.z a)) (by
      intro z hz hz'
      simp [hs z hz hz'])
  have he : T.t a = algebraMap k T.T.F (P.z a) := by simpa [sub_eq_zero] using hv
  obtain ⟨B,hb,hb',hs',ht⟩ := poleBundle T.normal T.proj T.dim T.t ⟨a,P.z a,ha,he⟩ T.variation
  refine ⟨B,hb,hb',?_,hs',fun R => ?_⟩
  · obtain ⟨m,hm,hm',hn⟩ := ht T.x
    have h := hn a
    rw [he,ord,Scheme.ord_div _ ((map_ne_zero (algebraMap k T.T.F)).mpr ha) hm] at h
    change 0 ≤ ord T.x (algebraMap k T.T.F _) - ord T.x (T.t m) at h
    rw [Line.constantOrder,zero_sub,neg_nonneg] at h
    have := T.T.locallyFiniteType
    obtain ⟨α,β,hα,hβ,hker⟩ := evaluationAtClosed (X := T.T) _ (Dimension.CurveTheory.closedPrime T.dim T.x)
    obtain ⟨u,hu,_⟩ := integralAt T.normal T.x α β hα hβ hker _ _ (T.specializes m)
    have := primeStalkDVR T.normal T.x
    have h' : 0 ≤ ord T.x (T.t m) :=
      (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := T.x.val) _).mp ⟨u,hu⟩
    obtain ⟨U,hU,_,hB⟩ := hm'
    apply frameOnCurve T.dim _ _ _ one_ne_zero
    intro R hR
    rw [show R = T.x from Subtype.ext hR,hB _ hU,ord,Scheme.ord_inv,
      show Scheme.ord (T.t m) T.x.val = 0 from le_antisymm h h']
    simp [ord]
  obtain ⟨j,hj,hj',_⟩ := ht R
  exact ⟨_,hj',j,inv_mul_cancel₀ hj⟩
end


-- @supports bb:equations
-- @proof bb:compactify | 8833 | research
/-- A nonconstant curve in a normalized marked slice yields a pencil on
the product. Clearing the common poles of the coefficient functions gives
the positive parameter degree and leaves only finitely many base points. -/
theorem pencilFromCurve [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (S : Fin m ↪ Prime C.T) (a : Params N h) (ha : P.z a ≠ 0)
    (I : Ideal (CoeffRing N h k)) (hs : MarkedSlice P S a I)
    (T : ParameterCurve I P.z) :
    ∃ F : Pencil H m (sumDegree P.D), F.T = C.T ∧ F.P = T.T := by
  obtain ⟨hi,_,g,hg,hs⟩ := hs
  obtain ⟨B,hb,hpos,hQ,hw,ht⟩ :=
    parameterBase P T a ha g hg (fun z hz hz' => (hs z hz hz').1)
  obtain ⟨W,⟨D⟩⟩ := Products.product C.normal T.normal C.dim T.dim C.proper T.proj
  have hu (j) : IsSection P.D ⊤ 1 (P.basis j) := by
    change P.basis j ∈ Bounded.complete P.D 1
    rw [← P.span]
    exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨F⟩ := Products.liftSystem D P.embedding P.pull.2.1 hb P.independent hu hw ht
    (parameterImage P T W D hi) T.x hQ T.specializes P.generates
  refine ⟨{ T := C.T, P := T.T, dimT := C.dim, dimP := T.dim,
            normT := C.normal, normP := T.normal, projT := C.proper, projP := T.proj,
            S := W, a := D.a, b := D.b, prod := D.prod, overK := D.overK,
            V := F.V, j := F.j, openImm := F.hj, finite := F.finite, base := F.ko,
            g := F.g, mapK := F.kg, A := P.D, B := B, deg := rfl, varies := hpos,
            splits := ⟨F.M,F.L,F.hi.restrict,F.hr.restrict,F.pull⟩, marks := S,
            fixed := fun l => ?_ },rfl,rfl⟩
  exact F.fixed P.embedding hu hw (S l) T.x P.z T.specializes I T.equations g hg
    (fun z hz hz' => (hs z hz hz').2.2 l) (P.generates _)


/-! ## Resolving the finite base locus -/

variable {d : ℝ}

/-- The numerical data on the final smooth surface. The exceptional basis
uses total transforms. Each exceptional strict transform is parametrized
by a rational curve. The sets near and through record subsequent blowup
centres on an exceptional curve and on a marked section respectively. -/
structure ResolvedPencil (F : Pencil H m d) where
  Y : Variety k
  normal : IsNormal Y.S
  proj : IsHProjective Y.toSpec
  a : Modification Y F.S
  g : Y.S ⟶ X.S
  «over» : g ≫ X.toSpec = Y.toSpec
  agrees : ∃ (T : Variety k) (i : T.S ⟶ Y.S) (j : T.S ⟶ F.V.S),
    IsOpenImmersion i ∧ i ≫ a.f = j ≫ F.j ∧ i ≫ g = j ≫ F.g
  I : IntersectionForm Y 2
  L : Divisor Y
  D : Divisor Y
  pull : RestrictsCartier g H L
  split : ∃ A B, RestrictsCartier (a.f ≫ F.a) F.A A ∧
    RestrictsCartier (a.f ≫ F.b) F.B B ∧ D = A+B
  r : ℕ
  b : Fin r → ℕ
  positive : ∀ i, 0 < b i
  E : Fin r → Divisor Y
  cartier : ∀ i, Cartier (E i)
  correction : LinEq L (D - ∑ i, b i • E i)
  orthogonal : ∀ i, I.pair D D (E i) = 0
  diagonal : ∀ i j, I.pair D (E i) (E j) = if i = j then -1 else 0
  near : Fin r → Finset (Fin r)
  later : ∀ i, ∀ j ∈ near i, i < j
  exceptional : Fin r → Curve Y
  rational : ∀ i, (exceptional i).Rational
  degreeOn : ∀ i, degree (exceptional i) L =
    I.pair D L (E i - ∑ j ∈ near i, E j)
  through : Fin m → Finset (Fin r)
  disjoint : ∀ i j, i ≠ j → Disjoint (through i) (through j)
  marks : Fin m → Curve Y
  contracted : ∀ i, ∀ x y, g ((marks i).f x) = g ((marks i).f y)
  initial : ∀ i, degree (marks i) D = sumDegree F.B
  hits : ∀ i j, degree (marks i) (E j) = if j ∈ through i then 1 else 0

variable {F : Pencil H m d}

open Centres in
private theorem resolvedFinal [IsAlgClosed k] {N : ℕ} {s : Fin N → X.F} {Y : Variety k}
    (A : Stage F s Y) (h : Bounded.Embedding H s)
    (hg : ∀ y, ∃ i, GeneratesAt A.L 1 (A.showMap.w i) y) : Nonempty (ResolvedPencil F) := by
  obtain ⟨p,hp,he,hr⟩ := A.showMap.resolve h A.normal F.mapK hg
  obtain ⟨U,V,i,j,hU,hV,hD⟩ := A.split
  refine ⟨{ Y := Y, normal := A.normal, proj := A.proj, a := A.a,
            g := p, «over» := hp, agrees := ⟨F.V,A.j,𝟙 _,A.showMap.immersion,
              by rw [Category.id_comp,A.base],by rw [Category.id_comp,he]⟩
            I := A.I, L := A.L, D := A.D, pull := hr,
            split := ⟨U,V,hU.restrict,hV.restrict,hD⟩
            r := A.r, b := A.b, positive := A.positive, E := A.E, cartier := A.cartier,
            correction := ?_, orthogonal := A.orthogonal, diagonal := A.diagonal,
            near := A.near, later := A.later, exceptional := A.exc, rational := A.rational,
            degreeOn := A.computes, through := A.through, disjoint := A.disjoint,
            marks := A.marks, contracted := fun l => markContract A.showMap A.a A.base
              A.domain l (A.marks l) (A.embed l) (A.image l) p hp he
            initial := A.initial, hits := A.hits }⟩
  rw [A.correction]
  exact ⟨1,one_ne_zero,fun P => by simp [ord]⟩

-- @supports bb:blowup
-- @proof bb:pointBlowups | 8833 | research
/-- Successive point blowups of the finite base ideal produce a smooth
resolution with orthogonal exceptional total transforms. A marked section
is smooth at each successive centre it meets, and the sections stay disjoint. -/
theorem resolveByPoints [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (ha : NV.VeryAmple H) (F : Pencil H m d) : Nonempty (ResolvedPencil F) := by
  obtain ⟨hH,N,s,hs,hgen,h⟩ := ha
  obtain ⟨A⟩ := Centres.initialStage (s := s) F
    (fun _ hG => pullCoordinates hx hG s hs hgen)
  obtain ⟨Y,B,hB⟩ := Centres.eliminate Centres.pointStep A
  exact resolvedFinal B ⟨hH,hs,hgen,h⟩ hB

open Session1 in
/-- A generated Cartier system has nef pullback. -/
theorem movingNef [IsAlgClosed k] {Y : Variety k} (hx : IsNormal X.S)
    (hy : IsNormal Y.S) {g : Y.S ⟶ X.S} {L : Divisor Y} (hg : RestrictsCartier g H L)
    (ha : NV.VeryAmple H) : AbsNef L := by
  refine ⟨realCartier hg.2.1, fun C => ?_⟩
  obtain ⟨hH, N, s, hs, gen, _⟩ := ha
  obtain ⟨D, hd⟩ := restrictCartier_exists hx (C.f ≫ g) hH
  obtain ⟨w, hw, _, i, _, hi, _⟩ := pullCoordinates hx hd s hs gen
  obtain ⟨G, hG, _⟩ := principalExists _ hi
  have hm : ∀ P, 0 ≤ (G+D) P := by
    intro P
    have he := (unroundedSectionTest D ⊤ 1 _ hi).mp (hw i) P trivial
    rw [Finsupp.add_apply, hG.2]
    simpa using he
  have hp : 0 ≤ total C.T (G+D) := Finsupp.sum_nonneg fun P _ => hm P
  rw [map_add, degree_principal C hG, zero_add] at hp
  rw [(degreeRestriction C L (realCartier hg.2.1) hy).2 D
    ⟨1, fun _ => 1, fun _ => L, fun _ => D,
      fun _ => restrictCartierThrough hx hg hd, by simp, by simp⟩]
  exact hp

open Session1
private theorem resolvedReal (R : ResolvedPencil F) : RCartier R.D := by
  obtain ⟨A, B, hA, hB, he⟩ := R.split
  rw [he]
  exact realAdd (realCartier hA.2.1) (realCartier hB.2.1)

private theorem movingPair [IsAlgClosed k] (R : ResolvedPencil F)
    {A : Divisor R.Y} (ha : RCartier A) :
    R.I.pair R.D R.L A =
      R.I.pair R.D R.D A - ∑ j, (R.b j : ℝ) * R.I.pair R.D (R.E j) A := by
  have hd := resolvedReal R
  have he (j) : RCartier (R.b j • R.E j) :=
    realCartier (Comparison.cartierNat (R.cartier j) _)
  have hs := realSum Finset.univ _ he
  rw [surfLinEq R.normal R.proj R.I hd (realCartier R.pull.2.1) (realSub hd hs) ha R.correction,
    surfSub R.I hd hd hs ha, surfSum R.I hd _ _ he ha]
  exact congrArg (fun x : ℝ => R.I.pair R.D R.D A - x)
    (Finset.sum_congr rfl fun j _ => surfNat R.I hd (realCartier (R.cartier j)) ha _)

private theorem movingExceptional [IsAlgClosed k] (R : ResolvedPencil F) (i : Fin R.r) :
    R.I.pair R.D R.L (R.E i) = R.b i := by
  rw [movingPair R (realCartier (R.cartier i)), R.orthogonal]
  simp [R.diagonal]

theorem movingSquareDifference [IsAlgClosed k] (R : ResolvedPencil F) :
    R.I.pair R.D R.L R.L = R.I.pair R.D R.D R.D - ∑ i, (R.b i : ℝ)^2 := by
  have h (i) : R.I.pair R.D (R.E i) R.D = 0 :=
    (R.I.pair_comm _ _ _).trans (R.orthogonal i)
  have h' (i) : R.I.pair R.D (R.E i) R.L = R.b i :=
    (R.I.pair_comm _ _ _).trans (movingExceptional R i)
  rw [movingPair R (realCartier R.pull.2.1), R.I.pair_comm R.D R.D R.L,
    movingPair R (resolvedReal R)]
  simp [h, h', sq]

theorem movingSquareNonneg [IsAlgClosed k] (hx : IsNormal X.S) (R : ResolvedPencil F)
    (ha : NV.VeryAmple H) : 0 ≤ R.I.pair R.D R.L R.L := by
  obtain ⟨_,N,s,hs,hg,_⟩ := ha
  obtain ⟨w,hw,hgen,_⟩ := pullCoordinates hx R.pull s hs hg
  have hm : Centres.Mobile R.L w :=
    ⟨R.pull.2.1,hw,hgen _,fun P => hgen P.val⟩
  exact hm.nonneg R.normal R.proj R.I R.D

/-- The residual degree is determined by the intersection data alone. -/
theorem proximityDegree [IsAlgClosed k] (R : ResolvedPencil F) (i : Fin R.r) :
    degree (R.exceptional i) R.L = (R.b i : ℝ) - ∑ j ∈ R.near i, (R.b j : ℝ) := by
  have hd := resolvedReal R
  have hl := realCartier R.pull.2.1
  have he (j) := realCartier (R.cartier j)
  rw [R.degreeOn, R.I.pair_comm, surfSub R.I hd (he i) (realSum (R.near i) R.E he) hl,
    surfSum R.I hd _ _ he hl]
  have h (j) : R.I.pair R.D (R.E j) R.L = R.b j :=
    (R.I.pair_comm _ _ _).trans (movingExceptional R j)
  simp only [h]

/-- On a normal target the pulled-back system also gives nonnegativity. -/
theorem proximityNormal [IsAlgClosed k] (hx : IsNormal X.S) (R : ResolvedPencil F)
    (ha : NV.VeryAmple H) (i : Fin R.r) :
    0 ≤ degree (R.exceptional i) R.L ∧ degree (R.exceptional i) R.L =
      (R.b i : ℝ) - ∑ j ∈ R.near i, (R.b j : ℝ) :=
  ⟨(movingNef hx R.normal R.pull ha).2 _,proximityDegree R i⟩

/-- Pull the product polarization back through the modification by using
the degree-one projection formula. -/
theorem splitSquare [IsAlgClosed k] (R : ResolvedPencil F) :
    R.I.pair R.D R.D R.D = 2*d*sumDegree F.B := by
  let C : Products.Product F.T F.P F.S :=
    ⟨F.a,F.b,F.prod,F.overK,F.projT,F.projP,F.normT,F.normP,F.dimT,F.dimP⟩
  obtain ⟨A,B,hA,hB,he⟩ := R.split
  obtain ⟨M,hM⟩ := Products.pull (i := C.i) C.compatible C.nT hA.1
  obtain ⟨N,hN⟩ := Products.pull (i := C.flip.i) C.flip.compatible C.nP hB.1
  have hres : Restricts R.a.f (M+N) R.D := by
    have hm : RestrictsCartier R.a.f M A := restrictCartierThrough F.normT hM.restrict hA
    have hn : RestrictsCartier R.a.f N B := restrictCartierThrough F.normP hN.restrict hB
    exact ⟨1,fun _ => 1,fun _ => M+N,fun _ => A+B,fun _ => restrict_add hm hn,by simp,by simp [he]⟩
  have := isProper_of_isProjectiveMorphism _ R.a.projective.1
  have hd : topologicalKrullDim F.S.S = (↑(2:ℕ) : WithBot ℕ∞) :=
    (R.a.birational.topologicalKrullDim_eq_of_isClosedMap R.a.f.isClosedMap).symm.trans
      R.I.dimension
  obtain ⟨I⟩ := intersectionExists C.normal C.projective 2 hd
  let e := R.a.pull.toRingHom
  letI := e.toAlgebra
  have hfin : Module.Finite F.S.F R.Y.F :=
    Module.Finite.of_surjective (Algebra.linearMap F.S.F R.Y.F) R.a.pull.surjective
  have heq : Module.finrank F.S.F R.Y.F = 1 :=
    Module.finrank_of_bijective_algebraMap (R := F.S.F) (S := R.Y.F) R.a.pull.bijective
  have h := genericallyFiniteTopDegree C.normal C.projective I R.I R.normal R.proj
    R.a.f R.a.projective.2 e R.a.generic hfin (fun _ => M+N) (fun _ => R.D) (fun _ => hres)
  change R.I.value (fun _ => R.D) = (Module.finrank F.S.F R.Y.F : ℝ) *
    I.value (fun _ => M+N) at h
  rw [heq,Nat.cast_one,one_mul,Products.product_square (C := C) I hM hN] at h
  change R.I.value (fun _ => R.D) = 2 * sumDegree F.A * sumDegree F.B at h
  rw [F.deg] at h
  rw [← h]
  unfold IntersectionForm.pair
  congr 1
  funext j
  fin_cases j <;> rfl

theorem movingSquareNormal [IsAlgClosed k] (hx : IsNormal X.S)
    (R : ResolvedPencil F) (ha : NV.VeryAmple H) :
    R.I.pair R.D R.D R.D = 2*d*sumDegree F.B ∧
    R.I.pair R.D R.L R.L = R.I.pair R.D R.D R.D - ∑ i, (R.b i : ℝ)^2 ∧
    0 ≤ R.I.pair R.D R.L R.L :=
  ⟨splitSquare R, movingSquareDifference R, movingSquareNonneg hx R ha⟩

-- @supports bb:blowup
-- @proof bb:surfaceSquare | 8833 | hard
/-- The split product class has square twice the product of degrees.
The moving class is nef and its square is obtained by subtracting the
squares of the successive base orders. -/
theorem movingSquare [IsAlgClosed k] (hx : IsNormal X.S)
    (R : ResolvedPencil F) (ha : NV.VeryAmple H) :
    R.I.pair R.D R.D R.D = 2*d*sumDegree F.B ∧
    R.I.pair R.D R.L R.L = R.I.pair R.D R.D R.D - ∑ i, (R.b i : ℝ)^2 ∧
    0 ≤ R.I.pair R.D R.L R.L :=
  movingSquareNormal hx R ha

private theorem zeroRestriction {Y : Variety k} (g : Y.S ⟶ X.S)
    (h : ∀ x y, g x = g y) (hc : Cartier H) : RestrictsCartier g H 0 := by
  obtain ⟨V, a, hv, ha0, heq⟩ := hc (g (genericPoint Y.S))
  have hl (x : Y.S) : LocalEquation H (g x) a := by
    rw [h x (genericPoint Y.S)]
    exact ⟨V, hv, ha0, heq⟩
  exact ⟨hc, Comparison.cartierZero, a, 1, hl _, one_ne_zero, fun Q =>
    ⟨a, 1, hl _, ⟨1, by rw [map_one, div_self ha0], map_one (g.stalkMap _).hom⟩,
      one_ne_zero, by simp [ord]⟩⟩

open Session1 in
theorem degreePullZero [IsAlgClosed k] {Y : Variety k} (hx : IsNormal X.S)
    (hy : IsNormal Y.S) {g : Y.S ⟶ X.S} {L : Divisor Y} (hg : RestrictsCartier g H L)
    (C : Curve Y) (h : ∀ x y, g (C.f x) = g (C.f y)) : degree C L = 0 := by
  have hz := restrictCartierThrough hx hg (zeroRestriction (C.f ≫ g) h hg.1)
  simpa using (degreeRestriction C L (realCartier hg.2.1) hy).2 0
    ⟨1, fun _ => 1, fun _ => L, fun _ => 0, fun _ => hz, by simp, by simp⟩

open Session1 in
private theorem degreeLinEq [IsAlgClosed k] (hx : IsNormal X.S) (C : Curve X)
    {D G : Divisor X} (hd : RCartier D) (hg : RCartier G) (h : LinEq D G) :
    degree C D = degree C G := by
  obtain ⟨a, ha⟩ := h
  have hl (x : X.S) : LocalEquation (D-G) x a :=
    ⟨⊤, trivial, ha.1, fun P _ => ha.2 P⟩
  have hcar : Cartier (D-G) := fun _ => ⟨⊤, a, trivial, ha.1, fun P _ => ha.2 P⟩
  have hr : RestrictsCartier C.f (D-G) 0 :=
    ⟨hcar, Comparison.cartierZero, a, 1, hl _, one_ne_zero, fun P =>
      ⟨a, 1, hl _, ⟨1, by rw [map_one, div_self ha.1], map_one (C.f.stalkMap _).hom⟩,
        one_ne_zero, by simp [ord]⟩⟩
  have hz : degree C (D-G) = 0 := by
    simpa using (degreeRestriction C _ (realSub hd hg) hx).2 0
      ⟨1, fun _ => 1, fun _ => D-G, fun _ => 0, fun _ => hr, by simp, by simp⟩
  have he := linearDegree hx C _ _ (-1) hd hg
  rw [neg_one_smul, ← sub_eq_add_neg, hz] at he
  linarith

open Session1 in
/-- At each mark the base orders account for the loss of degree. -/
theorem markedOrdersDifference [IsAlgClosed k] (R : ResolvedPencil F) (i : Fin m) :
    (∑ j ∈ R.through i, (R.b j : ℝ)) + degree (R.marks i) R.L = sumDegree F.B := by
  have hd := resolvedReal R
  have he (j) : RCartier (R.b j • R.E j) :=
    realCartier (Comparison.cartierNat (R.cartier j) _)
  have hs := realSum Finset.univ _ he
  have hz := degreeLinEq R.normal (R.marks i) (realCartier R.pull.2.1)
    (realSub hd hs) R.correction
  have hm := linearDegree R.normal (R.marks i) _ _ (-1) hd hs
  rw [neg_one_smul, ← sub_eq_add_neg, ← hz, R.initial, degree_sum R.normal _ _ _ he] at hm
  have hterm (j) : degree (R.marks i) (R.b j • R.E j) =
      if j ∈ R.through i then (R.b j : ℝ) else 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, degree_smul R.normal _ (realCartier (R.cartier j)), R.hits]
    simp
  simp only [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at hm
  linarith

open Session1 in
/-- For a normal target, a contracted mark has zero moving degree.
The order-only definition of a Cartier equation needs normality here. -/
theorem markedOrdersNormal [IsAlgClosed k] (hx : IsNormal X.S)
    (R : ResolvedPencil F) (i : Fin m) :
    ∑ j ∈ R.through i, (R.b j : ℝ) = sumDegree F.B := by
  have h := markedOrdersDifference R i
  rw [degreePullZero hx R.normal R.pull _ (R.contracted i),add_zero] at h
  exact h

-- @supports bb:blowup
-- @proof bb:markedOrders | 8833 | standard
/-- Contraction of a marked section consumes exactly its parameter degree
as base orders at the points on its successive strict transforms. -/
theorem markedOrders [IsAlgClosed k] (hx : IsNormal X.S)
    (R : ResolvedPencil F) (i : Fin m) :
    ∑ j ∈ R.through i, (R.b j : ℝ) = sumDegree F.B :=
  markedOrdersNormal hx R i

-- @supports bb:blowup
-- @proof bb:proximity | 8833 | hard
/-- Each exceptional curve has nonnegative moving degree equal to its
base order minus the orders of subsequent centres lying on it. -/
theorem proximity [IsAlgClosed k] (hx : IsNormal X.S)
    (R : ResolvedPencil F) (ha : NV.VeryAmple H) (i : Fin R.r) :
    0 ≤ degree (R.exceptional i) R.L ∧ degree (R.exceptional i) R.L =
      (R.b i : ℝ) - ∑ j ∈ R.near i, (R.b j : ℝ) :=
  proximityNormal hx R ha i

-- @supports bb:blowup
-- @proof bb:descendant | 8833 | standard
/-- Following positive orders forward from any index in a finite proximity
diagram reaches positive residual degree no larger than the starting order. -/
theorem descendant {r : ℕ} (b : Fin r → ℕ) (next : Fin r → Finset (Fin r))
    (hb : ∀ i, 0 < b i) (hn : ∀ i, ∀ j ∈ next i, i < j)
    (v : Fin r → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i = (b i : ℝ) - ∑ j ∈ next i, (b j : ℝ))
    (i : Fin r) : ∃ j, i ≤ j ∧ 0 < v j ∧ v j ≤ b i := by
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    have hnneg : 0 ≤ ∑ j ∈ next i, (b j : ℝ) :=
      Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
    have hi := hv i
    by_cases h : 0 < v i
    · exact ⟨i, le_rfl, h, hi.2.trans_le (sub_le_self _ hnneg)⟩
    have hs : ∑ j ∈ next i, (b j : ℝ) = b i := by linarith
    have hb' : 0 < (b i : ℝ) := by exact_mod_cast hb i
    obtain ⟨j, hj⟩ : (next i).Nonempty := by
      by_contra h'
      rw [Finset.not_nonempty_iff_eq_empty.mp h', Finset.sum_empty] at hs
      exact hb'.ne hs
    have hij := hn i j hj
    obtain ⟨l, hle, hv', hl⟩ := ih j hij
    exact ⟨l, hij.le.trans hle, hv', hl.trans ((Finset.single_le_sum
      (f := fun k => (b k : ℝ)) (fun _ _ => Nat.cast_nonneg _) hj).trans_eq hs)⟩

end BCHM.BB
end
end

