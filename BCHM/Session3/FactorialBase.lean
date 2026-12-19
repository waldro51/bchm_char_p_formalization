module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
public import BCHM.Session3.SpreadGeometry
public import BCHM.Session3.SmallModel
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
public import BCHM.Session3.NormalBase
import Mathlib.AlgebraicGeometry.PullbackCarrier

universe u

/-! Descent through a free algebra. Sections satisfying a family of
regularity tests can be expanded in sections over the original ring.
A product which is a unit at a specified prime then detects such a product
before extension. -/
@[expose] public noncomputable section
open scoped Classical
namespace BCHM.Session3.FactorialDescent
variable {R B F L : Type u} [CommRing R] [IsDomain R] [CommRing B]
  [Field F] [Field L] [Algebra R F] [IsFractionRing R F] [Algebra R B]
  [Module.Free R B]

def Tests (j : R →+* F) (U : Set F) (x : F) : Prop :=
  ∀ t ∈ U, ∃ r, j r = x * t

variable (l : B →+* L) (i : F →+* L)
  (hi : ∀ r, l (algebraMap R B r) = i (algebraMap R F r))
  (hl : Function.Injective l)

include hi hl in
theorem project (b c : B) (x : L) {u v : F} (hu : u ≠ 0)
    (hb : l b = x * i u) (hc : l c = x * i v) (φ : B →ₗ[R] R) :
    algebraMap R F (φ c) = algebraMap R F (φ b) / u * v := by
  let j := algebraMap R F
  obtain ⟨s,t,ht,he⟩ := IsFractionRing.div_surjective R (v/u)
  have ht' : j t ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
    (nonZeroDivisors.ne_zero ht)
  have h : j s * u = v * j t := (div_eq_div_iff ht' hu).mp he
  have hbc : s • b = t • c := by
    apply hl
    rw [Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,hi,hi,hb,hc]
    change i (j s) * (x * i u) = i (j t) * (x * i v)
    rw [mul_left_comm,mul_left_comm (i (j t)),← map_mul,← map_mul,h,mul_comm v]
  have hh := congrArg j (congrArg φ hbc)
  rw [map_smul φ,map_smul φ,smul_eq_mul,smul_eq_mul,map_mul,map_mul] at hh
  change j (φ c) = j (φ b) / u * v
  apply mul_left_cancel₀ ht'
  rw [← hh,div_mul_eq_mul_div,← mul_div_assoc,eq_div_iff hu]
  linear_combination j (φ b) * h

include hi hl in
theorem expansion (U : Set F) (hu : ∃ u ∈ U, u ≠ 0) (x : L)
    (hx : Tests l (i '' U) x) :
    ∃ (ι : Type u) (_ : Fintype ι) (a : ι → B) (s : ι → F),
      (∀ z, Tests (algebraMap R F) U (s z)) ∧ x = ∑ z, l (a z) * i (s z) := by
  obtain ⟨u,hu,h0⟩ := hu
  obtain ⟨b,hb⟩ := hx _ ⟨u,hu,rfl⟩
  let e := Module.Free.chooseBasis R B
  let T := (e.repr b).support
  let j := algebraMap R F
  refine ⟨T,inferInstance,fun z => e z.val,fun z => j (e.repr b z.val) / u,fun z v hv => ?_,?_⟩
  · obtain ⟨c,hc⟩ := hx _ ⟨v,hv,rfl⟩
    exact ⟨e.coord z.val c,project l i hi hl b c x h0 hb hc (e.coord z.val)⟩
  have hsum : ∑ z : T, e.repr b z.val • e z.val = b := by
    rw [Finset.sum_coe_sort T (fun z => e.repr b z • e z)]
    exact e.linearCombination_repr b
  apply mul_right_cancel₀ ((map_ne_zero_iff i i.injective).mpr h0)
  rw [← hb,Finset.sum_mul,← congrArg l hsum,map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Algebra.smul_def,map_mul,hi,mul_assoc,← map_mul,div_mul_cancel₀ _ h0,mul_comm]

include hi hl in
theorem product (U V : Set F) (hu : ∃ u ∈ U, u ≠ 0) (hv : ∃ v ∈ V, v ≠ 0)
    (hprod : ∀ s t : F, Tests (algebraMap R F) U s → Tests (algebraMap R F) V t →
      ∃ r : R, algebraMap R F r = s * t)
    (x y : L) (hx : Tests l (i '' U) x) (hy : Tests l (i '' V) y)
    (w : B) (hw : l w = x*y) (q : Ideal B) (hq : w ∉ q) :
    ∃ (s t : F) (r : R), Tests (algebraMap R F) U s ∧ Tests (algebraMap R F) V t ∧
      algebraMap R F r = s * t ∧ algebraMap R B r ∉ q := by
  obtain ⟨ι,fi,a,s,hs,ex⟩ := expansion l i hi hl U hu x hx
  obtain ⟨κ,fk,b,t,ht,ey⟩ := expansion l i hi hl V hv y hy
  choose r hr using fun z z' => hprod (s z) (t z') (hs z) (ht z')
  have he : w = ∑ z, ∑ z', (a z * b z') * algebraMap R B (r z z') := by
    apply hl
    rw [hw,ex,ey,Finset.sum_mul,map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum,map_sum]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [map_mul,map_mul,hi,hr,map_mul,mul_mul_mul_comm]
  by_contra h
  apply hq
  rw [he]
  exact q.sum_mem fun z _ => q.sum_mem fun z' _ => q.mul_mem_left _ (by
    by_contra hn
    exact h ⟨s z,t z',r z z',hs z,ht z',hr z z',hn⟩)

end BCHM.Session3.FactorialDescent
end

/-! Flat pullback of integral Weil divisors and the regularity tests
for the two associated divisorial modules on an affine open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace BCHM.Session3.FactorialDescent
variable {k K : Type u} [Field k] [Field K] {X : Variety k} {Y : Variety K}

theorem image_prime (i : Y.S ⟶ X.S) [Flat i] [IsDominant i] (Q : Prime Y)
    (hv : i Q.val ≠ genericPoint X.S) : Order.coheight (i Q.val) = 1 := by
  refine le_antisymm ?_ (Graphs.one_le_of_vertical _ hv)
  change Order.coheight (i Q.val) ≤ ((1 : ℕ) : ℕ∞)
  rw [Order.coheight_le_coe_iff]
  intro y hy
  obtain ⟨z,hz,hze⟩ := Flat.generalizingMap i (Scheme.le_iff_specializes.mp hy.le)
  have hlt : Q.val < z := by
    refine ⟨Scheme.le_iff_specializes.mpr hz, fun hh => hy.not_ge ?_⟩
    rw [← hze]
    exact Scheme.le_iff_specializes.mpr ((Scheme.le_iff_specializes.mp hh).map i.continuous)
  have hz0 := Order.coheight_strictAnti hlt
    ((Order.coheight_anti hlt.le).trans_lt (by simp [Q.property]))
  have he : z = genericPoint Y.S := by
    by_contra hn
    rw [Q.property] at hz0
    exact hz0.not_ge (Graphs.one_le_of_vertical z hn)
  have hg : i (genericPoint Y.S) = genericPoint X.S :=
    ((tfae_isDominant_of_isIntegral i).out 1 2).mp (inferInstance : IsDominant i)
  rw [← hze,he,hg,show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _]
  simp

theorem regular_pull (i : Y.S ⟶ X.S) [IsDominant i] (Q : Prime Y)
    (z : X.F) (hz : z ≠ 0)
    (h : ∃ r : X.S.presheaf.stalk (i Q.val),
      algebraMap _ X.S.functionField r = z) :
    0 ≤ ord Q (dominantFunctionFieldMap i z) := by
  obtain ⟨r,rfl⟩ := h
  have hn := (map_ne_zero_iff _ (dominantFunctionFieldMap i).injective).mpr hz
  rw [Graphs.dominant_stalk] at hn ⊢
  exact Scheme.ord_algebraMap_nonneg (fun he => hn (by rw [he,map_zero]))

theorem uniform_equations (hx : IsNormal X.S) (D : Divisor X) (hd : IntegralDiv D) :
    ∃ t : Prime X → X.F, (∀ P, t P ≠ 0) ∧ (∀ P, (ord P (t P) : ℝ) = D P) ∧
      ∀ P, D P = 0 → t P = 1 := by
  have h (P : Prime X) : ∃ f : X.F, f ≠ 0 ∧ (ord P f : ℝ) = D P ∧ (D P = 0 → f = 1) := by
    by_cases he : D P = 0
    · exact ⟨1,one_ne_zero,by simp [ord,he],fun _ => rfl⟩
    have := primeStalkDVR hx P
    obtain ⟨z,hz⟩ := hd P
    obtain ⟨r,hr⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
    refine ⟨algebraMap (X.S.presheaf.stalk P.val) X.S.functionField r ^ z,
      zpow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero hr.ne_zero),?_,fun h => (he h).elim⟩
    rw [ord,Scheme.ord_zpow_algebraMap_irreducible hr,hz]
  choose t ht ho hz using h
  exact ⟨t,ht,ho,hz⟩

def Bounds (V : X.S.Opens) (D : Divisor X) (z : X.F) : Prop :=
  ∀ P : Prime X, P.val ∈ V → D P ≤ (ord P z : ℝ)

theorem flat_pull (hx : IsNormal X.S) (i : Y.S ⟶ X.S) [Flat i] [IsDominant i]
    (D : Divisor X) (hd : IntegralDiv D) :
    ∃ H : Divisor Y, IntegralDiv H ∧
      ∀ (n : ℤ) (V : X.S.Opens) (z : X.F), z ≠ 0 → Bounds V (n • D) z →
        Bounds (i ⁻¹ᵁ V) (n • H) (dominantFunctionFieldMap i z) := by
  obtain ⟨t,ht,ho,hz⟩ := uniform_equations hx D hd
  let j := dominantFunctionFieldMap i
  let g (Q : Prime Y) := if hv : i Q.val = genericPoint X.S then (0 : ℝ) else
    (ord Q (j (t ⟨i Q.val,image_prime i Q hv⟩)) : ℝ)
  have hfin : (Function.support g).Finite := by
    apply (D.support.finite_toSet.biUnion fun P _ => finiteOrderSupport (j (t P))).subset
    intro Q hQ
    change g Q ≠ 0 at hQ
    unfold g at hQ
    split at hQ
    · contradiction
    next hv =>
      let P : Prime X := ⟨_,image_prime i Q hv⟩
      have hn : D P ≠ 0 := fun he => hQ (by rw [hz P he]; simp [ord])
      exact Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hn,fun h =>
        hQ (Int.cast_eq_zero.mpr h)⟩
  refine ⟨Finsupp.ofSupportFinite g hfin,fun Q => ?_,fun n V z h0 h Q hQ => ?_⟩
  · change ∃ a : ℤ, g Q = (a : ℝ)
    unfold g
    split
    · exact ⟨0,by simp⟩
    · exact ⟨_,rfl⟩
  rw [Finsupp.smul_apply,zsmul_eq_mul]
  change (n : ℝ) * g Q ≤ (ord Q (j z) : ℝ)
  by_cases hv : i Q.val = genericPoint X.S
  · rw [show g Q = 0 from dif_pos hv,mul_zero]
    have hreg : ∃ r : X.S.presheaf.stalk (i Q.val), algebraMap _ X.S.functionField r = z := by
      rw [hv]
      refine ⟨z,?_⟩
      change (X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S))).hom z = z
      rw [TopCat.Presheaf.stalkSpecializes_refl]
      rfl
    exact Int.cast_nonneg (regular_pull i Q z h0 hreg)
  let P : Prime X := ⟨_,image_prime i Q hv⟩
  have he : g Q = (ord Q (j (t P)) : ℝ) := dif_neg hv
  have ht' : t P ^ n ≠ 0 := zpow_ne_zero _ (ht P)
  have hreg : 0 ≤ ord P (z / t P ^ n) := by
    have hp := h P hQ
    rw [Finsupp.smul_apply,zsmul_eq_mul,← ho P] at hp
    rw [ord,Scheme.ord_div _ h0 ht',Scheme.ord_zpow]
    apply sub_nonneg.mpr
    exact_mod_cast hp
  have : IsDiscreteValuationRing (X.S.presheaf.stalk (i Q.val)) := primeStalkDVR hx P
  have hh := regular_pull i Q _ (div_ne_zero h0 ht')
    ((Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr hreg)
  change 0 ≤ ord Q (j (z / t P ^ n)) at hh
  rw [map_div₀,ord,Scheme.ord_div _ ((map_ne_zero_iff _ j.injective).mpr h0)
    ((map_ne_zero_iff _ j.injective).mpr ht'),map_zpow₀,Scheme.ord_zpow] at hh
  rw [he]
  exact_mod_cast sub_nonneg.mp hh

/-- A nonzero function giving a regular product with every test section
has the dual order bounds, since the orders can be attained prime by prime. -/
def testSet (V : X.S.Opens) (D : Divisor X) : Set X.F :=
  {f | f ≠ 0 ∧ Bounds V D f}

theorem test_nonempty (hx : IsNormal X.S) {V : X.S.Opens} (hv : IsAffineOpen V)
    [Nonempty V] (D : Divisor X) : ∃ u ∈ testSet V D, u ≠ 0 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  have hg : genericPoint X.S ∈ V := (genericPoint_specializes x.val).mem_open V.isOpen x.property
  obtain ⟨u,hu,h,_⟩ := Models.clear_away hx V hv _ hg (-D) 1 one_ne_zero (fun P hp => by
    have he := (hp.antisymm (genericPoint_specializes _)).eq
    have hz := P.property
    rw [he,show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at hz
    exact (zero_ne_one hz).elim)
  exact ⟨u,⟨hu,fun P hp => by
    have hh := h P hp
    rw [Finsupp.neg_apply,← sub_eq_add_neg] at hh
    exact sub_nonneg.mp hh⟩,hu⟩

theorem test_bound (hx : IsNormal X.S) {V : X.S.Opens} (hv : IsAffineOpen V) [Nonempty V]
    {D : Divisor X} (hd : IntegralDiv D) {s : X.F} (hs : s ≠ 0)
    (h : Tests (algebraMap Γ(X.S,V) X.S.functionField) (testSet V D) s) :
    Bounds V (-D) s := by
  intro P hp
  obtain ⟨m,hm⟩ := hd P
  obtain ⟨u,hu,hb,he⟩ := Models.exact_order hx V hv P hp (-D) (-m) (by simp [hm])
  obtain ⟨r,hr⟩ := h u ⟨hu,fun Q hq => by
    have hh := hb Q hq
    rw [Finsupp.neg_apply,← sub_eq_add_neg] at hh
    exact sub_nonneg.mp hh⟩
  have hr0 : r ≠ 0 := fun hh => mul_ne_zero hs hu (by rw [← hr,hh,map_zero])
  have hn : 0 ≤ ord P (s*u) := hr ▸ Scheme.ord_algebraMap_section_nonneg (U := V) ⟨P.val,hp⟩ hr0
  have hmul : ord P (s*u) = ord P s + ord P u := Scheme.ord_mul hs hu
  rw [hmul] at hn
  have hh : 0 ≤ (ord P s : ℝ) + ord P u := by exact_mod_cast hn
  linarith

theorem dual_product (hx : IsNormal X.S) {V : X.S.Opens} [Nonempty V]
    {D : Divisor X} {s t : X.F} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : Bounds V D s) (h' : Bounds V (-D) t) :
    ∃ r, algebraMap Γ(X.S,V) X.S.functionField r = s*t := by
  refine (regularInCodimensionOne hx V (s*t) (fun P hp => ?_)).exists
  have hs' := h P hp
  have ht' := h' P hp
  rw [Finsupp.neg_apply] at ht'
  have hh : 0 ≤ (ord P s : ℝ) + ord P t := by linarith
  rw [show ord P (s*t) = ord P s + ord P t from Scheme.ord_mul hs ht]
  exact_mod_cast hh

theorem at_point (hx : IsNormal X.S) {V : X.S.Opens} (hv : IsAffineOpen V) [Nonempty V]
    (x : X.S) (hxV : x ∈ V) {D : Divisor X} (hd : Cartier D) :
    ∃ (s t : X.F) (r : Γ(X.S,V)), s ∈ testSet V D ∧ t ∈ testSet V (-D) ∧
      algebraMap Γ(X.S,V) X.S.functionField r = s*t ∧ x ∈ X.S.basicOpen r := by
  obtain ⟨O,f,hO,hf,ho⟩ := hd x
  obtain ⟨s,hs,h,hso⟩ := Models.clear_away hx V hv x hxV (-D) f hf (fun P hp => by
    rw [Finsupp.neg_apply,ho P (hp.mem_open O.isOpen hO)]; simp)
  obtain ⟨t,ht,h',hto⟩ := Models.clear_away hx V hv x hxV D f⁻¹ (inv_ne_zero hf) (fun P hp => by
    rw [ho P (hp.mem_open O.isOpen hO),ord,Scheme.ord_inv]; simp [ord])
  have hb : Bounds V D s := fun P hp => by
    have hh := h P hp
    rw [Finsupp.neg_apply,← sub_eq_add_neg] at hh
    exact sub_nonneg.mp hh
  have hb' : Bounds V (-D) t := fun P hp => by
    rw [Finsupp.neg_apply]
    linarith only [h' P hp]
  obtain ⟨r,hr⟩ := dual_product hx hs ht hb hb'
  refine ⟨s,t,r,⟨hs,hb⟩,⟨ht,hb'⟩,hr,?_⟩
  have hn := mul_ne_zero hs ht
  obtain ⟨A,hA,_,hA'⟩ := equation_of_generization (0 : Divisor X) x hn (by
    intro P hp
    rw [show ord P (s*t) = ord P s + ord P t from Scheme.ord_mul hs ht,hso P hp,hto P hp]
    simp [ord,Scheme.ord_inv])
  obtain ⟨u,hu,hu'⟩ := ChartDivisor.germ_unit_of_order_zero hx hA _ hn (fun P hp => by
    have hh := hA' P hp
    simpa using hh.symm)
  have he : X.S.presheaf.germ V x hxV r = u := by
    apply IsFractionRing.injective _ X.S.functionField
    rw [X.S.algebraMap_germ_eq_germToFunctionField hxV r,hu']
    exact hr
  exact (X.S.mem_basicOpen r x hxV).mpr (he.symm ▸ hu)

theorem integral_neg {D : Divisor X} (hd : IntegralDiv D) : IntegralDiv (-D) := by
  intro P
  obtain ⟨n,hn⟩ := hd P
  exact ⟨-n,by simp [hn]⟩

theorem local_descent (hx : IsNormal X.S) {U : X.S.Opens} (hu : IsAffineOpen U)
    (x : X.S) (hxU : x ∈ U) {D : Divisor X} (hd : IntegralDiv D)
    [Nonempty U] {B L : Type u} [CommRing B] [Field L] [Algebra Γ(X.S,U) B]
    [Module.Free Γ(X.S,U) B] (l : B →+* L) (j : X.F →+* L)
    (hcomm : ∀ r, l (algebraMap Γ(X.S,U) B r) = j (algebraMap Γ(X.S,U) X.S.functionField r))
    (hl : Function.Injective l)
    (a b : L) (ha : Tests l (j '' testSet U (-D)) a) (hb : Tests l (j '' testSet U D) b)
    (w : B) (hw : l w = a*b) (q : Ideal B) (hq : w ∉ q)
    (hm : ∀ r : Γ(X.S,U), algebraMap Γ(X.S,U) B r ∉ q → x ∈ X.S.basicOpen r) :
    ∃ f : X.F, LocalEquation D x f := by
  have := functionField_isFractionRing_of_isAffineOpen X.S U hu
  have hprod (s t : X.F) (hs : Tests (algebraMap Γ(X.S,U) X.S.functionField) (testSet U (-D)) s)
      (ht : Tests (algebraMap Γ(X.S,U) X.S.functionField) (testSet U D) t) :
      ∃ r, algebraMap Γ(X.S,U) X.S.functionField r = s*t := by
    by_cases hs0 : s = 0
    · exact ⟨0,by simp [hs0]⟩
    by_cases ht0 : t = 0
    · exact ⟨0,by simp [ht0]⟩
    exact dual_product hx hs0 ht0 (by simpa using test_bound hx hu (integral_neg hd) hs0 hs)
      (test_bound hx hu hd ht0 ht)
  obtain ⟨s,t,r,hs,ht,hr,hrq⟩ := product l j hcomm hl _ _ (test_nonempty hx hu (-D))
    (test_nonempty hx hu D) hprod a b ha hb w hw q hq
  have hr0 : s*t ≠ 0 := by
    rw [← hr,map_ne_zero_iff _ (IsFractionRing.injective _ _)]
    exact fun he => hrq (by rw [he,map_zero]; exact q.zero_mem)
  obtain ⟨hs0,ht0⟩ := mul_ne_zero_iff.mp hr0
  have h1 : Bounds U D s := by simpa using test_bound hx hu (integral_neg hd) hs0 hs
  have h2 := test_bound hx hu hd ht0 ht
  refine ⟨s,equation_of_generization D x hs0 (fun P hp => ?_)⟩
  have hP := hp.mem_open U.isOpen hxU
  have ho : ord P (s*t) = 0 := by
    rw [← hr]
    exact Scheme.ord_eq_zero_of_mem_basicOpen (U := U) ⟨P.val,hP⟩
      (hp.mem_open (X.S.basicOpen r).isOpen (hm r hrq))
  rw [show ord P (s*t) = ord P s + ord P t from Scheme.ord_mul hs0 ht0] at ho
  have he : (ord P s : ℝ) + ord P t = 0 := by exact_mod_cast ho
  have hh := h2 P hP
  rw [Finsupp.neg_apply] at hh
  linarith only [h1 P hP,hh,he]

end BCHM.Session3.FactorialDescent
end

/-! Rational factoriality descends by testing at a lift of each point.
The same Cartier multiple upstairs works at all points downstairs. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace BCHM.Session3.FactorialDescent
variable {k K : Type u} [Field k] [Field K] {X : Variety k} {Y : Variety K}

theorem sections_commute (i : Y.S ⟶ X.S) [IsDominant i] {U : X.S.Opens} [Nonempty U]
    [Nonempty (i ⁻¹ᵁ U)] (s : Γ(X.S,U)) :
    algebraMap Γ(Y.S,i ⁻¹ᵁ U) Y.S.functionField (i.app U s) =
      dominantFunctionFieldMap i (algebraMap Γ(X.S,U) X.S.functionField s) := by
  obtain ⟨⟨y,hy⟩⟩ := (inferInstance : Nonempty (i ⁻¹ᵁ U))
  change Y.S.germToFunctionField (i ⁻¹ᵁ U) (i.app U s) =
    dominantFunctionFieldMap i (X.S.germToFunctionField U s)
  rw [← Y.S.algebraMap_germ_eq_germToFunctionField hy,
    ← X.S.algebraMap_germ_eq_germToFunctionField (show i y ∈ U from hy),
    Graphs.dominant_stalk,i.germ_stalkMap_apply]

theorem descend_point (hx : IsNormal X.S) (hy : IsNormal Y.S) (i : Y.S ⟶ X.S)
    [IsDominant i] (U : X.S.Opens) (hu : IsAffineOpen U) (hv : IsAffineOpen (i ⁻¹ᵁ U))
    (hfree : letI := (i.app U).hom.toAlgebra; Module.Free Γ(X.S,U) Γ(Y.S,i ⁻¹ᵁ U))
    (y : Y.S) (hyV : y ∈ i ⁻¹ᵁ U) (D : Divisor X) (G : Divisor Y)
    (hd : IntegralDiv D) (hg : Cartier G)
    (h1 : ∀ z, z ≠ 0 → Bounds U D z → Bounds (i ⁻¹ᵁ U) G (dominantFunctionFieldMap i z))
    (h2 : ∀ z, z ≠ 0 → Bounds U (-D) z → Bounds (i ⁻¹ᵁ U) (-G) (dominantFunctionFieldMap i z)) :
    ∃ f : X.F, LocalEquation D (i y) f := by
  let V := i ⁻¹ᵁ U
  have : Nonempty U := ⟨⟨i y,hyV⟩⟩
  have : Nonempty (i ⁻¹ᵁ U) := ⟨⟨y,hyV⟩⟩
  let := (i.app U).hom.toAlgebra
  let j := dominantFunctionFieldMap i
  let l := algebraMap Γ(Y.S,V) Y.S.functionField
  obtain ⟨a,b,w,⟨ha,ha'⟩,⟨hb,hb'⟩,hw,hwy⟩ := at_point hy hv y hyV hg
  let q := (hv.primeIdealOf ⟨y,hyV⟩).asIdeal
  refine local_descent hx hu (i y) hyV hd l j (sections_commute i)
    (Y.S.germToFunctionField_injective V) a b ?_ ?_ w hw q
    ((hv.mem_basicOpen_iff_notMem_primeIdealOf ⟨y,hyV⟩ w).mp hwy) ?_
  · rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
    exact dual_product hy ha ((map_ne_zero_iff _ j.injective).mpr hz) ha' (h2 z hz hz')
  · rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
    rw [mul_comm]
    exact dual_product hy ((map_ne_zero_iff _ j.injective).mpr hz) hb (h1 z hz hz') hb'
  · intro r hr
    change y ∈ i ⁻¹ᵁ X.S.basicOpen r
    rw [i.preimage_basicOpen]
    exact (hv.mem_basicOpen_iff_notMem_primeIdealOf ⟨y,hyV⟩ (i.app U r)).mpr hr

theorem base_surjective (e : k →+* K) (i : Y.S ⟶ X.S)
    (h : IsPullback i Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom e))) :
    Function.Surjective i := by
  intro x
  let g := Spec.map (CommRingCat.ofHom e)
  obtain ⟨y⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of K)))
  obtain ⟨z,hz,_⟩ := Scheme.Pullback.exists_preimage_pullback x y
    (Subsingleton.elim (X.toSpec x) (g y))
  exact ⟨h.isoPullback.inv z,(congrArg (fun m : Limits.pullback X.toSpec g ⟶ X.S =>
    m z) h.isoPullback_inv_fst).trans hz⟩

theorem descend [IsAlgClosed k] (hx : IsNormal X.S) (e : k →+* K)
    (i : Y.S ⟶ X.S) (h : IsPullback i Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom e)))
    (hf : QFactorial Y) : QFactorial X := by
  have hy := Specialization.normal_base e i h hx
  have hs := base_surjective e i h
  have : IsDominant i := ⟨hs.denseRange⟩
  have : Flat i := MorphismProperty.of_isPullback h.flip
    (inferInstance : Flat (Spec.map (CommRingCat.ofHom e)))
  intro D hD
  obtain ⟨H,hH,hb⟩ := flat_pull hx i D hD
  obtain ⟨n,hn,hc⟩ := hf H hH
  refine ⟨n,hn,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := hs x
  obtain ⟨U,hu,hyU,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (i y))
  have : Nonempty (i ⁻¹ᵁ U) := ⟨⟨y,hyU⟩⟩
  obtain ⟨hv,_,hfree⟩ := Specialization.affine_base e i h hx U hu
  have hd : IntegralDiv (n • D) := by
    intro P
    obtain ⟨z,hz⟩ := hD P
    exact ⟨(n : ℤ)*z,by simp [Finsupp.nsmul_apply,nsmul_eq_mul,hz]⟩
  obtain ⟨z,V,hyV,hz,hV⟩ := descend_point hx hy i U hu hv hfree y hyU (n • D) (n • H) hd hc
    (by simpa using hb n U) (by simpa using hb (-(n : ℤ)) U)
  exact ⟨V,z,hyV,hz,hV⟩

end BCHM.Session3.FactorialDescent
end
