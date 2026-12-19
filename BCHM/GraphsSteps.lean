module

public import BCHM.Types.Graphs
public import BCHM.Session3.GStepsFloor
import BCHM.Session3.GStepsLengthBelow
import BCHM.Session3.GStepsCompletion
public import BCHM.Session3.GStepsPolarization
import BCHM.Session3.GStepsNormalization
import BCHM.Session3.GStepsCenter
import BCHM.Session3.GStepsSupport
import BCHM.Session3.GStepsSeparate
import BCHM.Session3.GStepsNext
import BCHM.Session3.GStepsUpper
public import BCHM.Session3.GStepsSupportRay
import BCHM.Session3.GStepsExceptional
import BCHM.Session3.GStepsSaturation
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Contraction
import BCHM.Session3.GStepsSigns
import BCHM.Session3.GStepsProjection
import BCHM.Session3.GStepsBalanced
import BCHM.Session3.GStepsLate
import BCHM.Session3.GStepsLCPrime
import BCHM.Session4.DirMarked
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Finiteness.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! # Intermediate steps in the negative-floor, graph and point programs -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y W U T : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

/-! ### Exceptional scaling and inversion -/

include alg in
-- @supports pre:floorSupport
-- @proof pre:separate | 5800 | hard
/-- A rational curve generating an isolated negative extremal class
admits a rational nef support with ample adjoint difference and with
an ample perturbation in the direction of the negative floor. -/
theorem separateRay (hx : IsNormal X.S) (π : X.S ⟶ U.S) (hπ : ProjectiveOver π)
    (D H : Divisor X) (hc : RCartier D) (hh : Ample π H) (C : Curve X)
    (hr : Ray π C) (hd : degree C D < 0) (S : Prime X)
    (hs : QCartier S.divisor) (hn : degree C S.divisor < 0)
    (hi : ∃ V : Set (CurveClass X), IsOpen V ∧ (degree C H)⁻¹ • C.cls ∈ V ∧
      ∀ β ∈ V, Extremal π β → β H = 1 → OnRay C.cls β) :
    ∃ (L : Divisor X) (ε : ℚ), QCartier L ∧ Nef π L ∧ Ample π (L-D) ∧
      0 < ε ∧ Ample π (L-(ε:ℝ) • S.divisor) ∧
      ∀ β ∈ Cone π, β L = 0 ↔ OnRay C.cls β := by
  exact separateRayAux hx π hπ D H hc hh C hr hd S hs hn hi

-- The unconditional generateFloor is in Session3.GStepsGeneration.
-- Within the dimension induction use generateFloorOfThrough with the
-- program through n-1, or generateFloorOfLower with freeness below n.

include alg in
-- @supports pre:descent pre:givenDescent
-- @proof pre:commonStein | 5822 | hard
/-- Two Stein contractions that contract precisely the same curves and
are birational over a common base have isomorphic targets over that base. -/
theorem commonStein (a : Modification X Y) (b : Modification X W)
    (ha : Contraction a.f) (hb : Contraction b.f)
    (f : Y.S ⟶ U.S) (g : W.S ⟶ U.S) (hf : ProjectiveOver f) (hg : ProjectiveOver g)
    (he : a.f ≫ f = b.f ≫ g) (hc : ∀ C : Curve X, C.Vertical a.f ↔ C.Vertical b.f) :
    ∃ i : Y.S ≅ W.S, a.f ≫ i.hom = b.f ∧ i.hom ≫ g = f := by
  exact commonSteinAux a b ha hb f g hf hg he hc

include alg in
-- @supports pre:exceptionalEndpoint graph:3 graph:5
-- @proof pre:nextUpper | 5864 | hard
/-- An ample class on the wall target that pulls back to the wall
gives an ample upper parameter strictly below the old one on the next model. -/
theorem nextUpper (s t : Stage U) (r : ℝ) (hr : 0 < r) (w : Wall s t r)
    (A : Divisor w.Z) (ha : Ample w.q A) (hw : Restricts w.g.f A (t.D + r • t.C)) :
    ∃ u : ℝ, 0 < u ∧ u < r ∧ Ample t.π (t.D + u • t.C) := by
  have hπ : ProjectiveOver (w.g.f ≫ w.q) := w.right.symm ▸ t.proj
  rw [← w.right]
  exact ample_before t.pair.1.2.1.1 w.cg.2.1 hπ w.pos ha hr hw
    (realCartierOfFactorial t.fac t.C)

-- @supports pre:exceptionalEndpoint
-- @proof pre:oneZero | 5868 | standard
/-- If all exceptional degrees are nonpositive at the wall, only one
can be strictly negative. Independence of the scaling coefficients rules
out two equal nonzero ratios. -/
theorem oneNegativeCoordinate {r : ℕ} (a : Fin r → ℚ) (h v : Fin r → ℝ)
    (hi : Independent h) (hh : ∀ i, 0 < h i) (s : ℝ) (hs : 0 < s)
    (ha : ∀ i, (a i:ℝ) - s*h i ≤ 0) (hn : ∀ i, v i ≤ 0)
    (hw : ∑ i, ((a i:ℝ) - s*h i) * v i = 0) (he : ∃ i, v i < 0) :
    ∃! i, v i < 0 := by
  have h0 : ∀ i, v i < 0 → (a i : ℝ) = s * h i := by
    intro i hi'
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg_of_nonpos_of_nonpos (ha j) (hn j))).mp hw i (Finset.mem_univ i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hi'.ne)
  obtain ⟨i, hi'⟩ := he
  refine ⟨i, hi', ?_⟩
  intro j hj
  by_contra hji
  let b : Fin r → ℚ := fun l => (if i = l then a j else 0) - (if j = l then a i else 0)
  have hz : ∑ l, (b l : ℝ) * h l = 0 := by
    simp only [b, Rat.cast_sub, apply_ite Rat.cast, Rat.cast_zero, sub_mul, ite_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [h0 i hi', h0 j hj]
    ring
  have hj0 : a j = 0 := by simpa [b, hji] using hi b hz i
  have : 0 < (a j : ℝ) := (h0 j hj).symm ▸ mul_pos hs (hh j)
  simp [hj0] at this

include alg in
-- @supports pre:exceptionalEndpoint
-- @proof pre:coverExceptional | 5870 | hard
/-- A nef supporting class on an exceptional model which is a strictly
negative combination of all exceptional primes except one vanishes on
a covering set of contracted curves in that remaining prime. -/
theorem coverExceptional (a : Modification X W) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (hf : QFactorial X) {r : ℕ} (E : Fin r → Prime X)
    (he : Enumerates a E) (j : Fin r) (b : Fin r → ℝ) (hj : b j = 0)
    (hb : ∀ i, i ≠ j → 0 < b i) (L : Divisor X)
    (hl : NumEq a.f L (-∑ i, b i • (E i).divisor)) (hn : Nef a.f L) :
    ∀ O : X.S.Opens, (E j).val ∈ O → ∃ C : Curve X,
      C.Vertical a.f ∧ Set.range C.f ⊆ (E j).locus ∧ degree C L = 0 ∧
      ∃ x : C.T.S, C.f x ∈ O := by
  let D := ∑ i, b i • (E i).divisor
  have hD : 0 ≤ D := by
    refine Finset.sum_nonneg fun i _ => smul_nonneg ?_ ?_
    · by_cases h : i = j
      · rw [h,hj]
      exact (hb i h).le
    intro Q
    simp [Prime.divisor,Finsupp.single_apply]
    split <;> simp
  have hzero : D (E j) = 0 := by
    simp [D,Finset.sum_apply',Prime.divisor,Finsupp.single_apply,he.1.eq_iff,hj]
  exact cover_zero_coefficient a hx hw hf (E j) ((he.2 _).mp (Set.mem_range_self _))
    D L hD hzero hl hn

include alg in
-- @supports pre:inversion
-- @proof pre:saturatedSupport | 5930 | hard
/-- The support of an effective anti-nef divisor on a normal modification
contains the entire closed fibre whenever it meets that fibre. -/
theorem saturatedSupport (a : Modification Y X) (hc : Contraction a.f)
    (hy : IsNormal Y.S) (D : Divisor Y) (he : 0 ≤ D) (hn : Nef a.f (-D))
    (x : X.S) (hx : IsClosed ({x} : Set X.S)) (hm : x ∈ a.f '' support D) :
    a.f ⁻¹' {x} ⊆ support D := by
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  exact saturated_on_connected_fibre a hc hy D he hn x hx hm
    (a.f.isConnected_preimage_singleton_of_isIso_app hc.2.2.2 x)

include alg in
/-- Saturation over an arbitrary point follows by specializing to
a closed point outside the support but over its closed image. -/
theorem saturatedSupportAt (a : Modification Y X) (hc : Contraction a.f)
    (hy : IsNormal Y.S) (D : Divisor Y) (he : 0 ≤ D) (hn : Nef a.f (-D))
    (x : X.S) (hm : x ∈ a.f '' support D) :
    a.f ⁻¹' {x} ⊆ support D := by
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have := Y.locallyFiniteType
  have := LocallyOfFiniteType.jacobsonSpace Y.toSpec
  have h : IsClosed (support D) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  have h' := (a.f.isClosedMap _ h).preimage a.f.continuous
  intro y hy'
  by_contra hn'
  have hm' : a.f y ∈ a.f '' support D := (show a.f y = x from hy').symm ▸ hm
  obtain ⟨z,⟨hz,hout⟩,hcl⟩ := nonempty_inter_closedPoints
    (show (a.f ⁻¹' (a.f '' support D) ∩ (support D)ᶜ).Nonempty from ⟨y,hm',hn'⟩)
    (h'.isLocallyClosed.inter h.isOpen_compl.isLocallyClosed)
  have hclosed : IsClosed ({a.f z} : Set X.S) := by
    simpa using a.f.isClosedMap _ (show IsClosed ({z} : Set Y.S) from hcl)
  exact hout (saturatedSupport a hc hy D he hn (a.f z) hclosed hz rfl)

/-! ### The normalized graph of a system -/

omit alg in
private theorem Member.qCartier {G D : Divisor X} {f : X.F}
    (h : Member G f D) (hq : QCartier G) : QCartier D := by
  obtain ⟨m, hm, hc⟩ := hq
  refine ⟨m, hm, fun x => ?_⟩
  obtain ⟨U, t, hx, ht, he⟩ := hc x
  refine ⟨U, t * f ^ m, hx, mul_ne_zero ht (pow_ne_zero _ h.1.1), ?_⟩
  intro P hP
  have hs := h.1.2 P
  rw [Finsupp.sub_apply] at hs
  rw [ord, Scheme.ord_mul ht (pow_ne_zero _ h.1.1), Scheme.ord_pow,
    Int.cast_add, Int.cast_mul, Int.cast_natCast]
  change _ = (ord P t : ℝ) + m * (ord P f : ℝ)
  rw [← he P hP, ← hs, Finsupp.nsmul_apply, Finsupp.nsmul_apply,
    nsmul_eq_mul, nsmul_eq_mul]
  ring

include alg ch in
-- @supports budget:graph
-- @proof budget:fixedCentre | 6131 | hard
/-- Every component of the common zero set is dominated by a prime of
the fixed divisor, and its coefficient is the minimum order of the system. -/
theorem fixedCentre (hp : p.Prime) (hn : IsNormal X.S) (G : Divisor X)
    (V : Set X.F) (hs : LinearSystem G V) (x : X.S) (h : Component (BaseSet G V) x)
    (g : Modification Y X) (D : Divisor Y) (hg : GraphModel G V g D) :
    (∃ P : Prime Y, g.f P.val = x ∧ 0 < D P) ∧
      ∀ P : Prime Y, SystemOrder G V g P (D P) := by
  obtain ⟨hy, _, hd, M, hM, hgen⟩ := hg
  constructor
  · obtain ⟨y, he⟩ := modification_surj g x
    obtain ⟨f, hf, hf0, hfree⟩ := hgen y
    obtain ⟨A, ha⟩ := hs.2.2 f hf hf0
    have hpull := (hM f hf A ha).2.2
    have hyA : y ∈ support (D + M f) := by
      rw [pull_support_eq hn hy (ha.qCartier hs.1) ha.2 hpull]
      exact Set.mem_preimage.mpr (he.symm ▸ h.1 f hf A ha)
    obtain ⟨P, hP, hpy⟩ := Set.mem_iUnion₂.mp hyA
    have hzero : M f P = 0 := by
      by_contra hne
      exact hfree (Set.mem_iUnion₂.mpr ⟨P, Finsupp.mem_support_iff.mpr hne, hpy⟩)
    have hpos : 0 < D P := by
      refine lt_of_le_of_ne (hd P) ?_
      intro h0
      exact Finsupp.mem_support_iff.mp hP (by simp [hzero, ← h0])
    refine ⟨P, h.2 (g.f P.val) ?_ ?_, hpos⟩
    · intro t ht B hb
      obtain ⟨hm, _, hp⟩ := hM t ht B hb
      have hne : (D + M t) P ≠ 0 := by
        rw [Finsupp.add_apply]
        exact (add_pos_of_pos_of_nonneg hpos (hm P)).ne'
      exact pull_support_subset hn hp (support_of_coeff hne)
    · rw [← he]
      exact specializes_iff_mem_closure.mp
        ((specializes_iff_mem_closure.mpr hpy).map g.f.continuous)
  · intro P
    obtain ⟨f, hf, hf0, hfree⟩ := hgen P.val
    obtain ⟨A, ha⟩ := hs.2.2 f hf hf0
    refine ⟨⟨f, hf, A, ha, ?_⟩, ?_⟩
    · have hzero : M f P = 0 := by_contra fun hne => hfree (support_of_coeff hne)
      simpa [hzero] using (hM f hf A ha).2.2 P
    · rintro r ⟨t, ht, B, hb, hr⟩
      obtain ⟨hm, _, hp⟩ := hM t ht B hb
      rw [hr.unique (hp P) hn, Finsupp.add_apply]
      exact le_add_of_nonneg_right (hm P)

include alg ch in
-- @supports budget:3
-- @proof budget:projectionCover | 6058 | hard
/-- Over an infinite field a generated ample polarization in dimension s
has s plus one sections with affine nonvanishing opens covering the variety. -/
theorem projectionCover (hp : p.Prime) (hn : IsNormal X.S) (hx : IsHProjective X.toSpec)
    (s : ℕ) (hd : topologicalKrullDim X.S = s) (M : Divisor X) (hm : GeneratedAmple M) :
    ∃ (f : Fin (s+1) → X.F) (V : Fin (s+1) → X.S.Opens), iSup V = ⊤ ∧
      ∀ i, IsAffineOpen (V i) ∧ f i ≠ 0 ∧ IsSection M ⊤ 1 (f i) ∧
        ∀ x : X.S, x ∈ V i ↔ GeneratesAt M 1 (f i) x := by
  exact projectionCoverOfInfinite hn hx s hd M hm

/-! ### Two graph programs -/

include alg ch in
-- @supports graph:3
-- @proof graph:completion | 6406 | research
/-- After choosing a small ample correction the original plt source
has an effective complement with principal rational adjoint, giving a
crepant boundary on the normal affine base. -/
theorem completeSource (hp : p.Prime) (hd : InRange p X)
    (a : Modification X W) (hw : IsAffine W.S) (S : Prime X) (K B : Divisor X)
    (h : NegativeFloor a K S B) :
    ∃ (G : Divisor X) (L Θ : Divisor W), 0 ≤ G ∧ RationalDiv G ∧ G S = 0 ∧
      Plt K (S.divisor+B+G) ∧ Plt L Θ ∧ PushesTo a K L ∧
      PushesTo a (S.divisor+B+G) Θ ∧ PullsTo a (L+Θ) (K+S.divisor+B+G) ∧
      ∃ m : ℕ, 0 < m ∧ LinEq (m • (L+Θ)) 0 := by
  exact Completion.complete hp a hw S K B h

include alg ch in
-- @supports graph:3 graph:5
-- @proof graph:polarization | 6354 | research
/-- Resolve the projective graph of a generating list containing the
prescriptions. The first coordinate realizes the maximum pole on every
prime. Its divisor is generated and contains the strict floor. -/
theorem graphPolarization (hp : p.Prime) (hx : IsNormal X.S) (hw : IsAffine W.S)
    (a : Modification X W) (hc : Contraction a.f) (D : Prime W)
    (F : Finset X.F) (hf : (F : Set X.F) ⊆ Complement a D) :
    ∃ (M : Variety k) (b : Modification M X) (H : Divisor M) (G : Finset X.F),
      Regular M ∧ F ⊆ G ∧ 1 ∈ G ∧ (G : Set X.F) ⊆ Complement a D ∧
      Generated (b.f ≫ a.f) H ∧
      (∀ P : Prime M, IsGreatest {z : ℝ | ∃ f ∈ G, f ≠ 0 ∧
        z = -(ord P (b.pull f) : ℝ)} (H P)) ∧
      (∀ P : Prime M, a.f (b.f P.val) = D.val → 0 < H P) := by
  exact graphPolarizationOfIdeal hp hx hw a hc D F hf

include alg in
/-- On the first nef endpoint the pullback of the graph polarization
has positive integral degree on every negative floor ray over the original
base. Twice the floor dimension therefore gives a nef upper parameter. -/
theorem graphUpperOfLength (len : LengthOn X) (n : ℕ)
    (hn : topologicalKrullDim X.S = n) (hx : QFactorial X)
    (a : Modification X Y) (b : Modification Y W) (K B H : Divisor X)
    (h : Dlt K B) (hy : IsNormal Y.S) (hnef : Nef a.f (K+B)) (hc : Cartier H)
    (A : Divisor Y) (ha : AmpleCartier b.f A) (hA : RestrictsCartier a.f A H)
    (hr : ∀ α, Extremal (a.f ≫ b.f) α → α (K+B) < 0 → SeesFloor B α) :
    Nef (a.f ≫ b.f) (K+B + (2*((n:ℝ)-1)) • H) := by
  let c := 2 * ((n : ℝ) - 1)
  have hX := h.1.2.1.1
  have hD := h.1.2.1.2.2
  have hH := Session1.realCartier hc
  have hp' : ProjectiveOver (a.f ≫ b.f) := ⟨IsProjectiveMorphism.comp a.projective.1
    b.projective.1, by rw [Category.assoc, b.projective.2, a.projective.2]⟩
  have hdeg := graphDegree a b hX hy ha hA
  have htot := Session1.realAdd hD (Session1.realSmul hH c)
  refine (nefCurveCriterion (a.f ≫ b.f) hp' hX _ htot).mpr fun C hv => ?_
  by_contra! hneg
  have hcn : 0 ≤ c := by
    have hn' : 0 < (n : ℕ) := by
      by_contra! hn0
      have := dim_positive_of_curve C
      simp [hn, Nat.eq_zero_of_le_zero hn0] at this
    exact mul_nonneg zero_le_two (sub_nonneg.mpr (by exact_mod_cast hn'))
  obtain ⟨α, he, hneg'⟩ := negative_extremal hp' hX htot C hv hneg
  have hpos : 0 ≤ α H := by
    refine Session1.cone_nonneg hH (π := a.f ≫ b.f) ?_ he.1
    intro B hb
    rcases hdeg B hb with ⟨_, hzero⟩ | hpos
    · exact hzero.ge
    · exact zero_le_one.trans hpos
  rw [Session1.cone_linear hX hD hH c he.1] at hneg'
  have hα : α (K+B) < 0 := by linarith [mul_nonneg hcn hpos]
  obtain ⟨E, hvE, _, ⟨t, ht, ht'⟩, hlo, hup⟩ :=
    len n hn hx _ hp' K B h α he (hr α he hα) hα
  have heD : degree E (K+B) = t * α (K+B) := by
    simpa [Curve.cls, hD] using congrFun ht' (K+B)
  have heH : degree E H = t * α H := by
    simpa [Curve.cls, hH] using congrFun ht' H
  have ht0 : 0 < t := lt_of_le_of_ne ht fun hz => by
    simp [heD, ← hz] at hlo
  have hepos : 1 ≤ degree E H := by
    rcases hdeg E hvE with ⟨hEa, _⟩ | hpos'
    · have hge := (nefCurveCriterion a.f a.projective hX _ hD).mp hnef E hEa
      linarith
    · exact hpos'
  change -degree E (K+B) ≤ c at hup
  have hlow := mul_le_mul_of_nonneg_left hepos hcn
  rw [heD] at hup
  rw [heH] at hlow
  have hcontr := mul_neg_of_pos_of_neg ht0 hneg'
  linarith

include alg in
-- @supports graph:3
-- @proof graph:smallEndpoint | 6494 | hard
/-- A relatively nef positive combination of exceptional divisors has
empty support. Hence the endpoint is small if every exceptional prime
still has positive coefficient. -/
theorem smallEndpoint (a : Modification X W) (hx : IsNormal X.S) (hw : IsNormal W.S)
    (D : Divisor X) (hd : Nef a.f D) (he : 0 ≤ D)
    (h : ∀ P : Prime X, 0 < D P ↔ Exceptional a P) : D = 0 ∧ Small a := by
  have hpush : PushesTo a (-D) 0 := by
    intro P E hE
    have hle : D E ≤ 0 := le_of_not_gt fun hpos =>
      (h E).mp hpos (hE ▸ P.property)
    have heq := le_antisymm hle (he E)
    simp [heq]
  have hneg : 0 ≤ -D := negativity a hw hx (-D) 0 (by simpa using hd) hpush le_rfl
  have hz : D = 0 := le_antisymm (neg_nonneg.mp hneg) he
  refine ⟨hz, fun E => ?_⟩
  by_contra hex
  have := (h E).mpr hex
  simp [hz] at this

-- @supports graph:3 graph:5
-- @proof graph:floorSigns | 6505 | standard
/-- With nonpositive floor degrees a nonnegative combination cannot
have positive degree. If its degree is zero, each negative floor has
zero coefficient in the combination. -/
theorem floorSigns {n : ℕ} (h v : Fin n → ℝ) (hh : ∀ i, 0 ≤ h i)
    (hv : ∀ i, v i ≤ 0) :
    (∑ i, h i * v i) ≤ 0 ∧ ((∑ i, h i * v i) = 0 → ∀ i, v i < 0 → h i = 0) := by
  have hn : ∀ i ∈ Finset.univ, h i * v i ≤ 0 :=
    fun i _ => mul_nonpos_of_nonneg_of_nonpos (hh i) (hv i)
  refine ⟨Finset.sum_nonpos hn, fun he i hi => ?_⟩
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos hn).mp he i
    (Finset.mem_univ i))).resolve_right hi.ne

omit alg in
private theorem subtractPrincipalMultiple (D A : Divisor X) (q : ℚ)
    (hd : ∃ m : ℕ, 0 < m ∧ ∃ t, Principal (m • D) t) (ha : ∃ u, Principal A u) :
    ∃ n : ℕ, 0 < n ∧ ∃ t, Principal (n • (D - (q : ℝ) • A)) t := by
  obtain ⟨m, hm, f, hf, hD⟩ := hd
  obtain ⟨g, hg, hA⟩ := ha
  refine ⟨m * q.den, Nat.mul_pos hm q.den_pos, f ^ q.den / g ^ ((m : ℤ) * q.num),
    div_ne_zero (pow_ne_zero _ hf) (zpow_ne_zero _ hg), ?_⟩
  intro P
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  specialize hD P
  simp only [ord, Finsupp.nsmul_apply, nsmul_eq_mul] at hD
  simp only [ord, Scheme.ord_div _ (pow_ne_zero _ hf) (zpow_ne_zero _ hg), Scheme.ord_pow,
    Scheme.ord_zpow, Finsupp.sub_apply, Finsupp.smul_apply,
    nsmul_eq_mul, smul_eq_mul, hA, Rat.cast_def]
  push_cast
  rw [← hD]
  field_simp

include alg in
-- @supports graph:3
-- @proof graph:discardFraction | 6531 | hard
/-- Prescribed principal expressions with nonnegative exceptional orders
give a positive new bare slope upon dropping the surviving fractional part. -/
theorem discardFraction (K : Divisor X) (S : Prime X) {r : ℕ}
    (P : Fin r → Prime X) (b : Fin r → ℚ) (hb : ∀ i, 0 ≤ b i)
    (n v : Fin r → ℕ) (hn : ∀ i, 0 < n i)
    (hs : ∀ i, ∃ t, Principal (n i • (P i).divisor + v i • S.divisor) t)
    (q : ℚ) (hq : Slope K S (∑ i, (b i : ℝ) • (P i).divisor) q) :
    Slope K S 0 (q + ∑ i, b i * v i / n i) := by
  obtain ⟨hq, hprin⟩ := hq
  have hnonneg (i) : 0 ≤ b i * v i / n i :=
    div_nonneg (mul_nonneg (hb i) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  refine ⟨add_pos_of_pos_of_nonneg hq (Finset.sum_nonneg fun i _ => hnonneg i), ?_⟩
  let D := K + S.divisor + (∑ i, (b i : ℝ) • (P i).divisor) - (q:ℝ) • S.divisor
  let A (i) := n i • (P i).divisor + v i • S.divisor
  have hsub (F : Finset (Fin r)) : ∃ m : ℕ, 0 < m ∧
      ∃ t, Principal (m • (D - ∑ i ∈ F, ((b i / n i : ℚ):ℝ) • A i)) t := by
    induction F using Finset.induction_on with
    | empty => simpa using hprin
    | insert i F hi ih =>
      rw [Finset.sum_insert hi, add_comm, ← sub_sub]
      exact subtractPrincipalMultiple _ _ _ ih (hs i)
  have heq (i) : ((b i / n i : ℚ):ℝ) • A i =
      (b i : ℝ) • (P i).divisor + ((b i * v i / n i : ℚ):ℝ) • S.divisor := by
    have hn' : (n i : ℝ) ≠ 0 := by exact_mod_cast (hn i).ne'
    ext E
    simp only [A, Finsupp.smul_apply, Finsupp.add_apply,
      smul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
  specialize hsub Finset.univ
  simp_rw [heq] at hsub
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Rat.cast_sum] at hsub
  rw [add_zero, Rat.cast_add, add_smul]
  unfold D at hsub
  convert hsub using 3
  abel_nf


omit alg in
private theorem finiteType_range {R : Type u} [CommRing R] (g : k →+* R)
    (hg : g.FiniteType) (f : R →+* X.F) (hc : ∀ c, f (g c) = scalar X c) :
    FiniteType X (Set.range f) := by
  let := g.toAlgebra
  obtain ⟨s, hs⟩ := (@Algebra.FiniteType.out k R _ _ _ hg)
  refine ⟨s.image f, ?_⟩
  have ht : Subring.closure (Set.range g ∪ (s : Set R)) = ⊤ := by
    change Subring.closure (Set.range (algebraMap k R) ∪ (s : Set R)) = ⊤
    rw [← Algebra.adjoin_eq_ring_closure, hs]
    rfl
  have he := congrArg (fun A : Subring R => (A.map f : Set X.F)) ht
  simp only [RingHom.map_closure, Subring.coe_map, Subring.coe_top, Set.image_univ,
    Set.image_union, ← Set.range_comp', hc] at he
  rw [Finset.coe_image]
  exact he.symm

omit alg in
private theorem finiteType_sections (hw : IsAffine W.S) (f : Γ(W.S, ⊤) →+* X.F)
    (hc : ∀ c : k, f (W.toSpec.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) =
      scalar X c) : FiniteType X (Set.range f) := by
  have hft : LocallyOfFiniteType W.toSpec := by
    obtain ⟨n, i, _, hi, e⟩ := W.quasiProjective
    have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
    rw [← e]
    infer_instance
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  have he : e.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso e).2
  have ht : W.toSpec.appTop.hom.FiniteType := by
    have h := W.toSpec.finiteType_appLE (isAffineOpen_top _) (V := W.toSpec ⁻¹ᵁ ⊤)
      (isAffineOpen_top _) le_rfl
    rw [Scheme.Hom.appLE_eq_app] at h
    exact h
  exact finiteType_range (W.toSpec.appTop.hom.comp e.hom) (ht.comp he) f hc

omit alg in
private theorem finiteType_base (a : Modification X W) (hw : IsAffine W.S) :
    FiniteType X (Set.range fun s : Γ(W.S, ⊤) =>
      X.S.germToFunctionField ⊤ (a.f.appTop s)) := by
  refine finiteType_sections hw
    ((X.S.germToFunctionField ⊤).hom.comp a.f.appTop.hom) ?_
  intro c
  unfold scalar Variety.scalars
  rw [← a.projective.2, Scheme.Hom.comp_appTop]
  rfl

omit alg in
theorem pull_scalar (a : Modification X W) (c : k) :
    a.pull (scalar W c) = scalar X c := by
  let s := W.toSpec.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)
  let x := genericPoint X.S
  have ht : a.f x ∈ (⊤ : W.S.Opens) := trivial
  have : Nonempty (a.f ⁻¹ᵁ (⊤ : W.S.Opens)) := ⟨⟨x, ht⟩⟩
  have h := a.pull_stalk x (W.S.presheaf.germ ⊤ (a.f x) ht s)
  erw [a.f.germ_stalkMap_apply ⊤ x ht, W.S.algebraMap_germ_eq_germToFunctionField ht,
    X.S.algebraMap_germ_eq_germToFunctionField] at h
  unfold scalar Variety.scalars
  rw [← a.projective.2, Scheme.Hom.comp_appTop]
  exact h.symm

omit alg in
theorem chartBase (Z : Chart T) :
    FiniteType T Z.A ∧ ∀ x : T.F, ∃ y ∈ Z.A, ∃ z ∈ Z.A, x = y / z := by
  let e := Z.ι.trans Z.a.pull.symm
  let f := e.symm.toRingHom.comp (Z.W.S.germToFunctionField ⊤).hom
  have hn : IsNormal Z.W.S := Z.data.2.2.2.2.2.2.1.2.1
  have hf (s) : e (f s) = Z.W.S.germToFunctionField ⊤ s :=
    e.apply_symm_apply _
  have hA : Z.A = Set.range f := by
    ext x
    change IsSection (0 : Divisor Z.W) ⊤ 1 (e x) ↔ _
    constructor
    · intro hx
      obtain ⟨s, hs, _⟩ := regularInCodimensionOne hn ⊤ (e x) (by
        intro P hP
        rcases hx with h0 | h
        · simp [h0, ord]
        · simpa using h P hP)
      exact ⟨s, e.injective ((hf s).trans hs)⟩
    · rintro ⟨s, rfl⟩
      refine Or.inr fun P _ => ?_
      have := primeStalkDVR hn P
      have he : 0 ≤ Scheme.ord (e (f s)) P.val := by
        refine (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp
          ⟨Z.W.S.presheaf.germ ⊤ P.val trivial s, ?_⟩
        exact (Z.W.S.algebraMap_germ_eq_germToFunctionField (x := P.val)
          (U := ⊤) trivial s).trans (hf s).symm
      simpa [ord] using he
  rw [hA]
  constructor
  · refine finiteType_sections Z.affine f fun c => ?_
    apply Z.ι.injective
    change Z.ι (Z.ι.symm (Z.a.pull (scalar Z.W c))) = _
    rw [Z.ι.apply_symm_apply, pull_scalar, Z.const]
  · intro x
    have := Z.affine
    have := functionField_isFractionRing_of_isAffineOpen Z.W.S ⊤ (isAffineOpen_top Z.W.S)
    obtain ⟨y, z, _, he⟩ := IsFractionRing.div_surjective Γ(Z.W.S, ⊤) (e x)
    refine ⟨f y, Set.mem_range_self _, f z, Set.mem_range_self _, e.injective ?_⟩
    rw [map_div₀, hf, hf]
    exact he.symm

omit alg in
private theorem integral_stalk {R : Type u} [CommRing R] [Algebra R T.F]
    (e : T.F →+* W.F) (P : Prime W) (hw : IsNormal W.S)
    (h : ∀ x : R, 0 ≤ ord P (e (algebraMap R T.F x))) {f : T.F}
    (hi : IsIntegral R f) : 0 ≤ ord P (e f) := by
  have := primeStalkDVR hw P
  let j := algebraMap (W.S.presheaf.stalk P.val) W.S.functionField
  have hj : Function.Injective j := IsFractionRing.injective _ _
  choose g hg using fun x => (Scheme.exists_algebraMap_eq_iff_ord_nonneg
    (x := P.val) _).mpr (h x)
  change ∀ x, j (g x) = _ at hg
  let φ : R →+* W.S.presheaf.stalk P.val := {
    toFun := g
    map_zero' := hj (by simp [hg])
    map_one' := hj (by simp [hg])
    map_add' := fun x y => hj (by simp [hg])
    map_mul' := fun x y => hj (by simp [hg])
  }
  exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp
    (IsIntegrallyClosed.isIntegral_iff.mp
      (hi.map_of_comp_eq φ e (RingHom.ext hg)))

include alg in
-- @supports graph:5
-- @proof graph:firstChart | 6626 | hard
/-- Normalizing the affine ring of the prescribed graph coordinates
keeps it inside the complement. It stays of finite type, so a character
of the complement restricts to a point on this affine chart. -/
theorem firstChart (Z : Chart T) (F : Finset T.F) (hf : (F : Set T.F) ⊆ Z.C)
    (χ : T.F → k) (hc : BadCharacter Z χ) :
    ∃ A : Subring T.F, Z.A ⊆ A ∧ (F : Set T.F) ⊆ A ∧ (A : Set T.F) ⊆ Z.C ∧
      FiniteType T A ∧ Character T A χ ∧
      ∀ f : T.F, IsIntegral A f → f ∈ A := by
  let := T.scalars
  obtain ⟨⟨E, hE⟩, hfrac⟩ := chartBase Z
  let R := Algebra.adjoin k (↑(E ∪ F) : Set T.F)
  have hR : R.toSubring = Subring.closure (Z.A ∪ (F : Set T.F)) := by
    unfold R
    rw [Algebra.adjoin_eq_ring_closure, Finset.coe_union, ← Set.union_assoc,
      Subring.closure_union, Subring.closure_union Z.A, hE, Subring.closure_eq]
    rfl
  have hbase : Z.A ⊆ R.toSubring := by
    rw [hR]
    exact fun _ hx => Subring.subset_closure (Or.inl hx)
  have hF : (F : Set T.F) ⊆ R.toSubring := by
    rw [hR]
    exact fun _ hx => Subring.subset_closure (Or.inr hx)
  obtain ⟨A, hA, hint, ⟨G, hG⟩, hnorm⟩ := normalizeList (k := k) (E ∪ F) (by
    intro x
    obtain ⟨y, hy, z, hz, he⟩ := hfrac x
    exact ⟨y, hbase hy, z, hbase hz, he⟩)
  have hsub : (A : Set T.F) ⊆ Z.C := by
    intro f hfa
    refine Or.inr fun P hp => ?_
    have hn : IsNormal Z.W.S := Z.data.2.2.2.2.2.2.1.2.1
    have := primeStalkDVR hn P
    let e := (Z.ι.trans Z.a.pull.symm).toRingHom
    let B := (algebraMap (Z.W.S.presheaf.stalk P.val) Z.W.S.functionField).range.comap e
    have hm (x) : x ∈ B ↔ 0 ≤ ord P (e x) := Scheme.exists_algebraMap_eq_iff_ord_nonneg _
    have hb : R.toSubring ≤ B := by
      rw [hR, Subring.closure_le]
      intro x hx
      apply (hm x).mpr
      rcases hx with hx | hx
      · change IsSection (0 : Divisor Z.W) ⊤ 1 (e x) at hx
        rcases hx with h0 | h
        · simp [ord, h0]
        · simpa using h P trivial
      · have hx' := hf hx
        rcases hx' with h0 | h
        · change Z.ι x = 0 at h0
          change 0 ≤ ord P (Z.a.pull.symm (Z.ι x))
          simp [ord, h0]
        · exact h P hp
    exact integral_stalk (T := T) e P hn (fun x : R => (hm _).mp (hb x.property)) (hint f hfa)
  exact ⟨A, fun _ hx => hA (hbase hx), fun _ hx => hA (hF hx), hsub,
    ⟨G, congrArg (fun B : Subring T.F => (B : Set T.F)) hG⟩,
    ⟨hc.1.1, fun f hf g hg => hc.1.2 f (hsub hf) g (hsub hg)⟩, hnorm⟩

-- @supports graph:5
-- @proof graph:chooseIndependent | 6673 | standard
/-- In an open region of permissible ample corrections we may choose
the shifted discrepancy coordinates linearly independent over the rationals. -/
theorem chooseIndependent {r : ℕ} (q : Fin r → ℝ) (V : Set (Fin r → ℝ))
    (ho : IsOpen V) (hne : V.Nonempty) :
    ∃ t ∈ V, Independent (fun i => q i-t i) := by
  let S : {b : Fin r → ℚ // b ≠ 0} → Set (Fin r → ℝ) := fun b =>
    {x | ∑ i, (b.val i : ℝ) * (q i - x i) ≠ 0}
  have hoS (b) : IsOpen (S b) :=
    isOpen_ne_fun (continuous_finsetSum _ fun i _ => continuous_const.mul
      (continuous_const.sub (continuous_apply i))) continuous_const
  have hdS (b) : Dense (S b) := by
    rw [dense_iff_inter_open]
    rintro W hw ⟨x,hx⟩
    by_cases h : ∑ i, (b.val i : ℝ) * (q i - x i) = 0
    · obtain ⟨j, hj⟩ : ∃ j, b.val j ≠ 0 := by
        by_contra! hn
        exact b.property (funext hn)
      let y : ℝ → Fin r → ℝ := fun e i => x i + if j = i then e else 0
      have hy : Continuous y := by
        refine continuous_pi fun i => continuous_const.add ?_
        by_cases hij : j = i
        · simp only [ite_eq_left hij]
          exact continuous_id
        · simp only [ite_eq_right hij]
          exact continuous_const
      have hy0 : y 0 = x := by ext; simp [y]
      obtain ⟨e, he, hn⟩ := (dense_compl_singleton (0:ℝ)).inter_open_nonempty
        (y ⁻¹' W) (hw.preimage hy) ⟨0, by simpa [hy0] using hx⟩
      refine ⟨y e, he, ?_⟩
      change ∑ i, (b.val i : ℝ) * (q i - y e i) ≠ 0
      have hne : e ≠ 0 := hn
      simp only [y, ← sub_sub, mul_sub (b.val _ : ℝ) (_ - _), mul_ite, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, h]
      exact sub_ne_zero.mpr (Ne.symm (mul_ne_zero (by exact_mod_cast hj) hne))
    · exact ⟨x, hx, h⟩
  obtain ⟨x, hx, hs⟩ := (dense_iInter_of_isOpen hoS hdS).inter_open_nonempty V ho hne
  refine ⟨x, hx, fun b hb i => ?_⟩
  by_contra hn
  have hne' : b ≠ 0 := fun e => hn (congrFun e i)
  exact (Set.mem_iInter.mp hs ⟨b, hne'⟩) hb

omit alg in
theorem ungradedSections_eq (L : Divisor X) (hL : 0 ≤ L) (hi : IntegralDiv L) :
    (⋃ m : ℕ, {f : X.F | IsSection L ⊤ m f}) =
      {f | f = 0 ∨ ∀ P : Prime X, L P = 0 → 0 ≤ ord P f} := by
  ext f
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, h | h⟩
    · exact .inl h
    · exact .inr fun P hP => by simpa [hP] using h P trivial
  · rintro (hz | h)
    · exact ⟨0, .inl hz⟩
    · let b (P : Prime X) := (-ord P f).toNat
      let m := L.support.sup b
      refine ⟨m, .inr fun P _ => ?_⟩
      by_cases hP : L P = 0
      · simpa [hP] using h P hP
      have hm : b P ≤ m := Finset.le_sup (f := b) (Finsupp.mem_support_iff.mpr hP)
      have hb : -ord P f ≤ (m : ℤ) := Int.toNat_le.mp hm
      obtain ⟨z, hz⟩ := hi P
      have hz' : 0 < z := by
        have hpos : 0 < L P := lt_of_le_of_ne (hL P) (Ne.symm hP)
        rw [hz] at hpos
        exact_mod_cast hpos
      rw [hz, ← Int.cast_natCast, ← Int.cast_mul, Int.floor_intCast]
      have hh := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ z by omega) (Int.natCast_nonneg m)
      omega

include alg in
-- @supports graph:5 graph:6
-- @proof graph:evalFinite | 6740 | hard
/-- If the graded algebra of an effective divisor on an affine spread
is finitely generated, evaluating the grading variable at one generates
the ring of rational functions with poles confined to that divisor. -/
theorem evaluateAtOne (a : Modification X W) (hx : IsNormal X.S)
    (hw : IsAffine W.S) (hn : IsNormal W.S) (D : Divisor X) (he : 0 ≤ D)
    (hi : IntegralDiv D) (hf : FinitelyGeneratedOver a.f D) :
    FiniteType X {f | ∀ P : Prime X, D P = 0 → 0 ≤ ord P f} := by
  let ev := Polynomial.evalRingHom (1 : X.F)
  have hval : {f | ∀ P : Prime X, D P = 0 → 0 ≤ ord P f} =
      ev '' SectionAlgebra a.f D ⊤ := by
    ext f
    constructor
    · intro h
      have hsec : f ∈ ⋃ m : ℕ, {g | IsSection D ⊤ m g} := by
        rw [ungradedSections_eq D he hi]
        exact Or.inr h
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hsec
      refine ⟨Polynomial.monomial m f, ?_, by simp [ev]⟩
      intro i
      rw [Polynomial.coeff_monomial]
      by_cases hmi : m = i
      · subst i
        rw [Finsupp.single_eq_same]
        exact hm
      · rw [Finsupp.single_eq_of_ne (Ne.symm hmi)]
        exact Or.inl rfl
    · rintro ⟨p, hp, rfl⟩ P hP
      have := primeStalkDVR hx P
      let A := (algebraMap (X.S.presheaf.stalk P.val) X.S.functionField).range
      have hmem (i : ℕ) : p.coeff i ∈ A := by
        apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
        rcases hp i with hz | ht
        · simp [hz]
        · simpa [ord, hP] using ht P trivial
      apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp
      change Polynomial.eval 1 p ∈ A
      rw [Polynomial.eval_eq_sum_range]
      exact A.sum_mem fun i _ => by simpa using hmem i
  obtain ⟨G, hG, _, hgen⟩ := @hf ⟨⊤, isAffineOpen_top _⟩
    ⟨⟨genericPoint X.S, trivial⟩⟩
  let base := fun s : Γ(W.S, ⊤) => X.S.germToFunctionField ⊤ (a.f.appTop s)
  change SectionAlgebra a.f D ⊤ = (Subring.closure
    (Set.range (fun s => Polynomial.C (base s)) ∪ G) : Set _) at hgen
  obtain ⟨E, hE⟩ := finiteType_base a hw
  obtain ⟨F, hF⟩ := (hG.image ev).exists_finset_coe
  refine ⟨E ∪ F, ?_⟩
  rw [hval, hgen, ← Subring.coe_map, RingHom.map_closure, Set.image_union,
    ← Set.range_comp', Finset.coe_union, hF]
  have hev : (fun s => ev (Polynomial.C (base s))) = base := by ext; simp [ev]
  rw [hev, hE, ← Set.union_assoc, Subring.closure_union, Subring.closure_eq,
    ← Subring.closure_union]

-- @supports graph:5
-- @proof graph:retainedPoint | 6814 | standard
/-- When the point divisor has degree zero and every floor has
nonpositive degree, meeting its support supplies a degree-zero component
through the retained point. -/
theorem pointComponent {r : ℕ} (z v : Fin r → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hn : ∀ i, v i ≤ 0) (h0 : ∑ i, z i * v i = 0)
    (through : Set (Fin r)) (h : ∃ i ∈ through, 0 < z i) :
    ∃ i ∈ through, v i = 0 ∧ 0 < z i := by
  obtain ⟨i, hi, hpos⟩ := h
  refine ⟨i, hi, ?_, hpos⟩
  exact (hn i).eq_or_lt.resolve_right fun hneg =>
    hpos.ne' ((floorSigns z v hz hn).2 h0 i hneg)

include alg in
-- @supports graph:5 pt:inversion pt:average
-- @proof graph:minimalBasis | 6655 | hard
/-- General combinations of a finite set can be chosen to span it
and to attain its minimum simultaneously at a finite list of valuations. -/
theorem simultaneousMinimum (F : Finset T.F) (hf : F.Nonempty) (hz : 0 ∉ F)
    (V : Finset (T.F → ℝ)) (hv : ∀ v ∈ V, Weight T v) :
    ∃ G : Finset T.F, 0 ∉ G ∧ spanOf T G = spanOf T F ∧
      ∀ f ∈ G, ∀ v ∈ V, v f = idealOrder F v := by
  let := T.scalars
  have hspan (E : Finset T.F) :
      spanOf T E = (Submodule.span k (E : Set T.F) : Set T.F) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      simp only [scalar, ← Algebra.smul_def]
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        (Submodule.subset_span hi)
    · intro hx
      obtain ⟨a, _, ha⟩ := Submodule.mem_span_finset.mp hx
      exact ⟨a, by simpa only [scalar, ← Algebra.smul_def] using ha.symm⟩
  -- Both strict and weak valuation bounds cut out linear subspaces.
  let cut (v : V) (p : ℝ → Prop) (hp : Monotone p) : Submodule k T.F := {
    carrier := {x | x = 0 ∨ p (v.val x)}
    zero_mem' := Or.inl rfl
    add_mem' := by
      intro x y hx hy
      by_cases hxy : x + y = 0
      · exact Or.inl hxy
      by_cases hx0 : x = 0
      · simpa [hx0] using hy
      by_cases hy0 : y = 0
      · simpa [hy0] using hx
      refine Or.inr (hp ((hv v v.property).2.2.2 x y hx0 hy0 hxy) ?_)
      rcases min_choice (v.val x) (v.val y) with he | he
      · rw [he]; exact hx.resolve_left hx0
      · rw [he]; exact hy.resolve_left hy0
    smul_mem' := by
      intro c x hx
      by_cases h0 : c • x = 0
      · exact Or.inl h0
      have hc : algebraMap k T.F c ≠ 0 := by
        intro h
        exact h0 (by rw [Algebra.smul_def, h, zero_mul])
      have hx0 : x ≠ 0 := fun h => h0 (by rw [h, smul_zero])
      refine Or.inr ?_
      rw [Algebra.smul_def, (hv v v.property).2.2.1 _ _ hc hx0,
        (hv v v.property).2.1 c, zero_add]
      exact hx.resolve_left hx0
  }
  let M := Submodule.span k (F : Set T.F)
  let m : V → ℝ := fun v => idealOrder F v.val
  have hminimum (v : V) : ∃ x ∈ F, v.val x = m v ∧ ∀ y ∈ F, m v ≤ v.val y := by
    obtain ⟨x, hx, hmin⟩ := F.exists_min_image v.val hf
    have hleast : IsLeast {r | ∃ f ∈ F, f ≠ 0 ∧ r = v.val f} (v.val x) := by
      refine ⟨⟨x, hx, fun he => hz (he ▸ hx), rfl⟩, ?_⟩
      rintro _ ⟨y, hy, _, rfl⟩
      exact hmin y hy
    have hm : m v = v.val x := hleast.csInf_eq
    exact ⟨x, hx, hm.symm, by rw [hm]; exact hmin⟩
  have hlower (v : V) : M ≤ cut v (fun t => m v ≤ t) (fun _ _ h ht => ht.trans h) := by
    obtain ⟨_, _, _, hmin⟩ := hminimum v
    exact Submodule.span_le.mpr fun y hy => Or.inr (hmin y hy)
  let bad (v : V) := cut v (fun t => m v < t) (fun _ _ h ht => ht.trans_le h)
  let good : Set T.F := {x | x ∈ M ∧ x ≠ 0 ∧ ∀ v : V, v.val x = m v}
  have hgood : Submodule.span k good = M := by
    refine le_antisymm (Submodule.span_le.mpr (fun _ hx => hx.1)) ?_
    by_contra hfail
    -- Avoid the span of all good vectors as well as the strict cuts.
    let p : Option V → Submodule k M
      | none => (Submodule.span k good).comap M.subtype
      | some v => (bad v).comap M.subtype
    have hproper (i) : p i ≠ ⊤ := by
      intro he
      have hi (x : M) : x ∈ p i := by rw [he]; exact Submodule.mem_top
      cases i with
      | none => exact hfail (fun x hx => hi ⟨x, hx⟩)
      | some v =>
        obtain ⟨x, hx, heq, _⟩ := hminimum v
        have hbad : x = 0 ∨ m v < v.val x := hi ⟨x, Submodule.subset_span hx⟩
        exact (hbad.resolve_left (fun h => hz (h ▸ hx))).ne heq.symm
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hproper
    have hx0 : x.val ≠ 0 := fun h => hx none
      (show x.val ∈ Submodule.span k good from h.symm ▸ Submodule.zero_mem _)
    apply hx none
    change x.val ∈ Submodule.span k good
    refine Submodule.subset_span (show x.val ∈ good from ⟨x.property, hx0, ?_⟩)
    intro v
    have hle : x.val = 0 ∨ m v ≤ v.val x.val := hlower v x.property
    exact le_antisymm (le_of_not_gt fun h => hx (some v) (Or.inr h)) (hle.resolve_left hx0)
  have hfg : (Submodule.span k good).FG := hgood.symm ▸ Submodule.fg_span F.finite_toSet
  obtain ⟨G, hG, hgen⟩ := (Submodule.fg_span_iff_fg_span_finset_subset good).mp hfg
  refine ⟨G, fun h => (hG h).2.1 rfl, ?_, fun f hf v hv => (hG hf).2.2 ⟨v,hv⟩⟩
  rw [hspan, hspan, ← hgen, hgood]

/-! ### Rounding and persistence -/

/-- Balance the strict row by extra complementary functions of negative
floor order. The resulting rational row has plt residual boundary near
the floor. The old ideal is represented by a diluted minimal average. -/
def Balanced {Z : Chart T} (Y : Chart T) (B : Marks Z) (I : Finset T.F)
    (c t : ℚ) : Prop :=
  ∃ (n m : ℕ) (g : Fin n → T.F) (l : Fin m → T.F)
    (M : Fin B.count → Divisor Y.Y) (G : Fin n → Divisor Y.Y)
    (L : Fin m → Divisor Y.Y) (b : ℚ), 0 < n ∧ 0 < m ∧ 0 < b ∧
      (∀ i, Residual Y (B.f i) (M i)) ∧
      (∀ i, g i ∈ spanOf T I ∧ Y.v (g i) = idealOrder I Y.v ∧ Residual Y (g i) (G i)) ∧
      (∀ i, l i ∈ Y.C ∧ Y.v (l i) < 0 ∧ Residual Y (l i) (L i)) ∧
      (t:ℝ)*(B.val Y.v + (c:ℝ)*idealOrder I Y.v) + (b:ℝ)*(∑ i, Y.v (l i)) = Y.q ∧
      Along Y.K (Y.S.divisor +
        (t:ℝ) • ((∑ i, (B.e i:ℝ) • M i) + ((c:ℝ)/n) • ∑ i, G i) +
        (b:ℝ) • ∑ i, L i) Y.S.locus true

def CloseRows {Z : Chart T} (Y : Chart T) (B : Marks Z) (I : Finset T.F)
    (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t u : ℚ, 0 < t ∧ t < 1 ∧ 1-ε < (t:ℝ) ∧ 0 < u ∧
    |(u:ℝ)-c| < ε ∧ Balanced Y B I u t

include alg ch in
/-- This estimate needs only the location of the centres on the floor.
It also applies to the prime ideals used over a generic base. -/
theorem balancedEstimateAlong (hp : p.Prime) {Z : Chart T} (Y : Chart T)
    (B : Marks Z) (I : Finset T.F)
    (hi : I.Nonempty) (hz : 0 ∉ I) (c t : ℚ) (hc : 0 < c) (ht : 0 < t)
    (h : Balanced Y B I c t) (w : T.F → ℝ) (d : ℝ)
    (hq : Y.Q w d) (hw : ∀ x, Center Y.Y (w ∘ Y.ι.symm) x → x ∈ Y.S.locus)
    (hn : NonnegativeOn Y.C w) :
    (t:ℝ)*(B.val w + (c:ℝ)*idealOrder I w) ≤ d := by
  obtain ⟨n,m,g,l,M,G,L,b,hn',_,hb,hM,hG,hL,hbalance,halong⟩ := h
  have hQ := (Y.q_iff w d).mp hq
  obtain ⟨hwt,x,hx⟩ := hQ.2.1
  have hxS := hw x hx
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hcR : 0 < (c:ℝ) := by exact_mod_cast hc
  have htR : 0 < (t:ℝ) := by exact_mod_cast ht
  have hbR : 0 < (b:ℝ) := by exact_mod_cast hb
  let F := ∑ i, (B.e i:ℝ) • M i
  have h₁ : Value (w ∘ Y.ι.symm) (F + B.val Y.v • Y.S.divisor) (B.val w) :=
    Y.residual_value hx B.f M (fun i => (B.e i:ℝ)) hM
  have h₂ : Value (w ∘ Y.ι.symm)
      ((∑ i, G i) + ((n:ℝ)*idealOrder I Y.v) • Y.S.divisor) (∑ i, w (g i)) := by
    simpa only [one_smul,one_mul,(hG _).2.1,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] using
      Y.residual_value hx g G (fun _ => 1) (fun i => (hG i).2.2)
  have h₃ : Value (w ∘ Y.ι.symm)
      ((∑ i, L i) + (∑ i, Y.v (l i)) • Y.S.divisor) (∑ i, w (l i)) := by
    simpa only [one_smul,one_mul] using
      Y.residual_value hx l L (fun _ => 1) (fun i => (hL i).2.2)
  have h₂' := h₂.boundary_smul ((c:ℝ)/n)
  rw [smul_add,smul_smul,← mul_assoc,div_mul_cancel₀ _ hnR.ne'] at h₂'
  let D := Y.S.divisor + (t:ℝ) • (F + ((c:ℝ)/n) • ∑ i, G i) + (b:ℝ) • ∑ i, L i
  have hval : Value (w ∘ Y.ι.symm) (D - Y.bareBoundary)
      ((t:ℝ)*(B.val w + ((c:ℝ)/n)*(∑ i, w (g i))) + (b:ℝ)*(∑ i, w (l i))) := by
    have h' := ((h₁.plus hwt h₂').boundary_smul (t:ℝ)).plus hwt (h₃.boundary_smul (b:ℝ))
    convert h' using 1
    ext P
    simp only [D,Chart.bareBoundary,Finsupp.sub_apply,Finsupp.smul_apply,
      Finsupp.add_apply,smul_eq_mul,← hbalance]
    ring
  have htest := halong.pair_nonneg hp (hQ.shift_factorial Y.data.1 hval) hx hxS
  have hneg : 0 ≤ (b:ℝ)*(∑ i, w (l i)) :=
    mul_nonneg hbR.le (Finset.sum_nonneg fun i _ => hn _ (hL i).1)
  have hle : (c:ℝ)*idealOrder I w ≤ ((c:ℝ)/n)*(∑ i, w (g i)) := by
    have hm : (∑ _ : Fin n, idealOrder I w) ≤ ∑ i, w (g i) := by
      refine Finset.sum_le_sum fun i _ => Y.span_order hq (hG i).1 ?_
      exact (map_ne_zero Y.ι).mp (hG i).2.2.2.1
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hm
    have h' := mul_le_mul_of_nonneg_left hm (div_nonneg hcR.le hnR.le)
    rwa [← mul_assoc,div_mul_cancel₀ _ hnR.ne'] at h'
  exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hle) htR.le).trans
    ((le_add_of_nonneg_right hneg).trans (sub_nonneg.mp htest))

include alg ch in
-- @supports pt:comparison
-- @proof pt:evaluateBalanced | 7683 | hard
/-- At an exactly balanced plt row the coefficient of the floor
cancels. At any valuation over the point, nonnegativity of the
complementary lifts allows their nonnegative contribution to be dropped. -/
theorem balancedEstimate (hp : p.Prime) (hd : InRange p T) (Z Y : Chart T)
    (ha : Descendant Z Y) (B : Marks Z) (I : Finset T.F)
    (hi : I.Nonempty) (hz : 0 ∉ I) (c t : ℚ) (hc : 0 < c) (ht : 0 < t)
    (h : Balanced Y B I c t) (w : T.F → ℝ) (d : ℝ)
    (hq : Y.Q w d) (hw : Y.AtPoint w) (hn : NonnegativeOn Y.C w) :
    (t:ℝ)*(B.val w + (c:ℝ)*idealOrder I w) ≤ d := by
  refine balancedEstimateAlong hp Y B I hi hz c t hc ht h w d hq ?_ hn
  intro x hx
  obtain ⟨hS,hnef,him,hsup⟩ := Y.floor_data
  rw [← hsup]
  exact saturatedSupport Y.a Y.data.2.2.2.2.2.2.1 Y.barePair.1 Y.S.divisor hS hnef Y.w
    Y.closed him (show x ∈ Y.a.f ⁻¹' {Y.w} from Y.center_at_point hx hw)

include alg ch in
theorem strictSupportAlong (hp : p.Prime) {Z : Chart T} (Y : Chart T)
    (B : Marks Z) (I : Finset T.F)
    (hi : I.Nonempty) (hz : 0 ∉ I) (c : ℝ) (h : CloseRows Y B I c) :
    ∀ w d, Y.Q w d → (∀ x, Center Y.Y (w ∘ Y.ι.symm) x → x ∈ Y.S.locus) →
      NonnegativeOn Y.C w → B.val w + c * idealOrder I w ≤ d := by
  intro w d hq hw hn
  let f : ℝ × ℝ → ℝ := fun x => x.1 * (B.val w + x.2 * idealOrder I w)
  have hf : Continuous f := continuous_fst.mul (continuous_const.add
    (continuous_snd.mul continuous_const))
  have hl : (1,c) ∈ closure {x | f x ≤ d} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, u, ht, ht', htε, hu, huε, hbal⟩ := h ε hε
    refine ⟨((t:ℝ),(u:ℝ)), balancedEstimateAlong hp Y B I hi hz u t hu ht
      hbal w d hq hw hn, ?_⟩
    rw [dist_comm, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    have ht1 : (t:ℝ) < 1 := by exact_mod_cast ht'
    exact ⟨abs_lt.mpr ⟨by dsimp; linarith, by dsimp; linarith⟩, huε⟩
  rw [(isClosed_le hf (continuous_const (y := d))).closure_eq] at hl
  change f (1,c) ≤ d at hl
  simpa [f] using hl

include alg ch in
-- @supports pt:comparison pt:4
-- @proof pt:strictSupport | 7692 | hard
/-- The strict supporting inequality follows by taking a limit of
balanced rational rows without requiring a common set of auxiliary lifts. -/
theorem strictSupport (hp : p.Prime) (hd : InRange p T) (Z Y : Chart T)
    (ha : Descendant Z Y) (B : Marks Z) (I : Finset T.F)
    (hi : I.Nonempty) (hz : 0 ∉ I) (c : ℝ) (h : CloseRows Y B I c) :
    Supports Y B.val I c := by
  intro w d hq hw hn
  refine strictSupportAlong hp Y B I hi hz c h w d hq ?_ hn
  intro x hx
  obtain ⟨hS,hnef,him,hsup⟩ := Y.floor_data
  rw [← hsup]
  exact saturatedSupport Y.a Y.data.2.2.2.2.2.2.1 Y.barePair.1 Y.S.divisor hS hnef Y.w
    Y.closed him (show x ∈ Y.a.f ⁻¹' {Y.w} from Y.center_at_point hx hw)

-- @supports pt:comparison
-- @proof pt:equalitySupport | 7648 | standard
/-- At equality of the floor order and the row, inversion already
gives the supporting inequality for every test valuation over the point. -/
theorem equalitySupport (Y : Chart T) (B : (T.F → ℝ) → ℝ) (I : Set T.F)
    (c : ℝ) (h : Inverted Y B I c) (he : (Y.q:ℝ) = B Y.v + c*idealOrder I Y.v) :
    Supports Y B I c := by
  intro v d hq hp _
  have hq' := hq
  obtain ⟨a, s, _, hs, _⟩ := hq
  have hi := h v d s hq' hp hs
  rw [he, add_sub_cancel_left, sub_self, zero_mul] at hi
  linarith

def Selected {Z : Chart T} (B : Marks Z) (X Y : Chart T) (I : Finset T.F)
    (t : ℚ) (c ρ : ℝ) : Prop :=
  Descendant Z X ∧ Transition X Y ∧ Y.Failed ∧ GeneratesIdeal X I ∧
    c-ρ < (t:ℝ) ∧ (t:ℝ) < threshold X B.val ∧ MarkedPair Y B I t ∧
    B.val Y.v + (t:ℝ)*idealOrder I Y.v < Y.q

/-- Successive choices keeping a fixed background, including the
prescriptions of higher pole modules and the upper order inequalities. -/
structure Tower {Z : Chart T} (B : Marks Z) (X : Chart T) (a : ℝ) where
  Y : ℕ → Chart T
  start : Y 0 = X
  step : ∀ i, Transition (Y i) (Y (i+1))
  failed : ∀ i, (Y i).Failed
  pole : ∀ i : ℕ, ∀ f ∈ X.C, -((i:ℝ)+1) ≤ X.v f → f ∈ (Y (i+1)).A
  upper : ∀ i, ((Y (i+1)).q:ℝ) ≤ B.val (Y (i+1)).v +
    a * idealOrder (Y i).m (Y (i+1)).v

-- @supports pt:4
-- @proof pt:fieldRatio | 7738 | standard
/-- Equality for a positive integral system order and rational marked
values makes the supremum rational. -/
theorem rationalByOrder (q b : ℚ) (m : ℕ) (hm : 0 < m) (c : ℝ)
    (h : (q:ℝ) = b + c*m) : ∃ t : ℚ, c = t := by
  refine ⟨(q-b)/m, ?_⟩
  push_cast
  exact (eq_div_iff (by exact_mod_cast hm.ne' : (m:ℝ) ≠ 0)).mpr (by linarith)

-- @supports pt:4
-- @proof pt:noIncrease | 7740 | routine
/-- A saturated row with positive ideal value cannot remain supporting
after increasing its system coefficient. -/
theorem noIncrease (q b c d m : ℝ) (hm : 0 < m) (he : q = b+c*m)
    (h : b+d*m ≤ q) : d ≤ c := by
  exact le_of_mul_le_mul_right (by linarith : d*m ≤ c*m) hm


/-! ### Selecting finitely many profiles and the final diagonal sequence -/

/-- Data fixed before choosing a finite list in the character kernel.
The rows are normalized at the smooth prime but no approximating
sequence is part of these data. -/
structure Profiles (J : Prime X) (Θ : Divisor X) (C : Set X.F) where
  pos : 0 < 1 - Θ J
  n : ℕ
  P : Fin (n+1) → Profile X
  unit : ∀ i, evaluate (P i) (primeWeight J Θ) = 1
  nonneg : NonnegativeOn C (primeWeight J Θ)
  b : X.F
  mem : b ∈ C
  c : ℝ
  hc : 0 < c
  scale : c * primeWeight J Θ b = 1

variable {J : Prime X} {Θ : Divisor X} {C : Set X.F}

def Isolates (H : Profiles J Θ C) : Prop :=
  ∀ w q l, SameResidue C (primeWeight J Θ) w → Scores J Θ w q l →
    0 < q → (∀ i, q ≤ evaluate (H.P i) w) → Proportional w (primeWeight J Θ)

/-- A single prime suffices for each finite list at each precision.
The lower-bound constant is independent of both choices. -/
def Samples (H : Profiles J Θ C) (B : ℝ) : Prop :=
  ∀ F : Finset X.F, (∀ f ∈ F, f ∈ C ∧ 0 < primeWeight J Θ f) →
    ∀ N : ℕ, ∃ (v : X.F → ℝ) (q l j : ℝ), Divisorial X v ∧ Scores J Θ v q l ∧
      Value v J.divisor j ∧ 0 < l ∧ (N:ℝ)*l < j ∧
      (∀ i, q ≤ evaluate (H.P i) v) ∧
      ∀ f ∈ F, -B * primeWeight J Θ f * l ≤ v f - H.c * primeWeight J Θ f * v H.b

-- @supports pt:buildSequence
-- @proof pt:diagonal | 7965 | standard
/-- Exhausting the countable kernel by finite lists gives the required
sequence, with the original rows, distinguished function and constant. -/
theorem diagonalSequence (H : Profiles J Θ C) (hC : C.Countable)
    (B : ℝ) (hb : 0 ≤ B) (h : Samples H B) :
    ∃ D : ResidualData J Θ C, D.b = H.b ∧ D.c = H.c ∧ Set.range D.rows = Set.range H.P := by
  obtain ⟨g, hg⟩ := hC.exists_eq_range ⟨H.b, H.mem⟩
  let F : ℕ → Finset X.F := fun i =>
    ((Finset.range i).image g).filter (fun f => 0 < primeWeight J Θ f)
  have hF (i : ℕ) : ∀ f ∈ F i, f ∈ C ∧ 0 < primeWeight J Θ f := by
    intro f hf
    obtain ⟨hmem, hpos⟩ := Finset.mem_filter.mp hf
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hmem
    exact ⟨hg.symm ▸ Set.mem_range_self n, hpos⟩
  choose v q l j hs using fun i => h (F i) (hF i) i
  refine ⟨{
    positive := H.pos
    count := H.n
    rows := H.P
    normalized := H.unit
    u_nonnegative := H.nonneg
    b := H.b
    mem := H.mem
    c := H.c
    c_positive := H.hc
    scale := H.scale
    sequence := v
    L := l
    Q := q
    divisorial := fun i => (hs i).1
    scores := fun i => (hs i).2.1
    transverse := fun i => (hs i).2.2.2.1
    divergent := ?_
    upper := fun i => (hs i).2.2.2.2.2.1
    bound := ⟨B, hb, ?_⟩
  }, rfl, rfl, rfl⟩
  · intro M
    obtain ⟨n, hn⟩ := exists_nat_gt M
    filter_upwards [eventually_ge_atTop n] with i hi
    have hMi : M ≤ (i:ℝ) := hn.le.trans (Nat.cast_le.mpr hi)
    exact ⟨j i, (hs i).2.2.1, lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hMi (hs i).2.2.2.1.le) (hs i).2.2.2.2.1⟩
  · intro f hf hpos
    rw [hg] at hf
    obtain ⟨n, rfl⟩ := hf
    filter_upwards [eventually_gt_atTop n] with i hi
    exact (hs i).2.2.2.2.2.2 _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hi, rfl⟩, hpos⟩)

private theorem order_chart {V : X.S.Opens} [Nonempty V] (hX : IsNormal X.S)
    (P : Prime X) (hP : P.val ∈ V) (s : Γ(X.S,V)) :
    0 ≤ ord P (algebraMap Γ(X.S,V) X.S.functionField s) := by
  have := primeStalkDVR hX P
  exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp
    ⟨X.S.presheaf.germ V P.val hP s, X.S.algebraMap_germ_eq_germToFunctionField hP s⟩

private theorem affine_generators {U : X.S.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    FiniteType X (Set.range (algebraMap Γ(X.S,U) X.S.functionField)) := by
  have hft : LocallyOfFiniteType X.toSpec := by
    obtain ⟨n, i, _, hi, e⟩ := X.quasiProjective
    have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
    rw [← e]
    infer_instance
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  have he : e.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso e).2
  have hl : U ≤ X.toSpec ⁻¹ᵁ ⊤ := le_top
  have hg := X.toSpec.finiteType_appLE (isAffineOpen_top _) (V := U) hU hl
  refine finiteType_range ((X.toSpec.appLE ⊤ U hl).hom.comp e.hom)
    (hg.comp he) (algebraMap Γ(X.S,U) X.S.functionField) fun c => ?_
  have hx : genericPoint X.S ∈ U :=
    ((genericPoint_spec X.S).mem_open_set_iff U.isOpen).mpr (by simpa using (inferInstance : Nonempty U))
  exact X.S.presheaf.germ_res_apply (homOfLE hl) _ hx (X.toSpec.appTop (e c))

private theorem value_generators (hx : IsNormal X.S) (ht : Θ J < 1)
    {D : Divisor X} (hd : RCartier D) :
    ∃ F : Finset X.F, ∀ w, Centered X w → (∀ f ∈ F, w f = primeWeight J Θ f) →
      Value w D ((1 - Θ J)⁻¹ * D J) := by
  obtain ⟨V,r,c,f,hV,hf,hD⟩ := hd.localData J.val
  obtain ⟨_,⟨U,hU,rfl⟩,hJ,hUV⟩ := X.S.isBasis_affineOpens.exists_subset_of_mem_open hV V.isOpen
  have : Nonempty U := ⟨⟨_,hJ⟩⟩
  obtain ⟨E,hE⟩ := affine_generators hU
  refine ⟨E ∪ Finset.univ.image f, fun w hw he => ?_⟩
  obtain ⟨x,hc⟩ := hw.2
  have hnn : Subring.closure (Set.range (scalar X) ∪ (E : Set X.F)) ≤ hw.1.ring.toSubring := by
    apply Subring.closure_le.mpr
    rintro g (⟨a,rfl⟩ | hg)
    · exact (hw.1.2.1 a).ge
    have hg' : g ∈ Set.range (algebraMap Γ(X.S,U) X.S.functionField) := by
      rw [hE]
      exact Subring.subset_closure (Or.inr hg)
    obtain ⟨s,rfl⟩ := hg'
    change 0 ≤ w _
    rw [he _ (Finset.mem_union_left _ hg),primeWeight]
    exact div_nonneg (by exact_mod_cast order_chart hx J hJ s) (sub_pos.mpr ht).le
  have hxU : x ∈ U := (hc.affine_iff hw.1 U hU).mpr (fun s =>
    hnn (show algebraMap Γ(X.S,U) X.S.functionField s ∈
        (Subring.closure (Set.range (scalar X) ∪ (E : Set X.F)) : Set X.F) by
      rw [← hE]; exact Set.mem_range_self _))
  refine ⟨x,V,r,c,f,hc,hUV hxU,hf,hD,?_⟩
  rw [hD J hV, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
    primeWeight,div_eq_inv_mul,mul_left_comm]

private theorem complement_generators (hx : IsNormal X.S) (hw : IsNormal W.S)
    (ha : IsAffine W.S) (a : Modification X W) (D : Prime W) (J : Prime X) (Θ : Divisor X)
    (E : Finset X.F) :
    ∃ F : Finset X.F, (F : Set X.F) ⊆ Complement a D ∧ 0 ∉ F ∧
      ∀ w, Weight X w → (∀ f ∈ F, w f = primeWeight J Θ f) →
      ∀ f ∈ E, w f = primeWeight J Θ f := by
  have := primeStalkDVR hx J
  have := functionField_isFractionRing_of_isAffineOpen W.S ⊤ (isAffineOpen_top W.S)
  let φ := fun s : Γ(W.S,⊤) => a.pull (algebraMap Γ(W.S,⊤) W.S.functionField s)
  have hφ (s) : φ s ∈ Complement a D := by
    refine Or.inr fun P _ => ?_
    rw [show a.pull.symm (φ s) = _ from a.pull.symm_apply_apply _]
    exact order_chart hw P trivial s
  choose y z _ he using fun f : X.F =>
    IsFractionRing.div_surjective Γ(W.S,⊤) (a.pull.symm f)
  let B := E.image (φ ∘ y) ∪ E.image (φ ∘ z)
  refine ⟨B.erase 0,?_,Finset.notMem_erase _ _,fun w h heq f hf => ?_⟩
  · intro t ht
    rcases Finset.mem_union.mp (Finset.mem_erase.mp ht).2 with hy | hz
    · obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hy
      exact hφ _
    · obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hz
      exact hφ _
  have hrepr : f = φ (y f) / φ (z f) := by
    apply a.pull.symm.injective
    rw [map_div₀,show a.pull.symm (φ (y f)) = _ from a.pull.symm_apply_apply _,
      show a.pull.symm (φ (z f)) = _ from a.pull.symm_apply_apply _]
    exact (he f).symm
  rw [hrepr]
  by_cases hy : φ (y f) = 0
  · simp [hy,h.1,primeWeight,ord]
  by_cases hz : φ (z f) = 0
  · simp [hz,h.1,primeWeight,ord]
  have hy' := heq (φ (y f)) (Finset.mem_erase.mpr ⟨hy,
    Finset.mem_union_left _ (Finset.mem_image_of_mem (φ ∘ y) hf)⟩)
  have hz' := heq (φ (z f)) (Finset.mem_erase.mpr ⟨hz,
    Finset.mem_union_right _ (Finset.mem_image_of_mem (φ ∘ z) hf)⟩)
  unfold primeWeight ord at *
  rw [Scheme.ord_div _ hy hz,Int.cast_sub,sub_div,div_eq_mul_inv,
    h.2.2.1 _ _ hy (inv_ne_zero hz),h.inverse, hy',hz']
  simp only [sub_eq_add_neg]


include alg ch in
-- @supports pt:buildSequence pt:6
-- @proof pt:finiteCoordinates | 7843 | hard
/-- A finite list of complement functions suffices to test whether a
normalized valuation is the given prime order. Include numerators and
denominators of generators of an affine chart and a prime equation. -/
theorem finiteCoordinates (hp : p.Prime) (hx : Regular X) (hw : IsNormal W.S)
    (ha : IsAffine W.S) (a : Modification X W) (D : Prime W)
    (hj : SmoothPrime J) (ht : Θ J < 1) :
    ∃ F : Finset X.F, (F : Set X.F) ⊆ Complement a D ∧ 0 ∉ F ∧
      ∀ w l, Scores J Θ w 1 l → (∀ f ∈ F, w f = primeWeight J Θ f) →
        Proportional w (primeWeight J Θ) := by
  obtain ⟨A,hA⟩ := value_generators hx.normal ht (hx.realCartier Θ)
  obtain ⟨B,hB⟩ := value_generators hx.normal ht (hx.realCartier J.divisor)
  obtain ⟨F,hF,hF0,hE⟩ := complement_generators hx.normal hw ha a D J Θ (A ∪ B)
  refine ⟨F,hF,hF0,fun w l hs he => ?_⟩
  obtain ⟨d,t,j,hdis,htv,hjv,hdt,_⟩ := hs
  have hc := hdis.choose_spec.2.1
  have he' := hE w hc.1 he
  have ht' := Value.unique hc.1 hx.normal htv
    (hA w hc fun f hf => he' f (Finset.mem_union_left _ hf))
  have hj' := Value.unique hc.1 hx.normal hjv
    (hB w hc fun f hf => he' f (Finset.mem_union_right _ hf))
  rw [show J.divisor J = 1 by simp [Prime.divisor],mul_one] at hj'
  by_contra hm
  have hp' : 0 < j := hj'.symm ▸ inv_pos.mpr (sub_pos.mpr ht)
  have hlt := strict_smooth_score hx hj ht hdis hjv hp' hm
  linarith [inv_mul_cancel₀ (sub_pos.mpr ht).ne']

-- @supports pt:buildSequence
-- @proof pt:finiteRows | 7863 | standard
/-- Two-sided profile bounds force equality of the normalized values
of the marked functions by subtraction of adjacent rows. -/
theorem finiteRows (n : ℕ) (e c u v : ℕ → ℝ)
    (he : ∀ i < n, 0 < e i)
    (hu : ∀ j ≤ n, (∑ i ∈ Finset.range j, e i*u i) + c j = 1)
    (hv : ∀ j ≤ n, (∑ i ∈ Finset.range j, e i*v i) + c j ≤ 1)
    (hw : ∀ j ≤ n, 1 ≤ (∑ i ∈ Finset.range j, e i*v i) + c j) :
    ∀ i < n, v i = u i := by
  intro i hi
  have eq (j : ℕ) (hj : j ≤ n) :
      (∑ l ∈ Finset.range j, e l * v l) = ∑ l ∈ Finset.range j, e l * u l :=
    add_right_cancel ((le_antisymm (hv j hj) (hw j hj)).trans (hu j hj).symm)
  have hs := eq (i+1) hi
  rw [Finset.sum_range_succ, Finset.sum_range_succ, eq i hi.le] at hs
  exact mul_left_cancel₀ (he i hi).ne' (add_left_cancel hs)

-- @supports pt:buildSequence pt:average
-- @proof pt:equalPowers | 7884 | standard
/-- A finite list of functions of positive prime order can be raised
to positive integral powers to share the order of one power of b. -/
theorem equalPowers (H : Profiles J Θ C) (F : Finset X.F)
    (h : ∀ f ∈ F, 0 < primeWeight J Θ f) :
    ∃ (m : ℕ) (n : X.F → ℕ), 0 < m ∧ ∀ f ∈ F, 0 < n f ∧
      (n f : ℝ)*primeWeight J Θ f = m/H.c := by
  let a := fun f => (ord J f).toNat
  have hp (f : X.F) (hf : 0 < primeWeight J Θ f) :
      0 < a f ∧ (a f : ℝ) = (ord J f : ℝ) := by
    have h' : (0:ℝ) < (ord J f : ℝ) := (div_pos_iff_of_pos_right H.pos).mp hf
    have hf' : 0 < ord J f := by exact_mod_cast h'
    have hcast : (↑(a f) : ℤ) = ord J f := Int.toNat_of_nonneg hf'.le
    have hp' : (0:ℤ) < ↑(a f) := hcast.symm ▸ hf'
    exact ⟨by exact_mod_cast hp', by rw [← Int.cast_natCast, hcast]⟩
  have hb : 0 < primeWeight J Θ H.b :=
    pos_of_mul_pos_right (H.scale.symm ▸ zero_lt_one) H.hc.le
  let m := ∏ f ∈ F, a f
  have hm : 0 < m := Finset.prod_pos fun f hf => (hp f (h f hf)).1
  refine ⟨m, fun f => (m / a f) * a H.b, hm, ?_⟩
  intro f hf
  have hdiv : a f ∣ m := Finset.dvd_prod_of_mem a hf
  have hmul := Nat.div_mul_cancel hdiv
  have he : (↑(m / a f) : ℝ) * (a f:ℝ) = m := by exact_mod_cast hmul
  have hpos : 0 < m / a f := Nat.div_pos (Nat.le_of_dvd hm hdiv) (hp f (h f hf)).1
  refine ⟨Nat.mul_pos hpos (hp H.b hb).1, ?_⟩
  have hscale : primeWeight J Θ H.b = 1 / H.c :=
    (eq_div_iff H.hc.ne').mpr ((mul_comm _ _).trans H.scale)
  rw [← mul_one_div, ← hscale, primeWeight, primeWeight, Nat.cast_mul,
    ← (hp f (h f hf)).2, ← (hp H.b hb).2, ← he]
  ring

-- @supports pt:buildSequence
-- @proof pt:thresholdDrop | 7944 | routine
/-- The upper row at the isolated cluster and the supporting inequality
for the new background compute the exact threshold loss. -/
theorem exactDrop (c d η t b m : ℝ) (ht : 0 < t) (hc : 1 = b+c/t)
    (hm : m ≤ 1/t) (hd : 0 ≤ d) (hu : 1 ≤ b+η/t+d*m)
    (hl : b+(η+d)/t ≤ 1) : d = c-η := by
  have hm' := mul_le_mul_of_nonneg_left hm hd
  rw [mul_one_div] at hm'
  have he : (η + d) / t = c / t := by
    rw [add_div] at hl ⊢
    linarith
  have he' := (div_left_inj₀ ht.ne').mp he
  linarith

include alg ch in
-- @supports pt:buildSequence
-- @proof pt:isolatedLimit | 7937 | hard
/-- A cluster satisfying the old rows and having the correct residue
is proportional to the isolated prime. Normalizing and attaining one
row makes this equality of valuations. -/
theorem isolatedLimit (hp : p.Prime) (hx : Regular X) (H : Profiles J Θ C)
    (hi : Isolates H) (w : X.F → ℝ) (l : ℝ)
    (hr : SameResidue C (primeWeight J Θ) w) (hs : Scores J Θ w 1 l)
    (hu : ∀ i, 1 ≤ evaluate (H.P i) w) : w = primeWeight J Θ := by
  obtain ⟨r, hr, hprop⟩ := hi w 1 l hr hs zero_lt_one hu
  have hlow : 1 ≤ r := by
    have hev : evaluate (H.P 0) w = r * evaluate (H.P 0) (primeWeight J Θ) := by
      unfold evaluate Finsupp.sum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (H.P 0) i * w i = r * ((H.P 0) i * primeWeight J Θ i)
      rw [hprop, mul_left_comm]
    simpa [hev, H.unit] using hu 0
  have hr' := div_pos hr H.pos
  have hscaled (f : X.F) : w f = (r / (1 - Θ J)) * (ord J f : ℝ) := by
    rw [hprop, primeWeight]
    ring
  obtain ⟨a, t, j, hd, ht, _, hq, _⟩ := hs
  have ha := discrepancy_ge_prime_order hx J hr' hscaled hd
  have hn : IsNormal X.S := by
    obtain ⟨_, h, _⟩ := hd
    exact h.1
  have he := value_of_prime_order hn J hr' hscaled ht
  have hup : r ≤ 1 := by
    calc
      r = r / (1 - Θ J) * (1 - Θ J) := (div_mul_cancel₀ r H.pos.ne').symm
      _ = r / (1 - Θ J) - t := by rw [he]; ring
      _ ≤ 1 := by linarith
  exact funext fun f => by rw [hprop, le_antisymm hup hlow, one_mul]

include alg ch in
-- @supports pt:buildSequence
-- @proof pt:chooseLatePrime | 7967 | hard
/-- In a normalized sequence approaching the isolated prime, with the
prime itself eventually absent, one can make the ratio of prime order
to positive transverse discrepancy arbitrarily large. -/
theorem chooseLatePrime (hp : p.Prime) (hx : Regular X) (hj : SmoothPrime J)
    (ht : Θ J < 1) (v : ℕ → X.F → ℝ) (l : ℕ → ℝ)
    (hd : ∀ i, Divisorial X (v i)) (hs : ∀ i, Scores J Θ (v i) 1 (l i))
    (hm : ∀ᶠ i in atTop, ¬Proportional (v i) (primeWeight J Θ))
    (hc : Tendsto v atTop (𝓝 (primeWeight J Θ))) (N : ℕ) :
    ∀ᶠ i in atTop, 0 < l i ∧ ∃ j, Value (v i) J.divisor j ∧ (N:ℝ)*l i < j := by
  let u := primeWeight J Θ
  let r := (1 - Θ J)⁻¹
  have hr : 0 < r := inv_pos.mpr (sub_pos.mpr ht)
  have hu (f) : u f = r * (ord J f : ℝ) := by
    exact div_eq_inv_mul _ _
  have hcv (i) : Centered X (v i) := by
    obtain ⟨_, _, _, h, _⟩ := hs i
    exact h.choose_spec.2.1
  have hcu : Centered X u :=
    ⟨weight_limit (fun i => (hcv i).1) hc, J.val, center_of_prime_order hx.normal J hr hu⟩
  have hcont (D : Divisor X) : ∃ e : ℕ → ℝ, (∀ i, Value (v i) D (e i)) ∧
      Tendsto e atTop (𝓝 (r * D J)) := by
    obtain ⟨e, he, hd⟩ := RCartier.continuous_value hx.normal D (hx.realCartier D)
    refine ⟨e ∘ v, fun i => hd _ (hcv i), ?_⟩
    rw [← value_of_prime_order hx.normal J hr hu (hd _ hcu)]
    apply (he u hcu).tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨hc, Eventually.of_forall hcv⟩
  obtain ⟨t, ht', htt⟩ := hcont Θ
  obtain ⟨j, hj', htj⟩ := hcont J.divisor
  have h1 : J.divisor J = 1 := by simp [Prime.divisor]
  rw [h1,mul_one] at htj
  have hl (i) : 1 + t i - j i = l i := by
    obtain ⟨a,b,d,ha,hb,hjv,hq,hl⟩ := hs i
    rw [Value.unique (hcv i).1 hx.normal (ht' i) hb,
      Value.unique (hcv i).1 hx.normal (hj' i) hjv]
    linarith
  have hlt : Tendsto l atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := (1:ℝ))).add htt).sub htj).congr hl
    have h0 : 1 + r * Θ J - r = 0 := by
      have h1 := inv_mul_cancel₀ (sub_pos.mpr ht).ne'
      change r * (1 - Θ J) = 1 at h1
      linarith
    rwa [h0] at h
  have hbound : Tendsto (fun i => j i - N * l i) atTop (𝓝 r) := by
    simpa using htj.sub (hlt.const_mul (N:ℝ))
  filter_upwards [hm, htj.eventually (Ioi_mem_nhds hr), hbound.eventually (Ioi_mem_nhds hr)]
    with i hmi hji hbi
  refine ⟨?_, j i, hj' i, sub_pos.mp hbi⟩
  obtain ⟨a,b,d,ha,hb,hjv,_,hl'⟩ := hs i
  rw [hl', sub_pos]
  exact strict_smooth_score hx hj ht ha hjv
    ((Value.unique (hcv i).1 hx.normal (hj' i) hjv) ▸ hji) hmi

/-- A marked tower stores each point ideal before that stage's transition.
The order comparison on a later floor uses the later point ideal in every row. -/
structure MarkingTower (Z : Chart T) where
  Y : ℕ → Chart T
  start : Descendant Z (Y 0)
  next : ∀ i, Descendant (Y i) (Y (i+1))
  f : ℕ → T.F
  listed : Set.range f = (Y 0).C \ {0}
  e : ℕ → ℚ
  weight : ∀ i, 0 < e i
  c : ℕ → ℚ
  pos : ∀ i, 0 < c i
  I : ℕ → Finset T.F
  generates : ∀ i, GeneratesIdeal (Y i) (I i)
  P : ℕ → Chart T
  selected : ∀ i, Transition (Y i) (P i) ∧ Descendant (P i) (Y (i+1))
  supports : ∀ j, Supports (P j)
    (fun v => ∑ i ∈ Finset.range j, (e i:ℝ) * v (f i)) (I j) (c j)
  rows : ∀ j l, j ≤ l → ((P l).q:ℝ) ≤
    (∑ i ∈ Finset.range j, (e i:ℝ) * (P l).v (f i)) + (c j:ℝ)*idealOrder (I l) (P l).v
  cofinal : ∀ f ∈ (Y 0).C, ∃ i, f ∈ (Y i).A
  half : ∀ l, (∑ i ∈ Finset.range l, (e i:ℝ) * (P l).v (f i)) ≤ ((P l).q:ℝ)/2

include alg ch in
-- @supports pt:buildSequence
-- @proof pt:lcPrime | 7800 | research
/-- A rational-valued lc valuation for a log smooth pair is a scaled
prime order. The discrepancy forces its centre onto the unit strata. -/
theorem rationalLcPrime (hp : p.Prime) (hx : Regular X) (K B : Divisor X)
    (hs : ∀ x, SNCAt B x) (hl : SubLC K B) (u : X.F → ℝ)
    (hu : PairDiscrepancy K B u 0) (hnt : ∃ f, u f ≠ 0)
    (hr : ∀ f, ∃ r : ℚ, u f = r) : Divisorial X u := by
  exact lc_rational_divisorial hp hx K B hs hl hu hnt hr

end BCHM.Graphs
end
end
