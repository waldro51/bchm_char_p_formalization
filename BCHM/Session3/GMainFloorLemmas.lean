module

public import BCHM.Session3.GMainDownstream
import BCHM.Induction
public import BCHM.Session3.GStepsLength
import BCHM.Divisors
import BCHM.Numerical
import BCHM.Session3.ValRegular
import BCHM.Session3.GStepsChartSNC
import BCHM.Session3.GStepsInversionEndpoint
import BCHM.Session3.GMainShrink
import BCHM.Session4.FibreDimensions
import BCHM.Session4.ExDimension

/-!
The program used below runs only in dimensions strictly smaller than
the original variety. The comparison and generic-point arguments take
this program as an explicit parameter. In particular the construction
of the generic tower does not use the pointwise transitions proved here.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical

universe u

namespace BCHM.Graphs

variable {k : Type u} [Field k] {X Y W T U : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

theorem previous_program (hp : p.Prime) (hd : InRange p X)
    {n : ℕ} (hn : topologicalKrullDim X.S = n) (hpos : 0 < n) :
    Through.{u} p (n-1) := by
  have hr : n < p := by
    have h := hd.2
    rw [hn] at h
    exact_mod_cast h
  have h5 := hd.1
  suffices all : ∀ d : ℕ, d < n → Through.{u} p d from all (n-1) (by omega)
  intro d
  induction d with
  | zero =>
    intro _ L _ _ _ m hm
    exact startInduction p hp h5 L m (by omega)
  | succ d ih =>
    intro h
    by_cases hsmall : d+1 ≤ 1
    · intro L _ _ _ m hm
      exact startInduction p hp h5 L m (by omega)
    have hr' : max 5 (d+1) < p := by omega
    have h2 : 2 ≤ d+1 := by omega
    have prior : Through.{u} p (d+1-1) := ih (by omega)
    exact closeDimension p (d+1) hp hr' h2 prior (nextInputs p (d+1) hp hr' h2 prior)

include alg ch in
-- @proof pre:exceptionalEndpoint | 5874 | frontier
/-- On a regular model with all exceptional primes in the floor and
spanning the relative space, an ample fractional summand gives a nef
endpoint with strict discrepancy gain for every contracted prime. -/
theorem exceptionalEndpoint (hp : p.Prime) (hd : InRange p X) (a : Modification X W)
    (hw : IsNormal W.S) (hx : Regular X) (K B : Divisor X)
    (hb : Dlt K B) (hr : RationalDiv B) {r : ℕ} (E : Fin r → Prime X)
    (hE : Enumerates a E) (he : ∀ i, B (E i) = 1) (hs : Spanning a E)
    (ha : AmpleFraction a.f B) :
    ∃ (φ : BirationalContraction a.f) (L G : Divisor φ.Y), QFactorial φ.Y ∧
      TransformsTo φ K L ∧ TransformsTo φ B G ∧ Dlt L G ∧
      Negative φ (K+B) (L+G) ∧ Nef φ.ρ (L+G) := by
  obtain ⟨n,hn⟩ := Session4.dimensionNatural X
  by_cases hpos : 0 < n
  · exact exceptional_endpoint_of_through hp hd hn (previous_program hp hd hn hpos)
      a hw hx K B hb hr E hE he hs ha
  have hzero : topologicalKrullDim X.S = 0 := by rw [hn,show n = 0 by omega,Nat.cast_zero]
  have := Session4.pointSubsingleton (U := X) hzero
  have hf : QFactorial X := fun D hD => ⟨1,one_pos,by simpa using hx.integralCartier D hD⟩
  have hnX := hb.1.2.1.1
  let id := Modification.identity X
  let φ : BirationalContraction a.f :=
    ⟨X,hnX,a.f,a.projective,X,hnX,id,id,rfl,fun _ h => h⟩
  have ht (D : Divisor X) : TransformsTo φ D D := fun _ _ _ hp hq =>
    congrArg D (Subtype.ext (hq.symm.trans hp))
  have hD := hb.1.2.1.2.2
  obtain ⟨A,hA,_,_⟩ := pullbackExists hnX hnX id (K+B) hD
  have hneg : Negative φ (K+B) (K+B) :=
    ⟨⟨hD,fun J => ⟨A J,A J,hA J,hA J,le_rfl,fun _ => rfl⟩⟩,
      fun _ h h' => (h' h).elim⟩
  refine ⟨φ,K,B,hf,ht _,ht _,hb,hneg,(nefCurveCriterion _ a.projective hnX _ hD).mpr ?_⟩
  intro C _
  obtain ⟨x,y,hxy⟩ := C.nonconstant
  exact (hxy (Subsingleton.elim _ _)).elim

include alg ch in
-- @supports pre:inversion
-- @proof pre:lcNear | 5934 | research
/-- Klt adjunction first gives ambient log canonicity near the prime.
This is the conclusion before increasing the coefficients and interpolating. -/
theorem lcNear (hp : p.Prime) (hd : InRange p X) (hX : QFactorial X)
    (S : Prime X) (K B : Divisor X) (h : Plt K S.divisor) (he : 0 ≤ B)
    (hr : RationalDiv B) (hs : B S = 0) (N : PrimeNormalization S)
    (L Θ : Divisor N.T) (ha : IsDifferent N K B L Θ) (hk : KltPair L Θ) :
    Along K (S.divisor+B) S.locus false := by
  refine Inversion.lcNear_of_exceptional hp hd hX h he hr hs ha hk ?_ saturatedSupport
  intro Y a hn hy hf K' G hdlt hrat r E hE he' ha'
  have hdy : InRange p Y := ⟨hd.1,by rw [Session4.dimensionOfModification a]; exact hd.2⟩
  have hspan := (exceptionalBasis a hdlt.1.2.1.1 hn hf hX E hE).1
  obtain ⟨φ,L',G',hfac,hL,hG,hdlt',_,hne⟩ :=
    exceptionalEndpoint hp hdy a hn hy K' G hdlt hrat E hE he' hspan ha'
  exact ⟨φ,L',G',hfac,hL,hG,hdlt',hne⟩

include alg ch in
theorem default_near (hp : p.Prime) {δ : WithBot ℕ∞} : LcNearInput k p δ := by
  intro X _ hd
  exact lcNear hp hd

include alg ch in
-- @proof graph:3 | 6404 | frontier
/-- A failed small rational plt step admits a failed bare chart in the
same field. Any prescribed finite list of functions regular away from the
initial floor becomes regular on that chart. -/
theorem bareTransition (hp : p.Prime) (hd : InRange p X)
    (a : Modification X W) (hW : IsAffine W.S) (K B : Divisor X) (S : Prime X)
    (h : NegativeFloor a K S B) (D : Prime W) (hD : a.f S.val = D.val)
    (hf : ¬ FlipExists a K (S.divisor+B)) (F : Finset X.F)
    (hF : (F : Set X.F) ⊆ Complement a D) :
    ∃ Z : Chart X, Z.Failed ∧ (F : Set X.F) ⊆ Z.A ∧
      ∃ s ∈ Complement a D, s ≠ 0 ∧ s ∈ Z.A ∧ s⁻¹ ∈ Z.A ∧
        Z.C = Invert (Complement a D) s := by
  obtain ⟨n,hn⟩ := Session4.dimensionNatural X
  have h3 : 3 ≤ n := by exact_mod_cast h.dim_three.trans_eq hn
  exact bare_transition_of_through hp hd hn (previous_program hp hd hn (by omega))
    a hW K B S h D hD hf F hF

include alg ch in
-- @proof graph:complement | 6594 | standard
/-- The complement ring on a failed bare chart cannot be finitely generated.
Otherwise its generators would all be regular on a further chart. -/
theorem complementNotFinite (hp : p.Prime) (hd : InRange p T) (Z : Chart T)
    (hf : Z.Failed) : ¬FiniteType T Z.C := by
  exact complement_of_transition hp hd (fun {_ _} _ => bareTransition hp) Z hf

include alg ch in
-- @proof graph:5 | 6610 | frontier
/-- Under strict marked inequalities a graph transition over the selected
character realizes its prescribed finite list of values. The new floor has
positive ideal order, preserves the strict inequality, and its averaged
residual system together with the individual marks gives a plt pair. -/
theorem markedTransition (hp : p.Prime) (hd : InRange p T) (Z : Chart T)
    (hf : Z.Failed) (χ : T.F → k) (hc : BadCharacter Z χ)
    (F : Finset T.F) (hF : (F : Set T.F) ⊆ Z.C) (B : Marks Z)
    (I : Finset T.F) (hi : I.Nonempty) (hz : 0 ∉ I) (hm : (I : Set T.F) ⊆ Z.m)
    (t : ℚ) (ht : 0 < t) (h : Positive Z B.val I t) :
    ∃ Y : Chart T, Y.Failed ∧ Transition Z Y ∧ MarkedPair Y B I t ∧
      (∀ f ∈ F, f ∈ Y.A ∧ f - scalar T (χ f) ∈ Y.m) ∧
      0 < idealOrder I Y.v ∧ B.val Y.v + (t:ℝ) * idealOrder I Y.v < Y.q := by
  obtain ⟨n,hn⟩ := Session4.dimensionNatural T
  have h3 : 3 ≤ n := by
    have h' := Z.data.dim_three
    rw [chart_dim hp hd Z,hn] at h'
    exact_mod_cast h'
  exact marked_transition_of_through hp hd hn (previous_program hp hd hn (by omega))
    Z hf χ hc F hF B I hi hz hm t ht h

include alg ch in
-- @proof pre:inversion | 5884 | research
/-- Inversion along a prime plt floor on a rationally factorial variety.
Klt normalized adjunction gives plt near the floor, while lc adjunction
gives lc there. The added effective rational divisor need not be a boundary. -/
theorem inversion (hp : p.Prime) (hd : InRange p X) (hX : QFactorial X)
    (S : Prime X) (K B : Divisor X) (h : Plt K S.divisor) (he : 0 ≤ B)
    (hr : RationalDiv B) (hs : B S = 0) (N : PrimeNormalization S)
    (L Θ : Divisor N.T) (ha : IsDifferent N K B L Θ) :
    (KltPair L Θ → Along K (S.divisor+B) S.locus true) ∧
    (LC L Θ → Along K (S.divisor+B) S.locus false) := by
  exact inversion_from_near hp (default_near hp) hd hX S K B h he hr hs N L Θ ha

include alg ch in
-- @proof pt:inversion | 7623 | research
/-- Approximating the residual system by diluted members and applying
inversion of adjunction gives the discrepancy inequality at the new point. -/
theorem systemInversion (hp : p.Prime) (hd : InRange p T)
    (Z Y : Chart T) (ha : Transition Z Y) (B : Marks Z)
    (I : Finset T.F) (hi : I.Nonempty) (hz : 0 ∉ I) (hm : (I : Set T.F) ⊆ Z.m)
    (c : ℝ) (hc : 0 < c) (h : FloorTest Y B I c) :
    Inverted Y B.val I c := by
  exact system_from_near hp (default_near hp) hd Z Y ha B I hi hz hm c hc h

include alg ch in
theorem select_near (hp : p.Prime) (hd : InRange p T) {Z X : Chart T}
    (ha : Descendant Z X) (B : Marks Z) (hb : Positive Z B.val Z.m 0)
    {c ρ : ℝ} (hc : ρ < c) (h : c-ρ < threshold X B.val)
    (R : Tower B X (ceiling X B.val)) :
    ∃ Y I t, Selected B X Y I t c ρ ∧ I.Nonempty ∧ 0 < idealOrder I Y.v := by
  let M' : Marks X :=
    ⟨B.count,B.f,fun i => ⟨(descendant_data ha).1 (B.regular i).1,(B.regular i).2⟩,
      B.e,B.effective⟩
  have hb' : Positive X M'.val X.m 0 := by
    intro v hv d hd'
    obtain ⟨-,-,hp',hq⟩ := descendant_data ha
    change B.val v + 0 * idealOrder X.m v < d
    simpa using hb v (hp' v hv) d (hq v d hd')
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn h
  have ht0 : 0 < t := by exact_mod_cast (sub_pos.mpr hc).trans ht
  obtain ⟨I,hi,hI⟩ := point_generators X
  obtain ⟨χ,hχ⟩ := tower_bad_character hp R
  have hf : X.Failed := by simpa only [R.start] using R.failed 0
  obtain ⟨Y,hy,hty,hm,-,hpos,hq⟩ := markedTransition hp hd X hf χ hχ ∅
    (by simp) M' I hi hI.2.1 hI.1 t ht0 (below_threshold hp X M' hb' I hi hI t ht0 ht')
  exact ⟨Y,I,t,⟨ha,hty,hy,hI,ht,ht',hm,hq⟩,hi,hpos⟩

include alg ch in
theorem marked_inputs (hp : p.Prime) (hd : InRange p T)
    {n : ℕ} (hn : topologicalKrullDim T.S = n) :
    MarkedTree.Inputs T n := by
  exact ⟨⟨complementNotFinite hp hd,restoreDVR,chart_residue,chart_unit⟩,
    computesThreshold hp,thresholdMonotone hp,point_generators,below_threshold hp,
    markedTransition hp hd,transitionBudget hp hd n hn,systemInversion hp hd,roundOrder hp hd,
    fun {_ _} hI hi {_} hw hv => order_generated hI hi hw hv,
    fun Y => (fixedDiscrepancy hp Y).2.1,
    fun {_ _ _} h => chart_weight h,fun {_ _ _} h => chart_nonnegative h⟩

include alg ch in
/-- Strictly smaller-dimensional reduction of the marked-point argument.
The four system inputs are the threshold ACC, threshold bound, one-row
case of the averaging lemma and point denominators, respectively.
They belong to the simultaneous induction because the extraction
module of the systems proof already imports flips. -/
theorem point_of_lower (hp : p.Prime) (hd : InRange p T)
    (hk : LargeConstants k) {l : ℕ} (hl : 0 < l)
    (hn : topologicalKrullDim T.S = ↑(l+1)) (ih : Through.{u} p l)
    (acc : ∀ d ≤ l, ∀ r, 0 < d → max 5 d < p → ∀ v : ℕ → Fin r → ℝ,
      (∀ j i, 0 < v j i) → (∀ i, Monotone (fun j => v j i)) →
      ∀ s : ℕ → ℝ, (∀ j, Bounded.SystemThreshold.{u} p d (v j) (s j)) → ¬ StrictMono s)
    (bound : ∀ d ≤ l, ∀ r, 0 < d → max 5 d < p → ∀ v : Fin r → ℝ,
      (∀ i, 0 ≤ v i) → ∀ s, Bounded.SystemThreshold.{u} p d v s →
      s ≤ d ∧ ((∀ i, ∃ q : ℚ, v i = (q:ℝ)) → ∃ q : ℚ, s = (q:ℝ)))
    (avg : ∀ (X : Variety k), topologicalKrullDim X.S = l →
      ∀ L Θ : Divisor X, Bounded.RationalPair L Θ →
      ∀ r (M : Fin r → Bounded.Mark X), SystemGap.AdmitsAverages L Θ M)
    (den : 0 < l → max 5 l < p → WideTower.DenominatorInput.{u} p l)
    (Z : Chart T) : FlipExists Z.a Z.K Z.S.divisor := by
  exact point_of_inputs hp (default_near hp) hd hk hl hn ih (marked_inputs hp hd hn) acc bound avg den Z

include alg ch in
-- @proof pt:buildSequence | 7965 | frontier
/-- Over countable large constants a failed bare chart gives, on a smooth
model of a later affine chart, a prime and a sequence satisfying the full
uniform residual bounds and isolated by its finite list of profiles. -/
theorem buildResidualSequence (hp : p.Prime) (hd : InRange p T)
    [Countable k] (hk : LargeConstants k) (Z : Chart T) (hf : Z.Failed) :
    ∃ (Y : Chart T) (M : Variety k) (a : Modification M Y.W) (J : Prime M)
      (Θ : Divisor M) (H : ResidualData J Θ (Complement a Y.D)),
      Descendant Z Y ∧ Regular M ∧ SmoothPrime J ∧
      (∀ f ∈ Complement a Y.D, ∃ t : k,
        f = scalar M t ∨ 0 < primeWeight J Θ (f - scalar M t)) ∧
      ∀ w q l, SameResidue (Complement a Y.D) (primeWeight J Θ) w →
        Scores J Θ w q l → 0 < q → (∀ i, q ≤ evaluate (H.rows i) w) →
        Proportional w (primeWeight J Θ) := by
  obtain ⟨n,hn⟩ := Session4.dimensionNatural T
  have h3 : 3 ≤ n := by
    have h' := Z.data.dim_three
    rw [chart_dim hp hd Z,hn] at h'
    exact_mod_cast h'
  exact residual_sequence_of_through hp hd hn (previous_program hp hd hn (by omega)) hk Z hf

include alg ch in
-- @supports spread:main
-- @proof spread:countablePoint | 8397 | hard
/-- In the point-base case over countable large constants, a bare
failed chart is impossible by the isolated residual sequence and its
nonproportional perturbation. -/
theorem countablePointCase (hp : p.Prime) (hd : InRange p T)
    [Countable k] (hk : LargeConstants k) (Z : Chart T) :
    FlipExists Z.a Z.K Z.S.divisor := by
  by_contra hf
  obtain ⟨Y,M,a,J,Θ,H,_,hx,hj,hres,hiso⟩ := buildResidualSequence hp hd hk Z hf
  exact excludeResidualSequence hp hx Y.data.2.2.2.2.2.2.1.2.1 Y.affine a Y.D J hj Θ H hres hiso

include alg ch in
private theorem countable_generic_impossible (hp : p.Prime) [Countable k] (hk : LargeConstants k)
    (Z : GenericChart k) (hd : InRange p Z.X) : False := by
  -- A generic failure is already a failure on the total space. The
  -- countable point theorem applies to every bare chart, including the
  -- chart obtained by choosing a closed point on this floor.
  have := Z.W.locallyFiniteType
  have := LocallyOfFiniteType.jacobsonSpace Z.W.toSpec
  obtain ⟨w,hw,hcl⟩ := nonempty_inter_closedPoints
    (show Z.D.locus.Nonempty from ⟨Z.D.val,subset_closure rfl⟩)
    isClosed_closure.isLocallyClosed
  obtain ⟨q,hq⟩ := Z.slope
  let C : Chart Z.X := ⟨Z.X,Z.W,Z.a,Z.affine,Z.K,Z.S,Z.data,q,hq,Z.D,Z.image,
    RingEquiv.refl _,fun _ => rfl,w,hcl,hw⟩
  have hflip : FlipExists Z.a Z.K Z.S.divisor := countablePointCase hp hd hk C
  obtain ⟨z,_,hz⟩ := Z.failure
  exact hz ⊤ trivial (flip_on_top Z.a Z.data.1 Z.K Z.S.divisor hflip)

include alg ch in
-- @supports spread:main
-- @proof spread:genericResidual | 8495 | research
/-- The generic point construction on a bare failed spread produces
a horizontal residual sequence over countable large constants. Its
profiles isolate the prime among valuations trivial on the base. -/
theorem genericResidual (hp : p.Prime) [Countable k] (hk : LargeConstants k)
    (Z : GenericChart k) (hd : InRange p Z.X) :
    ∃ (M V : Variety k) (a : Modification M V) (D : Prime V) (J : Prime M)
      (Θ : Divisor M) (A : Subring M.F)
      (H : ResidualData J Θ (Localized (Complement a D) A)),
      Regular M ∧ IsNormal V.S ∧ IsAffine V.S ∧ SmoothPrime J ∧
      (∀ f ∈ A, ∀ P : Prime V, 0 ≤ ord P (a.pull.symm f)) ∧
      TrivialOn A (primeWeight J Θ) ∧ (∀ i, TrivialOn A (H.sequence i)) ∧
      (∀ f ∈ Localized (Complement a D) A, AlgebraicResidue A (primeWeight J Θ) f) ∧
      ∀ w q l, SameResidue (Localized (Complement a D) A) (primeWeight J Θ) w →
        TrivialOn A w → Scores J Θ w q l → 0 < q → (∀ i, q ≤ evaluate (H.rows i) w) →
        Proportional w (primeWeight J Θ) := by
  exact (countable_generic_impossible hp hk Z hd).elim

include alg ch in
theorem affine_floor_of_charts (hp : p.Prime)
    (charts : ∀ {Y : Variety k}, InRange p Y → ∀ Z : Chart Y, FlipExists Z.a Z.K Z.S.divisor)
    {Y V : Variety k} (hd : InRange p Y) (b : Modification Y V) (hv : IsAffine V.S)
    (L G : Divisor Y) (P : Prime Y) (h : NegativeFloor b L P G) :
    FlipExists b L (P.divisor+G) := by
  by_contra hf
  let D : Prime V := ⟨b.f P.val,h.2.2.2.2.2.1 P⟩
  obtain ⟨Z,hz,_⟩ := bareTransition hp hd b hv L G P h D rfl hf ∅ (by simp)
  exact hz (charts hd Z)

include alg ch in
theorem prime_floor_of_charts (hp : p.Prime)
    (charts : ∀ {Y : Variety k}, InRange p Y → ∀ Z : Chart Y, FlipExists Z.a Z.K Z.S.divisor)
    (hd : InRange p X) (a : Modification X W) (S : Prime X) (K B : Divisor X)
    (h : NegativeFloor a K S B) (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hs : Regular U) (hdom : DenseRange f) :
    (∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ FlipOn a K (S.divisor+B) (f ⁻¹ᵁ V)) ∧
    (IsIso U.toSpec → FlipExists a K (S.divisor+B)) := by
  have he := shrinking_of_affine (affine_floor_of_charts hp charts) hd a S K B h f hf hdom
  exact ⟨he,fun _ => point_flip_of_shrinking a h.2.2.2.2.2.2.1.2.1 K _ f he⟩

include alg ch in
private theorem countable_affine_floor [Countable k] (hp : p.Prime) (hk : LargeConstants k)
    {Y V : Variety k} (hd : InRange p Y) (b : Modification Y V) (hv : IsAffine V.S)
    (L G : Divisor Y) (P : Prime Y) (h : NegativeFloor b L P G) :
    FlipExists b L (P.divisor+G) := by
  exact affine_floor_of_charts hp (fun {_} h Z => countablePointCase hp h hk Z) hd b hv L G P h

include alg ch in
private theorem countable_prime_floor_flip (hp : p.Prime) [Countable k] (hk : LargeConstants k)
    (hd : InRange p X) (a : Modification X W) (S : Prime X) (K B : Divisor X)
    (h : NegativeFloor a K S B) (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hs : Regular U) (hdom : DenseRange f) :
    (∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ FlipOn a K (S.divisor+B) (f ⁻¹ᵁ V)) ∧
    (IsIso U.toSpec → FlipExists a K (S.divisor+B)) := by
  have he := shrinking_of_affine (countable_affine_floor hp hk) hd a S K B h f hf hdom
  exact ⟨he,fun _ => point_flip_of_shrinking a h.2.2.2.2.2.2.1.2.1 K _ f he⟩

end BCHM.Graphs
end
