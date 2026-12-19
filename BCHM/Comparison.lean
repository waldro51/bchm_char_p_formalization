module

public import BCHM.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import BCHM.ComparisonStages
public import BCHM.Session2.LowerComparison
public import BCHM.Session2.PencilFactor
public import BCHM.Session2.PencilAffine
import BCHM.Session2.PencilObstruction
public import BCHM.Session2.PencilLift
import BCHM.Session2.ResolutionBundleSigned
import BCHM.Session2.BundleDivisor
import BCHM.Session2.PencilTwist
import BCHM.Adjunction
import BCHM.Session2.PencilNumerical
import BCHM.Session2.PencilSmall
import BCHM.Session2.ResolutionPencilPlt
import BCHM.Session3.AmpleModels
public import BCHM.Session2.Approximation
import BCHM.Session2.Ambient
import BCHM.Session2.CrossingFrame
import BCHM.Session2.AdjunctionTwoFloors
import BCHM.Session2.ResolutionPencilTransform
import BCHM.Session2.ResolutionFanFinal
public import BCHM.Session2.Sections
public import BCHM.Session2.Residues
import BCHM.Session2.LocalOrders
import Mathlib.Order.Int.LeastGreatest
import BCHM.Session2.Kernels
import BCHM.Session2.CartierImage
import BCHM.Session2.Subdivision
import BCHM.Session2.Marked
import BCHM.Session2.Valuation
import BCHM.Session2.LatticeShifts
import BCHM.Session2.Uniform
import BCHM.Session2.SharpModel
import BCHM.Session2.Subboundary
import BCHM.Session2.Extension
import BCHM.Session2.ResolutionWall
import BCHM.Session2.BundleChart
import BCHM.Session2.BundlePositive
import BCHM.Session2.LatticeTests
import BCHM.Session2.LatticeIdeal
import BCHM.Session2.LocalMargin
import BCHM.Session2.LocalTraceTest
import BCHM.Session2.TraceMargin
import BCHM.Numerical
import BCHM.Session2.TraceSplit
import BCHM.Session2.ObstructionCech
import BCHM.Session2.SurfaceSplit
import BCHM.Session2.SurfaceComparison
import BCHM.Session2.ResolutionFanStarts
import BCHM.Session2.Ceiling
import BCHM.Session2.InitialForm
import BCHM.Session2.Denominator
import BCHM.Session2.Joint
import BCHM.Session2.TracePowers
import BCHM.Session2.TraceResidue
import BCHM.Session2.SourceWeight
import BCHM.Session2.FiniteCover
import BCHM.Session2.LeadingMap
import BCHM.Session2.Identification
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.ResolutionProduct
import BCHM.Divisors
import BCHM.Session1.Linear
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import BCHM.Types.Comparison
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
# Restricted sections, Cartier operators and comparison (§8)

All divisor inequalities take place in the rational frames of Main. An image under
restriction consists of functions on the normalized prime. A single conductor works
in an entire subgroup of shifts. The auxiliary vanishing problem is expressed with
Čech cocycles in a rational frame, sufficient for the torsion-free kernel and ideal.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped BigOperators

universe u
namespace BCHM.Comparison

variable {k : Type u} [Field k] {X W S Y Z : Variety k}

/-! ### External inputs for the two trace lemmas -/

-- @proof BB | 3428 | hard
/-- Over a noetherian ring the iterated images of a Cartier operator on a finite
module eventually stop changing. The operator is additive and inverse Frobenius linear. -/
theorem stableCartierImage {R M : Type u} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    {p e : ℕ} [CharP R p] (hp : p.Prime) (he : 0 < e) (C : M →+ M)
    (hC : ∀ (r : R) (x : M), C ((r ^ (p ^ e)) • x) = r • C x) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → Set.range ((⇑C)^[m]) = Set.range ((⇑C)^[n]) := by
  exact CartierImage.stable C hC (one_lt_pow₀ hp.one_lt he.ne')

variable {r : ℕ}

/-! ### A rational top form and its Cartier operator -/

variable {n : ℕ}

-- @proof cmp:traceRule | 3347 | hard
/-- The monomial extraction formula determines a unique rational trace in any
frame and for every positive Frobenius power. -/
theorem traceUnique [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (K : Frame X n) (e : ℕ) (f : X.F) : ∃! g : X.F, Trace K (p^e) f g := by
  letI := X.scalars
  have : Fact p.Prime := ⟨hp⟩
  have : CharP X.F p := CharP.of_ringHom_of_ne_zero (algebraMap k X.F) p hp.ne_zero
  obtain ⟨g,hg⟩ := Frobenius.traceExists (p := p) K e f
  exact ⟨g,hg,fun _ hh => Frobenius.traceUniquePower K e hh hg⟩

/-! ### Residue along the normalization of a prime -/

variable {L : Prime X}

-- @proof cmp:surface | 3803 | research
/-- At a codimension-two point the residue image lies between normalized
sections rounded up after subtracting the different and normalized sections
rounded down. The fractional part is bounded by the different. If the different
is below one, both inclusions are equalities and the prime is normal there. -/
theorem localSurface [IsAlgClosed k] (hX : IsNormal X.S) (ν : Normalization L S)
    (K : Frame X (n+1)) (R : Frame S n) (B : Divisor X) (Θ : Divisor S)
    (hB : Adjoins ν K R B Θ) (x : X.S) (hx : Order.coheight x = 2) (hL : x ∈ L.locus)
    (D : Divisor X) (G : Divisor S) (hD : D L = 0) (hd : Restriction ν.ι D G)
    (hfrac : FractionBound D B) :
    FibreSections ν (RoundUp (G - Θ)) x ⊆ LocalImage ν D x ∧
    LocalImage ν D x ⊆ FibreSections ν G x ∧
    (∀ P : Prime S, ν.ι P.val = x → G P - (⌊G P⌋ : ℝ) ≤ Θ P) ∧
    ((∀ P : Prime S, ν.ι P.val = x → 0 ≤ Θ P ∧ Θ P < 1) →
      FibreSections ν (RoundUp (G - Θ)) x = LocalImage ν D x ∧
      LocalImage ν D x = FibreSections ν G x ∧
      LocalImage ν 0 x = FibreSections ν 0 x) := by
  exact Surface.localSurfaceAll hX ν K R B Θ hB x hx hL D G hD hd hfrac

-- @proof cmp:residueTrace | 3365 | hard
/-- The Cartier operator commutes with residue in simple-pole frames. -/
theorem traceResidue [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hX : IsNormal X.S) (ν : Normalization L S) (K : Frame X (n+1)) (R : Frame S n)
    (h : Residue ν K R) (e : ℕ) (f g : X.F) (s : S.F)
    (hf : RestrictsFunction ν.ι f s) (hg : Trace K (p^e) f g) :
    ∃ t : S.F, RestrictsFunction ν.ι g t ∧ Trace R (p^e) s t := by
  have : Fact p.Prime := ⟨hp⟩
  exact Frobenius.residue hX K R h e f g s hf hg

-- @proof cmp:surface-trace | 3870 | research
/-- At a codimension-two point of a plt floor on a rationally factorial model,
different coefficients below one give the local trace test after removing the floor. -/
theorem surfaceTrace [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hX : QFactorial X) (ν : Normalization L S) (K : Frame X (n+1)) (R : Frame S n)
    (B : Divisor X) (Θ : Divisor S) (hB : Adjoins ν K R B Θ)
    (hplt : Plt K.K (L.divisor + B)) (x : X.S) (hx : Order.coheight x = 2)
    (hL : x ∈ L.locus) (ht : ∀ P : Prime S, ν.ι P.val = x → 0 ≤ Θ P ∧ Θ P < 1) :
    Splits p K B x := by
  have : Fact p.Prime := ⟨hp⟩
  exact Surface.split p hX hplt.1.2.1.1 ν K R B Θ hB x hx hL ht

/-! ### Simultaneous restricted systems -/

variable {A : Setup k n}

/-! ### The stages of the comparison argument -/

-- @proof cmp:freeParts | 3221 | hard
/-- The least order of a restricted section exists in each positive Cartier
degree. Multiplication gives the subadditivity inequality for these orders. -/
theorem freeParts (A : Setup k n) (Y : Variety k) (hn : IsNormal Y.S)
    (r : Modification Y A.S) (E : Prime Y) (i j : ℕ)
    (hi : 0 < i) (hj : 0 < j) (ci : Cartier (i • A.P)) (cj : Cartier (j • A.P)) :
    let v := fun s => ord E (r.pull s)
    ∃ a b c : ℤ, IsLeast (Orders A v i) a ∧ IsLeast (Orders A v j) b ∧
      IsLeast (Orders A v (i + j)) c ∧ c ≤ a + b := by
  let v := fun s => ord E (r.pull s)
  obtain ⟨D, _, _, _, _, _, _, hD⟩ := orderLimit A hn r
  have least (m : ℕ) (h : Allowed A m) : ∃ a, IsLeast (Orders A v m) a := by
    have lb : ∀ a ∈ Orders A v m, ⌈-D E * m⌉ ≤ a := by
      intro a ha
      have hg := (hD E).1 (show (a : ℝ) / m ∈ _ from ⟨m, a, h, ha, rfl⟩)
      exact Int.ceil_le.mpr ((le_div_iff₀ (by exact_mod_cast h.1 : (0 : ℝ) < m)).mp hg)
    obtain ⟨Z, _, a, _, _, H⟩ :=
      resolveSystems A hn r (fun _ : Fin 1 => m) (fun _ => h)
    obtain ⟨_, hfree, _⟩ := H 0
    obtain ⟨_, ⟨s, hs, rfl⟩, hnz, _⟩ := hfree.2.2.2 (genericPoint Z.S)
    have hs0 : s ≠ 0 := (map_ne_zero _).mp hnz
    obtain ⟨t, ht, ht'⟩ := Int.exists_least_of_bdd (P := fun b => b ∈ Orders A v m)
      ⟨_, lb⟩ ⟨_, s, hs, hs0, rfl⟩
    exact ⟨t, ht, fun _ => ht' _⟩
  obtain ⟨a, ha⟩ := least i ⟨hi, ci⟩
  obtain ⟨b, hb⟩ := least j ⟨hj, cj⟩
  obtain ⟨c, hc⟩ := least (i+j) ⟨by omega, by rw [add_smul]; exact cartierAdd ci cj⟩
  refine ⟨a, b, c, ha, hb, hc, hc.2 ?_⟩
  obtain ⟨s, hs, hs0, rfl⟩ := ha.1
  obtain ⟨t, ht, ht0, rfl⟩ := hb.1
  refine ⟨s*t, by rw [add_smul]; exact imageMul hs ht, mul_ne_zero hs0 ht0, ?_⟩
  unfold v ord
  rw [map_mul, Scheme.ord_mul ((map_ne_zero _).mpr hs0) ((map_ne_zero _).mpr ht0)]

-- @proof cmp:ambient | 3285 | hard
/-- Every normal projective model of the normalized prime occurs as the strict
transform in a normal projective modification of the ambient variety. -/
theorem ambientModel (A : Setup k n) (Z : Variety k) (hn : IsNormal Z.S)
    (r : Modification Z A.S) :
    ∃ (Y : Variety k) (_ : IsNormal Y.S) (g : Modification Y A.X)
      (L' : Prime Y) (ν : Normalization L' Z),
      g.f L'.val = A.L.val ∧ IsClosedImmersion ν.ι ∧ ν.ι ≫ g.f = r.f ≫ A.ν.ι := by
  exact Ambient.onPrime A.ν A.normalX hn r

-- @proof cmp:approx | 3521 | frontier
/-- On every higher model the normalized moving divisors approach the same
upper bound, with error uniformly controlled by one effective Cartier divisor. -/
theorem uniformApproximation [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (A : Setup k n) (hd : 2 ≤ n) (range : InRange p A.X) (M : Envelope A) :
    ∃ D : Divisor M.V, Cartier D ∧ 0 ≤ D ∧ ∀ ε : ℝ, 0 < ε →
      ∃ l : ℕ, 0 < l ∧ Cartier (l • A.P) ∧ ∀ m : ℕ, 0 < m → l ∣ m →
        ∀ (Y : Variety k), IsNormal Y.S → ∀ (h : Modification Y M.V) (E : Prime Y)
        (H' : Divisor M.V) (b d : ℝ), PullsTo M.π M.H H' →
          PullbackCoeff h H' E b → PullbackCoeff h D E d →
          ∃ a ∈ Orders A (fun s => ord E (h.pull (M.μ.pull (M.r.pull s)))) m,
            0 ≤ a + (m : ℝ) * b ∧ a + (m : ℝ) * b ≤ m * ε * d := by
  obtain ⟨D, hc, hz, _, ha⟩ := baseApproximation hp hd range M
  obtain ⟨H, hh, hr, _⟩ := pullbackExists M.normal M.normalV M.π M.H (Session1.ampleReal M.ample)
  refine ⟨D, hc, hz, fun ε hε => ?_⟩
  obtain ⟨l, hl, hb⟩ := ha H hh ε hε
  refine ⟨l, hl.1, hl.2, fun m hm hdiv Y hy g E H' b d hh' hb' hd' => ?_⟩
  have heq : H' = H := Finsupp.ext (fun Q => (hh' Q).unique (hh Q) M.normal)
  subst H'
  obtain ⟨_, ⟨s, hs, rfl⟩, hs0, hl'⟩ := belowMultiple hb m hdiv Y hy g E _
    (coeffSub hb' (coeffSmul hd' ε))
  have hs' : s ≠ 0 := (map_ne_zero _).mp hs0
  have hcart : Cartier (m • A.P) := by
    obtain ⟨u, hu⟩ := hdiv
    rw [hu, mul_comm, mul_smul]
    exact cartierNat hl.2 u
  have hmem : ord E (g.pull (M.μ.pull (M.r.pull s))) ∈
      Orders A (fun t => ord E (g.pull (M.μ.pull (M.r.pull t)))) m := ⟨s, hs, hs', rfl⟩
  refine ⟨_, hmem, M.upper Y hy g E m hm hcart H b hh hb' _ hmem, ?_⟩
  change (ord E (g.pull (M.μ.pull (M.r.pull s))) : ℝ) + m * (b - ε*d) ≤ 0 at hl'
  linarith only [hl']

-- @supports cmp:comparison cmp:approx
-- @proof cmp:positiveError | 3570 | hard
/-- Approximation gives effectivity of the difference between the old
restricted weight and the ample candidate on the graph. -/
theorem effectiveGraphError [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : InRange p A.X) (hn : 2 ≤ n) (M : Envelope A)
    (P : Divisor A.S) (PZ : Divisor M.Z) (PV H : Divisor M.V)
    (hr : Restriction A.ν.ι A.P P) (hz : PullsTo M.r P PZ)
    (hv : PullsTo M.μ PZ PV) (hh : PullsTo M.π M.H H) : 0 ≤ PV-H := by
  obtain ⟨i, hi, _, hi' , _⟩ := (show Restriction A.ν.ι A.P P from hr)
  have hc : QCartier P := ⟨i, hi, hi'⟩
  have hreal : RCartier P := by
    simpa only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀
      (by positivity : (i : ℝ) ≠ 0), one_smul] using
      Session1.realSmul (Session1.realCartier hi') (i : ℝ)⁻¹
  let a := Resolution.compose M.r M.μ
  have hPV : PullsTo a P PV := PullsTo.compose rfl A.ν.normal M.crepant.2.2.2.1.1 hz hv hreal
  obtain ⟨D, hD, hzD, h⟩ := uniformApproximation hp A hn hd M
  intro E
  change 0 ≤ (PV - H) E
  rw [Finsupp.sub_apply, sub_nonneg]
  by_contra! hlt
  let ε := (H E - PV E) / (D E + 1)
  have hpos : 0 ≤ D E := hzD E
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  have hstrict : ε * D E < H E - PV E := by
    have he : ε * (D E + 1) = H E - PV E := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨m, hm, _, hl⟩ := h ε hε
  let g := Modification.identity M.V
  obtain ⟨b, hb⟩ := coeffExists g E (show RCartier H from by
    obtain ⟨H', hH', hcart, _⟩ := pullbackExists M.normal M.normalV M.π M.H
      (Session1.ampleReal M.ample)
    have heq : H = H' := Finsupp.ext (fun P => (hh P).unique (hH' P) M.normal)
    rwa [heq])
  obtain ⟨d, hd'⟩ := coeffExists g E (Session1.realCartier hD)
  obtain ⟨_, ⟨s, ⟨f, hf, hs⟩, hs0, rfl⟩, _, hle⟩ :=
    hl m hm (dvd_refl m) M.V M.normalV g E H b d hh hb hd'
  rw [identityCoeff H E hb, identityCoeff D E hd'] at hle
  have hloc : Local (m • P) (a.f E.val) s := .inr fun Q _ =>
    restrictionOrder A.normalX A.ν.ι Q s hs0 (hf _) hs (restrictionNat hr m)
  have hge := pulledSectionOrder A.ν.normal M.normalV a E _ hc (hPV E) m hloc hs0
  rw [← M.r.pull_comp M.μ a rfl s] at hge
  change (ord E (M.μ.pull (M.r.pull s)) : ℝ) + m * H E ≤ m * ε * D E at hle
  linarith only [hge, hle, mul_lt_mul_of_pos_left hstrict (by positivity : (0 : ℝ) < m)]

private theorem boundaryTransfer (M : Envelope A) (K : Divisor M.T) :
    ∃ Λ, M.transfer (A.K.K + A.L.divisor + A.B) A.coeff (K + Λ) := by
  obtain ⟨d, b, hd, hb⟩ := A.relation
  have he := hb.2 A.L
  simp [Prime.divisor, A.adj.1.1, A.adj.2.1, A.Pavoids] at he
  have hz : ord A.L b = 0 := by exact_mod_cast he.symm
  have := primeDVR A.normalX A.L
  obtain ⟨s, hs⟩ := restrictOfReg A.ν (show Reg A.L.val b from
    (Scheme.exists_algebraMap_eq_iff_ord_nonneg b).mpr hz.ge)
  have hs' := (restrictInvOfOrdZero A.normalX hb.1 hz hs).1
  obtain ⟨D, hD, _⟩ := principalExists (M.π.pull.symm (M.μ.pull (M.r.pull s)))
    (by simpa using hs')
  refine ⟨(d : ℝ)⁻¹ • D + (A.coeff : ℝ) • M.H - K, d, b, s, hd, hb, hs, ?_⟩
  rw [add_comm K, sub_add_cancel, add_sub_cancel_right, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]
  exact hD

-- @supports cmp:comparison cmp:ceiling
-- @proof cmp:subboundary | 3583 | hard
/-- A lowered test boundary on the ample model has strictly positive log
discrepancies even before its effectivity has been proved. -/
theorem subboundaryDiscrepancies [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : InRange p A.X) (hn : 2 ≤ n) (M : Envelope A) (K Λ : Divisor M.T)
    (KV : Divisor M.V) (hk : IsCanonical KV) (hz : PushesTo M.μ KV M.KZ)
    (ht : PushesTo M.π KV K) (B : Divisor A.X) (c : ℚ) (hb : TestBoundary A B c)
    (h : M.transfer (A.K.K + A.L.divisor + B) c (K+Λ)) :
    SubPair K Λ ∧ Klt K Λ := by
  have hs : SubPair K Λ :=
    ⟨M.normal,canonicalPush M.π M.normalV M.normal hk ht,transferReal h⟩
  refine ⟨hs,?_⟩
  obtain ⟨P,hr,_,hr'⟩ := restrictionExists A.normalX A.ν A.index A.Pavoids
  have hnZ := M.crepant.2.2.2.1.1
  obtain ⟨PZ,hz',hz'',_⟩ := pullbackExists A.ν.normal hnZ M.r P hr'
  obtain ⟨PV,hv,_,_⟩ := pullbackExists hnZ M.normalV M.μ PZ hz''
  obtain ⟨H,hh,_,_⟩ := pullbackExists M.normal M.normalV M.π M.H (Session1.ampleReal M.ample)
  have he := effectiveGraphError hp hd hn M P PZ PV H hr hz' hv hh
  let r := Resolution.compose M.r M.μ
  have hpv : PullsTo r P PV := PullsTo.compose rfl A.ν.normal hnZ hz' hv hr'
  obtain ⟨R,hR,_,_⟩ := pullbackExists A.ν.normal M.normalV r (A.R.K+A.Δ) A.klt.1.2.2
  obtain ⟨J,hj,hc,_⟩ := pullbackExists M.normal M.normalV M.π (K+Λ) hs.2.2
  apply kltOnGraph M hk hz ht hs hj hc hR
  rcases le_or_gt 0 c with hpos | hneg
  · exact h.graphBound hpos hb.2.1 hr hpv hh hj he hR
  obtain ⟨Λ',h'⟩ := boundaryTransfer M K
  obtain ⟨J',hj',_,_⟩ := pullbackExists M.normal M.normalV M.π (K+Λ') (transferReal h')
  have hle := (h'.sub h).effective (sub_pos.mpr (hneg.trans A.positive))
    (sub_nonneg.mpr (add_le_add_right hb.2.1 _))
  refine le_trans ?_ (h'.graphBound A.positive.le le_rfl hr hpv hh hj' he hR)
  exact fun E => sub_nonneg.mp ((coeffSub (hj' E) (hj E)).nonneg M.normal hle)

-- @proof cmp:approximateIntegers | 3691 | standard
/-- If a fixed linear combination of the coefficients is irrational, simultaneous
integer approximations can have arbitrarily small strictly negative error in that combination. -/
theorem approximateFromBelow (x : Fin r → ℝ) (w : Fin r → ℤ)
    (hirr : ¬∃ q : ℚ, ∑ i, (w i : ℝ) * x i = (q : ℝ)) (N : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ (m : ℕ) (a : Fin r → ℤ), N < m ∧ (∀ i, |m * x i - a i| < ε) ∧
      ∑ i, (w i : ℝ) * (m * x i - a i) < 0 := by
  exact negativeApproximation x w hirr N ε he

-- @proof cmp:ceiling | 3687 | research
/-- Before rationality of the polarization is known, a sequence of Cartier
approximations with convergent errors satisfies the trace ceiling inequality
at every prescribed prime. The convergence takes place in a fixed finite
span of Cartier divisors. -/
theorem traceCeiling [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (A : Setup k n) (hd : 2 ≤ n) (range : InRange p A.X) (M : Envelope A)
    (J : Shift A) (G : Divisor M.T) (hg : M.transfer J.J J.θ G)
    (K Λ : Divisor M.T) (K' : Divisor M.V) (hk : IsCanonical K')
    (hz : PushesTo M.μ K' M.KZ) (ht : PushesTo M.π K' K)
    (B : Divisor A.X) (q : ℚ) (hb : TestBoundary A B q)
    (htest : M.transfer (A.K.K + A.L.divisor + B) q (K+Λ))
    (m : ℕ → ℕ) (hm : StrictMono m) (C : ℕ → Divisor M.T) (hc : ∀ i, Cartier (C i))
    (V : Divisor M.T) (hv : RCartier V) (H : Fin r → Divisor M.T) (hh : ∀ i, Cartier (H i))
    (u : ℕ → Fin r → ℝ) (hu : ∀ ε : ℝ, 0 < ε → ∃ i₀, ∀ i ≥ i₀, ∀ j, |u i j| < ε)
    (he : ∀ i, m i • M.H + G - C i = V + ∑ j, u i j • H j) (E : Prime M.T) :
    ∃ i₀, ∀ i ≥ i₀, C i E + (⌈V E - Λ E⌉ : ℝ) ≤ (m i : ℝ) * M.H E + G E := by
  obtain ⟨D, W, hW⟩ := someChart hp hd range M
  have hK := (subboundaryDiscrepancies hp range hd M K Λ K' hk hz ht B q hb htest).1.2.1
  have hdim : topologicalKrullDim M.T.S = n := by
    rw [← modificationDim M.π, modificationDim M.μ, modificationDim M.r, A.R.dim]
  obtain ⟨F, hF⟩ := frameOfCanonical K hK hdim
  subst K
  let S : ShiftTest M := ⟨J, G, hg, F, Λ, B, q, hb, htest, ⟨K', hk, hz, ht⟩,
    m, hm, C, hc, V, hv, fun i => ∑ j, u i j • H j, he, r, H, u, hh, fun _ => rfl, hu⟩
  let t := (⌈V E - Λ E⌉ : ℝ) - V E + Λ E
  have hlt : t < 1 := by unfold t; linarith [Int.ceil_lt_add_one (V E - Λ E)]
  obtain ⟨e, Ξ, he', hq, hΞ, htx, _, hcart, hsurj⟩ := traceAtPrime hp M F E t hlt
  have hpos : 0 < p^e - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp.one_lt he'.ne')
  obtain ⟨L, hL, hmar⟩ := marginAtPrime W S E Ξ hq hΞ ⟨_, hpos, hcart⟩ htx
  obtain ⟨I, hi, i₀, hgen⟩ := lowerComparison hp range hd W S L Ξ hmar e he' hcart hW
  obtain ⟨j, hj⟩ := exists_nat_gt (-J.θ)
  refine ⟨max i₀ j, fun i h => ?_⟩
  obtain ⟨hg', hsub⟩ := hgen i ((le_max_left _ _).trans h)
  have hj' : (j : ℚ) ≤ m i := by exact_mod_cast ((le_max_right _ _).trans h).trans (hm.id_le i)
  have hm' : 0 < (((m i : ℕ) : ℤ) : ℚ) + J.θ := by push_cast; linarith
  have hbound := generatedBound M.normal E I (hi _ hsurj) (C i+L) ((m i : ℤ) • M.H + G)
    (cartierAdd (hc i) hmar.1) hg' (hsub.trans (positiveWeights M J G hg _ hm'))
  change L E = (⌈V E - Λ E⌉ : ℝ) at hL
  simpa only [Finsupp.add_apply, hL, Finsupp.smul_apply, zsmul_eq_mul,
    Int.cast_natCast] using hbound

-- @supports cmp:comparison
-- @proof cmp:sharpTarget | 3704 | hard
/-- Rationality and the common-model approximation produce a rational
polarized target with the required infimum formula in every progression. -/
theorem sharpTargetExists [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : InRange p A.X) (hn : 2 ≤ n) (M : Envelope A) (hq : QCartier M.H) :
    ∃ T : Target A, SharpTarget T := by
  obtain ⟨P, hr, _, hr'⟩ := restrictionExists A.normalX A.ν A.index A.Pavoids
  have hnZ := M.crepant.2.2.2.1.1
  obtain ⟨PZ, hz, hz', _⟩ := pullbackExists A.ν.normal hnZ M.r P hr'
  obtain ⟨PV, hv, _, _⟩ := pullbackExists hnZ M.normalV M.μ PZ hz'
  obtain ⟨H, hh, _, _⟩ := pullbackExists M.normal M.normalV M.π M.H (Session1.ampleReal M.ample)
  have heff := effectiveGraphError hp hd hn M P PZ PV H hr hz hv hh
  obtain ⟨KV, ⟨hk, hK⟩, _⟩ := canonicalLift M.μ hnZ M.normalV M.KZ M.crepant.1
  obtain ⟨K, ht, _⟩ := pushforwardUnique M.π M.normal M.normalV KV
  obtain ⟨Λ, hΛ⟩ := boundaryTransfer M K
  have hB : TestBoundary A A.B A.coeff := ⟨A.adj.2.2.1, le_rfl, A.Bq, A.relation⟩
  have hcan := (subboundaryDiscrepancies hp hd hn M K Λ KV hk hK ht A.B A.coeff hB hΛ).1.2.1
  have hdim : topologicalKrullDim M.T.S = n := by
    rw [← modificationDim M.π, modificationDim M.μ, modificationDim M.r, A.R.dim]
  obtain ⟨F, hF⟩ := frameOfCanonical K hcan hdim
  subst K
  let r := Resolution.compose M.r M.μ
  have hpv : PullsTo r P PV := PullsTo.compose rfl A.ν.normal hnZ hz hv hr'
  let T : Target A := ⟨M.T, M.normal, M.τ, M.H, hq, M.ample, M.V, M.normalV, r, M.π,
    (Category.assoc _ _ _).trans M.comm, PV-H, heff, ⟨P, PV, H, hr, hpv, hh, rfl⟩,
    F, ⟨KV, hk, PushesTo.compose rfl A.ν.normal hnZ M.crepant.2.1 hK, ht⟩⟩
  obtain ⟨D, hc, hD, _, happ⟩ := baseApproximation hp hn hd M
  refine ⟨T, ?_⟩
  intro Y hy a E q hq' b hb
  constructor
  · rintro _ ⟨m, _, hm, _, ⟨s, hs, rfl⟩, hs0, rfl⟩
    have hs' : s ∈ Image A.ν (((m : ℚ) : ℝ) • A.P) := by
      simpa only [Rat.cast_natCast, Nat.cast_smul_eq_nsmul, natCast_zsmul, add_zero] using hs
    have hloc : Local (m • M.H) (a.f E.val) (T.transport s) := by
      refine .inr fun Q _ => ?_
      rw [Finsupp.smul_apply, nsmul_eq_mul]
      change 0 ≤ (ord Q (M.field s) : ℝ) + m * M.H Q
      simpa only [Rat.cast_natCast] using rationalOrder M Q m
        (by exact_mod_cast hm) s hs' ((map_ne_zero _).mp hs0)
    have h := pulledSectionOrder M.normal hy a E b hq hb m hloc hs0
    rw [le_div_iff₀ (by positivity)]
    linarith
  · intro x hx
    by_contra! hlt
    obtain ⟨Z, c, d, hn', he⟩ := commonModel M.normal M.π a
    obtain ⟨Q, hQ, _⟩ := d.primeOver hy E
    obtain ⟨v, hval⟩ := coeffExists c Q (Session1.realCartier hc)
    have hv' := hval.nonneg M.normalV hD
    let ε := (x+b)/(v+1)
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    have hstrict : ε*v < x+b := by
      have hdiv : ε*(v+1) = x+b := div_mul_cancel₀ _ (by positivity)
      linarith
    let u := Resolution.compose a d
    have hcomp : PullbackCoeff u M.H Q b := by
      obtain ⟨W, l, t, f, hw, hf, hH, heq⟩ := hb
      refine ⟨W, l, t, f, ?_, hf, hH, ?_⟩
      · change a.f (d.f Q.val) ∈ W
        rwa [hQ]
      · change b = ∑ j, t j * (ord Q (d.pull (a.pull (f j))) : ℝ)
        simpa only [d.ord_pull hy hn' Q E hQ] using heq
    have hcb := (pullCoeffComposite (c := u) he M.normal M.normalV
      (Session1.ampleReal M.ample) hh Q b).mpr hcomp
    obtain ⟨l, hl, hbelow⟩ := happ H hh ε hε
    obtain ⟨_, ⟨s, hs, rfl⟩, hs0, hbound⟩ :=
      belowMultiple hbelow (l*q) (dvd_mul_right _ _) Z hn' c Q _
        (coeffSub hcb (coeffSmul hval ε))
    have hm : 0 < l*q := Nat.mul_pos hl.1 hq'
    have hres : T.transport s ∈ Restricted T 0 (l*q : ℕ) :=
      ⟨s, by simpa only [natCast_zsmul, add_zero] using hs, rfl⟩
    have hle : x ≤ (ord E (a.pull (T.transport s)) : ℝ) / (l*q : ℕ) :=
      hx ⟨_, _, hm, dvd_mul_left _ _, hres, (map_ne_zero _).mpr ((map_ne_zero _).mp hs0), rfl⟩
    have hfield : d.pull (a.pull (T.transport s)) = c.pull (r.pull s) := by
      change u.pull (T.transport s) = _
      rw [← M.π.pull_comp c u he]
      change c.pull (M.π.pull (M.π.pull.symm (r.pull s))) = _
      rw [RingEquiv.apply_symm_apply]
    rw [le_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < (l*q : ℕ)),
      ← d.ord_pull hy hn' Q E hQ, hfield] at hle
    change (ord Q (c.pull (r.pull s)) : ℝ) + (l*q : ℕ) * (b - ε*v) ≤ 0 at hbound
    linarith only [hbound, hle,
      mul_lt_mul_of_pos_left hstrict (by exact_mod_cast hm : (0 : ℝ) < (l*q : ℕ))]

-- @proof cmp:rational | 3701 | research
/-- The trace bound on orders in near-integral weights forces the real ample
candidate to be rational Cartier. -/
theorem rationalEnvelope [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (A : Setup k n) (hd : 2 ≤ n) (range : InRange p A.X) (M : Envelope A) :
    QCartier M.H := by
  have hreal := Session1.ampleReal M.ample
  refine rationalSystem M.H hreal ?_
  have hB : TestBoundary A A.B A.coeff :=
    ⟨A.adj.2.2.1, le_rfl, A.Bq, A.relation⟩
  obtain ⟨KV, ⟨hk, hz⟩, _⟩ := canonicalLift M.μ M.crepant.2.2.2.1.1 M.normalV M.KZ M.crepant.1
  obtain ⟨K, ht, _⟩ := pushforwardUnique M.π M.normal M.normalV KV
  obtain ⟨Λ, hΛ⟩ := boundaryTransfer M K
  have hklt := (subboundaryDiscrepancies hp range hd M K Λ KV hk hz ht A.B A.coeff hB hΛ).2
  obtain ⟨K₀, _, hK, hc⟩ := hklt M.T M.normal (Modification.identity M.T)
  let J : Shift A := ⟨0, 0, fun _ => ⟨0, by simp⟩, rfl,
    ⟨1, 1, one_pos, one_ne_zero, fun _ => by simp [ord]⟩⟩
  have hg : M.transfer J.J J.θ 0 := by
    refine ⟨1, 1, 1, one_pos, ⟨one_ne_zero, fun _ => by simp [J, ord]⟩,
      ⟨1, map_one _, map_one (A.ν.ι.stalkMap _).hom⟩, ?_⟩
    simp [Principal, J, ord]
  obtain ⟨r, x, H, hh, he⟩ := hreal
  intro E
  obtain ⟨d, hd', hlt⟩ := hc E
  rw [identityCoeff _ _ hd', Finsupp.add_apply, hK E E rfl, add_comm 1] at hlt
  have hlt' := (add_lt_add_iff_left _).mp hlt
  choose w hw using fun j => integralOfCartier (hh j) E
  have hsum : M.H E = ∑ j, (w j : ℝ) * x j := by
    rw [he, Finset.sum_apply']
    exact Finset.sum_congr rfl fun j _ => by simp [hw, mul_comm]
  rw [hsum]
  apply coefficientRational x w (Λ E) hlt'
  intro m a hm ha
  let C (i : ℕ) := ∑ j, a i j • H j
  have hC (i : ℕ) : Cartier (C i) :=
    cartierSum _ _ (fun j => cartierInt (hh j) _)
  let u (i : ℕ) (j : Fin r) := (m i : ℝ) * x j - a i j
  have eq (i : ℕ) : m i • M.H + 0 - C i = (0 : Divisor M.T) + ∑ j, u i j • H j := by
    simp only [he, C, u, add_zero, zero_add, Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Int.cast_smul_eq_zsmul ℝ, ← mul_smul, sub_smul, Finset.sum_sub_distrib]
  obtain ⟨i₀, hi₀⟩ := traceCeiling hp A hd range M J 0 hg K Λ KV hk hz ht A.B A.coeff
    hB hΛ m hm C hC 0 Session1.realZero H hh u ha eq E
  refine ⟨i₀, fun i hi => ?_⟩
  have hbound := hi₀ i hi
  rw [Finsupp.zero_apply, zero_sub, add_zero, add_comm, ← le_sub_iff_add_le] at hbound
  convert hbound using 1
  simp only [hsum, C, Finset.sum_apply', Finsupp.smul_apply, zsmul_eq_mul, hw,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem shiftedBoundsOfEnvelope [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : InRange p A.X) (hn : 2 ≤ n) (T : Target A) (ht : SharpTarget T) (J : Shift A) (candidate : Envelope A) :
    ∃ G, Shifted T J.J J.θ G ∧ (0 ≤ J.J → 0 ≤ G) ∧
    ∀ B c, TestBoundary A B c → ∃ Λ, ComparedBoundary T B c Λ ∧ KltPair T.K.K Λ ∧
      ∀ m : ℤ, FractionBound (m • T.H + G) Λ := by
  let M := candidate
  obtain ⟨W, a, b, hw, he⟩ := commonModel A.ν.normal M.r T.r
  let N := sharpEnvelope T M a b ht hw he
  obtain ⟨KV,hk,hz,hπ⟩ := sharpCanonical T M a b hw he
  obtain ⟨G,hg⟩ := shiftExists T J.J J.θ J.avoids J.rel
  refine ⟨G, hg, SharpTarget.effective T ht hg, fun B c hb => ?_⟩
  have hzero : B A.L = 0 :=
    le_antisymm ((hb.2.1 A.L).trans_eq A.adj.2.1) (hb.1 A.L)
  obtain ⟨L,hl⟩ := shiftExists T (A.K.K + A.L.divisor + B) c
    (by simp [Prime.divisor,A.adj.1.1,hzero]) hb.2.2.2
  let Λ := L-T.K.K
  have hL : Shifted T (A.K.K + A.L.divisor + B) c (T.K.K+Λ) := by
    rwa [show T.K.K+Λ = L by unfold Λ; abel]
  have h₁ := sharpTransfer T M a b ht hw he hL
  obtain ⟨hpair, hklt⟩ := subboundaryDiscrepancies hp hd hn N T.K.K Λ KV hk hz hπ B c hb h₁
  obtain ⟨d, hd', hc⟩ := T.index
  have frac (m : ℤ) : FractionBound (m • T.H + G) Λ := by
    have eq {Y : Variety k} (D P : Divisor Y) :
        m • P + D - ((m + J.θ : ℚ) : ℝ) • P = D - (J.θ : ℝ) • P := by
      rw [Rat.cast_add, Rat.cast_intCast, add_smul, Int.cast_smul_eq_zsmul]
      abel
    let J' : Shift A := ⟨m • A.P + J.J, m + J.θ, fun Q => by
        obtain ⟨x,hx⟩ := A.integral Q
        obtain ⟨y,hy⟩ := J.integral Q
        exact ⟨m*x+y, by simp [hx,hy,zsmul_eq_mul]⟩,
      by simp [A.Pavoids,J.avoids], by rw [eq]; exact J.rel⟩
    let R := m • T.H + G
    have hr : N.transfer J'.J J'.θ R := by
      obtain ⟨l,f,s,hpos,hf,hs,hg'⟩ := sharpTransfer T M a b ht hw he hg
      refine ⟨l,f,s,hpos,?_,hs,?_⟩
      · change Principal (l • (m • A.P + J.J - ((m + J.θ : ℚ) : ℝ) • A.P)) f
        rw [eq]
        exact hf
      · change Principal (l • (m • T.H + G - ((m + J.θ : ℚ) : ℝ) • T.H)) _
        rw [eq]
        exact hg'
    have hR : RCartier R := by
      obtain ⟨l,hl',hl''⟩ := hg.1
      apply Session1.realAdd _ (realOfIndex _ l hl' hl'')
      rw [← Int.cast_smul_eq_zsmul ℝ]
      exact Session1.realSmul (Session1.ampleReal T.ample) _
    intro E
    obtain ⟨i,hi⟩ := traceCeiling hp A hn hd N J' R hr T.K.K Λ KV hk hz hπ B c hb h₁
      (fun i => i*d) (fun i j hij => Nat.mul_lt_mul_of_pos_right hij hd')
      (fun i => (i*d) • T.H) (fun i => by rw [mul_smul]; exact cartierNat hc _)
      R hR (r := 0) (fun _ => 0) (fun _ => cartierZero) (fun _ _ => 0)
      (fun _ _ => ⟨0, fun _ _ j => Fin.elim0 j⟩)
      (fun i => by
        change (i*d) • T.H + R - (i*d) • T.H = R + ∑ _ : Fin 0, (0 : ℝ) • (0 : Divisor T.T)
        simp) E
    apply (ceilingTest (R E) (Λ E) (SharpTarget.kltBound T.normal hklt E)).1.mp
    have h := hi i le_rfl
    change ((i*d) • T.H) E + (⌈R E - Λ E⌉ : ℝ) ≤ ((i*d : ℕ) : ℝ)*T.H E + R E at h
    rw [Finsupp.smul_apply, nsmul_eq_mul] at h
    exact (add_le_add_iff_left _).mp h
  refine ⟨Λ, ⟨hb,hL⟩, ⟨hpair,fun E => ?_,hklt⟩,frac⟩
  exact (sub_nonneg.mpr (Int.floor_le _)).trans (frac 0 E)

theorem localGeneratorOfEnvelope [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : InRange p A.X) (hn : 2 ≤ n) (T : Target A) (ht : SharpTarget T)
    (J : Shift A) (G : Divisor T.T) (hg : Shifted T J.J J.θ G)
    (d : ℕ) (hd' : 0 < d) (hc : Cartier (d • T.H)) (r : ℤ)
    (x : T.T.S) (hx : GoodPoint p T x) (s : T.T.F) (hs : Local (r • T.H + G) x s) (candidate : Envelope A) :
    ∃ (I : T.T.S.IdealSheafData) (C : Divisor T.T), Cartier C ∧ ProductAt I C x s ∧
      (∀ y f, ProductAt I C y f → Local (r • T.H + G) y f) ∧
      ∃ N : ℕ, ∀ m ≥ N,
        IdealSections I ((m*d) • T.H + C) ⊆ Restricted T J.J (r + ((m*d : ℕ) : ℤ)) := by
  have := A.affine
  have := A.finite
  have := isAffine_of_isAffineHom A.base
  obtain ⟨C,hC,hCs,hcle⟩ := LocalTest.capture T.normal T.ample hs
  obtain ⟨_,_,_,h⟩ := shiftedBoundsOfEnvelope hp hd hn T ht J candidate
  obtain ⟨B,c,Λ,hB,hΛ,hsp⟩ : ∃ B c Λ, ComparedBoundary T B c Λ ∧
      KltPair T.K.K Λ ∧ Splits p T.K Λ x := by
    rcases hx with hx|⟨B,c,Λ,hB,hsp⟩
    · obtain ⟨Λ,hB,hΛ,_⟩ := h A.B A.coeff ⟨A.adj.2.2.1,le_rfl,A.Bq,A.relation⟩
      exact ⟨_,_,Λ,hB,hΛ,LocalTest.splitCodimOne hp T.normal T.K Λ
        (SharpTarget.kltBound T.normal hΛ.2.2) hx⟩
    obtain ⟨Λ',hB',hΛ',_⟩ := h B c hB.1
    have he : Λ = Λ' := add_left_cancel (shiftedUnique hB.2 hB'.2)
    subst Λ'
    exact ⟨B,c,Λ,hB,hΛ',hsp⟩
  let M := candidate
  obtain ⟨W,a,b,hw,he⟩ := commonModel A.ν.normal M.r T.r
  let N := sharpEnvelope T M a b ht hw he
  have eq {Y : Variety k} (D P : Divisor Y) :
      r • P + D - ((r + J.θ : ℚ) : ℝ) • P = D - (J.θ : ℝ) • P := by
    rw [Rat.cast_add,Rat.cast_intCast,add_smul,Int.cast_smul_eq_zsmul]
    abel
  let J' : Shift A := ⟨r • A.P + J.J,r + J.θ,fun Q => by
      obtain ⟨m,hm⟩ := A.integral Q
      obtain ⟨l,hl⟩ := J.integral Q
      exact ⟨r*m+l,by simp [hm,hl,zsmul_eq_mul]⟩,
    by simp [A.Pavoids,J.avoids],by rw [eq]; exact J.rel⟩
  let G' := r • T.H + G
  have hG' : N.transfer J'.J J'.θ G' := by
    obtain ⟨l,f,t,hl,hf,ht',hg'⟩ := sharpTransfer T M a b ht hw he hg
    refine ⟨l,f,t,hl,?_,ht',?_⟩
    · change Principal (l • (r • A.P + J.J - ((r + J.θ : ℚ) : ℝ) • A.P)) f
      rw [eq]; exact hf
    · change Principal (l • (r • T.H + G - ((r + J.θ : ℚ) : ℝ) • T.H)) _
      rw [eq]; exact hg'
  let S : ShiftTest N := ⟨J',G',hG',T.K,Λ,B,c,hB.1,sharpTransfer T M a b ht hw he hB.2,
    sharpCanonical T M a b hw he,fun i => i*d,fun i j hij => Nat.mul_lt_mul_of_pos_right hij hd',
    fun i => (i*d) • T.H,fun i => by rw [mul_smul]; exact cartierNat hc _,
    G',transferReal hG',fun _ => 0,fun i => by
      change (i*d) • T.H + G' - (i*d) • T.H = G' + 0
      abel,0,fun _ => 0,fun _ _ => 0,fun _ => cartierZero,fun i => by simp,
    fun _ _ => ⟨0,fun _ _ j => Fin.elim0 j⟩⟩
  obtain ⟨D,V,hV⟩ := someChart hp hn hd N
  obtain ⟨e,Ξ,he',hm,hcart,hsurj⟩ := V.localMargin hp S x hΛ.2.1 hsp C hC hcle
  obtain ⟨I,hi,i₀,hgen⟩ := lowerComparison hp hd hn V S C Ξ hm e he' hcart hV
  refine ⟨I,C,hC,LocalTest.product (hi x hsurj) hCs,fun y f hf =>
    localMono hcle (localOfProduct T.normal hf),i₀,fun m hm f hf => ?_⟩
  obtain ⟨t,ht',he'⟩ := (hgen m hm).2 hf
  refine ⟨t,?_,?_⟩
  · change t ∈ Image A.ν ((r + ((m*d : ℕ) : ℤ)) • A.P + J.J)
    rw [add_smul,add_assoc,add_left_comm]
    exact ht'
  · change (Resolution.compose T.π b).pull.symm (a.pull (M.r.pull t)) = f at he'
    rw [← graphField T M a b he t,RingEquiv.symm_apply_apply] at he'
    exact he'

open Lattice in
theorem conductorResidueOfEnvelope [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : InRange p A.X) (hn : 2 ≤ n) (T : Target A) (ht : SharpTarget T)
    (J : Shift A) (G : Divisor T.T) (hg : Shifted T J.J J.θ G)
    (d : ℕ) (hd' : 0 < d) (hc : Cartier (d • T.H)) (r : ℤ) (candidate : Envelope A) :
    ∃ (I : T.T.S.IdealSheafData) (N : ℕ), ConductorAway p T I ∧ ∀ m ≥ N,
      let l := r + ((m*d : ℕ) : ℤ)
      IdealSections I (l • T.H + G) ⊆ Restricted T J.J l := by
  have := A.finite
  have := A.affine
  let D := r • T.H + G
  let H := d • T.H
  let P (M : Lattice T.T 1) := ∃ a : ℕ, ∀ m ≥ a, ∀ s : T.T.F,
    (∀ y, Twist M (m • H) y (fun _ => s)) → s ∈ Restricted T J.J (r + ((m*d : ℕ) : ℤ))
  have hv (x : T.T.S) (hx : GoodPoint p T x) (v : Fin 1 → T.T.F)
      (h : v ∈ (divisorial T.normal D).stalk x) :
      ∃ M, P M ∧ v ∈ M.stalk x := by
    obtain ⟨I,C,hC,hs,_,a,ha⟩ := localGeneratorOfEnvelope hp hd hn T ht J G hg d hd' hc r x hx (v 0) h candidate
    refine ⟨(ideal I).twist T.normal C hC,⟨a,fun m hm s h => ha m hm ?_⟩,
      (ideal_twist T.normal hC _).mpr hs⟩
    rw [mul_smul,add_comm]
    intro y
    exact (ideal_twist T.normal (cartierAdd hC (cartierNat hc m)) _).mp
      (((ideal I).twist_add T.normal hC (cartierNat hc m)).mpr (h y))
  obtain ⟨l,M,hM,hcov⟩ := finiteTests (divisorial T.normal D) {x | GoodPoint p T x} P hv
  obtain ⟨N,hN⟩ := mapFamily (family M) (totalMap T.T l)
  choose a ha using hM
  obtain ⟨b,hb⟩ := keelerVanishing hp _ T.τ.projective (isAffine_of_isAffineHom A.base) T.normal
    ((family M).cut (LinearMap.ker (totalMap T.T l))) H (amplePeriod T.ample hd' hc)
  refine ⟨(divisorial T.normal D).conductor N,max b (Finset.univ.sup a),
    fun x hx => conductorAway _ N (by rw [hN]; exact hcov x hx),fun m hm s hs => ?_⟩
  have hzero : Nef T.τ.f 0 := (nefCurveCriterion _ T.τ.projective T.normal _
    (Session1.realCartier cartierZero)).mpr (fun C _ => (Session1.degree_zero T.normal C).ge)
  have hz := hb m ((le_max_left _ _).trans hm) _ cartierZero hzero
  rw [add_zero] at hz
  have he : (r + ((m*d : ℕ) : ℤ)) • T.H + G = D + m • H := by
    dsimp only [D,H]; rw [add_smul,natCast_zsmul,mul_smul]; abel
  rw [he] at hs
  obtain ⟨z,hz',rfl⟩ := liftSum T.normal (cartierNat hc m) M N hN hz hs
  exact restrictedSum T z (fun i => ha i m
    ((Finset.le_sup (Finset.mem_univ i)).trans ((le_max_right _ _).trans hm)) _ (hz' i))

theorem simultaneousComparisonOfEnvelope [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (A : Setup k n) (hd : 2 ≤ n) (range : InRange p A.X) (candidate : Envelope A) :
    ∃ T : Target A, FullComparison p T := by
  let M := candidate
  obtain ⟨T, ht⟩ := sharpTargetExists hp range hd M (rationalEnvelope hp A hd range M)
  have hu (E : Prime T.T) : IsGLB {x : ℝ | ∃ (m : ℕ) (f : T.T.F), 0 < m ∧ 1 ∣ m ∧
      f ∈ Restricted T 0 m ∧ f ≠ 0 ∧ x = (ord E f : ℝ) / m} (-T.H E) := by
    obtain ⟨x, hx⟩ := coeffExists (Modification.identity T.T) E (Session1.ampleReal T.ample)
    obtain rfl := identityCoeff _ _ hx
    exact ht _ T.normal (Modification.identity T.T) E 1 one_pos _ hx
  let J₀ : Shift A := ⟨A.P, 1, A.integral, A.Pavoids,
    ⟨1, 1, one_pos, by simpa using (principalUnit (X := A.X))⟩⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · intro B c hb
    obtain ⟨_, _, _, h⟩ := shiftedBoundsOfEnvelope hp range hd T ht J₀ candidate
    obtain ⟨Λ, hΛ, hk, _⟩ := h B c hb
    exact ⟨Λ, hΛ, hk⟩
  · intro J
    obtain ⟨G, hg, he, h⟩ := shiftedBoundsOfEnvelope hp range hd T ht J candidate
    refine ⟨G, hg, he, ?_, shiftedUpper T J.J J.θ G hg hu⟩
    intro B c Λ hΛ
    obtain ⟨Λ', hΛ', _, hfrac⟩ := h B c hΛ.1
    have hEq : Λ = Λ' := add_left_cancel (shiftedUnique hΛ.2 hΛ'.2)
    rw [hEq]
    exact hfrac
  · intro r D
    obtain ⟨d, hd', hc⟩ := T.index
    have hcnd (J : Shift A) :
        ∃ (G : Divisor T.T) (I : T.T.S.IdealSheafData) (N : ℕ),
          Shifted T J.J J.θ G ∧ ConductorAway p T I ∧
          ∀ m : ℕ, N ≤ m → IdealSections I ((m*d) • T.H + G) ⊆ Restricted T J.J (m*d : ℕ) := by
      obtain ⟨G, hg, _⟩ := shiftedBoundsOfEnvelope hp range hd T ht J candidate
      obtain ⟨I, N, hI, hN⟩ := conductorResidueOfEnvelope hp range hd T ht J G hg d hd' hc 0 candidate
      exact ⟨G, I, N, hg, hI, fun m hm => by simpa only [zero_add, natCast_zsmul] using hN m hm⟩
    let F : Fin (r+1) → Shift A := Fin.cons (α := fun _ => Shift A) J₀ D
    obtain ⟨I, N, hI, hN⟩ := LatticeShifts.lower (T := T) (P := GoodPoint p T) d hd' hcnd F
    refine ⟨I, N, fun x hx => ?_, fun B c Λ hΛ x hsp => hI x (.inr ⟨B, c, Λ, hΛ, hsp⟩), ?_⟩
    · by_contra! hn
      exact hI x (.inl (by simpa using hn)) hx
    intro a m J θ G hg
    refine ⟨?_, shiftedUpper T J θ G hg hu m⟩
    intro hbound
    let b : Fin (r+1) → ℤ := Fin.cons (α := fun _ => ℤ) m a
    have hw : LatticeShifts.weight F b = m + θ := by
      simp [LatticeShifts.weight, F, b, Fin.sum_univ_succ, J₀, θ]
    have htot : LatticeShifts.total F b = m • A.P + J := by
      simp [LatticeShifts.total, F, b, Fin.sum_univ_succ, J₀, J]
    have hcorr : Corresponds T (LatticeShifts.delta F b)
        (m • T.H + G - (LatticeShifts.weight F b : ℝ) • T.H) := by
      simp only [LatticeShifts.delta, hw, htot, Rat.cast_add, Rat.cast_intCast, add_smul,
        Int.cast_smul_eq_zsmul, add_sub_add_left_eq_sub]
      exact corresponding hg
    simpa only [htot, Restricted] using hN b _ hcorr (by rwa [hw])

-- @proof cmp:valuation | 3780 | hard
/-- The infimum of the normalized orders of nonzero restricted sections in
any divisible progression is the negative pullback coefficient of the polarization. -/
theorem valuationFormula {p : ℕ} (T : Target A) (hc : FullComparison p T)
    (hY : IsNormal Y.S) (a : Modification Y T.T) (E : Prime Y) (q : ℕ) (hq : 0 < q)
    (b : ℝ) (hb : PullbackCoeff a T.H E b) :
    IsGLB {x : ℝ | ∃ (m : ℕ) (s : T.T.F), 0 < m ∧ q ∣ m ∧
      s ∈ Restricted T 0 m ∧ s ≠ 0 ∧ x = (ord E (a.pull s) : ℝ) / m} (-b) := by
  obtain ⟨t, N, ht, hu, hl⟩ := basicConductor T hc
  have := A.affine
  have := A.finite
  obtain ⟨m, hm, s, hs, hs0, he⟩ :=
    ampleAttains T.τ.f (isAffine_of_isAffineHom A.base) T.H T.index T.ample a E
  have hp := coeffSmul hb m
  rw [Nat.cast_smul_eq_nsmul] at hp
  have heq := hp.unique he T.normal
  constructor
  · rintro _ ⟨l, f, hpos, _, hf, hf0, rfl⟩
    have h := pulledSectionOrder T.normal hY a E b T.index hb l (hu l hf (a.f E.val)) hf0
    rw [le_div_iff₀ (by exact_mod_cast hpos : (0 : ℝ) < l)]
    linarith
  · intro x hx
    by_contra! h
    have hpos : 0 < x + b := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((ord E (a.pull t) : ℝ) / (x+b))
    let i := (k+N+1)*q
    let l := i*m
    have hi : 0 < i := Nat.mul_pos (by omega) hq
    have hi' : k + N + 1 ≤ l :=
      (Nat.le_mul_of_pos_right _ hq).trans (Nat.le_mul_of_pos_right i hm)
    have hl' : 0 < l := Nat.mul_pos hi hm
    have hq' : q ∣ l := dvd_mul_of_dvd_left (dvd_mul_left q _) _
    have hs' : s^i ∈ Sections (l • T.H) := by
      unfold l
      rw [mul_smul]
      exact fun y => localPow (hs y) i
    have hbound : x ≤ (ord E (a.pull (t*s^i)) : ℝ) / l :=
      hx ⟨l, _, hl', hq', hl l (by omega) _ hs', mul_ne_zero ht (pow_ne_zero _ hs0), rfl⟩
    rw [le_div_iff₀ (by exact_mod_cast hl' : (0 : ℝ) < l), map_mul, map_pow, ord,
      Scheme.ord_mul ((map_ne_zero _).mpr ht) (pow_ne_zero _ ((map_ne_zero _).mpr hs0)),
      Scheme.ord_pow] at hbound
    have hkl : (k : ℝ) ≤ l := by exact_mod_cast (show k ≤ l by omega)
    have hlo := (div_lt_iff₀ hpos).mp (hk.trans_le hkl)
    unfold ord at hlo heq
    unfold l at hlo hbound
    push_cast at hlo hbound
    linarith only [hlo, hbound, congrArg (fun r : ℝ => (i : ℝ) * r) heq]

-- @proof cmp:uniqueTarget | 3789 | hard
/-- Two comparison targets in the same rational frame are isomorphic over the
normalized image, identifying their polarizations as divisors. -/
theorem uniqueTarget {p : ℕ} (T U : Target A)
    (ht : FullComparison p T) (hu : FullComparison p U) :
    ∃ i : T.T.S ≅ U.T.S, i.hom ≫ U.τ.f = T.τ.f ∧
      ∀ (P : Prime T.T) (Q : Prime U.T), i.hom P.val = Q.val → T.H P = U.H Q := by
  obtain ⟨W, c, d, hw, he⟩ := commonModel A.ν.normal T.r U.r
  let a := Resolution.compose T.π c
  let b := Resolution.compose U.π d
  have he' : a.f ≫ T.τ.f = b.f ≫ U.τ.f := by
    change (c.f ≫ T.π.f) ≫ _ = (d.f ≫ U.π.f) ≫ _
    rw [Category.assoc, Category.assoc, ← T.comm, ← U.comm, ← Category.assoc, he,
      Category.assoc]
  have eq (s : A.S.F) : a.pull (T.transport s) = b.pull (U.transport s) := by
    unfold a b
    rw [T.onGraph c, U.onGraph d]
    exact T.r.pull_comp c (Resolution.compose U.r d) he s
  obtain ⟨L, hl, _, _⟩ := pullbackExists T.normal hw a T.H (Session1.ampleReal T.ample)
  obtain ⟨M, hm, _, _⟩ := pullbackExists U.normal hw b U.H (Session1.ampleReal U.ample)
  have hLM : L = M := by
    ext E
    have h := valuationFormula T ht hw a E 1 one_pos _ (hl E)
    have h' := valuationFormula U hu hw b E 1 one_pos _ (hm E)
    apply neg_injective
    refine h.unique ?_
    convert h' using 1
    ext x
    constructor
    · rintro ⟨m, _, hpos, hd, ⟨s, hs, rfl⟩, hn, rfl⟩
      exact ⟨m, U.transport s, hpos, hd, ⟨s, hs, rfl⟩,
        (map_ne_zero _).mpr ((map_ne_zero _).mp hn), by rw [eq]⟩
    · rintro ⟨m, _, hpos, hd, ⟨s, hs, rfl⟩, hn, rfl⟩
      exact ⟨m, T.transport s, hpos, hd, ⟨s, hs, rfl⟩,
        (map_ne_zero _).mpr ((map_ne_zero _).mp hn), by rw [eq]⟩
  subst M
  have := A.affine
  have := A.finite
  have ha := isAffine_of_isAffineHom A.base
  obtain ⟨f, hf⟩ := factorPolarization a b hw T.normal U.normal U.τ.f ha T.index U.index
    U.ample hl hm
  obtain ⟨g, hg⟩ := factorPolarization b a hw U.normal T.normal T.τ.f ha U.index T.index
    T.ample hm hl
  have := Session3.Models.epi_modification a
  have := Session3.Models.epi_modification b
  have hfg : f ≫ g = 𝟙 _ := by rw [← cancel_epi a.f, ← Category.assoc, hf, hg, Category.comp_id]
  have hgf : g ≫ f = 𝟙 _ := by rw [← cancel_epi b.f, ← Category.assoc, hg, hf, Category.comp_id]
  refine ⟨⟨f, g, hfg, hgf⟩, show f ≫ _ = _ by
    rw [← cancel_epi a.f, ← Category.assoc, hf, he'], fun P Q h => ?_⟩
  obtain ⟨E, hE, _⟩ := a.primeOver T.normal P
  rw [← hl.pushesTo T.normal hw P E hE, hm.pushesTo U.normal hw Q E]
  rw [← hf, Scheme.Hom.comp_apply, hE]
  exact h

-- @proof cmp:marks | 3915 | hard
/-- Both bare differents have standard coefficients. On both models each
integral combination of the bare adjoint, the weight and the chosen shifts
has fractional part bounded by the bare different. -/
theorem markedSystems [IsAlgClosed k] {p : ℕ} (T : Target A)
    (hc : FullComparison p T) (hl : LinEq A.P A.L.divisor)
    (q : ℚ) (Λ : Divisor T.T) (hΛ : ComparedBoundary T 0 q Λ)
    (Δ₀ P : Divisor A.S) (hΔ : Restriction A.ν.ι (A.K.K + A.L.divisor) (A.R.K + Δ₀))
    (hp : Restriction A.ν.ι A.P P)
    (J : Fin r → Shift A) (D : Fin r → Divisor A.S) (G : Fin r → Divisor T.T)
    (hd : ∀ i, Restriction A.ν.ι (J i).J (D i)) (hg : ∀ i, Shifted T (J i).J (J i).θ (G i)) :
    Marked A.R.K Δ₀ P D ∧ Marked T.K.K Λ T.H G := by
  have hk (Y : Variety k) (l : ℕ) (F : Frame Y l) : IntegralDiv F.K := by
    intro E
    obtain ⟨z, hz, _⟩ := F.coeff E
    exact ⟨z, hz⟩
  have ht := hΛ.1
  have hs := corresponding hΛ.2
  rw [add_zero] at hs
  have h₀ : Joint T (A.R.K + Δ₀) (T.K.K + Λ) := by
    have he := ht.2.2.2
    rw [add_zero] at he
    refine ⟨⟨_, q, fun E => ?_, ?_, he⟩, hΔ, hs⟩
    · obtain ⟨z, hz⟩ := hk _ _ A.K E
      obtain ⟨w, hw⟩ := primeIntegral A.L E
      exact ⟨z+w, by simp [hz, hw]⟩
    · simp [A.adj.1.1, Prime.divisor]
  have hall (a b : ℤ) (c : Fin r → ℤ) :
      Joint T (a • (A.R.K+Δ₀) + b • P + ∑ i, c i • D i)
        (a • (T.K.K+Λ) + b • T.H + ∑ i, c i • G i) := by
    apply Joint.add ((h₀.int a).add ((Joint.weight T hp).int b))
    refine Joint.sum _ _ (fun i => ?_) _
    exact Joint.int (show Joint T (D i) (G i) from ⟨J i, hd i, corresponding (hg i)⟩) _
  obtain ⟨Λ', hΛ', ht'⟩ := hc.1 0 q ht
  have heq : Λ = Λ' := add_left_cancel (shiftedUnique hΛ.2 hΛ'.2)
  subst Λ'
  have hlt (E : Prime A.S) : Δ₀ E < 1 := by
    have hr := restrictionSub A.adj.2.2.2 hΔ
    rw [add_sub_cancel_left, add_sub_add_left_eq_sub] at hr
    have hloc : Local A.B (A.ν.ι E.val) 1 := .inr fun Q _ => by
      simpa [ord] using A.adj.2.2.1 Q
    have hle := restrictionOrder A.normalX A.ν.ι E _ one_ne_zero hloc (restrictUnit _) hr
    simp [ord] at hle
    exact lt_of_le_of_lt hle (kltBelowOne _ _ A.klt E)
  constructor
  · refine standardOfBounds _ _ _ _ (hk _ _ A.R) hlt fun a b c E => ?_
    obtain ⟨U, hu, _⟩ := hall a b c
    obtain ⟨he, hL⟩ := codimensionOfPrime A E
    have hbare : Adjoins A.ν A.K A.R 0 Δ₀ :=
      ⟨A.adj.1, rfl, le_rfl, by rwa [add_zero]⟩
    have hfrac : FractionBound U.J 0 := by
      intro Q
      obtain ⟨z, hz⟩ := U.integral Q
      simp [hz]
    exact (localSurface A.normalX A.ν A.K A.R _ _ hbare _ he hL U.J _
      U.avoids hu hfrac).2.2.1 E rfl
  · refine standardOfBounds _ _ _ _ (hk _ _ T.K) (kltBelowOne _ _ ht') fun a b c => ?_
    obtain ⟨U, _, hu⟩ := hall a b c
    obtain ⟨B, hb, _, hf, _⟩ := hc.2.1 U
    have he := sub_left_inj.mp (hu.unique (corresponding hb))
    rw [he]
    simpa using hf _ _ _ hΛ 0

-- @proof cmp:markFunction | 3940 | standard
/-- A function regular off the prime gives an effective shifted divisor on the
target after removing the order of its pole or zero along the prime. -/
theorem markedFunction {p : ℕ} (T : Target A) (hc : FullComparison p T)
    (t f : A.X.F) (ht : Principal (A.L.divisor - A.P) t)
    (hf : f ≠ 0) (hreg : ∀ x ∉ A.L.locus, Reg x f)
    (M : Divisor A.X) (hM : Principal (M + ord A.L f • A.L.divisor) f) :
    ∃ (b : A.S.F) (G : Divisor T.T), RestrictsFunction A.ν.ι (f * t ^ (-ord A.L f)) b ∧
      Principal (G + ord A.L f • T.H) (T.transport b) ∧ 0 ≤ G ∧
      Shifted T M (-(ord A.L f : ℚ)) G := by
  exact removeOrder T hc t f ht hf hreg M hM

/-! ### Two floors and a common cut -/

variable {D : TwoFloors X W}

variable {C : Crossing D}

-- @proof cmp:frames | 3989 | hard
/-- With one component of the cut we may choose two integral representatives
avoiding its generic point, with compatible rational equations. -/
theorem crossingFrames [IsAlgClosed k] (D : TwoFloors X W)
    (x : X.S) (hx : Order.coheight x = 2)
    (hc : D.S.locus ∩ D.A.locus = closure {x}) : ∃ C : Crossing D, C.x = x := by
  exact CrossingFrame.ofSnc D x hx hc (Adjunction.doubleInOpenAll D x hx hc)

-- @proof cmp:kernel | 4049 | standard
/-- The two homogeneous kernels of restriction to the floors are generated
by their respective canonical sections, even in negative bidegrees. -/
theorem quotientKernels (C : Crossing D) (a : Normalization D.S S)
    (b : Normalization D.A Y) (i j : ℤ) (f : X.F) (hf : f ∈ Sections (Weight C i j)) :
    (RestrictsFunction a.ι f 0 ↔ f / C.t ∈ Sections (Weight C (i-1) j)) ∧
    (RestrictsFunction b.ι f 0 ↔ f / C.u ∈ Sections (Weight C i (j-1))) := by
  have hx := D.dlt.1.2.1.1
  have hx' : C.x ∈ D.S.locus ∩ D.A.locus := by
    rw [C.cut]
    exact subset_closure (Set.mem_singleton C.x)
  have h0 (L : Prime X) (hl : C.x ∈ L.locus) : Weight C i j L = 0 := by
    have he (H : Divisor X) (hh : C.x ∉ support H) : H L = 0 := by
      by_contra hn
      exact hh (Set.mem_iUnion.mpr ⟨L, Set.mem_iUnion.mpr ⟨Finsupp.mem_support_iff.mpr hn, hl⟩⟩)
    simp [Weight, he _ C.avoids.1, he _ C.avoids.2]
  have test (R P : Divisor X) (t : X.F) (ht : Principal (P - R) t) :
      f ∈ Sections (Weight C i j - P) ↔ f / t ∈ Sections (Weight C i j - R) := by
    have ht' : Principal ((Weight C i j - R) - (Weight C i j - P)) t := by
      rwa [show (Weight C i j - R) - (Weight C i j - P) = P - R by abel]
    exact ⟨fun h x => principalReturn ht' (h x),
      fun h x => by simpa only [div_mul_cancel₀ _ ht.1] using principalTransfer ht' (h x)⟩
  rw [kernelAtPrime hx a (h0 _ hx'.1) hf, kernelAtPrime hx b (h0 _ hx'.2) hf,
    test _ _ _ C.divt, test _ _ _ C.divu]
  simp only [Weight, sub_smul, one_smul, sub_add_eq_add_sub, add_sub_assoc, and_self]

-- @proof cmp:leadingGeneration | 4158 | hard
/-- If ambient leading terms generate a positive Cartier weight on the first
target, its full ambient section algebra is finitely generated. -/
theorem leadingGeneration (C : Crossing D) (R : Side C D.S) (hr : R.Valid)
    (m : ℕ) (hm : 0 < m) (hc : Cartier (m • R.H))
    (hg : ∀ x : R.T.S, ∃ b ∈ R.image m 0, GeneratesAt R.H m b x) :
    FinitelyGeneratedOver D.f.f C.P := by
  exact Leading.side R hr m hm hg

-- @proof cmp:graded | 4175 | hard
/-- In the two-parameter regular local ring, expansions with no lower-weight
terms have identical coefficients at the indicated weight after reduction. -/
theorem initialUnique (G : Cut C) (a b d : ℕ) (ha : 0 < a) (hb : 0 < b)
    (f : X.F) (c c' : ℕ → ℕ → G.G.F) (hc : Initial G a b d f c)
    (hc' : Initial G a b d f c') (i j : ℕ) (h : a*i + b*j = d) : c i j = c' i j := by
  exact InitialForm.unique G a b d ha hb f c c' hc hc' i j h

-- @proof cmp:denominator | 4196 | research
/-- At each prime of the common cut one denominator suffices in every bidegree.
After inversion the kernel of evaluation on the cut is generated by the two
parameters, and all evaluations satisfy the divisor bound there. -/
theorem commonDenominator [IsAlgClosed k] (G : Cut C) (hc : Retained C)
    (hg : G.Valid) (E : Prime G.G) :
    ∃ (v : X.F) (e : ℕ) (b : G.G.F), 0 < e ∧ v ∈ Sections (e • C.P) ∧
      Cartier (e • G.H) ∧ G.reduces v b ∧ GeneratesAt G.H e b E.val ∧
      ∀ (i j : ℤ) (f : X.F), f ∈ Localized C v e i j →
        ∃ s : G.G.F, G.reduces f s ∧ Local (i • G.H + j • G.Q) E.val s ∧
          (s = 0 → ∃ r ∈ Localized C v e (i-1) j, ∃ t ∈ Localized C v e i (j-1),
            f = C.t*r + C.u*t) := by
  obtain ⟨_,hh,_,_,_,_,R,_,hr,_,⟨F,ν,_,ho,_,haway,hH,hQ,h⟩,_⟩ := hg
  obtain ⟨v,e,b,w,he,hv,hc',hvb,hg',hvw,hw⟩ :=
    Denominator.choose hr hH hh h E (haway E.val E.property.le)
  have hv0 : v ≠ 0 := by
    obtain ⟨a,ha,ha'⟩ := hvb
    intro hz
    have he := FaithfulSMul.algebraMap_injective _ _ ((ha.trans hz).trans (map_zero _).symm)
    exact hg'.1 (by rw [← ha',he,map_zero])
  refine ⟨v,e,b,he,hv,hc',hvb,hg',fun i j f hf => ?_⟩
  obtain ⟨a,ha⟩ := InitialForm.locReg (G := G) ⟨b,hvb,hg'.1⟩ hf
  let s := G.res a
  obtain ⟨m,hm⟩ := hf
  have red : G.reduces (v^m*f) (b^m*s) := by
    obtain ⟨u,hu,hu'⟩ := hvb
    exact ⟨u^m*a,by rw [map_mul,map_pow,hu,ha],by rw [map_mul,map_pow,hu']⟩
  refine ⟨s,⟨a,ha,rfl⟩,?_,fun hz => ?_⟩
  · obtain ⟨_,_,_,_,hl⟩ := Denominator.evaluation hr hH hQ h E hm red
    by_cases hs : s = 0
    · exact .inl hs
    refine .inr fun P hp => ?_
    have heP := samePrime hp
    subst P
    have hb := hg'.2
    obtain ⟨V,hV,hb⟩ := hb
    have h₁ := hb E hV
    have h₂ := hl.resolve_left (mul_ne_zero (pow_ne_zero _ hg'.1) hs) E (specializes_refl _)
    rw [ord,Scheme.ord_mul (pow_ne_zero _ hg'.1) hs,Scheme.ord_pow,Int.cast_add,Int.cast_mul,
      Int.cast_natCast] at h₂
    simp only [Finsupp.add_apply,Finsupp.smul_apply,zsmul_eq_mul,Int.cast_add,Int.cast_mul,
      Int.cast_natCast,ord] at h₂ h₁ ⊢
    linarith only [h₂,congrArg (fun z : ℝ => m*z) h₁]
  · rw [hz,mul_zero] at red
    obtain ⟨n,t,r,hr',ht',heq⟩ :=
      Denominator.liftZero hr ho hH hQ h E he hw hv hvw hm red
    have hpow := pow_ne_zero (n+m) hv0
    refine ⟨r/v^(n+m),⟨n+m,?_⟩,t/v^(n+m),⟨n+m,?_⟩,?_⟩
    · rw [mul_div_cancel₀ _ hpow,show i-1+↑(n+m)*(e:ℤ) = i+(m:ℤ)*e+n*e-1 by
        push_cast; ring]
      exact hr'
    · rw [mul_div_cancel₀ _ hpow,show i+↑(n+m)*(e:ℤ) = i+(m:ℤ)*e+n*e by
        push_cast; ring]
      exact ht'
    · rw [← mul_div_assoc,← mul_div_assoc,← add_div,← heq,← mul_assoc,← pow_add,mul_comm,
        mul_div_cancel_right₀ _ hpow]

-- @proof cmp:coeff | 4184 | research
/-- Every coefficient of a weighted initial form at the retained crossing is a
section on the common cut, with both exponents subtracted from the old bidegree. -/
theorem weightedCoefficient [IsAlgClosed k] (G : Cut C) (hc : Retained C)
    (hg : G.Valid) (a b d : ℕ) (ha : 0 < a) (hb : 0 < b)
    (i j : ℤ) (f : X.F) (hf : f ∈ Sections (Weight C i j))
    (c : ℕ → ℕ → G.G.F) (hc' : Initial G a b d f c)
    (α β : ℕ) (hw : a*α + b*β = d) :
    c α β ∈ Sections ((i - (α : ℤ)) • G.H + (j - (β : ℤ)) • G.Q) := by
  intro x
  by_cases hz : c α β = 0
  · exact .inl hz
  refine .inr fun E _ => ?_
  obtain ⟨v, e, z, he, hv, _, hvz, hgen, hloc⟩ := commonDenominator G hc hg E
  have hv0 : v ≠ 0 := by
    obtain ⟨r, hr, hr'⟩ := hvz
    intro hv'
    have h0 := (FaithfulSMul.algebraMap_injective _ _)
      ((hr.trans hv').trans (map_zero _).symm)
    exact hgen.1 (by rw [← hr', h0, map_zero])
  have unique (t : X.F) (u w : G.G.F) (hu : G.reduces t u) (hw : G.reduces t w) : u = w := by
    obtain ⟨r, hr, rfl⟩ := hu
    obtain ⟨s, hs, rfl⟩ := hw
    rw [FaithfulSMul.algebraMap_injective _ _ (hr.trans hs.symm)]
  have hk i j t (ht : t ∈ Localized C v e i j) (hr : G.reduces t 0) :
      ∃ r ∈ Localized C v e (i-1) j, ∃ s ∈ Localized C v e i (j-1), t = C.t*r + C.u*s := by
    obtain ⟨u, hu, _, h⟩ := hloc i j t ht
    exact h (unique t u 0 hu hr)
  obtain ⟨t, ht, hr⟩ := raiseWeight G v e hv0 he hv ⟨z, hvz, hgen.1⟩ hk a b d ha hb i j f hf c hc' α β hw
  obtain ⟨u, hu, hl, _⟩ := hloc _ _ t ht
  rw [unique t u _ hu hr] at hl
  exact hl.resolve_left hz E (specializes_refl _)

/-! ### The normalized pencil and the signed charts -/

variable {J : PencilWeights C}

private theorem pencilBound [IsAlgClosed k] (hc : Retained C)
    (G : Cut C) (hg : G.Valid) (J : PencilWeights C) : PencilExpansion.Bound G J := by
  have he : 0 < J.g := Nat.gcd_pos_of_pos_left _ J.pos.1
  have ha : 0 < J.a := Nat.div_pos (Nat.le_of_dvd J.pos.2 (Nat.gcd_dvd_right _ _)) he
  have hb' : 0 < J.b := Nat.div_pos (Nat.le_of_dvd J.pos.1 (Nat.gcd_dvd_left _ _)) he
  intro m l r v c hv hc' i j hw
  exact weightedCoefficient G hc hg J.a J.b _ ha hb' _ _ v hv c hc' i j hw

-- @supports cmp:pencil-model
-- @proof cmp:pencilUpper | 4373 | hard
/-- On a marked pencil model the map from the normalized graph must agree
with the specified identification of function fields. -/
theorem pencilUpper [IsAlgClosed k] {B : Pencil J} {G : Cut C}
    (hc : Retained C) (hb : B.Properties) (hg : G.Valid) (T : PencilModel B G)
    (ht : PencilExpansion.Compatible T) (V : B.V.S.affineOpens)
    (m : ℕ) (f : B.Y.F) (s : T.U.F)
    (hf : IsSection B.P (B.f.f ⁻¹ᵁ V.1) m f) (hs : RestrictsFunction T.ν.ι f s) :
    IsSection T.H (T.π ⁻¹ᵁ V.1) m (T.field s) := by
  exact PencilExpansion.localBound hb (pencilBound hc G hg J) ht (PencilExpansion.regionAffine B)
    V hf hs

alias pencilUpperCompatible := pencilUpper

/-- For a fixed model, the upper estimate for all affine base opens
is equivalent to compatibility of the marking. Necessity only uses degree zero. -/
theorem pencilUpper_iff [IsAlgClosed k] {B : Pencil J} {G : Cut C}
    (hc : Retained C) (hb : B.Properties) (hg : G.Valid) (T : PencilModel B G) :
    (∀ (V : B.V.S.affineOpens) (m : ℕ) (f : B.Y.F) (s : T.U.F),
      IsSection B.P (B.f.f ⁻¹ᵁ V.1) m f → RestrictsFunction T.ν.ι f s →
      IsSection T.H (T.π ⁻¹ᵁ V.1) m (T.field s)) ↔ PencilExpansion.Compatible T := by
  refine ⟨fun h => ?_,fun ht => pencilUpper hc hb hg T ht⟩
  have hr : PencilRoots.ScalarRegular T := PencilRoots.regularOfUpper (fun V => h V 0)
  exact ⟨PencilRoots.genericOfRegular hr,fun hf h' => PencilRoots.markingOfRegular hr hf h'⟩

-- @proof cmp:pencilWeights | 4257 | standard
/-- For two negative primes one can choose positive Cartier weights giving a
principal relation and hence a pencil in the original frames. -/
theorem pencilWeights (C : Crossing D) (neg : D.ρ < 0) : Nonempty (PencilWeights C) := by
  have hl : C.l < 0 := by
    rw [C.slope] at neg
    rw [div_lt_iff₀ (by exact_mod_cast C.positive : (0 : ℚ) < C.h), zero_mul] at neg
    exact_mod_cast neg
  let a := (-C.l).toNat
  have ha : (a : ℤ) = -C.l := Int.toNat_of_nonneg (by omega)
  have hap : 0 < a := by omega
  obtain ⟨p, hp, hs⟩ := D.factorial _ (primeIntegral D.S)
  obtain ⟨q, hq, ht⟩ := D.factorial _ (primeIntegral D.A)
  let d := p*q
  have hd := show 0 < d from Nat.mul_pos hp hq
  refine ⟨⟨d*a, d*C.h, ⟨Nat.mul_pos hd hap, Nat.mul_pos hd C.positive⟩,
    ⟨?_, ?_⟩, (C.z^d)⁻¹, ⟨inv_ne_zero (pow_ne_zero _ C.divz.1), ?_⟩, ?_⟩⟩
  · rw [show d*a = q*a*p by unfold d; ring, mul_smul]
    exact cartierNat hs _
  · rw [show d*C.h = p*C.h*q by unfold d; ring, mul_smul]
    exact cartierNat ht _
  · intro E
    have he := C.divz.2 E
    have he' : (a : ℝ) = -(C.l : ℝ) := by exact_mod_cast ha
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, zsmul_eq_mul,
      nsmul_eq_mul, ord, Scheme.ord_inv, Scheme.ord_pow, Int.cast_neg, Int.cast_mul,
      Int.cast_natCast, Nat.cast_mul, he'] at he ⊢
    linear_combination -(d : ℝ) * he
  · have he' : (a : ℚ) = -(C.l : ℚ) := by exact_mod_cast ha
    rw [C.slope]
    simp only [Nat.cast_mul, he']
    have hh := C.positive
    field_simp

-- @proof cmp:pencilGraph | 4270 | research
/-- The normalized graph has a unique exceptional prime of the primitive
weights, remains rationally factorial and gives a small rank-one contraction.
Lowering the two strict transforms leaves a plt pair with anti-ample adjoint. -/
theorem pencilGraph [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (neg : D.ρ < 0) (hc : Retained C) (J : PencilWeights C) :
    ∃ B : Pencil J, B.Properties := by
  obtain ⟨B,h⟩ := PencilBlowup.pencils J
  have he (E : Prime B.Y) (hE : Order.coheight (B.r.f E.val) ≠ 1) : E = B.E :=
    h.unique B.exceptional hE
  have hf := PencilNumerical.small hc B he (h.transcendental B.exceptional)
  obtain ⟨S,A,hs,ha,hs',ha',hμ,hy⟩ := PencilBlowup.axes B h
  obtain ⟨hr,ham,hneg⟩ := PencilNumerical.result rank B hy hf he S A hs ha hs' hμ
  obtain ⟨K,Δ,hK,hK',hΔ,h0,hp',hplt⟩ := PencilBlowup.boundary B h hy S A hs ha hs' ha'
  exact ⟨B,hy,hf,hr,Session3.Models.contractionOfModification B.f B.gw.1,
    PencilBlowup.integral B h,ham,he,S,A,hs,ha,hs',ha',hμ,K,Δ,hK,hK',hΔ,h0,hp',
    fun δ hd hd' => ⟨hplt δ hd hd',hneg K Δ hp' δ hd hd'⟩⟩

-- @proof fan:compactification | 4736 | research
/-- The two signed coefficient algebras compactify to a projective normal
rational line bundle with reduced sections and the expected coordinate divisor. -/
theorem compactification (h : IsNormal S.S) (N : Divisor S) (hn : QCartier N) :
    Nonempty (Bundle N) := by
  obtain ⟨R⟩ := BundleModel.prebundle h hn
  exact BundleModel.finish h hn R

/-- Choose the map to the pencil with its prescribed marking on the exceptional field. -/
theorem pencilCandidateCompatible [IsAlgClosed k] (hc : Retained C) (B : Pencil J)
    (hb : B.Properties) (G : Cut C) (hg : G.Valid) :
    ∃ T : PencilModel B G, PencilExpansion.Compatible T := by
  obtain ⟨z,hz,hr⟩ := PencilExpansion.relation G hg J
  have hq : QCartier (Pencil.twist G J) :=
    ⟨J.g,Nat.gcd_pos_of_pos_left _ J.pos.1,fun _ => ⟨⊤,z,trivial,hr.1,fun P _ => hr.2 P⟩⟩
  obtain ⟨R⟩ := compactification G.normal _ hq
  obtain ⟨N,_⟩ := reducedPrime B.E
  obtain ⟨T,s,hs,ht⟩ := PencilExpansion.makeFrame hb hg R N.comparison hz hr
  exact PencilExpansion.makeModel hc hb hg (pencilBound hc G hg J) T hs ht

/-- For an even power with trivial scalar in characteristic different
from two, at least one allowed marking violates the estimate. -/
theorem pencilUpperObstruction [IsAlgClosed k] (hc : Retained C) (B : Pencil J)
    (hb : B.Properties) (G : Cut C) (hg : G.Valid)
    (h₂ : (2:k) ≠ 0) (hz : J.z = 1) (he : Even J.g) :
    ∃ (T : PencilModel B G) (V : B.V.S.affineOpens) (f : B.Y.F) (s : T.U.F),
      IsSection B.P (B.f.f ⁻¹ᵁ V.1) 0 f ∧ RestrictsFunction T.ν.ι f s ∧
        ¬ IsSection T.H (T.π ⁻¹ᵁ V.1) 0 (T.field s) := by
  obtain ⟨_,ht⟩ := pencilCandidateCompatible hc B hb G hg
  exact Reflection.failure ht h₂ hz he

-- @supports cmp:pencil-model
-- @proof cmp:pencilCandidate | 4341 | research
/-- The signed bundle with the pencil twist maps to the normalized pencil
base. The primitive coordinate identifies its field with the exceptional
residue field and the pullback of the old polarization is relatively ample. -/
theorem pencilCandidate [IsAlgClosed k] (hc : Retained C) (B : Pencil J)
    (hb : B.Properties) (G : Cut C) (hg : G.Valid) : Nonempty (PencilModel B G) := by
  obtain ⟨T,_⟩ := pencilCandidateCompatible hc B hb G hg
  exact ⟨T⟩

-- @proof cmp:pencil-model | 4325 | frontier
/-- The comparison over the pencil is the normalized projective line over
the common cut in the primitive monomial extension. The polarization pulls
back from the cut, including when the index is divisible by the characteristic. -/
theorem pencilComparison [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (hc : Retained C) (B : Pencil J) (hb : B.Properties)
    (G : Cut C) (hg : G.Valid) : ∃ T : PencilModel B G, T.Compares := by
  obtain ⟨T,ht⟩ := pencilCandidateCompatible hc B hb G hg
  have hq' : QCartier T.H := by
    obtain ⟨d, hd, _, ht, _⟩ := T.pol
    exact ⟨d, hd, ht⟩
  refine ⟨T, fun Y hy a E V hv d hd q hq => ⟨?_, ?_⟩⟩
  · rintro _ ⟨m, f, s, hm, _, hf, hs, hs0, rfl⟩
    have hl := sectionOn.mp (pencilUpper hc hb hg T ht V m f s hf hs) (a.f E.val) hv
    have hu := pulledSectionOrder T.R.normal hy a E d hq' hd m hl ((map_ne_zero _).mpr hs0)
    rw [le_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)]
    linarith
  · intro x hx
    by_contra! hlt
    obtain ⟨c, hcost⟩ := pencilFixedFactor hc hb hg T hy a E V hv d hd q hq
    have hpos : 0 < x + d := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (c / (x+d))
    obtain ⟨m, f, s, hm, hm', hf, hs, hs0, hle⟩ := hcost N
    have hmp := Nat.zero_lt_of_lt hm
    have hl : x ≤ (ord E (a.pull (T.field s)) : ℝ) / m :=
      hx ⟨m, f, s, hmp, hm', hf, hs, hs0, rfl⟩
    rw [le_div_iff₀ (by exact_mod_cast hmp : (0 : ℝ) < m)] at hl
    have hh := (div_lt_iff₀ hpos).mp (hN.trans (Nat.cast_lt.mpr hm))
    linarith

-- @proof cmp:pencilTransform | 4403 | research
/-- Over any affine open admitting a small ample model the part of the
pencil comparison over it normalizes the transformed prime and carries the
restriction of the transformed weight. -/
theorem pencilTransform {G : Cut C} {B : Pencil J} (hb : B.Properties)
    (T : PencilModel B G) (ht : T.Compares)
    (O : B.V.S.affineOpens) (ho : B.f.f B.E.val ∈ O.1)
    (j : Z.S ⟶ B.V.S) (hj : IsOpenImmersion j) (hr : Set.range (⇑j) = (O.1 : Set B.V.S))
    (a : Modification Y Z) (ha : Small a) (hy : IsNormal Y.S)
    (e : B.Y.F ≃+* Y.F) (he : ∀ b, RestrictsFunction (a.f ≫ j) b (e (B.f.pull b)))
    (P : Divisor Y) (hq : QCartier P) (hp : Ample a.f P)
    (hP : ∀ (F : Prime B.Y) (L : Prime Y), B.f.f F.val = j (a.f L.val) → B.P F = P L)
    (L : Prime Y) (hL : B.f.f B.E.val = j (a.f L.val)) :
    ∃ (U : Variety k) (ν : Normalization L U) (i : U.S ⟶ T.R.T.S) (H : Divisor U),
      IsOpenImmersion i ∧ Set.range (⇑i) = T.π ⁻¹' (O.1 : Set B.V.S) ∧
      i ≫ T.π = ν.ι ≫ a.f ≫ j ∧ Restriction i T.H H ∧ Restriction ν.ι P H := by
  exact PencilGraph.transform hb T ht O ho j hj hr a ha hy e he P hq hp hP L hL

/-! ### Regular subdivisions and the walls of the fan -/

variable {m : ℕ}

-- @proof fan:resolution | 4508 | research
/-- Successively normalizing the two-generator blowups realizes a regular
subdivision by a rationally factorial crepant dlt model. Nonadjacent boundary
primes are disjoint. The two total transforms have the prescribed weights. -/
theorem realizeFan [IsAlgClosed k] (C : Crossing D) (F : Fan m) :
    ∃ (Y : Variety k) (p : Modification Y X) (E : Fin (m+1) → Prime Y)
      (K B : Divisor Y), QFactorial Y ∧ Function.Injective E ∧ separated E ∧
      p.f (E 0).val = D.S.val ∧ p.f (E (Fin.last m)).val = D.A.val ∧
      (∀ i, i ≠ 0 → i ≠ Fin.last m → p.f (E i).val = C.x) ∧
      PullsTo p D.S.divisor (∑ i, (F.v i).1 • (E i).divisor) ∧
      PullsTo p D.A.divisor (∑ i, (F.v i).2 • (E i).divisor) ∧
      PushesTo p K D.K ∧ PushesTo p B D.B ∧ (∀ i, B (E i) = 0) ∧
      Dlt K ((∑ i, (E i).divisor) + B) ∧
      PullsTo p (D.K + D.S.divisor + D.A.divisor + D.B)
        (K + (∑ i, (E i).divisor) + B) := by
  exact FanBlowup.resolve C F

-- @proof fan:degrees | 4585 | standard
/-- On a wall the two linear relations and the vanishing degrees off the
adjacent pair determine the remaining degrees by the determinant-one identity. -/
theorem wallDegrees (ρ l x y : ℝ) (v w : Ray) (h : det v w = 1)
    (hs : v.1 * x + w.1 * y = -l) (ha : v.2 * x + w.2 * y = ρ*l) :
    x = -(w.2 + ρ * w.1)*l ∧ y = (v.2 + ρ * v.1)*l := by
  unfold det at h
  have hd : (v.1 : ℝ) * w.2 - v.2 * w.1 = 1 := by exact_mod_cast h
  constructor
  · linear_combination (w.2 : ℝ) * hs - (w.1 : ℝ) * ha - x * hd
  · linear_combination (v.1 : ℝ) * ha - (v.2 : ℝ) * hs - y * hd

-- @proof fan:bundleWeights | 4756 | hard
/-- For a positive signed weight proportional to the polarization, infinity
is semiample. Adding any positive multiple of the pulled-back polarization
makes it ample. -/
theorem bundleWeights (G : Cut C) (hg : G.Valid) (v : Ray) (hv : 0 < slope D.ρ v)
    (R : Bundle (v.2 • G.H - v.1 • G.Q)) (H : Divisor R.T)
    (h : Restriction R.π G.H H) :
    SemiampleQ (R.π ≫ G.π) R.Zᵢ.divisor ∧
    ∀ ε : ℚ, 0 < ε → Ample (R.π ≫ G.π) (R.Zᵢ.divisor + (ε : ℝ) • H) := by
  have := D.affine
  exact R.positive G.normal hg.2.2.1 hg.2.1 h (Bundle.cutWeight G hg v hv)

-- @proof fan:bundleSections | 4779 | hard
/-- On the chart away from infinity a rational function is a section of a
pulled-back weight precisely when it is a polynomial whose coefficients obey
the signed shifts on the base. -/
theorem bundleSections (N M : Divisor S) (R : Bundle N) (M' : Divisor R.T)
    (hr : Restriction R.π M M') (f : R.T.F) :
    IsSection M' R.U₀ 1 f ↔ ∃ (d : ℕ) (c : Fin d → S.F),
      (∀ j, c j ∈ Sections (M + j.val • N)) ∧
      f = ∑ j, R.ι (c j) * R.ζ ^ j.val := by
  exact R.sections hr f

-- @proof fan:bounds | 5078 | hard
/-- The first neighbour can be fixed sufficiently far out while all later walls
satisfy the required strict lower bound for the product of the two weights. -/
theorem interiorRays (ρ : ℚ) (h : 0 ≤ ρ) (B N : ℕ) (hn : B < N+1) (hn' : 0 < N) :
    ∃ (m : ℕ) (F : Fan m) (j : Fin (m+1)), j.val = 1 ∧ F.v j = (N,1) ∧
      ∀ i : Fin m, 0 < i.val →
        (B : ℚ) < ((F.v i.castSucc).1 + (F.v i.castSucc).2 : ℚ) * slope ρ (F.v i.succ) := by
  exact Subdivision.interior ρ h B N hn'

-- @proof fan:extension | 4613 | hard
/-- A nef rational Cartier weight that is semiample on the reduced support
of an effective divisor becomes semiample everywhere if subtracting a positive
multiple of that divisor makes the weight ample. -/
theorem frobeniusExtension [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hX : IsNormal X.S) (π : X.S ⟶ W.S) (h : ProjectiveOver π) (hw : IsAffine W.S)
    (M E : Divisor X) (hm : QCartier M) (hn : Nef π M)
    (he : QCartier E) (he' : 0 ≤ E) (ha : Ample π (M-E)) (hg : GeneratedOn M (support E)) :
    SemiampleQ π M := by
  let := X.scalars
  have : Fact p.Prime := ⟨hp⟩
  have : CharP X.F p := charP_of_injective_algebraMap (algebraMap k X.F).injective p
  obtain ⟨d,I,V,n,f,hd,hD,hcov,hsec,hgen,hcompat⟩ := hg
  obtain ⟨e,he,hE⟩ := he
  have hd' := Nat.mul_pos he hd
  have hA : Cartier ((e*d) • (M-E)) := by
    rw [smul_sub,mul_smul,mul_smul,smul_comm e d E,sub_eq_add_neg]
    exact cartierAdd (cartierNat hD e) (by simpa using cartierInt (cartierNat hE d) (-1))
  obtain ⟨m₀,hz⟩ := keelerVanishing hp π h hw hX (Lattice.divisorial hX 0) _
    (Lattice.amplePeriod ha hd' hA)
  let m := m₀+1
  let B := (m*(e*d)) • E
  have hpos : 0 < m*(e*d) := Nat.mul_pos (Nat.succ_pos _) hd'
  have hb : 0 ≤ B := nsmul_nonneg he' _
  have hs : support B = support E := by
    have heq : B.support = E.support := by
      ext P
      simp [B,Finsupp.mem_support_iff,hpos.ne']
    unfold support
    rw [heq]
  obtain ⟨a,ha'⟩ := exists_nat_gt (∑ P ∈ B.support, B P)
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (max a (m*e)) hp.one_lt
  let q := p^r
  have hq : 0 < q := pow_pos hp.pos _
  have hq' : m*e ≤ q := (le_max_right _ _).trans hr.le
  have hbound (P) : B P ≤ ((p^r : ℕ) : ℝ) := by
    by_cases hP : P ∈ B.support
    · exact (Finset.single_le_sum (f := B) (fun Q _ => hb Q) hP).trans
        (ha'.le.trans (Nat.cast_le.mpr ((le_max_left _ _).trans hr.le)))
    rw [Finsupp.notMem_support_iff.mp hP]
    positivity
  let N := (q-m*e) • (d • M)
  have hc : Cartier N := cartierNat hD _
  have hN : Nef π N := by
    rw [show N = (((q-m*e)*d : ℕ) : ℝ) • M by
      rw [Nat.cast_smul_eq_nsmul,mul_smul]]
    apply (nefCurveCriterion π h hX _ (Session1.realSmul hn.1 _)).mpr
    intro C hC
    rw [Session1.degree_smul hX C hn.1]
    exact mul_nonneg (Nat.cast_nonneg _) ((nefCurveCriterion π h hX _ hn.1).mp hn C hC)
  have heq : m • ((e*d) • (M-E)) + N = q • (d • M) - B := by
    dsimp only [B,N]
    rw [smul_sub,smul_sub,← mul_smul,← mul_smul,← Nat.mul_assoc,mul_smul (m*e) d,
      sub_add_eq_add_sub,← add_smul,Nat.add_sub_of_le hq']
  have hzero := hz m (Nat.le_succ _) N hc hN
  have hcart := cartierAdd (cartierNat hA m) hc
  rw [heq] at hzero hcart
  obtain ⟨l,hl,hspan⟩ := finiteSpans ha ⟨_,hd',hA⟩
  refine ⟨l*(q*d),Nat.mul_pos hl (Nat.mul_pos hq hd),?_,fun U x _ => ?_⟩
  · rw [mul_smul,mul_smul]; exact cartierNat (cartierNat hD _) _
  have hex : ∃ t ∈ Sections ((l*(q*d)) • M), GeneratesAt ((l*(q*d)) • M) 1 t x := by
    by_cases hx : x ∈ support E
    · obtain ⟨i,hi⟩ := hcov x hx
      obtain ⟨j,hj⟩ := hgen i x hx hi
      have hgen' : GeneratesAt (d • M) 1 (f i j) x := by
        simpa only [GeneratesAt,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul] using hj
      rw [← hs] at hx hcov hcompat
      obtain ⟨t,ht,ht'⟩ := Extension.lift hX hb hbound hD hcart hzero hx V (fun i => f i j)
        hcov (fun i => sectionOn.mp (hsec i j)) (fun i i' => hcompat i i' j) i hi hgen'
      rw [mul_smul,mul_smul]
      exact ⟨t^l,fun y => localPow (ht y) l,by simpa only [one_smul] using Extension.power ht' l⟩
    obtain ⟨_,u,hu,hu'⟩ := (hspan (l*(q*d)) (dvd_mul_right _ _)).2
    obtain ⟨i,hi⟩ := hu' x
    obtain ⟨hi,W,hw',hg'⟩ := hi
    have hcl : IsClosed (support E) := isClosed_biUnion_finset fun _ _ => isClosed_closure
    let Z : X.S.Opens := ⟨_,hcl.isOpen_compl⟩
    refine ⟨u i,fun y => localMono (smul_le_smul_of_nonneg_left
      (sub_le_self _ he') (Nat.zero_le _)) (hu i y),hi,W ⊓ Z,⟨hw',hx⟩,fun P hP => ?_⟩
    have hp' : E P = 0 := by
      by_contra hne
      exact hP.2 (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hne,subset_closure rfl⟩)
    simpa only [Finsupp.sub_apply,hp',sub_zero,Finsupp.smul_apply,nsmul_eq_mul,
      Nat.cast_one,one_mul] using hg' P hP.1
  obtain ⟨t,ht,ht'⟩ := hex
  exact ⟨t,sectionOn.mpr (fun y _ => by rw [one_smul]; exact ht y),ht'⟩

-- @proof fan:monomial | 4809 | standard
/-- At an interior ray, a monomial of weight zero has a unique Laurent
exponent. The two adjacent valuation bounds force that exponent into the
closed interval from zero to the wall degree. -/
theorem wallMonomial (v w u : Ray) (hl : det u v = 1) (hr : det v w = 1)
    (x y : ℤ) (n : ℕ) (h : v.1*x + v.2*y = 0)
    (hx : -(n : ℤ) ≤ u.1*x + u.2*y) (hy : 0 ≤ w.1*x + w.2*y) :
    ∃! j : ℕ, j ≤ n ∧ x = -(v.2 : ℤ)*j ∧ y = (v.1 : ℤ)*j := by
  unfold det at hl hr
  let z : ℤ := w.1*x + w.2*y
  have h1 : x = -(v.2 : ℤ)*z := by
    unfold z
    linear_combination (w.2 : ℤ) * h - x * hr
  have h2 : y = (v.1 : ℤ)*z := by
    unfold z
    linear_combination -(w.1 : ℤ) * h - y * hr
  have hu : (u.1 : ℤ)*x + u.2*y = -z := by
    linear_combination (u.1 : ℤ)*h1 + (u.2 : ℤ)*h2 - z*hl
  have hz : 0 ≤ z := hy
  have hz' : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
  refine ⟨z.toNat, ⟨by omega, by rw [hz']; exact h1, by rw [hz']; exact h2⟩, ?_⟩
  rintro j ⟨_, hj, hk⟩
  have hj' : z = j := by
    unfold z
    linear_combination (w.1 : ℤ)*hj + (w.2 : ℤ)*hk + (j : ℤ)*hr
  omega

-- @proof fan:passed | 4888 | standard
/-- Comparing the wall polarizations at two distinct positive perturbations
determines the restriction of the original weight on the passed normalization. -/
theorem passedPolarization (M P Z H : Divisor X) (a b : ℚ) (hne : a ≠ b)
    (ha : M + (a : ℝ) • P = Z + (a : ℝ) • H)
    (hb : M + (b : ℝ) • P = Z + (b : ℝ) • H) : M = Z ∧ P = H := by
  have eqn : ((a : ℝ) - b) • (P - H) = 0 := by
    rw [smul_sub, sub_smul, sub_smul, sub_eq_zero]
    calc
      _ = (M + (a : ℝ) • P) - (M + (b : ℝ) • P) := by abel
      _ = _ := by rw [ha, hb]; abel
  have hp := sub_eq_zero.mp ((smul_eq_zero.mp eqn).resolve_left
    (sub_ne_zero.mpr (by exact_mod_cast hne)))
  rw [hp] at ha
  exact ⟨add_right_cancel ha, hp⟩

/-! ### Fixed generators, jets and their lifting -/

-- @proof jet:finite | 5200 | research
/-- On the complement of a closed subset of codimension at least three in
a normal affine variety, first cohomology of an integral divisorial sheaf is
a finite module. The generators are expressed here by Čech cocycles. -/
theorem finiteObstructions (hx : IsNormal X.S) (ha : IsAffine X.S)
    (U : BigOpen X r) (P : Divisor X) (hp : IntegralDiv P) :
    ∃ (s : ℕ) (w : Fin s → Fin r → Fin r → X.F), (∀ i, Cocycle U P (w i)) ∧
      ∀ z, Cocycle U P z → ∃ c : Fin s → X.F, (∀ i x, Reg x (c i)) ∧
        Coboundary U P (fun i j => z i j - ∑ l, c l * w l i j) := by
  exact Obstruction.finite hx ha U P hp

-- @proof jet:stabilization | 5216 | standard
/-- For a fixed finite list of weights, the kernels on first cohomology
obtained by increasing the allowed order of pole along a prime stabilize uniformly. -/
theorem kernelStabilization (hx : IsNormal X.S) (ha : IsAffine X.S)
    (U : BigOpen X r) (P : Fin n → Divisor X) (hp : ∀ i, IntegralDiv (P i))
    (E : Prime X) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ i z, Cocycle U (P i) z →
      Coboundary U (P i + (j+1) • E.divisor) z → Coboundary U (P i + j • E.divisor) z := by
  have h (i : Fin n) : ∃ N : ℕ, ∀ j ≥ N, ∀ z, Cocycle U (P i) z →
      Coboundary U (P i + (j+1) • E.divisor) z → Coboundary U (P i + j • E.divisor) z := by
    obtain ⟨s, w, _, hw⟩ := finiteObstructions hx ha U (P i) (hp i)
    exact stableOnGenerators hx ha U (P i) E w hw
  choose N hN using h
  exact ⟨Finset.univ.sup N, fun j hj i =>
    hN i j ((Finset.le_sup (Finset.mem_univ i)).trans hj)⟩

-- @proof jet:lift | 5180 | research
/-- A section in weight m modulo length L on a big open lifts in its leading
term after every sufficiently high Frobenius power, provided L is at least
m times the ratio of the two principal weights. -/
theorem liftJet [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (ha : IsAffine X.S) (U : BigOpen X r)
    (P : Divisor X) (hi : IntegralDiv P) (E : Prime X)
    (d e m L : ℕ) (hd : 0 < d) (he : 0 < e) (hm : 0 < m) (hl : 0 < L)
    (h : LinEq (d • P) (e • E.divisor)) (hL : m*e ≤ L*d)
    (f : Fin r → X.F) (hf : Jet U P E m L f) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ g ∈ Sections ((p^n*m) • P), ∀ i, E.val ∈ (U.V i).1 →
      Local ((p^n*m) • P - E.divisor) E.val (g - (f i)^(p^n)) := by
  let H : Fin d → Divisor X := fun i => i.val • P
  have hH : ∀ i, IntegralDiv (H i) := by
    intro i Q
    obtain ⟨a, ha⟩ := hi Q
    exact ⟨(i.val : ℤ)*a, by simp [H, ha, nsmul_eq_mul]⟩
  obtain ⟨b, hb⟩ := kernelStabilization hx ha U H hH E
  obtain ⟨N, hN⟩ := truncationLength p d e m L hp.one_lt hd he hm hL b
  refine ⟨N, fun n hn => ?_⟩
  let i : Fin d := ⟨p^n*m % d, Nat.mod_lt _ hd⟩
  let l := p^n*m/d
  let j := e*l
  obtain ⟨hj, hj'⟩ := hN n hn
  change b < j at hj
  have hlin : LinEq ((p^n*m) • P - j • E.divisor) (H i) := by
    obtain ⟨t, ht, ht'⟩ := h
    refine ⟨t^l, pow_ne_zero _ ht, fun Q => ?_⟩
    have hdecomp : p^n*m = i.val + d*l := (Nat.mod_add_div _ _).symm
    have hi' := ht' Q
    unfold H j
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul, ord,
      Scheme.ord_pow, Int.cast_mul, Int.cast_natCast] at hi' ⊢
    rw [hdecomp, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    linear_combination (l : ℝ)*hi'
  apply liftObstruction hx U P (H i) E _ _ j (by omega) hj' hlin _ (powerJet hp U P E m L f hf n)
  intro z hz hco
  exact hb (j-1) (by omega) i z hz (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)])

-- @supports fan:initial jet:interior pen:charts
-- @proof jet:actual | 5347 | hard
/-- Sufficient jets for finitely many generators on the comparison yield
actual leading generators in one common Frobenius weight. -/
theorem actualFromJets [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (A : WallBase X) (m L : ℕ) (h : A.Jets m L) (hl : m*A.e ≤ L*A.d) :
    ∃ n₀, ∀ n ≥ n₀, A.Actual (p^n*m) := by
  obtain ⟨hm, hc, r, s, U, f, b, hf, hb, hg⟩ := h
  have hL : 0 < L := Nat.pos_of_ne_zero fun hz =>
    (mul_pos hm A.pos.2).not_ge (by simpa [hz] using hl)
  choose N hN using fun j => liftJet hp A.normal A.affine U A.P A.integral A.E
    A.d A.e m L A.pos.1 A.pos.2 hm hL A.principal hl (f j) (hf j)
  refine ⟨Finset.univ.sup N, fun n hn =>
    ⟨Nat.mul_pos (pow_pos hp.pos _) hm, by rw [mul_smul]; exact cartierNat hc _, fun y => ?_⟩⟩
  obtain ⟨j, hbj, V, hy, he⟩ := hg y
  obtain ⟨g, hgs, hgl⟩ := hN j n ((Finset.le_sup (Finset.mem_univ j)).trans hn)
  obtain ⟨i, hi⟩ := U.large A.E.val (by rw [A.E.property]; decide)
  refine ⟨g, hgs, b j ^ (p^n), ?_, pow_ne_zero _ hbj, V, hy, fun Q hQ => ?_⟩
  · have hr := restrictPow (hb j i hi) (p^n)
    rcases hgl i hi with hz | ht
    · rwa [sub_eq_zero.mp hz]
    by_cases hz : g - f j i ^ (p^n) = 0
    · rwa [sub_eq_zero.mp hz]
    have h1 := ht A.E (specializes_refl _)
    simp [Prime.divisor, A.avoids] at h1
    have h0 := (restrictZeroAt A.normal A.π A.generic hz).mpr
      (by exact_mod_cast (show (1 : ℝ) ≤ ord A.E (g - f j i ^ (p^n)) by linarith))
    simpa only [sub_add_cancel, zero_add] using restrictAdd h0 hr
  · have hh := he Q hQ
    unfold ord at hh ⊢
    rw [Scheme.ord_pow]
    push_cast
    linear_combination ((p : ℝ)^n)*hh

-- @proof jet:source | 5227 | hard
/-- A single weight, fixed before subdivision, provides generating sets on
both targets. Away from the comparison ideals each generator is a quotient
of actual leading terms with a nonvanishing denominator of divisible weight. -/
theorem sourceWeight (G : Cut C) (R : Side C D.S) (T : Side C D.A)
    (hg : G.Valid) (hr : R.Valid) (ht : T.Valid) :
    ∃ m : ℕ, 0 < m ∧ SourceWeight G R m ∧ SourceWeight G T m := by
  have := D.affine
  obtain ⟨a, ha, hA⟩ := finiteSpans hr.2.1 hr.1
  obtain ⟨b, hb, hB⟩ := finiteSpans ht.2.1 ht.1
  obtain ⟨d, hd, hc⟩ := hg.2.1
  let m := a*b*d
  have hc' : Cartier (m • G.H) := by
    unfold m
    rw [mul_smul]
    exact cartierNat hc _
  exact ⟨m, Nat.mul_pos (Nat.mul_pos ha hb) hd,
    sourceOfSpans G R hr hc' (hA m (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)),
    sourceOfSpans G T ht hc' (hB m (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))⟩

-- @proof jet:length | 5345 | routine
/-- The fan bound guarantees sufficient length on the side with larger order. -/
theorem jetLength (v : Ray) (c : ℚ) (m : ℕ) (hc : 0 < c)
    (h : 2*(m : ℚ) < ((v.1 : ℚ)+v.2)*c) : (m : ℚ) / c < (max v.1 v.2 : ℕ) := by
  rw [div_lt_iff₀ hc]
  have ha : (v.1 : ℚ) ≤ (max v.1 v.2 : ℕ) := by exact_mod_cast le_max_left v.1 v.2
  have hb : (v.2 : ℚ) ≤ (max v.1 v.2 : ℕ) := by exact_mod_cast le_max_right v.1 v.2
  linarith [mul_le_mul_of_nonneg_right (add_le_add ha hb) hc.le]

/-! ### Running the wall sequence and returning from the pencil -/

-- @proof pen:sector | 5461 | hard
/-- A regular subdivision can contain the primitive pencil ray and an
arbitrarily distant right neighbour. The later rays can simultaneously
satisfy the strict jet inequalities in the original lattice. -/
theorem pencilSector (a b N M : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    ∃ (m : ℕ) (F : Fan m) (j : Fin m),
      F.v j.castSucc = (a,b) ∧ N < (F.v j.succ).1 ∧
      ∀ i : Fin m, j < i →
        (M : ℚ) < ((F.v i.castSucc).1 + (F.v i.castSucc).2 : ℚ) *
          slope (-(b : ℚ)/a) (F.v i.succ) := by
  exact Subdivision.sector a b N M ha hb hc

end BCHM.Comparison
end
end
