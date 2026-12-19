module

public import BCHM.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Compactness.Compact
public import BCHM.Types.Valuations
public import BCHM.ValuationsSteps
public import BCHM.Session3.ValResidual
public import BCHM.Session3.ValMultiplier
public import BCHM.Session3.ValDiscrete
public import BCHM.Session3.ValCanonical
public import BCHM.Session3.ValValue
public import BCHM.Session3.ValDVR
public import BCHM.Session3.ValMonomial
public import BCHM.Session3.ValPrime
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-!
# Divisorial limits and residual perturbation (§15)

Orders are stored as real-valued functions with the unused slot at zero set to zero.
All valuation inequalities involving a finite order restrict to nonzero arguments.
Working with finite test lists allows nets over uncountable fields.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Filter

universe u

namespace BCHM.Graphs

variable {k : Type u} [Field k] {X W : Variety k}

variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

include alg ch in
-- @proof val:basic | 6983 | hard
/-- On a regular model, a prime of a normal modification has finite discrepancy
equal to one plus its coefficient in the relative canonical divisor. -/
theorem discrepancyAtPrime (hp : p.Prime) (hX : Regular X)
    (hW : IsNormal W.S) (a : Modification W X) (K : Divisor X) (L : Divisor W)
    (hK : IsCanonical K) (hL : IsCanonical L) (hpush : PushesTo a L K)
    (P : Prime W) (d : ℝ) (hd : PullbackCoeff a K P d) :
    Discrepancy X (fun f => (ord P (a.pull f) : ℝ)) (1 + L P - d) := by
  have hs : SubPair K 0 := ⟨hX.normal,hK,hX.realCartier _⟩
  exact ⟨K,pair_discrepancy_prime hp a hW K 0 hs L hL hpush P d (by simpa using hd)⟩

include alg ch in
/-- The precise section condition for the two-sided estimate in
`regularOrderBound` is regularity on the normal source of the modification.
The necessity already follows by testing its own prime divisors. -/
theorem regularOrderBound_iff (hp : p.Prime) (a : Modification X W)
    (K B : Divisor X) (hs : SubPair K B) (hk : Klt K B) (f : W.F) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ v d, PairDiscrepancy K B v d →
      0 ≤ v (a.pull f) ∧ v (a.pull f) ≤ C*d) ↔
    IsSection (0 : Divisor X) ⊤ 1 (a.pull f) := by
  constructor
  · rintro ⟨C,_,hC⟩
    right
    intro P _
    have hpush : PushesTo (.identity X) K K := fun Q E h => congrArg K (Subtype.ext h)
    have hpb : PullbackCoeff (.identity X) (K+B) P ((K+B) P) := by
      obtain ⟨V,n,c,g,hV,hg,hD⟩ := hs.2.2.localData P.val
      exact ⟨V,n,c,g,hV,hg,hD,hD _ hV⟩
    have hp' := pair_discrepancy_prime hp (.identity X) hs.1 K B hs K hs.2.1 hpush P _ hpb
    have h : (0:ℝ) ≤ (ord P (a.pull f) : ℝ) := (hC _ _ hp').1
    norm_cast at h
    simpa using h
  · intro h
    exact normal_order_bound hp (.identity X) hs.1 K B hs hk (a.pull f) h

include alg ch in
-- @supports val:compact val:pairCompact
-- @proof val:coordinateBound | 7054 | hard
/-- Test regularity on the normal source. On a nonnormal base a pole on
one branch can cancel a zero on another in the Weil order. -/
theorem regularOrderBound (hp : p.Prime) (a : Modification X W)
    (K B : Divisor X) (hs : SubPair K B) (hk : Klt K B) (f : W.F)
    (hf : IsSection (0 : Divisor X) ⊤ 1 (a.pull f)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v d, PairDiscrepancy K B v d →
      0 ≤ v (a.pull f) ∧ v (a.pull f) ≤ C*d :=
  (regularOrderBound_iff hp a K B hs hk f).mpr hf

include alg ch in
-- @proof val:subpairChange | 7013 | hard
/-- The discrepancy of any subpair equals the discrepancy of its
crepant trace on a higher normal model, with centres transported by
the function-field identification. -/
theorem crepantChange (hp : p.Prime) (hW : IsNormal W.S)
    (a : Modification W X) (K B : Divisor X) (L G : Divisor W)
    (hK : SubPair K B) (hL : SubPair L G) (hpush : PushesTo a L K)
    (hG : PullsTo a (K+B) (L+G)) (v : X.F → ℝ) (d : ℝ) :
    PairDiscrepancy K B v d ↔ PairDiscrepancy L G (v ∘ a.pull.symm) d := by
  constructor
  · intro h
    exact ⟨hL,h.2.1.pull a,(crepant_lub hp hK a hL hpush hG h.2.1 d).mp h.2.2⟩
  · intro h
    have hv := Centered.downstairs a h.2.1
    exact ⟨hK,hv,(crepant_lub hp hK a hL hpush hG hv d).mpr h.2.2⟩

include alg ch in
-- @proof val:change | 7003 | hard
/-- Passing to a regular higher model subtracts the value of the relative
canonical divisor from the ordinary discrepancy. -/
theorem discrepancyChange (hp : p.Prime) (hX : Regular X) (hW : Regular W)
    (a : Modification W X) (K : Divisor X) (L G : Divisor W)
    (hK : IsCanonical K) (hL : IsCanonical L) (hpush : PushesTo a L K)
    (hG : ∀ P : Prime W, PullbackCoeff a K P (G P))
    (v : X.F → ℝ) (b d : ℝ) (hv : Discrepancy X v d)
    (hb : Value (v ∘ a.pull.symm) (L - G) b) :
    Discrepancy W (v ∘ a.pull.symm) (d - b) := by
  have hs : SubPair K 0 := ⟨hX.normal,hK,hX.realCartier _⟩
  have hT : SubPair L (G-L) := ⟨hW.normal,hL,hW.realCartier _⟩
  have he : PullsTo a (K+0) (L+(G-L)) := by rw [add_zero,add_comm L,sub_add_cancel]; exact hG
  have hd' := (crepantChange hp hW.normal a K 0 L (G-L) hs hT hpush he v d).mp
    (hv.pair_zero hs)
  exact ⟨L,hd'.subtract hW (by simpa using hb : Value (v ∘ a.pull.symm) (0-(G-L)) b)⟩

include alg ch in
-- @proof val:evaluation | 7042 | hard
/-- The value of a fixed real Cartier divisor on a normal model is
continuous in the pointwise topology on centred valuations. -/
theorem continuousValue (hp : p.Prime) (hX : IsNormal X.S)
    (D : Divisor X) (hc : RCartier D) :
    ∃ e : (X.F → ℝ) → ℝ, ContinuousOn e {v | Centered X v} ∧
      ∀ v, Centered X v → Value v D (e v) := by
  exact RCartier.continuous_value hX D hc

include alg ch in
-- @supports val:pairCompact val:series-A val:compact
-- @proof val:lowerSemi | 7048 | hard
/-- Pointwise limits of valuations centred on an affine birational base
remain centred upstairs and preserve any fixed upper discrepancy bound. -/
theorem discrepancyClosed (hp : p.Prime) (a : Modification X W) (ha : IsAffine W.S)
    (K B : Divisor X) (hs : SubPair K B) (C : ℝ) :
    IsClosed {v : X.F → ℝ | ∃ d ≤ C, PairDiscrepancy K B v d} := by
  exact discrepancy_closed hp a ha K B hs C

include alg ch in
-- @proof val:pairCompact | 7052 | research
/-- Over an affine birational base, the centred valuations of bounded
sub-klt discrepancy form a compact set. This includes the negative bare
subboundaries in the graph program. -/
theorem compactPairSublevel (hp : p.Prime) (a : Modification X W) (ha : IsAffine W.S)
    (K B : Divisor X) (hs : SubPair K B) (hk : Klt K B) (C : ℝ) :
    IsCompact {v : X.F → ℝ | ∃ d ≤ C, PairDiscrepancy K B v d} := by
  have box (f : X.F) : ∃ I : Set ℝ, IsCompact I ∧
      ∀ v d, d ≤ C → PairDiscrepancy K B v d → v f ∈ I := by
    by_cases hf : f = 0
    · exact ⟨{0}, isCompact_singleton, fun v d _ hd => by rw [hf]; exact hd.2.1.1.1⟩
    obtain ⟨l,hl,hl'⟩ := rational_order_bound hp K B hs hk _ (inv_ne_zero hf)
    obtain ⟨r,hr,hr'⟩ := rational_order_bound hp K B hs hk _ hf
    refine ⟨Set.Icc (-(l*C)) (r*C), isCompact_Icc, ?_⟩
    intro v d hd h
    have hlow := hl' v d h
    rw [h.2.1.1.inverse] at hlow
    exact ⟨neg_le.mp (hlow.trans (mul_le_mul_of_nonneg_left hd hl)),
      (hr' v d h).trans (mul_le_mul_of_nonneg_left hd hr)⟩
  choose I hI hbox using box
  apply (isCompact_pi_infinite hI).of_isClosed_subset (discrepancyClosed hp a ha K B hs C)
  rintro v ⟨d,hd,hv⟩ f
  exact hbox f v d hd hv

include alg ch in
-- @proof val:compact | 7053 | hard
/-- On a smooth affine variety the real valuations with centre and discrepancy
bounded by a fixed constant form a compact set for pointwise convergence. -/
theorem compactSublevel (hp : p.Prime) (hX : Regular X) (hA : IsAffine X.S) (C : ℝ) :
    IsCompact {v : X.F → ℝ | ∃ d ≤ C, Discrepancy X v d} := by
  obtain ⟨K,hK⟩ := canonicalExists X hX.normal
  have hs : SubPair K 0 := ⟨hX.normal,hK,hX.realCartier _⟩
  have he : {v : X.F → ℝ | ∃ d ≤ C, Discrepancy X v d} =
      {v : X.F → ℝ | ∃ d ≤ C, PairDiscrepancy K 0 v d} := by
    ext v
    exact ⟨fun ⟨d,hd,hv⟩ => ⟨d,hd,hv.pair_zero hs⟩,fun ⟨d,hd,hv⟩ => ⟨d,hd,K,hv⟩⟩
  rw [he]
  exact compactPairSublevel hp (.identity X) hA K 0 hs (hX.klt_zero K hK) C

variable {J : Prime X}

include alg ch in
-- @supports val:perturb val:generic
-- @proof val:uniformCoefficients | 7451 | research
/-- The common denominator for iterated coordinate projections turns
a lower bound on leading residues into a linear lower bound for every
positive coefficient, uniformly over the entire complement ring. -/
theorem uniformCoefficients (hp : p.Prime) (hx : Regular X) (hw : IsNormal W.S)
    (haff : IsAffine W.S) (a : Modification X W) (D : Prime W)
    {U : PrimeChart J} {ξ : U.S.S} (A : Expansion U ξ) (ha : Adapted A p)
    (μ : U.S.F → ℝ) (hv : Weight U.S μ) (hc : Center U.S μ ξ)
    (hn : ∀ f ∈ Complement a D, 0 ≤ ord J f) (hi : InitialBound U μ (Complement a D)) :
    Decay A μ (Complement a D) := by
  exact decay_of_adapted hp hw haff a D A ha μ hv hc hn hi

include alg ch in
-- @supports val:perturb val:generic
-- @proof val:profiles | 7332 | hard
/-- On a chart trivializing the boundary one can take a cluster of the
residual orders. Subtracting the leading prime terms gives the residual
profile bounds and in particular makes the cluster nontrivial. -/
theorem residualProfiles (hp : p.Prime) (hx : Regular X) (hj : SmoothPrime J)
    {Θ : Divisor X} {C : Set X.F} (D : ResidualData J Θ C) :
    ∃ (U : PrimeChart J) (P : Profile X) (μ : U.S.F → ℝ) (d : ℝ),
      Recorded U Θ P ∧ ResidualLimit D U μ ∧ Discrepancy U.S μ d ∧ d ≤ 1 ∧
      (∃ r, μ r ≠ 0) ∧ ∀ i, 1 - evaluate P (residual U μ) ≤ evaluate (D.rows i) (residual U μ) := by
  exact profile_of_compact hp hx hj D (fun U => compactSublevel hp U.regular U.affine 1)

include alg ch in
-- @proof val:pBasis | 7112 | standard
/-- The full function field of an n-dimensional variety over an algebraically
closed field has a basis of p to the n elements over its p-th powers. -/
theorem fullFrobeniusBasis (hp : p.Prime) (n : ℕ) (hdim : topologicalKrullDim X.S = n) :
    Nonempty (Projections X p n) := by
  exact variety_projections hp X n hdim

include alg ch in
-- @supports val:cartier
-- @proof val:primeProjection | 7133 | research
/-- Near a given centre the multiplier of a Frobenius coordinate can
be fixed independently of the prime order and of the input. The trace
estimate then bounds that coordinate at every such prime order. -/
theorem divisorialProjection (hp : p.Prime) (hx : Regular X) (x : X.S)
    (n : ℕ) (b : Projections X p n) (i : Fin (p^n)) :
    ∃ (c : X.F) (V : X.S.Opens), c ≠ 0 ∧ x ∈ V ∧
      ∀ w d, Divisorial X w → Discrepancy X w d → (∃ y ∈ V, Center X w y) →
      ∀ f : X.F, f ≠ 0 → b.coord i f ≠ 0 →
        w f + w c - ((p:ℝ)-1)*d ≤ (p:ℝ)*w (b.coord i f) := by
  exact projection_at_divisors hp hx x n b i

include alg ch in
-- @proof val:cartier | 7123 | research
/-- The coordinate operators of any Frobenius basis lose a bounded amount
of valuation after division by p, uniformly on inputs with nonzero output. -/
theorem projectionBound (hp : p.Prime) (hX : Regular X) (n : ℕ)
    (b : Projections X p n) (v : X.F → ℝ) (d : ℝ) (hd : Discrepancy X v d) :
    ∃ B : ℝ, ∀ (f : X.F) (i : Fin (p^n)), f ≠ 0 → b.coord i f ≠ 0 →
      v f / p - B ≤ v (b.coord i f) := by
  obtain ⟨x,hx⟩ := hd.choose_spec.2.1.2
  choose B hB using fun i => extend_projection hp hX b i x hd hx
  obtain ⟨R,hR⟩ := (Set.finite_range B).bddAbove
  exact ⟨R, fun f i hf hfi => (sub_le_sub_left (hR (Set.mem_range_self i)) _).trans
    (hB i f hf hfi)⟩

include alg ch in
-- @supports val:smoothDvr
-- @proof val:scaledProjection | 7166 | hard
/-- A single power of the uniformizer makes every coordinate projection
of the Frobenius module integral on the valuation ring. -/
theorem scaledProjection (hp : p.Prime) (hx : Regular X) (v : X.F → ℝ)
    (R : DiscreteRing X v) (n : ℕ) (b : Projections X p n)
    (d : ℝ) (hd : Discrepancy X v d) :
    ∃ m : ℕ, ∀ x : R.V, ∀ i, (R.t.val)^m * b.coord i x ∈ R.V := by
  obtain ⟨B,hB⟩ := projectionBound hp hx n b v d hd
  obtain ⟨m,hm⟩ := exists_nat_gt (B / v R.t)
  have hmt := (div_lt_iff₀ R.positive).mp hm
  obtain ⟨_,_,⟨hv,_⟩,_⟩ := hd
  have ht : R.t.val ≠ 0 := by
    intro he
    have h := R.positive
    rw [he, hv.1] at h
    exact lt_irrefl _ h
  refine ⟨m, ?_⟩
  intro x i
  by_cases hi : b.coord i x = 0
  · rw [hi, mul_zero]
    exact R.V.zero_mem
  have hnx : x.val ≠ 0 := by
    intro he
    have h0 := b.coord_mul_pow i 0 1
    simp [zero_pow hp.ne_zero] at h0
    exact hi (he ▸ h0)
  apply (R.mem _).mpr
  rw [hv.2.2.1 _ _ (pow_ne_zero _ ht) hi, hv.pow _ ht]
  have hnx' := (R.mem _).mp x.property
  linarith [hB x i hnx hi, div_nonneg hnx' (Nat.cast_nonneg (α := ℝ) p)]

section DiscreteConstruction
omit alg

private lemma Weight.division {v : X.F → ℝ} (h : Weight X v)
    {x y : X.F} (hx : x ≠ 0) (hy : y ≠ 0) : v (x/y) = v x - v y := by
  have hm := h.2.2.1 _ _ (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at hm
  linarith

private lemma leastPositiveValue (v : X.F → ℝ) (h : Weight X v)
    (hnt : ∃ f, v f ≠ 0) (hdisc : Discrete v) :
    ∃ t, 0 < v t ∧ ∀ a, 0 < v a → v t ≤ v a := by
  classical
  obtain ⟨r,hr,hi⟩ := hdisc
  have ex : ∃ f, 0 < v f := by
    obtain ⟨x,hx⟩ := hnt
    rcases lt_or_gt_of_ne hx with hn | hp
    · have hx' : x ≠ 0 := fun he => hx (he ▸ h.1)
      exact ⟨1/x, by rw [h.division one_ne_zero hx', h.one]; linarith⟩
    · exact ⟨x,hp⟩
  have natValue (a : X.F) (ha : 0 < v a) : ∃ n : ℕ, v a = r * n := by
    obtain ⟨z,hz⟩ := hi a
    have hpos : 0 < (z : ℝ) := pos_of_mul_pos_right (hz ▸ ha : 0 < r * (z:ℝ)) hr.le
    have hpos' : 0 < z := by exact_mod_cast hpos
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hpos'.le
    exact ⟨n,by simpa using hz⟩
  have hex : ∃ n : ℕ, ∃ a, 0 < v a ∧ v a = r * n := by
    obtain ⟨x,hx⟩ := ex
    obtain ⟨n,hn⟩ := natValue x hx
    exact ⟨n,x,hx,hn⟩
  obtain ⟨t,ht,he⟩ := Nat.find_spec hex
  refine ⟨t,ht,?_⟩
  intro a ha
  obtain ⟨n,hn⟩ := natValue a ha
  rw [he,hn]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.find_min' hex ⟨a,ha,hn⟩)) hr.le

private lemma makeDiscreteRing (v : X.F → ℝ) (h : Weight X v)
    (t : X.F) (ht : 0 < v t) (hmin : ∀ a, 0 < v a → v t ≤ v a) :
    Nonempty (DiscreteRing X v) := by
  let V : Subring X.F := {
    carrier := {x | 0 ≤ v x}
    zero_mem' := h.1.symm.le
    one_mem' := h.one.symm.le
    neg_mem' := by
      intro a ha
      change 0 ≤ v (-a)
      rw [h.neg]; exact ha
    add_mem' := by
      intro a b ha hb
      by_cases hn : a + b = 0
      · rw [hn]; exact h.1.symm.le
      by_cases h₁ : a = 0
      · rwa [h₁,zero_add]
      by_cases h₂ : b = 0
      · rwa [h₂,add_zero]
      exact (le_min ha hb).trans (h.2.2.2 _ _ h₁ h₂ hn)
    mul_mem' := by
      intro a b ha hb
      by_cases hn : a * b = 0
      · rw [hn]; exact h.1.symm.le
      change 0 ≤ v (a*b)
      rw [h.2.2.1 _ _ (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
      exact add_nonneg ha hb }
  have hnz {a : V} (ha : a ≠ 0) : a.val ≠ 0 := fun he => ha (Subtype.ext he)
  have hnu (x : V) : x ∈ nonunits V ↔ x = 0 ∨ 0 < v x := by
    rw [mem_nonunits_iff]
    by_cases hx : x = 0
    · simp [hx]
    rw [or_iff_right hx]
    constructor
    · intro hu
      by_contra! hl
      have hm : 1/x.val ∈ V := by
        change 0 ≤ v (1/x.val)
        rw [h.division one_ne_zero (hnz hx), h.one]
        linarith
      exact hu (isUnit_iff_exists_inv.mpr ⟨⟨1/x.val,hm⟩,
        Subtype.ext (show x.val * (1/x.val) = 1 by field_simp [hnz hx])⟩)
    · intro hl hu
      obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hu
      have hy' : y ≠ 0 := by rintro rfl; simp at hy
      have he : x.val * y.val = 1 := congrArg Subtype.val hy
      have hv := h.2.2.1 x y (hnz hx) (hnz hy')
      rw [he,h.one] at hv
      exact (add_pos_of_pos_of_nonneg hl (show 0 ≤ v y from y.property)).ne hv
  have : IsLocalRing V := IsLocalRing.of_nonunits_add (by
    intro x y hx hy
    by_cases hx' : x = 0
    · rwa [hx',zero_add]
    by_cases hy' : y = 0
    · rwa [hy',add_zero]
    rw [hnu]
    by_cases he : x + y = 0
    · exact Or.inl he
    exact Or.inr ((lt_min ((hnu x).mp hx |>.resolve_left hx')
      ((hnu y).mp hy |>.resolve_left hy')).trans_le
      (h.2.2.2 _ _ (hnz hx') (hnz hy') (hnz he))))
  let τ : V := ⟨t,ht.le⟩
  have hk (x : V) : IsLocalRing.residue V x = 0 ↔ x = 0 ∨ 0 < v x := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, hnu]
  refine ⟨⟨V, fun _ => Iff.rfl, IsLocalRing.ResidueField V, IsLocalRing.residue V,
    IsLocalRing.residue_surjective, hk, τ, ht, ?_⟩⟩
  intro x
  constructor
  · intro hx
    rcases (hk x).mp hx with he | hv
    · rw [he]; exact dvd_zero _
    have hx' : x.val ≠ 0 := by intro he; rw [he,h.1] at hv; exact lt_irrefl _ hv
    have ht' : t ≠ 0 := by intro he; rw [he,h.1] at ht; exact lt_irrefl _ ht
    have hm : x.val/t ∈ V := by
      change 0 ≤ v (x.val/t)
      rw [h.division hx' ht']
      exact sub_nonneg.mpr (hmin _ hv)
    exact ⟨⟨x.val/t,hm⟩, Subtype.ext (show x.val = t * (x.val/t) from
      (mul_div_cancel₀ _ ht').symm)⟩
  · rintro ⟨y,rfl⟩
    rw [map_mul, (hk τ).mpr (Or.inr ht), zero_mul]

omit ch in
private lemma projections_dim_pos (hp : p.Prime) (v : X.F → ℝ) (h : Weight X v)
    (t : X.F) (ht : 0 < v t) (hmin : ∀ a, 0 < v a → v t ≤ v a)
    (b : Projections X p 0) : False := by
  let i : Fin (p^0) := ⟨0,by simp⟩
  have he (f : X.F) : f = b.basis i * b.coord i f ^ p := by
    conv_lhs => rw [b.expansion f]
    exact Finset.sum_eq_single i (fun j _ h => (h (Fin.ext (by
      have := j.isLt; have := i.isLt; simp only [pow_zero] at *; omega))).elim)
      (fun hi => (hi (Finset.mem_univ i)).elim)
  have hn (f : X.F) (hf : f ≠ 0) : b.coord i f ≠ 0 := by
    intro hz
    have H := he f
    rw [hz,zero_pow hp.ne_zero,mul_zero] at H
    exact hf H
  have ht0 : t ≠ 0 := by intro he; rw [he,h.1] at ht; exact lt_irrefl _ ht
  have he' : t = (b.coord i t / b.coord i 1)^p := by
    rw [div_pow,eq_div_iff (pow_ne_zero _ (hn _ one_ne_zero))]
    calc
      _ = (b.basis i * b.coord i t ^ p) * b.coord i 1 ^ p := congrArg (· * _) (he t)
      _ = 1 * b.coord i t ^ p := by
        calc
          _ = (b.basis i * b.coord i 1 ^ p) * b.coord i t ^ p := by ring
          _ = _ := congrArg (· * _) (he 1).symm
      _ = _ := one_mul _
  let z := b.coord i t / b.coord i 1
  have hz : z ≠ 0 := div_ne_zero (hn _ ht0) (hn _ one_ne_zero)
  have hv : v t = p * v z := (congrArg v he').trans (h.pow _ hz p)
  have hpp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hpz : 0 < v z := pos_of_mul_pos_right (hv ▸ ht : 0 < (p:ℝ)*v z) (Nat.cast_nonneg _)
  exact (hmin z hpz).not_gt (hv.symm ▸ lt_mul_of_one_lt_left hpz hpp : v z < v t)

end DiscreteConstruction

include alg ch in
-- @supports val:smoothDvr
-- @proof val:residueRank | 7169 | research
/-- An integral embedding of the Frobenius module makes it finite free.
Reducing modulo the uniformizer and counting the p successive residue
quotients gives the residual p-degree. -/
theorem residueRank (hp : p.Prime) (v : X.F → ℝ) (h : Weight X v)
    (R : DiscreteRing X v) (n : ℕ) (hn : 0 < n) (b : Projections X p n)
    (m : ℕ) (hm : ∀ x : R.V, ∀ i, (R.t.val)^m * b.coord i x ∈ R.V) :
    PowerBasisSize (K := R.κ) p (p^(n-1)) := by
  exact R.power_basis hp h hn b m hm

include alg ch in
-- @supports val:smoothDvr val:res-A
-- @proof val:heightOne | 7180 | hard
/-- Lifting n minus one independent residue elements to a graph and
normalizing produces a height-one centre for the discrete order. -/
theorem heightOneCentre (hp : p.Prime) (hx : IsNormal X.S) (v : X.F → ℝ)
    (h : Centered X v) (R : DiscreteRing X v) (n : ℕ) (hd : topologicalKrullDim X.S = n+1)
    (c : k →+* R.V) (hc : ∀ t : k, (c t).val = (letI := X.scalars; algebraMap k X.F t))
    (ht : letI := (R.res.comp c).toAlgebra
          ∃ t : Fin n → R.κ, AlgebraicIndependent k t) : Divisorial X v := by
  exact discrete_height_one hp hx h R n hd c hc ht

include alg ch in
-- @proof val:smoothDvr | 7164 | research
/-- A nontrivial centred valuation with discrete real values and finite
discrepancy on a smooth model is a positive multiple of a prime order. -/
theorem discreteIsDivisorial (hp : p.Prime) (hX : Regular X)
    (v : X.F → ℝ) (d : ℝ) (hd : Discrepancy X v d)
    (hnt : ∃ f, v f ≠ 0) (hdisc : Discrete v) : Divisorial X v := by
  have hcent := hd.choose_spec.2.1
  have hv := hcent.1
  obtain ⟨t,ht,hmin⟩ := leastPositiveValue v hv hnt hdisc
  obtain ⟨n,hdim,_⟩ := hd.choose_spec.1.2.1
  obtain ⟨b⟩ := fullFrobeniusBasis hp n hdim
  cases n with
  | zero => exact (projections_dim_pos hp v hv t ht hmin b).elim
  | succ n =>
    obtain ⟨R⟩ := makeDiscreteRing v hv t ht hmin
    obtain ⟨m,hm⟩ := scaledProjection hp hX v R _ b d hd
    have hsize := residueRank hp v hv R _ (Nat.succ_pos n) b m hm
    letI := X.scalars
    let c : k →+* R.V := (algebraMap k X.F).codRestrict R.V (fun x =>
      (R.mem _).mpr (hv.2.1 x).symm.le)
    apply heightOneCentre hp hd.choose_spec.1.1 v hcent R n (by simpa using hdim) c (fun _ => rfl)
    letI := (R.res.comp c).toAlgebra
    exact residueTranscendence (k := k) hp R.κ n hsize

include alg ch in
-- @supports val:series-A
-- @proof val:divisorialSeries | 7387 | research
/-- For a scaled prime residual order and rational positive weight the
series valuation is a scaled prime on the two-parameter monomial model,
and its discrepancy is the weighted sum. -/
theorem divisorialSeries (hp : p.Prime) (hx : Regular X) (hj : SmoothPrime J)
    {U : PrimeChart J} {ξ : U.S.S} (A : Expansion U ξ) (ha : Adapted A p)
    (μ : U.S.F → ℝ) (hc : Center U.S μ ξ)
    (hr : ∃ (T : Variety k) (_ : IsNormal T.S) (a : Modification T U.S)
      (P : Prime T) (r : ℚ), 0 < r ∧ ∀ f, μ f = (r:ℝ) * (ord P (a.pull f) : ℝ))
    (d : ℝ) (hd : Discrepancy U.S μ d) (s : ℚ) (hs : 0 < s)
    (w : X.F → ℝ) (hw : Measures A μ s w) :
    Divisorial X w ∧ Discrepancy X w (1 + (s:ℝ)*d) := by
  have hμ := hd.choose_spec.2.1.1
  have hs' : (0:ℝ) < s := Rat.cast_pos.mpr hs
  obtain ⟨w',⟨hw',hc',_⟩,_⟩ := extendWeights hp hx A ha μ hμ hc _ hs'
  have hc'' : Center X w (U.i ξ) := fun a ha => by
    rw [(hw.2 a ha).unique (hw'.2 a ha)]
    exact hc' a ha
  obtain ⟨T,hT,a,P,r,hr,hv⟩ := hr
  have hdiv : Divisorial U.S μ := ⟨T,hT,a,P,r,Rat.cast_pos.mpr hr,hv⟩
  have hdisc := hw.discrete s r (fun f => ⟨_,hv f⟩)
  have hnt : ∃ f, w f ≠ 0 := by
    have ht : Growing μ s (A.e U.t) := by
      intro C
      filter_upwards [Filter.eventually_gt_atTop (1 : ℤ)] with i hi hi'
      exact (hi' (by rw [A.parameter,if_neg hi.ne'])).elim
    obtain ⟨i,hi,heq⟩ := (hw.cost hμ hc hs' _ U.cuts.1 ht).1
    have hi' : i = 1 := by by_contra hn; exact hi (by rw [A.parameter,if_neg hn])
    rw [hi',A.parameter,if_pos rfl,hμ.one,mul_zero,add_zero,Int.cast_one] at heq
    exact ⟨U.t,heq.trans_ne one_ne_zero⟩
  let := U.S.scalars
  obtain ⟨_,hn⟩ := U.S.differentialDimension
  obtain ⟨S⟩ := Operator.exists_of_regular hp U.regular hn
  obtain ⟨z,hz⟩ := Expansion.local_power_coordinates hp U.regular ξ hn
  obtain ⟨Q,_⟩ := TopProjection.of_coordinates hp U.regular S ξ z hz
  have hX : topologicalKrullDim X.S =
      ↑(Module.finrank U.S.F (KaehlerDifferential k U.S.F) + 1 : ℕ) := by
    rw [Expansion.dimension_prime U,hn,Nat.cast_add,Nat.cast_one]
  obtain ⟨R⟩ := Operator.exists_of_regular hp hx hX
  obtain ⟨e,he,hd'⟩ := hw.series_upper hp hx hs' hdiv hc hd hc'' Q R
  have hdiv' := discreteIsDivisorial hp hx _ _ hd' hnt hdisc
  have h := hw.series_lower hp hx hs' hc hd hc'' hdiv' hd' Q R
  exact ⟨hdiv',le_antisymm he h ▸ hd'⟩

include alg ch in
-- @supports val:approx val:series-A
-- @proof val:monomial | 7096 | hard
/-- Rational positive weights in regular parameters are realized by a
scaled prime order with those parameter values and discrepancy their sum. -/
theorem monomialOrder (hp : p.Prime) (hx : Regular X) (x : X.S)
    (r : ℕ) (hr : 0 < r) (t : Fin r → X.S.presheaf.stalk x)
    (hd : ringKrullDim (X.S.presheaf.stalk x) = r)
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _)
    (a : Fin r → ℚ) (ha : ∀ i, 0 < a i) :
    ∃ v, Divisorial X v ∧ Center X v x ∧
      (∀ i, v (germ X x (t i)) = a i) ∧ Discrepancy X v (∑ i, (a i : ℝ)) := by
  classical
  let m := ∏ i, (a i).den
  have hm : 0 < m := Finset.prod_pos fun _ _ => Rat.den_pos _
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hex (i) : ∃ d : ℕ, 0 < d ∧ (m : ℝ)⁻¹ * d = a i := by
    obtain ⟨l,hl⟩ := (show (a i).den ∣ m from Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    have hl' : 0 < l := Nat.pos_of_ne_zero (fun h => hm.ne' (by rw [hl,h,mul_zero]))
    have hn := Rat.num_pos.mpr (ha i)
    have hn' : (((a i).num.natAbs : ℕ) : ℤ) = (a i).num := Int.natAbs_of_nonneg hn.le
    have he : (((a i).num : ℝ) / (a i).den) = a i := by
      simpa using congrArg (fun q : ℚ => (q : ℝ)) (Rat.num_div_den (a i))
    refine ⟨(a i).num.natAbs * l,Nat.mul_pos (Int.natAbs_pos.mpr hn.ne') hl',?_⟩
    rw [hl,Nat.cast_mul,Nat.cast_mul,← he,← Int.cast_natCast (R := ℝ) (a i).num.natAbs,hn']
    have hden : 0 < ((a i).den : ℝ) := by exact_mod_cast (a i).den_pos
    have hl'' : 0 < (l : ℝ) := by exact_mod_cast hl'
    field_simp
  choose d hd' hq using hex
  obtain ⟨v,hdisc,hc,he,hd''⟩ := Filtered.integral_weight hx hd ht hd'
  have hnt : ∃ f, v f ≠ 0 := by
    let i : Fin r := ⟨0,hr⟩
    exact ⟨_, (he i).trans_ne ((Nat.cast_pos.mpr (hd' i)).ne')⟩
  obtain ⟨T,hT,b,P,z,hz,hv⟩ := discreteIsDivisorial hp hx v _ hd'' hnt hdisc
  let w := fun f => (m:ℝ)⁻¹ * v f
  have hm0 := inv_pos.mpr hm'
  refine ⟨w,⟨T,hT,b,P,(m:ℝ)⁻¹*z,mul_pos hm0 hz,fun f => ?_⟩,hc.rescale hm0,fun i => ?_,?_⟩
  · unfold w
    rw [hv,mul_assoc]
  · unfold w
    rw [he,hq]
  · obtain ⟨K,hK⟩ := hd''
    refine ⟨K,?_⟩
    simpa only [Finset.mul_sum,hq] using hK.rescale hm0

section
omit alg
variable {v : X.F → ℝ}

lemma monomial_approximate_upstairs [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : Regular X) (x : X.S) {d : ℝ} {K : Divisor X} (hd : PairDiscrepancy K 0 v d)
    (hc : Center X v x) (ht : ∃ f, v f ≠ 0) (F : Finset X.F) (ε : ℝ) (hε : 0 < ε) :
    ∃ (W : Variety k) (a : Modification W X) (L G : Divisor W) (w : X.F → ℝ) (b : ℝ),
      IsNormal W.S ∧ SubPair L G ∧ PushesTo a L K ∧ PullsTo a (K+0) (L+G) ∧
      PairDiscrepancy L G (w ∘ a.pull.symm) b ∧ Divisorial X w ∧ Center X w x ∧
      b < d + ε ∧ (∀ f ∈ F, |w f - v f| < ε) ∧ ∃ f, ∃ r : ℚ, 0 < r ∧ w f = r := by
  obtain ⟨z,hz⟩ := ht
  classical
  let T := insert z F
  obtain ⟨W,a,L,G,S,hw,hL,hk,hG,hs,hSupp⟩ := resolve_list hp hx hd.1 T
  obtain ⟨_,y,hy⟩ := hd.2.1.pull a
  have hyx := hd.2.1.1.center_unique (hy.downstairs a) hc
  obtain ⟨C⟩ := CrossingChart.of_snc (hs y)
  obtain ⟨hn,q,hq,hb,hclose⟩ := C.approximate hd a hw L G hL hk hG T hSupp hy
    ⟨z,Finset.mem_insert_self ..,hz⟩ ε hε
  obtain ⟨u,hu,huy,huq,hdu⟩ := monomialOrder hp hw y C.n hn C.t C.dim C.span q hq
  let w := u ∘ a.pull
  have he : w ∘ a.pull.symm = u := funext fun t => by simp [w]
  let b := (∑ i, (q i : ℝ)) - C.evaluation G (fun i => (q i : ℝ))
  have hv : Value u (G-0) (C.evaluation G (fun i => (q i : ℝ))) := by
    have hp : C.parameters u = (fun i => (q i : ℝ)) := funext huq
    rw [sub_zero,← hp]
    exact C.value G (fun E hE => (hSupp E hE).1) huy
  have h0 := hdu.pair_zero (K := L) ⟨hw.normal,hL,hw.realCartier _⟩
  have hb' : PairDiscrepancy L G (w ∘ a.pull.symm) b := by
    rw [he]
    exact h0.subtract hw hv
  have hw' : Center X w x := by
    rw [← hyx]
    exact Center.downstairs a (by rw [he]; exact huy)
  refine ⟨W,a,L,G,w,b,hw.normal,hb'.1,hk,hG,hb',Divisorial.downstairs a (by rw [he]; exact hu),
    hw',hb,fun f hf => hclose u h0.2.1.1 huy huq f (Finset.mem_insert_of_mem hf),?_⟩
  let i : Fin C.n := ⟨0,hn⟩
  refine ⟨a.pull.symm (germ W y (C.t i)),q i,hq i,?_⟩
  simpa [w] using huq i

end

include alg ch in
-- @proof val:approx | 7072 | research
/-- A centred nontrivial finite-discrepancy valuation on a smooth variety can
be approximated on any finite list by a scaled divisorial valuation, with a
generizing centre and discrepancy increasing by less than the given tolerance. -/
theorem monomialApproximation (hp : p.Prime) (hX : Regular X)
    (v : X.F → ℝ) (x : X.S) (d : ℝ) (hd : Discrepancy X v d)
    (hc : Center X v x) (ht : ∃ f, v f ≠ 0) (F : Finset X.F) (ε : ℝ) (hε : 0 < ε) :
    ∃ (w : X.F → ℝ) (y : X.S) (b : ℝ), Divisorial X w ∧ Center X w y ∧
      x ∈ closure ({y} : Set X.S) ∧ Discrepancy X w b ∧ b < d + ε ∧
      ∀ f ∈ F, |w f - v f| < ε := by
  obtain ⟨K,hK⟩ := hd
  obtain ⟨W,a,L,G,w,b,hw,hs,hp',hg,hb,hw',hy,hlt,hclose,_⟩ :=
    monomial_approximate_upstairs hp hX x hK hc ht F ε hε
  exact ⟨w,x,b,hw',hy,subset_closure (Set.mem_singleton _),⟨K,
    (crepantChange hp hw a K 0 L G hK.1 hs hp' hg w b).mpr hb⟩,hlt,hclose⟩

include alg ch in
-- @proof val:dvr | 7158 | hard
/-- On any normal model a nontrivial centred discrete valuation of
finite log discrepancy for a subpair is divisorial up to scale. -/
theorem discretePairIsDivisorial (hp : p.Prime) (K B : Divisor X)
    (v : X.F → ℝ) (d : ℝ) (hd : PairDiscrepancy K B v d)
    (hnt : ∃ f, v f ≠ 0) (hdisc : Discrete v) : Divisorial X v := by
  obtain ⟨_,T,hT,a,L,G,hL,hpush,hG,_⟩ := hd.test_exists
  have hpair : SubPair L (G-L) := ⟨hT.normal,hL,hT.realCartier _⟩
  have heq : PullsTo a (K+B) (L+(G-L)) := by simpa using hG
  have h' := (crepantChange hp hT.normal a K B L (G-L) hd.1 hpair hpush heq v d).mp hd
  obtain ⟨e,he⟩ := h'.ordinary_exists hT
  apply Divisorial.downstairs a
  apply discreteIsDivisorial hp hT _ _ he
  · obtain ⟨f,hf⟩ := hnt
    exact ⟨a.pull f,by simpa using hf⟩
  · obtain ⟨r,hr,hr'⟩ := hdisc
    exact ⟨r,hr,fun x => hr' _⟩

include alg ch in
-- @proof val:res-A | 7287 | research
/-- Along a subsequence there are induced valuations on one affine chart
of the prime, normalized by transverse discrepancy. Their discrepancies
are at most one and for every fixed function they eventually give its
exact leading-coefficient formula. -/
theorem residualOrders (hp : p.Prime) (hx : Regular X) (J : Prime X)
    (hj : SmoothPrime J) (Θ : Divisor X) (C : Set X.F) (D : ResidualData J Θ C) :
    ∃ (U : PrimeChart J) (σ : ℕ → ℕ) (μ : ℕ → U.S.F → ℝ),
      StrictMono σ ∧ (∀ n, ∃ d ≤ 1, Discrepancy U.S (μ n) d) ∧
      ∀ f : X.F, f ≠ 0 → ∃ r : U.S.F, Leading U f r ∧
        ∀ᶠ n in atTop, ∃ j, Value (D.sequence (σ n)) J.divisor j ∧
          D.sequence (σ n) f = (ord J f : ℝ)*j + D.L (σ n)*μ n r := by
  exact tubeSequence hp hx J hj Θ C D

end BCHM.Graphs
end
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X : Variety k} {J : Prime X}
  {U : PrimeChart J} {ξ : U.S.S} {A : Expansion U ξ} {s : ℝ}
  {μ : U.S.F → ℝ} {w : X.F → ℝ}
  {ι : Type*} {l : Filter ι}

variable [IsAlgClosed k] {p : ℕ} [CharP k p]

set_option maxHeartbeats 700000 in
lemma Measures.tendsto_germ (hs : 0 < s) (hv : Weight U.S μ) (hc : Center U.S μ ξ)
    (h : Measures A μ s w) {ν : ι → U.S.F → ℝ} {v : ι → X.F → ℝ}
    (hn : Tendsto ν l (𝓝 μ)) (hν : ∀ i, Weight U.S (ν i)) (hx : ∀ i, Center U.S (ν i) ξ)
    (hm : ∀ i, Measures A (ν i) s (v i))
    (a : X.S.presheaf.stalk (U.i ξ)) (ha : a ≠ 0) :
    Tendsto (fun i => v i (germ X _ a)) l (𝓝 (w (germ X _ a))) := by
  let f := germ X _ a
  have hf : f ≠ 0 := Scheme.algebraMap_functionField_ne_zero ha
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := truncateWeights (A.e f) ((map_ne_zero A.e).mpr hf) s hs μ
    (A.coeff_nonneg hv hc a) ε hε
  have he : ∀ᶠ i in l, ∀ j ∈ Finset.Icc (0:ℤ) N,
      |μ ((A.e f).coeff j) - ν i ((A.e f).coeff j)| < ε/s := by
    refine (eventually_all_finset _).mpr fun j _ => ?_
    have hh := (continuous_apply ((A.e f).coeff j)).continuousAt.tendsto.comp hn
    simpa [Real.dist_eq,abs_sub_comm] using Metric.tendsto_nhds.mp hh _ (div_pos hε hs)
  filter_upwards [he] with i hi
  have hclose (j : ℤ) (hj : j ≤ N) :
      |μ ((A.e f).coeff j) - ν i ((A.e f).coeff j)| < ε/s := by
    by_cases hj' : 0 ≤ j
    · exact hi j (Finset.mem_Icc.mpr ⟨hj',hj⟩)
    have hz := (A.terms f hf).1 j ((lt_of_not_ge hj').trans_le (PrimeChart.nonneg (U := U) (ξ := ξ) a))
    simpa [hz,hv.1,(hν i).1] using div_pos hε hs
  have hbound := (hN (ν i) (A.coeff_nonneg (hν i) (hx i) a) hclose).1
  rw [(h.2 a ha).csInf_eq,((hm i).2 a ha).csInf_eq] at hbound
  simpa [Real.dist_eq,abs_sub_comm] using hbound

lemma Measures.tendsto (hs : 0 < s) (hv : Weight U.S μ) (hc : Center U.S μ ξ)
    (h : Measures A μ s w) {ν : ι → U.S.F → ℝ} {v : ι → X.F → ℝ}
    (hn : Tendsto ν l (𝓝 μ)) (hν : ∀ i, Weight U.S (ν i)) (hx : ∀ i, Center U.S (ν i) ξ)
    (hm : ∀ i, Measures A (ν i) s (v i)) : Tendsto v l (𝓝 w) := by
  apply tendsto_pi_nhds.mpr
  intro f
  by_cases hf : f = 0
  · simp only [hf,(hm _).1.1,h.1.1]
    exact tendsto_const_nhds
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (X.S.presheaf.stalk (U.i ξ)) f
  have hb' := nonZeroDivisors.ne_zero hb
  have hb0 := Scheme.algebraMap_functionField_ne_zero hb'
  have he' := (div_eq_iff hb0).mp he
  have ha : a ≠ 0 := fun ha => mul_ne_zero hf hb0 (he'.symm.trans (by simp [ha]))
  have hu (u : X.F → ℝ) (h : Weight X u) :
      u (germ X _ a) - u (germ X _ b) = u f := by
    unfold germ
    rw [he',h.2.2.1 _ _ hf hb0,add_sub_cancel_right]
  have ht := (h.tendsto_germ hs hv hc hn hν hx hm a ha).sub
    (h.tendsto_germ hs hv hc hn hν hx hm b hb')
  simp only [hu _ h.1, hu _ (hm _).1] at ht
  exact ht

lemma discrepancy_tendsto (hp : p.Prime) (hX : Regular X)
    {v : ι → X.F → ℝ} {D : ι → ℝ} {C : ℝ} [l.NeBot]
    (hv : Tendsto v l (𝓝 w)) (hw : Centered X w)
    (hD : Tendsto D l (𝓝 C)) (hd : ∀ i, ∃ d ≤ D i, Discrepancy X (v i) d) :
    ∃ d ≤ C, Discrepancy X w d := by
  obtain ⟨K,hK⟩ := canonicalExists X hX.normal
  have hs : SubPair K 0 := ⟨hX.normal,hK,hX.realCartier _⟩
  have hid : PullsTo (.identity X) (K+0) (K+0) := by
    intro P
    obtain ⟨U,n,c,f,hx,hf,hD⟩ := hs.2.2.localData P.val
    exact ⟨U,n,c,f,hx,hf,hD,hD _ hx⟩
  have hpush : PushesTo (.identity X) K K := fun _ _ he => congrArg K (Subtype.ext he)
  let S := {r | Test K 0 w r}
  have hle : C ∈ upperBounds S := by
    intro r hr
    obtain ⟨Y,c,R,hY,hR,hsup⟩ := Test.refine_on hp hs (.identity X) hs hpush hid hw hr
    obtain ⟨e,he,he'⟩ := RCartier.continuous_value hY.normal R (hY.realCartier R)
    let f := fun v : X.F → ℝ => v ∘ c.pull.symm
    have hf : Continuous f := continuous_pi (fun _ => continuous_apply _)
    have hcont : ContinuousOn (e ∘ f) {v | Centered X v} := he.comp hf.continuousOn
      (fun _ h => Centered.pull h c)
    have hcen (i) : Centered X (v i) := (hd i).choose_spec.2.choose_spec.2.1
    have ht := (hcont w hw).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hv,Eventually.of_forall hcen⟩)
    have heq : r = (e ∘ f) w := Value.unique (hw.pull c).1 hY.normal hR (he' _ (hw.pull c))
    rw [heq]
    apply le_of_tendsto_of_tendsto' ht hD
    intro i
    obtain ⟨d,hd',hd''⟩ := hd i
    obtain ⟨s,hs',hle⟩ := hsup (v i) (hcen i) _ (he' _ ((hcen i).pull c))
    exact hle.trans (((hd''.pair_zero hs).2.2.1 hs').trans hd')
  have hne : S.Nonempty := centered_test_exists hp hs hw
  exact ⟨sSup S,csSup_le hne hle,K,hs,hw,isLUB_csSup hne ⟨_,hle⟩⟩

lemma discrete_approximation (hp : p.Prime) (hX : Regular X) (x : X.S)
    {d : ℝ} (hd : Discrepancy X w d) (hc : Center X w x) (ht : ∃ f, w f ≠ 0)
    (F : Finset X.F) (ε : ℝ) (hε : 0 < ε) :
    ∃ (v : X.F → ℝ) (b : ℝ), Center X v x ∧
      (∃ (T : Variety k) (_ : IsNormal T.S) (a : Modification T X)
        (P : Prime T) (r : ℚ), 0 < r ∧ ∀ f, v f = (r:ℝ) * (ord P (a.pull f) : ℝ)) ∧
      Discrepancy X v b ∧ b < d+ε ∧ ∀ f ∈ F, |v f - w f| < ε := by
  obtain ⟨K,hK⟩ := hd
  obtain ⟨W,a,L,G,v,b,hw,hs,hp',hg,hb,hv,hy,hlt,hclose,f,r,hr,he⟩ :=
    monomial_approximate_upstairs hp hX x hK hc ht F ε hε
  have hc' := Centered.downstairs a hb.2.1
  have hval : Discrepancy X v b :=
    ⟨K,hK.1,hc',(crepant_lub hp hK.1 a hs hp' hg hc' b).mpr hb.2.2⟩
  obtain ⟨T,hT,m,P,c,hc,hord⟩ := hv
  let z := ord P (m.pull f)
  have hz : (0:ℝ) < z := pos_of_mul_pos_right
    ((hord f) ▸ (he.symm ▸ Rat.cast_pos.mpr hr : 0 < v f)) hc.le
  have hq : ((r/(z:ℚ) : ℚ) : ℝ) = c := by
    push_cast
    rw [div_eq_iff hz.ne',← he,hord]
  refine ⟨v,b,hy,⟨T,hT,m,P,r/(z:ℚ),?_,?_⟩,hval,hlt,hclose⟩
  · exact div_pos hr (by exact_mod_cast hz)
  · intro g
    rw [hq,hord]

lemma extension_discrepancy (hp : p.Prime) (hX : Regular X) (hj : SmoothPrime J)
    (ha : Adapted A p) (q : ℚ) (hq : 0 < q)
    {d : ℝ} (hd : Discrepancy U.S μ d) (hc : Center U.S μ ξ)
    (hm : Measures A μ q w) (hw : Center X w (U.i ξ)) :
    ∃ e ≤ 1+(q:ℝ)*d, Discrepancy X w e := by
  have hq' : (0:ℝ) < q := Rat.cast_pos.mpr hq
  have hv := hd.choose_spec.2.1.1
  by_cases ht : ∃ f, μ f ≠ 0
  · let I := ℕ × Finset U.S.F
    let l : Filter I := atTop ×ˢ atTop
    let ε := fun i : I => (1:ℝ)/(i.1+1)
    have hε : Tendsto ε l (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_fst
    choose ν b hν hdiv hdisc hbd hclose using fun i : I =>
      discrete_approximation hp U.regular ξ hd hc ht i.2 (ε i) (by unfold ε; positivity)
    have hν' (i) := (hdisc i).choose_spec.2.1.1
    have hn : Tendsto ν l (𝓝 μ) := by
      apply tendsto_pi_nhds.mpr
      intro f
      apply Metric.tendsto_nhds.mpr
      intro δ hδ
      have he : ∀ᶠ i in l, f ∈ i.2 :=
        (show Tendsto Prod.snd l (atTop : Filter (Finset U.S.F)) from tendsto_snd).eventually
          (Filter.eventually_atTop.2 ⟨{f},fun F hF => Finset.mem_of_subset hF (Finset.mem_singleton_self _)⟩)
      filter_upwards [he,hε.eventually (gt_mem_nhds hδ)] with i hi hi'
      rw [Real.dist_eq]
      exact (hclose i f hi).trans hi'
    choose v hval using fun i => (extendWeights hp hX A ha (ν i) (hν' i) (hν i) q hq').exists
    have hvm (i) := (hval i).1
    have hlim := hm.tendsto hq' hv hc hn hν' hν hvm
    let D := fun i => 1 + (q:ℝ)*(d+ε i)
    have hlim' : Tendsto D l (𝓝 (1 + (q:ℝ)*d)) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
        ((tendsto_const_nhds (x := (q:ℝ))).mul ((tendsto_const_nhds (x := d)).add hε)))
    refine discrepancy_tendsto hp hX hlim ⟨hm.1,_,hw⟩ hlim' (fun i => ?_)
    exact ⟨_,add_le_add_right (mul_le_mul_of_nonneg_left (hbd i).le hq'.le) _,
      (divisorialSeries hp hX hj A ha (ν i) (hν i) (hdiv i) _ (hdisc i) q hq (v i) (hvm i)).2⟩
  push Not at ht
  have hd0 : 0 ≤ d := by
    obtain ⟨s,hs⟩ := hd.choose_spec.test_exists
    have hle := hd.choose_spec.2.2.1 hs
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,_,_,he⟩,hs⟩ := hs
    simpa [hs,he,Function.comp,ht] using hle
  have hw' : w = (fun f => (ord J f : ℝ)) := by
    funext f
    by_cases hf : f = 0
    · simp [hf,hm.1.1,ord]
    have hg : Growing μ q (A.e f) := by
      intro C
      filter_upwards [(tendsto_intCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop C)]
        with i hi _
      simpa [ht] using hi
    have hh := hm.cost hv hc hq' f hf hg
    obtain ⟨i,hi,he⟩ := hh.1
    have h₁ := hh.2 (show (ord J f : ℝ) + q * μ ((A.e f).coeff (ord J f)) ∈ _ from
      ⟨_,(A.terms f hf).2.2.1,rfl⟩)
    rw [ht,mul_zero,add_zero] at h₁ he
    have h₂ : ord J f ≤ i := le_of_not_gt (fun hlt => hi ((A.terms f hf).1 i hlt))
    exact le_antisymm h₁ ((Int.cast_le.mpr h₂).trans_eq he.symm)
  obtain ⟨K,hK⟩ := canonicalExists X hX.normal
  have hs : SubPair K 0 := ⟨hX.normal,hK,hX.realCartier _⟩
  have hid : PullbackCoeff (.identity X) (K+0) J (K J) := by
    obtain ⟨V,n,c,f,hV,hf,hD⟩ := (hX.realCartier K).localData J.val
    exact ⟨V,n,c,f,hV,hf,by simpa using hD,hD _ hV⟩
  have hk : PushesTo (.identity X) K K := fun _ _ h => congrArg K (Subtype.ext h)
  have hprime := pair_discrepancy_prime hp (.identity X) hX.normal K 0 hs K hK hk J (K J) hid
  rw [add_sub_cancel_right] at hprime
  rw [hw']
  exact ⟨1,le_add_of_nonneg_right (mul_nonneg hq'.le hd0),K,hprime⟩

end BCHM.Graphs
end
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k} {J : Prime X}
  {Θ : Divisor X} {U : PrimeChart J} {ξ : U.S.S} {A : Expansion U ξ}
  {μ : U.S.F → ℝ} {w : X.F → ℝ}

lemma complement_mem {a : Modification X W} {D : Prime W} {f : X.F} :
    f ∈ Complement a D ↔ ∀ P : Prime W, P ≠ D → 0 ≤ ord P (a.pull.symm f) := by
  refine ⟨?_,Or.inr⟩
  rintro (rfl|h)
  · simp [ord]
  · exact h

def complementRing (a : Modification X W) (D : Prime W) (hw : IsNormal W.S) :
    Subring X.F where
  carrier := Complement a D
  zero_mem' := Or.inl rfl
  one_mem' := complement_mem.mpr (by simp [ord])
  neg_mem' := by
    intro f hf
    refine complement_mem.mpr ?_
    intro Q hQ
    simpa [ord] using complement_mem.mp hf Q hQ
  add_mem' := by
    intro f g hf hg
    have h := complement_mem.mp hf
    have h' := complement_mem.mp hg
    refine complement_mem.mpr ?_
    intro Q hQ
    have := primeStalkDVR hw Q
    rw [map_add]
    by_cases hz : a.pull.symm f + a.pull.symm g = 0
    · rw [hz];simp [ord]
    exact (le_min (h Q hQ) (h' Q hQ)).trans (Scheme.ord_add hz)
  mul_mem' := by
    intro f g hf hg
    by_cases hz : f*g = 0
    · exact Or.inl hz
    refine complement_mem.mpr ?_
    intro Q hQ
    unfold ord
    rw [map_mul,Scheme.ord_mul ((map_ne_zero _).mpr (left_ne_zero_of_mul hz))
      ((map_ne_zero _).mpr (right_ne_zero_of_mul hz))]
    exact add_nonneg (complement_mem.mp hf _ hQ) (complement_mem.mp hg _ hQ)

def localizeRing (C B : Subring X.F) (h : B ≤ C) : Subring X.F where
  carrier := Localized (C : Set X.F) B
  zero_mem' := ⟨1,B.one_mem,one_ne_zero,by simp⟩
  one_mem' := ⟨1,B.one_mem,one_ne_zero,by simp⟩
  neg_mem' := by
    rintro f ⟨d,hd,hd',hf⟩
    exact ⟨d,hd,hd',by simpa using C.neg_mem hf⟩
  add_mem' := by
    rintro f g ⟨d,hd,hd',hf⟩ ⟨e,he,he',hg⟩
    refine ⟨d*e,B.mul_mem hd he,mul_ne_zero hd' he',?_⟩
    rw [show d*e*(f+g) = e*(d*f)+d*(e*g) by ring]
    exact C.add_mem (C.mul_mem (h he) hf) (C.mul_mem (h hd) hg)
  mul_mem' := by
    rintro f g ⟨d,hd,hd',hf⟩ ⟨e,he,he',hg⟩
    refine ⟨d*e,B.mul_mem hd he,mul_ne_zero hd' he',?_⟩
    rw [show d*e*(f*g) = (d*f)*(e*g) by ring]
    exact C.mul_mem hf hg

lemma prime_weight (hX : IsNormal X.S) (hΘ : 0 < 1 - Θ J) :
    Weight X (primeWeight J Θ) := by
  have hw : Weight X (fun f => (ord J f : ℝ)) := (centered_prime (.identity X) hX J).1
  unfold primeWeight
  refine ⟨by simp [ord],fun c => by simpa only [zero_div] using congrArg (· / (1-Θ J)) (hw.2.1 c),?_,?_⟩
  · intro f g hf hg
    exact (congrArg (· / (1-Θ J)) (hw.2.2.1 f g hf hg)).trans (add_div ..)
  · intro f g hf hg hfg
    rcases min_le_iff.mp (hw.2.2.2 _ _ hf hg hfg) with h|h
    · exact min_le_iff.mpr (Or.inl (div_le_div_of_nonneg_right h hΘ.le))
    · exact min_le_iff.mpr (Or.inr (div_le_div_of_nonneg_right h hΘ.le))

lemma residual_zero_of_algebraic {C : Set X.F} (D : ResidualData J Θ C)
    (hX : IsNormal X.S) (B : Subring X.F)
    (hb : TrivialOn B (primeWeight J Θ)) (hs : ∀ i, TrivialOn B (D.sequence i))
    (hr : ResidualLimit D U μ) (f : X.F) (hf : AlgebraicResidue B (primeWeight J Θ) f)
    (hord : ord J f = 0) : residual U μ f = 0 := by
  by_cases hf0 : f = 0
  · simp [hf0,residual,Leading]
  obtain ⟨P,hP,hg⟩ := relation_of_value_zero (prime_weight hX D.positive) hf0
    (by simp [primeWeight,hord]) hf
  let g := P.eval₂ B.subtype f
  obtain ⟨a,v,ha,_,hv,hcl⟩ := hr
  have hvc := mapClusterPt_def.mpr hcl
  by_contra hn
  have hne : ∀ᶠ z in 𝓝 μ, residual U z f ≠ 0 :=
    (continuous_residual U f).continuousAt.eventually (eventually_ne_nhds hn)
  have hterm : ∀ᶠ i in atTop, residual U (v i) f ≠ 0 →
      g ≠ 0 ∧ D.sequence (a i) g ≤ 0 := by
    filter_upwards [hv f hf0] with i hi hne'
    obtain ⟨j,_,he⟩ := hi
    rw [hord,Int.cast_zero,zero_mul,zero_add] at he
    obtain ⟨_,_,_,hd,_⟩ := D.scores (a i)
    exact eval_weight_nonpos hd.choose_spec.2.1.1 (hs _) _ hf0
      (he.symm ▸ mul_ne_zero (D.transverse _).ne' hne') P hP
  have hg0 : g ≠ 0 := by
    obtain ⟨i,hi,hg'⟩ := ((hvc.frequently hne).and_eventually hterm).exists
    exact (hg' hi).1
  have hpos : 0 < (ord J g : ℝ) :=
    (div_pos_iff_of_pos_right D.positive).mp (hg.resolve_left hg0)
  let M := (1 - residual U μ g) / (ord J g : ℝ)
  have hμ : 0 < (ord J g : ℝ)*M + residual U μ g := by
    unfold M
    rw [mul_div_cancel₀ _ hpos.ne']
    linarith
  have hp : ∀ᶠ z in 𝓝 μ, 0 < (ord J g : ℝ)*M + residual U z g :=
    (continuous_const.add (continuous_residual U g)).continuousAt.eventually (lt_mem_nhds hμ)
  obtain ⟨i,⟨hi,hi'⟩,hl,⟨j,hj,he⟩,⟨j',hj',hle⟩⟩ :=
    ((hvc.frequently (hne.and hp)).and_eventually
      (hterm.and ((hv g hg0).and (ha.tendsto_atTop.eventually (D.divergent M))))).exists
  rw [← (D.divisorial _).value_unique hX hj hj'] at hle
  have hlow := mul_pos (D.transverse (a i)) hi'
  have hcomp := mul_lt_mul_of_pos_left hle hpos
  linarith only [hlow,hcomp,he,(hl hi).2]

lemma lower_from_prime (hX : Regular X) (hj : SmoothPrime J) (hc : Center X w (U.i ξ))
    (hJ : Value w J.divisor 1) {d : ℝ} (hd : Discrepancy X w d) : 1 ≤ d := by
  have hm : U.i ξ ∈ J.locus :=
    (show U.i ξ ∈ J.locus ∩ (U.V : Set X.S) by rw [← U.image]; exact Set.mem_range_self _).1
  obtain ⟨K,hs,hw,hbound⟩ := hd
  have hid : PullsTo (.identity X) (K+0) (K+0) := by
    intro P
    obtain ⟨U,n,c,f,hx,hf,hD⟩ := hs.2.2.localData P.val
    exact ⟨U,n,c,f,hx,hf,hD,hD _ hx⟩
  have hpush : PushesTo (.identity X) K K := fun _ _ he => congrArg K (Subtype.ext he)
  have hle (P : Prime X) : J.divisor P ≤ 1 := by
    simp only [Prime.divisor,Finsupp.single_apply]
    split <;> simp
  obtain ⟨n,t,b,h₁,h₂,h₃,h₄⟩ := snc_value_le (hj _ hm) hle hw.1 hc
  have h0 : Value w (K-(K+0)) 0 := by
    rw [add_zero,sub_self]
    exact ⟨_,⊤,0,Fin.elim0,Fin.elim0,hc,trivial,fun i => Fin.elim0 i,by simp,by simp⟩
  apply (Value.unique hw.1 hX.normal hJ h₃).trans_le
  refine h₄.trans (hbound.1 (show Test K 0 w _ from ?_))
  exact ⟨X,hX,.identity X,K,K+0,hs.2.1,hpush,hid,_,n,t,0,hc,h₁,h₂,h0,(zero_add _).symm⟩

lemma nontrivial_leading (A : Expansion U ξ) (hv : Weight U.S μ) (hnt : ∃ r, μ r ≠ 0) :
    ∃ f r, Leading U f r ∧ ord J f = 0 ∧ μ r ≠ 0 := by
  obtain ⟨z,hz⟩ := hnt
  have hz0 : z ≠ 0 := fun h => hz (h.symm ▸ hv.1)
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (U.S.S.presheaf.stalk ξ) z
  have hb' := Scheme.algebraMap_functionField_ne_zero (nonZeroDivisors.ne_zero hb)
  have he' := (div_eq_iff hb').mp he
  obtain ⟨t,ht⟩ : ∃ t : U.S.S.presheaf.stalk ξ, μ (germ U.S ξ t) ≠ 0 := by
    by_cases hb0 : μ (germ U.S ξ b) = 0
    · refine ⟨a,?_⟩
      unfold germ at *
      rw [he',hv.2.2.1 _ _ hz0 hb',hb0,add_zero]
      exact hz
    · exact ⟨b,hb0⟩
  obtain ⟨c,hc⟩ := A.jets 1 (fun _ => t)
  let f := germ X (U.i ξ) c
  have hzero : (A.e f).coeff 0 = germ U.S ξ t := hc 0
  have hn : (A.e f).coeff 0 ≠ 0 := by
    intro h
    apply ht
    rw [← hzero,h,hv.1]
  have hf : f ≠ 0 := fun h => hn (by rw [h,map_zero];simp)
  have ho : ord J f = 0 := le_antisymm (le_of_not_gt (fun he => hn ((A.terms f hf).1 _ he)))
    (PrimeChart.nonneg (U := U) (ξ := ξ) c)
  exact ⟨f,_,(A.terms f hf).2,ho,by rw [ho,hzero]; exact ht⟩

variable [IsAlgClosed k] {p : ℕ} [CharP k p]

lemma transverse_distinct (hp : p.Prime) (hX : Regular X) (ha : Adapted A p)
    (hv : Weight U.S μ) (hc : Center U.S μ ξ) (hnt : ∃ r, μ r ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ w, Measures A μ s w → ¬ Proportional w (primeWeight J Θ) := by
  obtain ⟨f,r,hr,hf,hn⟩ := nontrivial_leading A hv hnt
  obtain ⟨δ,hδ,hfixed⟩ := fixedTerm hp hX A ha μ hv hc f r hr
  filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Set.Ioi 0)) (gt_mem_nhds hδ)]
    with s hs hs'
  rintro w hw ⟨c,hc',he⟩
  have h := hfixed s hs hs' w hw
  rw [he,primeWeight,hf,Int.cast_zero,zero_div,mul_zero,zero_add] at h
  exact mul_ne_zero (show 0 < s from hs).ne' hn h.symm

lemma profile_expansion (hp : p.Prime) (hX : Regular X) (ha : Adapted A p)
    (hv : Weight U.S μ) (hc : Center U.S μ ξ) (P : Profile X) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ w, Measures A μ s w →
      evaluate P w = evaluate P (fun f => (ord J f : ℝ)) + s * evaluate P (residual U μ) := by
  have hf : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ f ∈ P.support, ∀ w, Measures A μ s w →
      w f = (ord J f : ℝ) + s * residual U μ f := by
    refine (eventually_all_finset _).mpr (fun f _ => ?_)
    by_cases hf : f = 0
    · exact Eventually.of_forall (fun s w hw => by simp [hf,hw.1.1,ord,residual,Leading])
    have hr := (A.terms f hf).2
    obtain ⟨δ,hδ,hfixed⟩ := fixedTerm hp hX A ha μ hv hc f _ hr
    rw [hr.residual_eq]
    filter_upwards [self_mem_nhdsWithin,(nhdsWithin_le_nhds (s := Set.Ioi 0)) (gt_mem_nhds hδ)]
      with s hs hs'
    exact hfixed _ hs hs'
  filter_upwards [hf] with s hs
  intro w hw
  unfold evaluate Finsupp.sum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f hf => ?_
  dsimp only
  rw [hs f hf _ hw]
  ring

lemma profile_score {C : Set X.F} (D : ResidualData J Θ C) (hX : Regular X)
    (hj : SmoothPrime J) (P : Profile X) (hP : Recorded U Θ P)
    (hμ : ∀ i, 1-evaluate P (residual U μ) ≤ evaluate (D.rows i) (residual U μ))
    {s : ℚ} (hs : 0 < s) (hw : Center X w (U.i ξ)) (hJ : Value w J.divisor 1)
    (he : ∃ e ≤ 1+(s:ℝ), Discrepancy X w e)
    (hp : evaluate P w = evaluate P (fun f => (ord J f : ℝ)) + s * evaluate P (residual U μ))
    (hrows : ∀ i, evaluate (D.rows i) w = evaluate (D.rows i) (fun f => (ord J f : ℝ)) +
      s * evaluate (D.rows i) (residual U μ))
    (hpos : Θ J + s * evaluate P (residual U μ) < 1) :
    ∃ q l : ℝ, Scores J Θ w q l ∧ l ≤ (s : ℝ) ∧ 0 < q ∧ ∀ i, q ≤ evaluate (D.rows i) w := by
  obtain ⟨e,he,hd⟩ := he
  have hJ' : J.val ∈ U.V := by
    have h := (show U.i ξ ∈ J.locus ∩ (U.V : Set X.S) by rw [← U.image]; exact Set.mem_range_self _)
    exact (specializes_iff_mem_closure.mpr h.1).mem_open U.V.isOpen h.2
  rw [hP J hJ'] at hp
  have hv := hd.choose_spec.2.1.1
  have hval := hP.value hv hw
  refine ⟨e-evaluate P w,e-1,⟨e,evaluate P w,1,hd,hval,hJ,rfl,rfl⟩,by linarith,?_,?_⟩
  · linarith [lower_from_prime hX hj hw hJ hd]
  intro i
  have hnorm : evaluate (D.rows i) (fun f => (ord J f : ℝ)) = 1-Θ J := by
    have h := D.normalized i
    unfold evaluate primeWeight Finsupp.sum at h
    simp only [← mul_div_assoc, ← Finset.sum_div] at h
    exact (div_eq_one_iff_eq D.positive.ne').mp h
  rw [hrows,hnorm,hp]
  have hh := mul_le_mul_of_nonneg_left (hμ i) (Rat.cast_pos.mpr hs : 0 < (s:ℝ)).le
  linarith

lemma measured_trivial (hv : Weight U.S μ) (hc : Center U.S μ ξ)
    (B : Subring X.F) (hB : TrivialOn B (primeWeight J Θ)) (hΘ : 0 < 1-Θ J)
    (hres : ∀ f ∈ B, residual U μ f = 0)
    (hreg : ∀ f ∈ B, ∃ t : X.S.presheaf.stalk (U.i ξ), germ X _ t = f)
    {s : ℝ} (hs : 0 < s) (hm : Measures A μ s w) : TrivialOn B w := by
  intro f hf
  by_cases hz : f = 0
  · rw [hz,hm.1.1]
  obtain ⟨t,ht⟩ := hreg f hf
  have ht0 : t ≠ 0 := fun h => hz (by rw [← ht,h,map_zero])
  have ho : ord J f = 0 := by
    have h : (ord J f : ℝ) = 0 :=
      (div_eq_zero_iff.mp (hB f hf)).resolve_right hΘ.ne'
    exact_mod_cast h
  have hr := hres _ hf
  rw [((A.terms _ hz).2).residual_eq,ho] at hr
  have hmin := hm.2 t ht0
  rw [ht] at hmin
  apply le_antisymm
  · have hn := (A.terms _ hz).2.2.1
    rw [ho] at hn
    apply hmin.2
    exact ⟨0,hn,by simp [hr]⟩
  · obtain ⟨i,hi,he⟩ := hmin.1
    have hge : 0 ≤ i := ho ▸ le_of_not_gt (fun h => hi ((A.terms _ hz).1 i h))
    rw [he,← ht]
    exact add_nonneg (Int.cast_nonneg hge) (mul_nonneg hs.le (A.coeff_nonneg hv hc t i))

lemma perturb_core (hp : p.Prime) (hX : Regular X) (hW : IsNormal W.S)
    (haff : IsAffine W.S) (a : Modification X W) (D : Prime W)
    (J : Prime X) (hJ : SmoothPrime J) (Θ : Divisor X)
    (B C : Subring X.F) (hB : ∀ f ∈ B, ∀ P : Prime W, 0 ≤ ord P (a.pull.symm f))
    (hBC : B ≤ C) (hC : Complement a D ⊆ C) (hC' : (C : Set X.F) ⊆ Localized (Complement a D) B)
    (H : ResidualData J Θ C)
    (hcompact : ∀ U : PrimeChart J, IsCompact {μ | ∃ d ≤ 1, Discrepancy U.S μ d})
    (hbase : TrivialOn B (primeWeight J Θ)) (hseq : ∀ i, TrivialOn B (H.sequence i))
    (hres : ∀ f ∈ C, AlgebraicResidue B (primeWeight J Θ) f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < ε →
      ∃ w, Perturbed H w s ∧ TrivialOn B w := by
  obtain ⟨U,P,μ,d,hP,hlim,hd,hd',hnt,hprof⟩ := profile_of_compact hp hX hJ H hcompact
  obtain ⟨hv,ξ,hc⟩ := hd.choose_spec.2.1
  obtain ⟨A,hA⟩ := adaptedExpansion hp hX hJ U ξ
  have hz (f) (hf : f ∈ C) (ho : ord J f = 0) : residual U μ f = 0 :=
    residual_zero_of_algebraic H hX.normal B hbase hseq hlim f (hres f hf) ho
  have hb (f) (hf : f ∈ B) : residual U μ f = 0 := by
    have h : (ord J f : ℝ) = 0 := (div_eq_zero_iff.mp (hbase _ hf)).resolve_right H.positive.ne'
    exact hz _ (hBC hf) (by exact_mod_cast h)
  have hreg (f) (hf : f ∈ B) : ∃ t : X.S.presheaf.stalk (U.i ξ), germ X _ t = f := by
    obtain ⟨t,ht⟩ := pullRegularGerm a hW ⊤ (U.i ξ) trivial (a.pull.symm f) (fun P _ => hB _ hf P)
    exact ⟨t,ht.trans (a.pull.apply_symm_apply f)⟩
  have hn (f) (hf : f ∈ Complement a D) : 0 ≤ ord J f := by
    have h := H.u_nonnegative f (hC hf)
    have hh : 0 ≤ (ord J f : ℝ) := by simpa using (le_div_iff₀ H.positive).mp h
    exact_mod_cast hh
  obtain ⟨b,hb',hb''⟩ := leadingBound hp hX H U μ hlim hz
  have hi : InitialBound U μ (Complement a D) :=
    ⟨b,hb',fun f hf => hb'' f (hC hf)⟩
  have hdec := decay_of_adapted hp hW haff a D A hA μ hv hc hn hi
  obtain ⟨δ,hδ,hδ'⟩ := uniformExtension hp hX A hA μ hv hc _ hdec
  have evp : ∀ᶠ s : ℝ in 𝓝[>] 0, Θ J + s * evaluate P (residual U μ) < 1 := by
    have hcont : Continuous (fun s : ℝ => Θ J + s * evaluate P (residual U μ)) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using sub_pos.mp H.positive))
  have ev : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ r : ℚ, 0 < r → (r:ℝ) = s →
      ∃ w, Perturbed H w r ∧ TrivialOn B w := by
    have hev := eventually_all.mpr (fun i => profile_expansion hp hX hA hv hc (H.rows i))
    filter_upwards [(nhdsWithin_le_nhds (s := Set.Ioi 0)) (gt_mem_nhds hδ),evp,hev,
      profile_expansion hp hX hA hv hc P,transverse_distinct (Θ := Θ) hp hX hA hv hc hnt]
      with s hs hs' hrows hp' hdis
    rintro r hr rfl
    have hs0 : (0:ℝ) < r := Rat.cast_pos.mpr hr
    obtain ⟨w,hm,hx,hj⟩ := (extendWeights hp hX A hA μ hv hc r hs0).exists
    have hwb := measured_trivial hv hc B hbase H.positive hb hreg hs0 hm
    have hu := prime_weight hX.normal H.positive
    have hpos (f) (hf : f ∈ C) (hf' : 0 < primeWeight J Θ f) : 0 < w f := by
      obtain ⟨z,hz,hz0,hzf⟩ := hC' hf
      have hf0 : f ≠ 0 := fun h => hf'.ne (h.symm ▸ hu.1).symm
      have hzf' : 0 < primeWeight J Θ (z*f) := by
        rw [hu.2.2.1 _ _ hz0 hf0,hbase _ hz,zero_add]
        exact hf'
      have ho : 0 < ord J (z*f) := Int.cast_pos.mp
        ((div_pos_iff_of_pos_right H.positive).mp hzf')
      have h := hδ' r hs0 hs w hm _ hzf ho
      rw [hm.1.2.2.1 _ _ hz0 hf0,hwb _ hz,zero_add] at h
      exact h
    have he : ∃ e ≤ 1+(r:ℝ), Discrepancy X w e := by
      obtain ⟨e,he,h⟩ := extension_discrepancy hp hX hJ hA r hr hd hc hm hx
      exact ⟨e,he.trans (add_le_add_right (mul_le_of_le_one_right hs0.le hd') _),h⟩
    refine ⟨w,⟨sameAlgebraicKernel C B hBC _ _ hu hm.1 H.u_nonnegative hbase hwb hres hpos,
      hdis _ hm,hj,?_⟩,hwb⟩
    exact profile_score H hX hJ P hP hprof hr hx hj he (hp' _ hm) (fun i => hrows i _ hm) hs'
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ev
  exact ⟨ε,hε,fun s hs hs' => he ⟨Rat.cast_pos.mpr hs,hs'⟩ s hs rfl⟩

end BCHM.Graphs
end
end

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Filter

universe u

namespace BCHM.Graphs

variable {k : Type u} [Field k] {X W : Variety k}

variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

include alg ch in
-- @proof val:series-A | 7384 | frontier
/-- Extending a residual valuation in the normal direction with rational
weight gives order one on the prime and discrepancy at most one plus
the weighted residual discrepancy. Each fixed rational function is
eventually evaluated by its leading term. -/
theorem transverseExtension (hp : p.Prime) (hx : Regular X) (J : Prime X)
    (hj : SmoothPrime J) (U : PrimeChart J) (μ : U.S.F → ℝ) (d : ℝ)
    (hm : Discrepancy U.S μ d) :
    ∃ w : ℚ → X.F → ℝ,
      (∀ s : ℚ, 0 < s → Value (w s) J.divisor 1 ∧
        ∃ e ≤ 1+(s:ℝ)*d, Discrepancy X (w s) e) ∧
      ∀ f r, Leading U f r → ∃ ε : ℚ, 0 < ε ∧ ∀ s : ℚ, 0 < s → s < ε →
        w s f = (ord J f : ℝ) + (s:ℝ)*μ r := by
  obtain ⟨hv,ξ,hc⟩ := hm.choose_spec.2.1
  obtain ⟨A,hA⟩ := adaptedExpansion hp hx hj U ξ
  have hex (s : ℚ) : ∃ w, 0 < s → Measures A μ s w ∧ Center X w (U.i ξ) ∧
      Value w J.divisor 1 := by
    by_cases h : 0 < s
    · obtain ⟨w,hw⟩ := (extendWeights hp hx A hA μ hv hc s (Rat.cast_pos.mpr h)).exists
      exact ⟨w,fun _ => hw⟩
    exact ⟨0,fun hs => (h hs).elim⟩
  choose w hw using hex
  refine ⟨w,fun s hs => ⟨(hw _ hs).2.2,extension_discrepancy hp hx hj hA s hs hm hc
    (hw _ hs).1 (hw _ hs).2.1⟩,?_⟩
  intro f r hr
  obtain ⟨ε,hε,h⟩ := fixedTerm hp hx A hA μ hv hc f r hr
  obtain ⟨δ,hδ,hδ'⟩ := exists_rat_btwn hε
  exact ⟨δ,Rat.cast_pos.mp hδ,fun s hs hs' => h s (Rat.cast_pos.mpr hs)
    ((Rat.cast_lt.mpr hs').trans hδ') _ (hw s hs).1⟩

include alg ch in
-- @proof val:perturb | 7212 | frontier
/-- At a normalized divisorial limit with the specified uniform kernel bound,
small rational transverse weights give nonproportional valuations with the same
residue character on the complement, positive discrepancy and all profile bounds. -/
theorem residualPerturbation (hp : p.Prime) (hX : Regular X) (hW : IsNormal W.S)
    (haff : IsAffine W.S) (a : Modification X W) (D : Prime W)
    (J : Prime X) (hJ : SmoothPrime J) (Θ : Divisor X)
    (H : ResidualData J Θ (Complement a D))
    (hres : ∀ f ∈ Complement a D, ∃ t : k,
      letI := X.scalars
      f = algebraMap k X.F t ∨ 0 < primeWeight J Θ (f - algebraMap k X.F t)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < ε →
      ∃ w, Perturbed H w s := by
  let := X.scalars
  let A := (algebraMap k X.F).range
  let C := complementRing a D hW
  have hA (f : X.F) (hf : f ∈ A) (Q : Prime W) : 0 ≤ ord Q (a.pull.symm f) := by
    obtain ⟨t,rfl⟩ := hf
    rw [← a.pull_constants,RingEquiv.symm_apply_apply,ord_scalar_zero]
  have hAC : A ≤ C := fun _ h => complement_mem.mpr (fun Q _ => hA _ h Q)
  have hC : (C : Set X.F) ⊆ Localized (Complement a D) A :=
    fun f hf => ⟨1,A.one_mem,one_ne_zero,by rw [one_mul]; exact hf⟩
  have triv (v : X.F → ℝ) (hv : Weight X v) : TrivialOn A v := by
    rintro _ ⟨t,rfl⟩
    exact hv.2.1 t
  have hseq (i) : TrivialOn A (H.sequence i) := by
    obtain ⟨_,_,_,hd,_⟩ := H.scores i
    exact triv _ hd.choose_spec.2.1.1
  have he (f : X.F) (hf : f ∈ C) : AlgebraicResidue A (primeWeight J Θ) f := by
    obtain ⟨t,ht⟩ := hres f hf
    let z : A := ⟨algebraMap k X.F t,t,rfl⟩
    refine ⟨Polynomial.X - Polynomial.C z,Polynomial.X_sub_C_ne_zero z,?_⟩
    rw [Polynomial.eval₂_sub,Polynomial.eval₂_X,Polynomial.eval₂_C]
    exact ht.imp (fun he => sub_eq_zero.mpr he) id
  obtain ⟨ε,hε,h⟩ := perturb_core hp hX hW haff a D J hJ Θ A C hA hAC
    (fun _ h => h) hC H (fun U => compactSublevel hp U.regular U.affine 1) (triv _ (prime_weight hX.normal H.positive)) hseq he
  exact ⟨ε,hε,fun s hs hs' => (h s hs hs').imp (fun _ hh => hh.1)⟩

include alg ch in
-- @proof val:multiplier | 7427 | hard
/-- One denominator clears every iterated Frobenius coordinate projection
on the complement ring, uniformly in the number of iterations. -/
theorem uniformProjectionMultiplier (hp : p.Prime) (hW : IsNormal W.S)
    (haff : IsAffine W.S) (a : Modification X W) (D : Prime W)
    (n : ℕ) (b : Projections X p n) :
    ∃ d : X.F, d ≠ 0 ∧ IsSection (0 : Divisor W) ⊤ 1 (a.pull.symm d) ∧
      ∀ (f : X.F), f ∈ Complement a D → ∀ digits : List (Fin (p^n)),
        d^2 * digits.foldl (fun z i => b.coord i z) f ∈ Complement a D := by
  exact clearingProjection hp hW haff a D b

include alg ch in
-- @proof val:generic | 7484 | research
/-- The residual perturbation on a localization preserves the character kernel
with algebraic residue field and stays trivial on the base function field. -/
theorem genericPerturbation (hp : p.Prime) (hX : Regular X) (hW : IsNormal W.S)
    (haff : IsAffine W.S) (a : Modification X W) (D : Prime W)
    (J : Prime X) (hJ : SmoothPrime J) (Θ : Divisor X)
    (A : Subring X.F) (hA : ∀ f ∈ A, ∀ P : Prime W, 0 ≤ ord P (a.pull.symm f))
    (H : ResidualData J Θ (Localized (Complement a D) A))
    (hbase : TrivialOn A (primeWeight J Θ)) (hseq : ∀ i, TrivialOn A (H.sequence i))
    (hres : ∀ f ∈ Localized (Complement a D) A, AlgebraicResidue A (primeWeight J Θ) f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < ε →
      ∃ w, Perturbed H w s ∧ TrivialOn A w := by
  let B := complementRing a D hW
  have hAB : A ≤ B := fun _ h => complement_mem.mpr (fun P _ => hA _ h P)
  let C := localizeRing B A hAB
  have hC : B ≤ C := fun f hf => ⟨1,A.one_mem,one_ne_zero,by simpa using hf⟩
  exact perturb_core hp hX hW haff a D J hJ Θ A C hA (hAB.trans hC) hC
    (fun _ h => h) H (fun U => compactSublevel hp U.regular U.affine 1) hbase hseq hres

end BCHM.Graphs
end
end
