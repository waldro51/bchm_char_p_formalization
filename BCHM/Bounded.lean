module

public import BCHM.Session1.BoundedImages
import BCHM.Session1.BoundedUltra
import BCHM.Session1.BoundedInvariant
import BCHM.Session1.BoundedResolve
public import BCHM.Session1.BoundedIsolated
public import BCHM.Session1.BoundedFixed
public import BCHM.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import BCHM.Intersection
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Length
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import BCHM.BoundedSteps
public import BCHM.Session1.BoundedEmbedding
public import BCHM.Session1.BoundedProducts
public import BCHM.Session1.BoundedSheaf
public import BCHM.Session1.BoundedTrace
public import BCHM.Types.Bounded
public import BCHM.Session1.BoundedMoving
public import BCHM.Session1.BoundedApproximation

/-!
# First birational degree at a fixed prime

Statements for §5. Hilbert degrees use the leading coefficient of the series of
products. All local orders are taken in the actual local rings, including those
of varieties over imperfect function fields.
-/

@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Topology Classical
universe u

namespace BCHM.Bounded

variable {k : Type u} [Field k] {X Y : Variety k}
attribute [local instance] Variety.scalars

-- @proof bir:serre | 984 | hard
/-- Every sufficiently high anticanonical Weil power on a normal Fano variety
has a nonzero section, and a first positive birational degree exists. -/
theorem anticanonicalNonempty [IsAlgClosed k] {d : ℕ} {ε : ℝ} (K : Divisor X)
    (h : Fano K d ε) :
    (∀ᶠ j : ℕ in atTop, ∃ f ∈ complete (-K) j, f ≠ 0) ∧
    ∃ r, FirstDegree K r := by
  have ha := h.2.2.2.2.2.1
  constructor
  · filter_upwards [ampleDominates h.1 ha 0] with j hj
    obtain ⟨s,hs,hj⟩ := hj
    exact ⟨s,(unroundedSectionTest _ _ _ _ hs).mpr (fun Q _ => hj Q),hs⟩
  · obtain ⟨T,hT⟩ := finiteRationalGenerators X
    have ht : ∀ᶠ n : ℕ in atTop, (T : Set X.F) ⊆ ratios (complete (-K) n) :=
      T.finite_toSet.eventually_all.mpr fun x _ => eventuallyRatio h.1 ha x
    obtain ⟨n,hn,hg⟩ := ((eventually_gt_atTop 0).and ht).exists
    let S := {j : ℕ | 0 < j ∧ BirationalSeries X (complete (-K) j)}
    have hs : S.Nonempty := ⟨n,hn,top_unique (hT ▸ IntermediateField.adjoin.mono k _ _ hg)⟩
    exact ⟨Nat.find hs,Nat.find_spec hs,fun _ ha => Nat.find_min' hs ha⟩

/-! ## Products, jets and moving degrees -/

-- @proof LM | 1131 | research
/-- The moving top degree of the degree m jets at slope 2B is at least
m^d times the volume minus the jet cost and one, for arbitrarily divisible m.
This is the precise approximation input used from Lazarsfeld–Mustaţă. -/
theorem jetMovingDegree [Infinite k] (L : Divisor X) (x : X.S) (d B : ℕ) (v : ℝ)
    (hX : IsNormal X.S) (hpr : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = d) (hdpos : 0 < d)
    (hreg : IsRegularLocalRing (X.S.presheaf.stalk x)) (closed : IsClosed ({x} : Set X.S))
    (rational : IsIso ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x))
    (hL : QCartier L) (hA : AbsoluteAmple L) (hV : Volume L d v)
    (hB : (2 * (B : ℝ)) ^ d < v) (N : ℕ) (hN : 0 < N) :
    ∃ m : ℕ, 0 < m ∧ N ∣ m ∧ Cartier (m • L) ∧
      ∃ D, MovingDegree X (jets L x (2*B) m) d D ∧
        (m : ℝ)^d * (v - (2*(B : ℝ))^d - 1) ≤ D := by
  obtain ⟨a,ha,ha'⟩ := hL
  obtain ⟨b,hb,l,s,he,_⟩ := ((eventually_gt_atTop 0).and
    (Moving.ample_embedding hX hpr (Moving.ample_nsmul hA (N*a) (Nat.mul_pos hN ha))
      (by rw [mul_smul]; exact Generation.cartier_nat ha' N))).exists
  let h := b*(N*a)
  have hh : 0 < h := Nat.mul_pos hb (Nat.mul_pos hN ha)
  rw [← mul_smul] at he
  have hvol : Volume (h • L) d ((h:ℝ)^d*v) := by
    have h' := Loss.growth_scale hV h hh
    have heq (m : ℕ) : complete (h • L) m = complete L (m*h) := by
      rw [← GrowthBound.nsmul_complete,← GrowthBound.nsmul_complete L,mul_smul m h L]
    unfold Volume
    convert h' using 1
    funext n
    rw [heq]
  obtain ⟨c,hc⟩ := exists_nat_gt ((h:ℝ)^d*v)
  obtain ⟨m,hm,happrox⟩ := ((eventually_gt_atTop 0).and
    (Moving.approximation hdpos hh _ v (Loss.growth_scale hV h hh) (2*B) c)).exists
  obtain ⟨D,hD,hlo⟩ := Moving.lower_degree hX hpr hd hdpos closed hreg rational he _
    hvol (2*B) m c hm hc
  refine ⟨m*h,Nat.mul_pos hm hh,dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_right N a) b) m,?_,D,hD,?_⟩
  · rw [mul_smul]; exact Generation.cartier_nat he.1 m
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using happrox D hlo

-- @proof bir:jets | 1046 | research
/-- Above the adjoint separation bound and below the volume root the diagonal
jet base locus has positive local dimension and is proper, provided the first
birational degree exceeds one. -/
theorem jetBaseDimension [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (d r t : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) (K : Divisor X) (h : Fano K d ε)
    (hr : FirstDegree K r) (hr' : 1 < r) (C : Diagonal K r) (v : ℝ)
    (hv : Volume C.L d v) (ht : 2*d+1 < t) (htv : (t : ℝ)^d < v) :
    ∃ (y : C.Y.S) (f : ℕ), 0 < f ∧ f < d ∧
      maximalThrough (stableBase C.L C.x t) C.x y f := by
  have : Infinite X.F := Infinite.of_injective (algebraMap k X.F) (algebraMap k X.F).injective
  have hd' := (Moving.dimension C).trans h.2.2.1
  obtain ⟨a,ha,hc,_⟩ := C.pull
  have hamp := Moving.diagonal_ample C hr.1.1 h.2.1 h.2.2.2.2.2.1
  have hproper := Separation.proper C.normal (Moving.projective C h.2.1) hd' (by omega)
    (Moving.closed C) (Moving.regular hp h.2.2.1 C) (Moving.rational C) ⟨a,ha,hc⟩ hamp hv htv
  refine Separation.maximal hd' ?_ hproper ?_
  · rw [(Moving.closed C).closure_eq]
    exact Set.singleton_subset_iff.mpr (Separation.based C.normal C.L C.x (by omega))
  intro hx
  obtain ⟨z,hz,hjets⟩ := Separation.large_jets hp h.2.2.1 (by omega) ht C hx hr hr'
    (anticanonicalNonempty K h).1
  have hq : Tendsto (fun e : ℕ => p^e) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hp.one_lt
  obtain ⟨e,he,h₁,h₂⟩ := ((eventually_gt_atTop 0).and (hq.eventually hjets)).exists
  obtain ⟨T,hT,hT',hsec⟩ := Separation.anticanonical_trace hp h.1 h.2.2.2.1 e he hr.1.1
  obtain ⟨s,hs⟩ := finiteRationalGenerators X
  have hg := Separation.trace_generates hp s hs z hz e T hT hT' hsec h₁ h₂
  have hle := hr.2 (show 0 < r-1 ∧ BirationalSeries X (complete (-K) (r-1)) from
    ⟨by omega,hg⟩)
  omega

-- @proof bir:orders | 1069 | frontier
/-- For a maximal diagonal component common to the three stabilized slopes,
both high jet spaces vanish along it to order strictly exceeding m times the
indicated slope. The degree against the scaled anticanonical polarization is
bounded in terms of d, f and B alone. -/
theorem jetOrders [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (d r B t f : ℕ) (ε : ℝ) (hε : 0 < ε) (K : Divisor X) (h : Fano K d ε)
    (hr : FirstDegree K r) (C : Diagonal K r) (v : ℝ) (hv : Volume C.L d v)
    (hB : 2*d+1 < B) (ht : 2*B < t) (htv : (t : ℝ)^d < v)
    (hf : 0 < f) (hfd : f < d) (y : C.Y.S)
    (hy : ∀ j ∈ ({B, 2*B, t} : Set ℕ), maximalThrough (stableBase C.L C.x j) C.x y f) :
    (∀ j ∈ ({2*B,t} : Set ℕ), ∀ m : ℕ, 0 < m → Cartier (m • C.L) →
      ∀ s ∈ jets C.L C.x j m, s ≠ 0 →
        Vanishes C.L m s y (⌊(m : ℝ) * jetSlope d B j⌋₊ + 1)) ∧
    ∃ D : ℝ, DegreeAt C.L y f D ∧ D * (jetSlope d B (2*B))^(d-f) ≤ (2*(B : ℝ))^d + 1 := by
  have : Infinite X.F := Infinite.of_injective (algebraMap k X.F) (algebraMap k X.F).injective
  have h₀ := (hy B (by simp)).1
  have h₂ := hy (2*B) (by simp)
  have hn := C.normal
  have horders (j : ℕ) (hj : j ∈ ({2*B,t} : Set ℕ)) (m : ℕ) (hm : 0 < m)
      (hc : Cartier (m • C.L)) (s : C.Y.F) (hs : s ∈ jets C.L C.x j m) (hs' : s ≠ 0) :
      Vanishes C.L m s y (⌊(m : ℝ) * jetSlope d B j⌋₊ + 1) := by
    have hb : B ≤ j := by simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hj; omega
    have hv : 0 ≤ jetSlope d B j := by
      unfold jetSlope
      exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hb)) (by positivity)
    suffices h' : ∀ a : ℕ, a ≤ ⌊(m : ℝ) * jetSlope d B j⌋₊ + 1 →
        Vanishes C.L m s y a from h' _ le_rfl
    intro a ha
    induction a with
    | zero =>
      obtain ⟨U,w,hU,hw,h'⟩ := hc y
      have hs₀ := hs.1
      rw [← GrowthBound.nsmul_complete] at hs₀
      obtain ⟨z,hz⟩ := Pairing.section_germ hn (x := y) ⟨U,hU,hw,h'⟩ hs₀
      exact ⟨w,⟨hw,U,hU,h'⟩,z,by simp,hz⟩
    | succ a ih =>
      by_contra hne
      have ha' : (a:ℝ) ≤ m*jetSlope d B j :=
        (Nat.cast_le.mpr (Nat.le_of_succ_le_succ ha)).trans (Nat.floor_le (by positivity))
      unfold jetSlope at ha'
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at ha'
      have hc' : B*(m+2*a*(2*d+1)) + a ≤ m*j := by
        have h' : (B:ℝ)*(m+2*a*(2*d+1)) + a ≤ m*j := by linarith only [ha']
        exact_mod_cast h'
      obtain ⟨m',hm',hc'',z,hz,hg⟩ := separateComponent hp h hr (by omega) C y B j m a
        h₀.1 hm hc s hs hs' (ih (by omega)) hne hc'
      exact h₀.2.1 (subset_closure (Set.mem_singleton y)) m' hm' hc'' z hz hg
  refine ⟨horders,?_⟩
  have ha := Moving.diagonal_ample C hr.1.1 h.2.1 h.2.2.2.2.2.1
  have hd := (Moving.dimension C).trans h.2.2.1
  have hpr := Moving.projective C h.2.1
  obtain ⟨a,ha',hc,_⟩ := C.pull
  have hai := Moving.ample_embedding hn hpr (Moving.ample_nsmul ha a ha') hc
  obtain ⟨u,hu,l,z,hz,_⟩ := ((eventually_gt_atTop 0).and hai).exists
  rw [← mul_smul] at hz
  obtain ⟨D,hD⟩ := Moving.degreeAt hn h₂.2.1 (Nat.mul_pos hu ha') hz
  refine ⟨D,hD,?_⟩
  have hDn : 0 ≤ D := by
    obtain ⟨w,s,hw,_,_,hg⟩ := hD
    exact nonneg_of_mul_nonneg_right (Loss.growth_nonneg hg) (by positivity)
  obtain ⟨N,hN,hN'⟩ := GraphChange.stable C.L C.x (2*B) ha' hc
  have ht' : (2*(B:ℝ))^d < v :=
    lt_trans (pow_lt_pow_left₀ (by exact_mod_cast ht) (by positivity) (by omega : d ≠ 0)) htv
  obtain ⟨m,hm,hdv,hc,W,hw,hle⟩ := jetMovingDegree C.L C.x d B v hn hpr hd (by omega)
    (Moving.regular hp h.2.2.1 C) (Moving.closed C) (Moving.rational C) ⟨a,ha',hc⟩ ha hv ht' N hN
  have hy' := h₂.1
  rw [(hN' m hm hdv).2] at hy'
  let b := ⌊(m:ℝ) * jetSlope d B (2*B)⌋₊ + 1
  have ho (s : C.Y.F) (hs : s ∈ jets C.L C.x (2*B) m) : Vanishes C.L m s y b := by
    by_cases hne : s = 0
    · obtain ⟨U,w,hU,hw,h'⟩ := hc y
      exact ⟨w,⟨hw,U,hU,h'⟩,0,Ideal.zero_mem _,by simp [hne]⟩
    exact horders _ (by simp) _ hm hc s hs hne
  have hcost := Loss.multiplicity C.L C.x y hpr hn hd h₂.2.1 ha (2*B) m b hm hc
    v W D hv hD hw hy' ho
  have h₁ : 0 ≤ jetSlope d B (2*B) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show B ≤ 2*B by omega))) (by positivity)
  have hb : (m:ℝ)*jetSlope d B (2*B) ≤ b := by
    rw [show b = _ + 1 from rfl,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (m:ℝ)^d)
  calc
    _ = (m:ℝ)^f * D * ((m:ℝ)*jetSlope d B (2*B))^(d-f) := by
      rw [mul_pow,show (m:ℝ)^d = (m:ℝ)^f * (m:ℝ)^(d-f) by rw [← pow_add,Nat.add_sub_of_le hfd.le]]
      ring
    _ ≤ (m:ℝ)^f * D * (b:ℝ)^(d-f) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (by positivity)
    _ ≤ (m:ℝ)^d * v - W := hcost
    _ ≤ _ := by linarith only [hle]

/-! ## Local calculation at the parameter graph -/

variable {A : Type u} [CommRing A] {b : ℕ}

-- @proof bir:trace | 1296 | research
/-- In regular graph parameters, primary jets of slope c and a fixed pole clearer
give a nonzero socle coefficient in the restricted series, with the explicit
degree bound. Multiplication by that coefficient followed by absolute trace
preserves the restricted series in the indicated degrees. -/
theorem graphTrace {p r : ℕ} [CharP k p] [CharP A p] (hp : p.Prime) (hr : 0 < r)
    (w : Fin b → A) (ρ : A →+* k) (R : ℕ → Set A) (c : ℝ) (hc : 0 < c)
    (G : GraphData w ρ R r c) (T : ℕ → k →+ k)
    (ht : ∀ e, TraceCoordinates w ρ R (p^e) (T e)) :
    ∀ᶠ e : ℕ in atTop, let q := p^e
    ∃ (m : ℕ) (P z : A), P ∈ R (m*r) ∧ ρ z ≠ 0 ∧ ρ z ∈ ρ '' R (m*r) ∧
      (m : ℝ) ≤ (b : ℝ)*(q-1 : ℕ)/c + G.l ∧ P - z * topMonomial w q ∈ frobeniusIdeal w q ∧
      ∀ i j : ℕ, i + m*r = q*(j+1)-1 → ∀ u ∈ ρ '' R i, T e (ρ z * u) ∈ ρ '' R j := by
  exact Eventually.of_forall fun e =>
    traceFromProduct hc G (pow_pos hp.pos e) (ht e)

/-! ## Bounds on polynomial presentations -/

-- @proof vdDS | 1374 | research
/-- Uniform polynomial bounds over fields. Minimal primes of ideals given in
bounded presentation have bounded presentations. Nonprime proper ideals have
bounded zero divisor witnesses, and bounded degree elements of the ideal have
bounded degree membership certificates. -/
theorem polynomialBounds (n d : ℕ) :
    ∃ B : ℕ, ∀ (k : Type u) [Field k] (f : Fin d → Poly n k),
      (∀ i, (f i).totalDegree ≤ d) →
      let I := Ideal.span (Set.range f)
      (∀ P ∈ I.minimalPrimes, Equations P B) ∧
      ((I ≠ ⊤ ∧ ¬ I.IsPrime) → ∃ a b : Poly n k, a.totalDegree ≤ B ∧
        b.totalDegree ≤ B ∧ a ∉ I ∧ b ∉ I ∧ a*b ∈ I) ∧
      (∀ g ∈ I, g.totalDegree ≤ d → ∃ h : Fin d → Poly n k,
        (∀ i, (h i).totalDegree ≤ B) ∧ g = ∑ i, f i * h i) := by
  exact Ultra.uniform n d (fun U k _ => Ultra.transfer U k n)

-- @proof bir:regular | 1353 | frontier
/-- Bounded degree integral projective varieties over infinite fields of bounded
p-rank admit regular projective models with bounded embeddings and equations of
their graphs. The inverse image of the marked and nonregular loci has strict
normal crossings. A bounded multiple of the original hyperplane dominates the
new very ample class up to linear equivalence. -/
theorem uniformRegularModels (p b d : ℕ) (hp : p.Prime) :
    ∃ B : ℕ, ∀ (k : Type u) [Field k] [CharP k p] [Infinite k], pRankBound k p b →
    ∀ (X : Variety k) (n l : ℕ) (H : Divisor X) (s : Fin n → X.F) (Z : Fin l → Set X.S),
      IsHProjective X.toSpec → n ≤ d → l ≤ d → EmbeddedDegree H s d →
      (∀ j, MarkedDegree H s (Z j) d ∧ Z j ≠ Set.univ) →
      let bad := (⋃ j, Z j) ∪ {x : X.S | ¬ IsRegularLocalRing (X.S.presheaf.stalk x)}
      ∃ (Y : Variety k) (a : Modification Y X) (m : ℕ) (G M S : Divisor Y)
        (t : Fin m → Y.F) (c : ℕ), IsHProjective Y.toSpec ∧
        m ≤ B ∧ EmbeddedDegree G t B ∧ BoundedGraph a s t B ∧
        (∃ V : X.S.Opens, (V : Set X.S) = badᶜ ∧ IsIso (a.f ∣_ V)) ∧
        (∀ y : Y.S, SNCAt S y) ∧ (∀ E, S E = 0 ∨ S E = 1) ∧
        support S = a.f ⁻¹' bad ∧ RestrictsCartier a.f H M ∧
        0 < c ∧ c ≤ B ∧ ∃ z ∈ complete (c • M - G) 1, z ≠ 0 := by
  obtain ⟨B,hB⟩ := Resolve.uniform.{u} p b d hp
  refine ⟨B,fun k _ _ _ hr X n l H s Z hX hn hl he hm => ?_⟩
  obtain ⟨Y,a,m,G,M,S,t,c,hy,hsize,hdeg,hgraph,hi,hs,hs',hsupp,hM,hc,hc',hz,_⟩ :=
    hB k hr n l hn hl ⟨X,H,s,Z,hX,hn,he,hm⟩
  exact ⟨Y,a,m,G,M,S,t,c,hy,hsize,hdeg,hgraph,hi,hs,hs',hsupp,hM,hc,hc',hz⟩

-- @proof bir:deg | 1173 | frontier
/-- When the gap between the two jet slopes is sufficiently large, the
stabilized component descends as the reduced generic fibre of a rational map.
After extending to the original function field the generic length and the
degree including multiplicity are uniformly bounded. -/
theorem componentDescent (p d B f : ℕ) (hp : p.Prime) (hB : 2*d+1 < B)
    (hf : 0 < f) (hfd : f < d) :
    ∃ D : ℕ, ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X : Variety k)
      (K : Divisor X) (ε : ℝ) (r t : ℕ) (C : Diagonal K r) (v : ℝ) (y : C.Y.S),
      0 < ε → Fano K d ε → FirstDegree K r → Volume C.L d v → 2*B < t →
      (B : ℝ) < jetSlope d B t → (t : ℝ)^d < v →
      (∀ j ∈ ({B, 2*B, t} : Set ℕ), maximalThrough (stableBase C.L C.x j) C.x y f) →
      ∃ (L : IntermediateField k X.F) (S : Variety L) (π : S.S ⟶ X.S)
        (e : X.F ≃+* S.F) (T : Scheme.{u}) (a : T ⟶ S.S) (i : T ⟶ C.Y.S)
        (z : T) (n : ℕ) (w : ℝ),
        topologicalKrullDim S.S = f ∧ IsHProjective S.toSpec ∧
        π ≫ X.toSpec = S.toSpec ≫ Spec.map (CommRingCat.ofHom (algebraMap k L)) ∧
        S.S.fromSpecStalk (genericPoint S.S) ≫ π =
          Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.S.fromSpecStalk (genericPoint X.S) ∧
        (∀ x : L, e x.val = algebraMap L S.F x) ∧
        IsPullback a (i ≫ C.Y.toSpec) S.toSpec (Spec.map (CommRingCat.ofHom L.subtype)) ∧
        i ≫ C.π = a ≫ π ∧ IsClosedImmersion i ∧
        Set.range i = closure ({y} : Set C.Y.S) ∧ i z = y ∧
        Module.length (T.presheaf.stalk z) (T.presheaf.stalk z) = n ∧
        n ≤ D ∧ DegreeAt C.L y f w ∧ (n : ℝ)*w ≤ D := by
  obtain ⟨e,he,hh⟩ := Invariant.exponent hp hB f
  refine ⟨Invariant.bound p d e,?_⟩
  intro k _ _ _ X K ε r t C v y hε h hr hv ht hb htv hy
  obtain ⟨ho,w,hw,hw'⟩ := jetOrders hp d r B t f ε hε K h hr C v hv hB ht htv hf hfd y hy
  obtain ⟨L,S,π,e',T,a,i,z,n,v,_,h'⟩ := Invariant.descent hp (by omega) h hr y
    (hy B (by simp)) (hy t (by simp))
    (fun m hm hc s hs hn => Invariant.order_of_slope hb
      (ho t (by simp) m hm hc s hs hn)) he hw (hh w hw')
  exact ⟨L,S,π,e',T,a,i,z,n,v,h'⟩

/-! ## Trace and degree descent -/

/-- In a rational linear equation the errors of integer test vectors lie in
a discrete subgroup of the reals, after clearing the fixed row denominators. -/
private theorem discreteRow {n : ℕ} (a : Fin n → ℚ) (b : ℚ)
    (l : ℕ → ℕ) (z : ℕ → Fin n → ℤ)
    (h : Tendsto (fun r => (l r : ℝ) * b - ∑ j, (a j : ℝ) * z r j) atTop (𝓝 0)) :
    ∀ᶠ r in atTop, ∑ j, a j * z r j = l r * b := by
  let D := b.den * ∏ j, (a j).den
  have hD : 0 < D := Nat.mul_pos b.den_pos
    (Finset.prod_pos fun j _ => (a j).den_pos)
  have clear (x : ℚ) (hx : x.den ∣ D) : ∃ u : ℤ, (D : ℝ) * (x : ℝ) = u := by
    obtain ⟨m, hm⟩ := hx
    refine ⟨x.num * m, ?_⟩
    rw [hm, Rat.cast_def]
    push_cast
    have hden : (x.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr x.den_pos).ne'
    rw [mul_comm (x.den : ℝ), mul_assoc, mul_div_cancel₀ _ hden, mul_comm]
  obtain ⟨c,hc⟩ := clear b (dvd_mul_right _ _)
  choose u hu using fun j => clear (a j)
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ j)) _)
  have h' := (h.const_mul (D : ℝ)).abs
  simp only [mul_zero, abs_zero] at h'
  filter_upwards [h'.eventually (gt_mem_nhds zero_lt_one)] with r hr
  let e : ℤ := l r * c - ∑ j, u j * z r j
  have he : (D : ℝ) * ((l r : ℝ) * b - ∑ j, (a j : ℝ) * z r j) = e := by
    dsimp [e]
    push_cast
    rw [mul_sub, mul_left_comm, hc, Finset.mul_sum]
    simp only [← mul_assoc, hu]
  change |(D : ℝ) * ((l r : ℝ) * b - ∑ j, (a j : ℝ) * z r j)| < 1 at hr
  rw [he] at hr
  have he0 : e = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hr)
  rw [he0, Int.cast_zero] at he
  have hz := (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (Nat.cast_pos.mpr hD).ne')).symm
  exact_mod_cast hz

-- @proof bir:approx | 1614 | hard
/-- A convergent vector sequence whose limit satisfies a rational linear
system admits a single rational solution whose distance to every late vector,
multiplied by its common denominator, is arbitrarily small. -/
theorem integralApproximation {m n : ℕ} (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ)
    (x : ℕ → Fin n → ℝ) (y : Fin n → ℝ) (h : ∀ j, Tendsto (fun i => x i j) atTop (𝓝 (y j)))
    (he : ∀ i, ∑ j, (A i j : ℝ)*y j = (b i : ℝ)) (δ : ℝ) (hd : 0 < δ) :
    ∃ (l : ℕ) (z : Fin n → ℤ), 0 < l ∧
      (∀ i, ∑ j, A i j * z j = l * b i) ∧
      ∀ᶠ i in atTop, ∀ j, |(l : ℝ) * x i j - z j| < δ := by
  -- Approximate the original coordinates, then use discreteness in each row.
  choose z l hl _ hz using
    fun t : ℕ => Real.exists_pi_nat_abs_mul_sub_lt y (Nat.succ_pos t)
  have err (j : Fin n) : Tendsto (fun t => (l t : ℝ) * y j - z t j) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun t => by
      simpa using (hz t j).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have rows : ∀ᶠ t in atTop, ∀ i, ∑ j, A i j * z t j = l t * b i := by
    apply eventually_all.mpr
    intro i
    apply discreteRow
    have lim := tendsto_finsetSum Finset.univ fun j _ => (err j).const_mul (A i j : ℝ)
    simp only [mul_zero, Finset.sum_const_zero] at lim
    apply lim.congr'
    filter_upwards with t
    rw [← he, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have close : ∀ᶠ t in atTop, ∀ j, |(l t : ℝ) * y j - z t j| < δ :=
    eventually_all.mpr fun j => (err j).abs.eventually (gt_mem_nhds (by simpa using hd))
  obtain ⟨t, ht, hclose⟩ := (rows.and close).exists
  refine ⟨l t, z t, hl t, ht, eventually_all.mpr fun j => ?_⟩
  exact (((h j).const_mul (l t : ℝ)).sub_const (z t j : ℝ)).abs.eventually
    (gt_mem_nhds (hclose j))

-- @proof bir:initial | 1744 | hard
/-- In a regular local ring, multiplying a low order element by the n-th powers
of any subset of the parameters keeps it outside the q-th Frobenius power
when the original order is less than q minus n. -/
theorem localSurvival [IsRegularLocalRing A] {p : ℕ} [CharP A p]
    (hp : p.Prime) (w : Fin b → A) (hd : ringKrullDim A = b)
    (hw : Ideal.span (Set.range w) = IsLocalRing.maximalIdeal A)
    (e n : ℕ) (hn : n < p^e) (S : Finset (Fin b)) (z : A)
    (hz : z ∉ IsLocalRing.maximalIdeal A ^ (p^e-n)) :
    z * (∏ i ∈ S, w i ^ n) ∉ frobeniusIdeal w (p^e) := by
  exact Parameters.survival w hw hd hn S z hz

-- @proof bir:start | 1647 | hard
/-- If a multiplicative series has a nonzero section and is birational in
degree r, then a positive multiple of r contains a free embedding for a
divisor linearly equivalent to the prescribed very ample divisor. -/
theorem startEmbedding (V : ℕ → Set X.F) (r : ℕ) (hr : 0 < r)
    (hg : Multiplicative V) (hb : BirationalSeries X (V r))
    (hne : ∃ s ∈ V r, s ≠ 0)
    (hv : ∀ i, ∀ x ∈ V i, ∀ y ∈ V i, x+y ∈ V i ∧ ∀ a : k, a • x ∈ V i)
    (H : Divisor X) (hh : CanEmbed (complete H 1) H) :
    ∃ (B : ℕ) (J : Divisor X), 0 < B ∧ LinEq J H ∧ CanEmbed (V (B*r)) J :=
  startEmbeddingOfNonzero V r hg hb hne hv H hh

-- @proof bir:products | 1680 | hard
/-- On a normal variety, the section spaces of high powers of an embedding
divisor are contained in the matching graded pieces of any multiplicative
series containing its embedding system. -/
theorem embeddingProducts (V : ℕ → Set X.F) (h : ℕ) (hx : IsNormal X.S)
    (hg : Multiplicative V) (hs : ∀ i, ∀ x ∈ V i, ∀ y ∈ V i, x+y ∈ V i ∧ ∀ a : k, a • x ∈ V i)
    (J : Divisor X) (hemb : CanEmbed (V h) J) :
    ∀ᶠ u : ℕ in atTop, complete J u ⊆ V (u*h) :=
  embeddingProductsNormal V h hx hg hs J hemb

-- @proof bir:sheaf | 1719 | research
/-- If every local cut equation survives modulo the Frobenius power and
the resulting Frobenius module twisted down by H is generated, traces of
global sections of the cut system contain a free embedding of J. -/
theorem traceEmbedding (p e n : ℕ) [CharP k p] (hp : p.Prime)
    (K J H S Z : Divisor X) (hreg : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x))
    (hk : Cartier K) (hj : Cartier J) (hc : Cartier (n • S + Z))
    (he : 0 ≤ n • S + Z) (hh : CanEmbed (complete H 1) H)
    (T : X.F →+ X.F) (ht : PerfectTrace K (p^e) T)
    (hs : ∀ x : X.S, ∃ z : X.S.presheaf.stalk x,
      LocalEquation (n • S + Z) x (algebraMap (X.S.presheaf.stalk x) X.S.functionField z) ∧
      z ∉ Ideal.span {w | ∃ y ∈ IsLocalRing.maximalIdeal (X.S.presheaf.stalk x), w = y^(p^e)})
    (hg : ∀ x : X.S,
      let D := cutTrace K J S Z (p^e) n - (p^e) • H
      let R := X.S.presheaf.stalk x
      ∀ t, LocalEquation D x t → ∀ u : R,
        ∃ (m : ℕ) (a : Fin m → R) (z : Fin m → X.F), (∀ i, z i ∈ complete D 1) ∧
          algebraMap R X.S.functionField u =
            ∑ i, (algebraMap R X.S.functionField (a i))^(p^e) * (t * z i)) :
    CanEmbed (T '' complete (cutTrace K J S Z (p^e) n) 1) J := by
  exact traceEmbeddingFromPairing p e n hp K J H S Z hreg hk hj hc he hh T ht hs hg

/-- The cut inequality is exactly what is needed for division by the
two fixed sections in the rational frame. -/
private theorem divideTraceSection (K D D' S Z F : Divisor X)
    (q m r t u h h' n : ℕ) (hd : q*(h'+1) = m*r + t + u*h + 1)
    {a z : X.F} (hf : Principal F a)
    (hcost : u • D + F - (m*r+t) • K - q • D' ≤ n • S + Z)
    (hz : z ∈ complete (cutTrace K (embeddingDiv K D' h') S Z q n) 1) :
    z/a ∈ complete (embeddingDiv K D h) u := by
  by_cases h0 : z = 0
  · exact Or.inl (by rw [h0,zero_div])
  apply (unroundedSectionTest _ _ _ _ (div_ne_zero h0 hf.1)).mpr
  intro P hP
  have hy := (unroundedSectionTest _ _ _ _ h0).mp hz P hP
  have hdeg := congrArg (fun j : ℕ => (j : ℝ) * K P) hd
  specialize hcost P
  simp only [cutTrace, embeddingDiv, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply,
    Finsupp.smul_apply, zsmul_eq_mul, nsmul_eq_mul, hf.2 P, ord,
    Scheme.ord_div _ h0 hf.1, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Int.cast_sub,
    Int.cast_one, Int.cast_natCast] at hdeg hy hcost ⊢
  linarith only [hdeg,hy,hcost]

/-- The degree descent for normal models. Normality ensures that the
complete Weil systems coincide with the regular section spaces on charts. -/
theorem decreaseDegreeNormal {p h l r : ℕ} [CharP k p] (hp : p.Prime) (hl : 0 < l) (hh : l < h)
    (K D γ : Divisor X) (V : ℕ → Set X.F) (hx : IsNormal X.S)
    (hg : Multiplicative V) (hs : ∀ i, ∀ x ∈ V i, ∀ y ∈ V i, x+y ∈ V i ∧ ∀ a : k, a • x ∈ V i)
    (hemb : CanEmbed (V h) (embeddingDiv K D h))
    (hc : ∀ N : ℕ, ∃ u ≥ N, StepData K D (D - l • γ) V p h (h-l) r u) :
    CanEmbed (V (h-l)) (embeddingDiv K (D - l • γ) (h-l)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (embeddingProducts V h hx hg hs _ hemb)
  obtain ⟨u,hu,e,m,t,n,α,z,T,S,Z,F,hd,_,_,_,hz,hT,hf,hcost,he⟩ := hc N
  obtain ⟨w,s,hs',hsV⟩ := he
  refine ⟨w,s,hs',fun a ha => ?_⟩
  obtain ⟨x,hx,rfl⟩ := hsV ha
  have hy := hN u hu (divideTraceSection K D (D - l • γ) S Z F (p^e) m r t u h (h-l)
    n hd hf hcost hx)
  have hv := hT _ (hg.2 t (u*h) z hz _ hy)
  rwa [← mul_assoc, mul_div_cancel₀ _ hf.1] at hv

-- @proof bir:step | 1658 | research
/-- On a normal variety, trace and cut data for arbitrarily large product
powers give a restricted embedding in degree h minus l, with the marking
reduced by l times the simultaneous rational approximation. -/
theorem decreaseDegree {p h l r : ℕ} [CharP k p] (hp : p.Prime) (hl : 0 < l) (hh : l < h)
    (K D γ : Divisor X) (V : ℕ → Set X.F) (hx : IsNormal X.S)
    (hg : Multiplicative V) (hs : ∀ i, ∀ x ∈ V i, ∀ y ∈ V i, x+y ∈ V i ∧ ∀ a : k, a • x ∈ V i)
    (hemb : CanEmbed (V h) (embeddingDiv K D h))
    (hc : ∀ N : ℕ, ∃ u ≥ N, StepData K D (D - l • γ) V p h (h-l) r u) :
    CanEmbed (V (h-l)) (embeddingDiv K (D - l • γ) (h-l)) :=
  decreaseDegreeNormal hp hl hh K D γ V hx hg hs hemb hc

-- @proof bir:sign | 1644 | standard
/-- If the crepant section inequalities hold for a space containing a free
embedding of the marked divisor, the marking dominates the degree times the
crepant correction at every prime. -/
theorem markingSign (V : Set X.F) (K D Γ : Divisor X) (h : ℕ)
    (hemb : CanEmbed V (embeddingDiv K D h))
    (he : ∀ z ∈ V, z ≠ 0 → ∀ E : Prime X, (h : ℝ) * (K+Γ) E ≤ (ord E z : ℝ)) :
    h • Γ ≤ D :=
  signOfEmbedding V K D Γ h hemb he

-- @proof bir:restriction | 1307 | standard
/-- In the absolute branch the perfect trace in an integral canonical frame
takes anticanonical sections of degree q(j+1)−1 to sections of degree j,
including at primes where the canonical class has nontrivial global index. -/
theorem absoluteTrace (K : Divisor X) (hK : IntegralDiv K) (q : ℕ) (hq : 0 < q) (hx : IsNormal X.S)
    (T : X.F →+ X.F) (ht : PerfectTrace K q T) (j : ℕ) :
    T '' complete (-K) (q*(j+1)-1) ⊆ complete (-K) j :=
  absoluteTraceIntegral K hK q hq hx T ht j

end BCHM.Bounded
end
end

/-! # Reduction to a fixed bound on restricted section ranks -/
@[expose] public noncomputable section
open scoped Classical Topology
open AlgebraicGeometry CategoryTheory Filter Stacks.HProjective
universe u
namespace BCHM.Bounded.Assembly
open Invariant
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k}

def BoundedAt (p d f D : ℕ) (ε η : ℝ) (R : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X : Variety k) (K : Divisor X),
    Fano K d ε → ∀ r, FirstDegree K r → Witness K r d p f D η → r ≤ R

theorem slope_threshold (d B D : ℕ) (hD : 0 < D) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ t in atTop, (B:ℝ) < jetSlope d B t ∧
      (d:ℝ) / (jetSlope d B t / (2*D)) < η := by
  have h : Tendsto (fun t => jetSlope d B t) atTop atTop := by
    apply Tendsto.atTop_div_const (by positivity)
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (a + (B:ℝ)))] with t ht
    exact le_sub_iff_add_le.mpr ht

  filter_upwards [h.eventually (eventually_gt_atTop (B:ℝ)),
    h.eventually (eventually_gt_atTop ((d:ℝ)*(2*D)/η))] with t ht ht'
  have hh : 0 < jetSlope d B t := (Nat.cast_nonneg _).trans_lt ht
  refine ⟨ht,?_⟩
  rw [div_div_eq_mul_div,div_lt_iff₀ hh,mul_comm η]
  exact (div_lt_iff₀ hη).mp ht'

theorem select_jump (p d : ℕ) (hp : p.Prime)
    (η : ℕ → ℕ → ℝ) (hη : ∀ f D, 0 < η f D) :
    ∃ (jump : ℕ → ℕ) (e : ℕ → ℕ → ℕ), (∀ i, 2*i < jump i) ∧
      ∀ i, 2*d+1 < i → ∀ f ≤ d, 0 < e i f ∧
        (∀ w : ℝ, w * (jetSlope d i (2*i))^(d-f) ≤ (2*(i:ℝ))^d + 1 →
          2^f*w ≤ ((p^(e i f):ℕ):ℝ)) ∧
        (i:ℝ) < jetSlope d i (jump i) ∧
        (d:ℝ)/(jetSlope d i (jump i)/(2*(bound p d (e i f):ℝ))) <
          η f (bound p d (e i f)) := by
  have aux (i f : ℕ) : ∃ e : ℕ, 0 < e ∧ (2*d+1 < i → ∀ w : ℝ,
      w * (jetSlope d i (2*i))^(d-f) ≤ (2*(i:ℝ))^d + 1 → 2^f*w ≤ ((p^e:ℕ):ℝ)) := by
    by_cases hi : 2*d+1 < i
    · obtain ⟨e,he,h⟩ := exponent hp hi f
      exact ⟨e,he,fun _ => h⟩
    exact ⟨1,by decide,fun h => (hi h).elim⟩
  choose e he he' using aux
  have aux' (i : ℕ) : ∃ t, 2*i < t ∧ ∀ f ≤ d, (i:ℝ) < jetSlope d i t ∧
      (d:ℝ)/(jetSlope d i t/(2*(bound p d (e i f):ℝ))) < η f (bound p d (e i f)) := by
    have h := (Set.finite_Iic d).eventually_all.mpr (fun f _ => slope_threshold d i
      (bound p d (e i f)) (by unfold bound;have := hp.pos;positivity) _ (hη f (bound p d (e i f))))
    exact ((eventually_gt_atTop (2*i)).and h).exists
  choose j hj hj' using aux'
  exact ⟨j,e,hj,fun i hi f hf => ⟨he i f,he' i f hi,hj' i f hf⟩⟩

theorem positive_dimension [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (d r t : ℕ) (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) (K : Divisor X) (h : Fano K d ε)
    (hr : FirstDegree K r) (hr' : 1 < r) (C : Diagonal K r) (v : ℝ)
    (hv : Volume C.L d v) (ht : 2*d+1 < t) (htv : (t : ℝ)^d < v) :
    ∃ (y : C.Y.S) (f : ℕ), 0 < f ∧ f < d ∧
      maximalThrough (stableBase C.L C.x t) C.x y f := by
  have : Infinite X.F := Infinite.of_injective (algebraMap k X.F) (algebraMap k X.F).injective
  have hd' := (Moving.dimension C).trans h.2.2.1
  obtain ⟨a,ha,hc,_⟩ := C.pull
  have hamp := Moving.diagonal_ample C hr.1.1 h.2.1 h.2.2.2.2.2.1
  have hproper := Separation.proper C.normal (Moving.projective C h.2.1) hd' (by omega)
    (Moving.closed C) (Moving.regular hp h.2.2.1 C) (Moving.rational C) ⟨a,ha,hc⟩ hamp hv htv
  refine Separation.maximal hd' ?_ hproper ?_
  · rw [(Moving.closed C).closure_eq]
    exact Set.singleton_subset_iff.mpr (Separation.based C.normal C.L C.x (by omega))
  intro hx
  obtain ⟨z,hz,hjets⟩ := Separation.large_jets hp h.2.2.1 (by omega) ht C hx hr hr'
    (anticanonicalNonempty K h).1
  have hq : Tendsto (fun e : ℕ => p^e) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hp.one_lt
  obtain ⟨e,he,h₁,h₂⟩ := ((eventually_gt_atTop 0).and (hq.eventually hjets)).exists
  obtain ⟨T,hT,hT',hsec⟩ := Separation.anticanonical_trace hp h.1 h.2.2.2.1 e he hr.1.1
  obtain ⟨s,hs⟩ := finiteRationalGenerators X
  have hg := Separation.trace_generates hp s hs z hz e T hT hT' hsec h₁ h₂
  have hle := hr.2 (show 0 < r-1 ∧ BirationalSeries X (complete (-K) (r-1)) from
    ⟨by omega,hg⟩)
  omega

set_option maxHeartbeats 1200000 in
theorem reduction (p d : ℕ) (hp : p.Prime) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε)
    (hb : ∀ f D, 0 < f → f ≤ d → ∃ (η : ℝ) (R : ℕ), 0 < η ∧ BoundedAt.{u} p d f D ε η R) :
    ∃ R : ℕ, ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
      (X : Variety k) (K : Divisor X), Fano K d ε →
        ∃ r : ℕ, FirstDegree K r ∧ r ≤ R := by
  have haux (f D : ℕ) : ∃ (η : ℝ) (R : ℕ), 0 < η ∧
      (0 < f → f ≤ d → BoundedAt.{u} p d f D ε η R) := by
    by_cases h : 0 < f ∧ f ≤ d
    · obtain ⟨η,R,hη,hR⟩ := hb f D h.1 h.2
      exact ⟨η,R,hη,fun _ _ => hR⟩
    exact ⟨1,1,by norm_num,fun a b => (h ⟨a,b⟩).elim⟩
  choose η R hη hR using haux
  obtain ⟨jump,e,hj,he⟩ := select_jump p d hp η hη
  obtain ⟨N,hN⟩ := threshold.{u} d jump hj
  let U := fun i : Fin (N+1) × Fin (d+1) =>
    R i.2.val (bound p d (e i.1.val i.2.val))
  obtain ⟨a,ha⟩ := exists_nat_gt (2^d * (N:ℝ)^d)
  let D := bound p d (a+1)
  have hD : 0 < D := by unfold D bound;have := hp.pos;positivity
  refine ⟨1+R d D+Finset.univ.sup U,fun k _ _ _ X K h => ?_⟩
  obtain ⟨r,hr⟩ := (anticanonicalNonempty K h).2
  refine ⟨r,hr,?_⟩
  by_cases hr' : 1 < r
  case neg => omega
  obtain ⟨C,v,hv⟩ := diagonal h hr
  have hdim := (Moving.dimension C).trans h.2.2.1
  by_cases hv' : (N:ℝ)^d < v
  · have hsel := hN X.F C.Y C.L C.x hdim (fun j hj hle =>
      positive_dimension hp d r j hd ε hε K h hr hr' C v hv hj
        ((pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hle) d).trans_lt hv'))
    obtain ⟨B,hB,hj',y,f,hf,hfd,hy⟩ := hsel
    obtain ⟨he₁,he₂,he₃,he₄⟩ := he B hB f hfd.le
    obtain ⟨ho,w,hw,hw'⟩ := jetOrders hp d r B (jump B) f ε hε K h hr C v hv hB (hj _)
      ((pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hj') d).trans_lt hv') hf hfd y hy
    have hvan := ho (jump B) (by simp)
    obtain ⟨W⟩ := witness hp hd h hr y (hy B (by simp)) (hy (jump B) (by simp))
      (fun m hm hc s hs hn => order_of_slope he₃ (hvan m hm hc s hs hn))
      he₁ hw (he₂ w hw') hfd.le _ _ ((Nat.cast_nonneg _).trans_lt he₃) he₄ hvan
    have hle := hR _ _ hf hfd.le k X K h r hr W
    let i : Fin (N+1) × Fin (d+1) := (⟨B,by have := hj B;omega⟩,⟨f,by omega⟩)
    exact hle.trans ((Finset.le_sup (f := U) (Finset.mem_univ i)).trans (Nat.le_add_left _ _))
  obtain ⟨q,hq,hc,_⟩ := C.pull
  have hamp := Moving.diagonal_ample C hr.1.1 h.2.1 h.2.2.2.2.2.1
  obtain ⟨B,w,hw,hdegree,hB⟩ := full_component C.normal (Moving.projective C h.2.1) hdim hd
    C.x hv hamp ⟨q,hq,hc⟩
  obtain ⟨t,ht,hc,hη'⟩ := ((eventually_ge_atTop B).and
    (slope_threshold d B D hD (η d D) (hη d D))).exists
  have hlead : 2^d*w ≤ ((p^(a+1):ℕ):ℝ) := by
    have hl : a ≤ p^(a+1) := (Nat.lt_two_pow_self).le.trans
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ a)).trans
        (Nat.pow_le_pow_left hp.two_le _))
    exact (mul_le_mul_of_nonneg_left (hw.trans (le_of_not_gt hv')) (by positivity)).trans
      (ha.le.trans (Nat.cast_le.mpr hl))
  obtain ⟨W⟩ := witness hp hd h hr _ (hB B le_rfl).1 (hB t ht).1
    (fun m hm _ z hz hn => (hn ((hB t ht).2 m hm z hz)).elim) (Nat.succ_pos a)
    hdegree hlead le_rfl _ _ ((Nat.cast_nonneg _).trans_lt hc) hη'
    (fun m hm _ z hz hn => (hn ((hB t ht).2 m hm z hz)).elim)
  have := hR d D hd le_rfl k X K h r hr W
  omega

end BCHM.Bounded.Assembly
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Topology Classical
universe u
namespace BCHM.Bounded
variable {k : Type u} [Field k] {X Y : Variety k}
attribute [local instance] Variety.scalars
/-- A direct finite descent. At a minimal degree the section-error
inequality ensures there is room for one more step if the proposed
uniform bound fails. The trace power can vary from step to step. -/
theorem boundOfDescent {p f l r : ℕ} [CharP k p] (hp : p.Prime)
    (F : DescentFrame X p f) (V : ℕ → Set X.F)
    (Γ γ A : Divisor X) (C η : ℝ) (hc : 0 < C)
    (hr : 0 < r) (hl : 0 < l) (hη : 0 < η)
    (hs : 4*C*η ≤ 1) (hd : 2*C*η < F.δ)
    (hg : Multiplicative V) (hb : BirationalSeries X (V r)) (hne : ∃ s ∈ V r, s ≠ 0)
    (hv : ∀ i, ∀ x ∈ V i, ∀ y ∈ V i, x+y ∈ V i ∧ ∀ a : k, a • x ∈ V i)
    (hV : ControlledSeries F V Γ r C) (ht : TraceSupply F V r η)
    (hm : Γ ≤ (1-(F.ε : ℝ)) • F.S) (ha : l • (γ-Γ) ≤ ((F.ε : ℝ)/8) • F.S)
    (he : CanEmbed (complete A 1) A)
    (hA : ∀ J : Divisor X, LinEq J A → ∀ i : ℕ,
      Cartier (J + i • (l • (F.K + γ))) ∧ VanishingSlopes F (J + i • (l • (F.K + γ)))) :
    (r : ℝ) ≤ 2*C*l := by
  obtain ⟨B,J,_,hJ,hJ'⟩ := startEmbedding V r hr hg hb hne hv A he
  let U := {h : ℕ | ∃ D : Divisor X, CanEmbed (V h) (embeddingDiv F.K D h) ∧
    ∃ i : ℕ, embeddingDiv F.K D h = J + i • (l • (F.K+γ))}
  have hu : U.Nonempty := by
    let D := -((B*r) • F.K) - J
    have heq : embeddingDiv F.K D (B*r) = J := by unfold embeddingDiv D; abel
    exact ⟨B*r,D,heq.symm ▸ hJ',0,by rw [heq,zero_smul,add_zero]⟩
  let h := Nat.find hu
  obtain ⟨D,hD,i,hi⟩ := Nat.find_spec hu
  have hx : IsNormal X.S := Pairing.normal fun x => (F.snc x).1
  have h1 : (r : ℝ) ≤ C*h := excludeLastDegree F V Γ D C hr hV hD
  by_contra! h2
  have h3 : 2 * (l : ℝ) < h := (mul_lt_mul_iff_right₀ hc).mp
    (by linarith only [h1,h2])
  have hh : l < h := by exact_mod_cast (show (l : ℝ) < h by linarith)
  have h4 : 2 * η * r ≤ ((h-l : ℕ) : ℝ) := by
    rw [Nat.cast_sub hh.le]
    apply (mul_le_mul_iff_right₀ hc).mp
    have h5 := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) r)
    linarith only [h1,h2,h5]
  have heq : embeddingDiv F.K (D-l • γ) (h-l) = J + (i+1) • (l • (F.K+γ)) := by
    rw [succ_nsmul,← add_assoc,← hi]
    change -((h-l) • F.K) - (D-l • γ) = -(h • F.K) - D + l • (F.K+γ)
    have he' : (h-l) • F.K = h • F.K - l • F.K := eq_sub_iff_add_eq.mpr
      (by rw [← add_smul,Nat.sub_add_cancel hh.le])
    rw [he',smul_add]
    abel
  have hstep := hA J hJ (i+1)
  rw [← heq] at hstep
  have hcan := decreaseDegree hp hl hh F.K D γ V hx hg hv hD
    (constructStep hp F V Γ γ D C η hc hr hl hh hη h4 hd hV ht hm ha hD hstep.1 hstep.2)
  exact (not_lt.mpr (Nat.find_min' hu (show h-l ∈ U from ⟨_,hcan,i+1,heq⟩)))
    (Nat.sub_lt (hl.trans hh) hl)



end BCHM.Bounded
end

/-! Two regular models and the descent on the second one. The first
model bounds the discrepancy support. Only after that support has been
marked and resolved do we select a rounding denominator. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
open BCHM.Comparison
attribute [local instance] Variety.scalars
variable {p d f D r B N : ℕ} {ε C : ℝ}

private theorem finish {k : Type u} [Field k] [IsAlgClosed k] [CharP k p]
    {X : Variety k} (hp : p.Prime) (hd : 0 < d)
    {K : Frame X d} (h : Fano K.K d ε) (hr : FirstDegree K.K r)
    (hc : 0 < C) (hb : (B:ℝ) ≤ C) (m : Margins ε C)
    (W : Witness K.K r d p (f+1) D m.η)
    (A : RegularImage (restricted_system W.base hr W.member W.nz) B)
    (Z : ImageData K hr W A C N) (T : Divisor A.X)
    (ht : ∀ x, SNCAt T x) (ht' : ∀ Q, T Q = 0 ∨ T Q = 1)
    (hzero : ∀ Q, T Q = 0 → (Z.U-Z.M) Q = 0)
    (hU : ∀ Q, ε ≤ 1 + Z.M Q - Z.U Q)
    (l : ℕ) (γ : Divisor A.X) (hl : 0 < l)
    (he : ∀ Q, |(l • (γ-(Z.U-Z.M))) Q| ≤
      if Q ∈ (Z.U-Z.M).support then (m.e:ℝ)/8 else 0)
    (hs : PreservesAmple (l • (Z.M+γ))) : (r:ℝ) ≤ 2*C*l := by
  have : CharP W.base p := CharP.of_ringHom_of_ne_zero (algebraMap k W.base) p hp.ne_zero
  obtain ⟨F,hK,hS,hε,hδ,hV,htr⟩ := Z.prepare hp h m T ht ht' hb
  obtain ⟨hm,ha⟩ := margin_rows Z T ht' hzero hU m he
  rw [← hK] at hs
  obtain ⟨J,hJ,hJ'⟩ := slope_embedding F _ hs
  have hb' : ∀ c : k, ∃ u : W.base,
      A.e.toRingEquiv (algebraMap k X.F c) = algebraMap W.base A.X.F u := by
    intro c
    refine ⟨algebraMap k W.base c,?_⟩
    rw [IsScalarTower.algebraMap_apply k W.base X.F]
    exact A.e.commutes _
  refine boundOfDescent hp F _ (Z.U-Z.M) γ J C m.η hc hr.1.1 hl m.positive
    m.error (by rw [hδ];exact m.loss) (restricted_multiplicative _ _)
    (restricted_birational _ _ hb' hr) (restricted_nonzero _ _ hd h hr)
    (restricted_linear _ _) hV htr ?_ ?_ hJ hJ'
  · rwa [hε,hS]
  rwa [hε,hS]

set_option maxHeartbeats 2400000 in
theorem fixed_bound (p d f D : ℕ) (hp : p.Prime) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (η : ℝ) (R : ℕ), 0 < η ∧ BoundedAt.{u} p d (f+1) D ε η R := by
  obtain ⟨B,hB⟩ := regular_image.{u} p d (f+1) D hp
  obtain ⟨C,N,_,_,hm,ht,hn⟩ := image_bounds.{u} p d f D B hp ε hε
  obtain ⟨B',hB'⟩ := second_image.{u} p d f B N hp
  obtain ⟨C',N',hc,hb,hm',ht',hn'⟩ := image_bounds.{u} p d f D B' hp ε hε
  obtain ⟨m⟩ := margins hε hc
  have he : 0 < (m.e:ℝ) := by exact_mod_cast m.margin.1
  have hc' : 0 < C'+N' := by positivity
  obtain ⟨b,hb'⟩ := uniform_round.{u} p f N' hp (C'+N') ((m.e:ℝ)/8) hc' (by positivity)
  obtain ⟨R,hR⟩ := exists_nat_gt (2*C'*(b:ℝ))
  refine ⟨m.η,max b R,m.positive,fun k _ _ _ X K h r hr W => ?_⟩
  by_cases hsmall : r ≤ b
  · exact le_max_of_le_left hsmall
  obtain ⟨K₀,rfl,⟨S⟩⟩ := separating hp hd h hr
  have : CharP W.base p := CharP.of_ringHom_of_ne_zero (algebraMap k W.base) p hp.ne_zero
  have : Infinite W.base := Infinite.of_injective _ (algebraMap k W.base).injective
  have : Algebra.EssFiniteType k W.base := IntermediateField.essFiniteType_iff.mpr W.field.1
  have : CharP X.F p := CharP.of_ringHom_of_ne_zero (algebraMap k X.F) p hp.ne_zero
  let V := restricted_system W.base hr W.member W.nz
  obtain ⟨A⟩ := hB W.base X.F W.rank W.bound W.finite V W.dimension W.series
  obtain ⟨Z,_⟩ := image_data hp K₀ h hε hr W S A hm ht hn
  obtain ⟨Y,T,hT⟩ := hB' W.base X.F W.rank W.bound W.finite V A Z.I (Z.U-Z.M) Z.card Z.primes
  obtain ⟨Z',hU⟩ := image_data hp K₀ h hε hr W S Y hm' ht' hn'
  have htr (e : ℕ) (_ : 0 < e) : ∃ U, PerfectTrace Z'.M (p^e) U := by
    obtain ⟨_,U,_,_,hu,_⟩ := Z'.frame.traces hp h.1 K₀ Y.regular e
    exact ⟨U,hu⟩
  obtain ⟨z,hz⟩ := Z'.member
  have ha := mobile_member h Y.regular Z'.shown hz
  have hc'' : C' ≤ C'+N' := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hG := geom_upper (Pairing.normal Y.regular) Y.projective Z'.I Y.embedded
  obtain ⟨l,γ,hl,hl',he',hs⟩ :=
    hb' W.base Y.X Z'.I Y.n r Y.H Z'.M (Z'.U-Z'.M) Z'.P Y.s Y.regular Y.projective
      Y.embedded.1 Z'.canon htr (lt_of_not_ge hsmall) Z'.positive ha
      (hG.trans (hb.trans hc'')) (Z'.cost.trans hc'') (Z'.bound.trans hc'')
      ⟨z,by rw [add_sub_cancel];exact hz⟩ Z'.card (fun Q hQ =>
        (Z'.primes Q hQ).trans (le_add_of_nonneg_left hc.le))
  have hle := finish hp hd h hr hc hb m W Y Z' T hT.1 hT.2.1
    (clean_transfer h Z Z' T hT) hU l γ hl he' hs
  apply le_max_of_le_right
  exact_mod_cast hle.trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl')
    (show 0 ≤ 2*C' by positivity)).trans hR.le)

end BCHM.Bounded.Assembly
end

@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Topology Classical
universe u

namespace BCHM.Bounded

variable {k : Type u} [Field k] {X Y : Variety k}
attribute [local instance] Variety.scalars

-- @proof bir:main | 939 | frontier
/-- For fixed positive dimension, characteristic and positive bare discrepancy margin,
one of the first R complete anticanonical Weil systems is birational. The same R
works over every algebraically closed field of the given characteristic. -/
theorem firstBirationalDegree (p d : ℕ) (hp : p.Prime) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
      (X : Variety k) (K : Divisor X), Fano K d ε →
        ∃ r : ℕ, FirstDegree K r ∧ r ≤ R := by

  apply Assembly.reduction p d hp hd ε hε
  intro f D hf _
  cases f with
  | zero => exact ((lt_irrefl 0) hf).elim
  | succ f => exact Assembly.fixed_bound p d f D hp hd ε hε

end BCHM.Bounded
end
end
