module

public import BCHM.Session4.InductionBound
public import BCHM.Quotient
public import BCHM.Bridge
public import BCHM.Adjunction
public import BCHM.DropBase
public import BCHM.FibreSeparation
public import BCHM.Session5.MovWitness
public import BCHM.FixedParts
public import BCHM.LimitSteps
public import BCHM.Moving
public import BCHM.Session5.MovLate
public import BCHM.Session5.MovLimit
public import BCHM.NumericalDescent
public import BCHM.Session5.DescentAssembly
public import BCHM.Session5.IdealComparison
public import BCHM.Session5.PartsComparison
public import BCHM.Types.Nonvanishing
public import BCHM.Session5.Ample
import BCHM.Session2.DilutionRegular
public import BCHM.Session5.MovDegrees
public import BCHM.Session5.MovEffective
public import BCHM.Session5.MovCost
public import BCHM.Session5.ProperGraph
public import BCHM.Session5.Sequence
public import BCHM.Session5.DropAssembly
public import BCHM.Session5.CompactReduction
public import BCHM.Session5.Late
public import BCHM.Session5.Traces
public import BCHM.Session5.NullLimit
import BCHM.Session5.PsefCharts
import BCHM.Session5.FiniteNull
import BCHM.Session1.BBVeryAmple
import BCHM.Session4.FibreDimensions
import Mathlib.Tactic.Abel
public import BCHM.Session5.Tilt
public import BCHM.Session5.UniformOrder
public import BCHM.Session5.PayForError
import BCHM.Effective
import BCHM.BasePointFree

/-!
# Nonvanishing via the limiting movable class

Continuation of §22. The descent calculation over the generic field weights
degrees of closed points by residue degree. The fixed-part estimates compare
actual pullbacks of divisors, including at exceptional primes.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Topology Classical
universe u
namespace BCHM.NV

variable {k : Type u} [Field k] {X Y U W V Z : Variety k}
attribute [local instance] Variety.scalars

/-! ## Numerical descent over the generic field -/

-- @proof nv:lem:descent | 11324 | frontier
/-- For a contraction of regular projective models one can fix a birational
diagram on which every closed movable class trivial over the generic base
descends numerically via its fibre average, up to subtracting an effective
divisor exceptional on the old source and over codimension at least two on
the new base. The average is itself closed movable. -/
theorem numericalDescent {p b r : ℕ} [CharP k p] [Infinite k] (hp : p.Prime)
    (hb : ∃ z : Fin (p^b) → k, ∀ t : k, ∃ a : Fin (p^b) → k, t = ∑ i, a i ^ p * z i)
    (f : X.S ⟶ Z.S) (hf : Contraction f) (hx : Regular X) (hz : Regular Z)
    (hpx : IsHProjective X.toSpec) (hpz : IsHProjective Z.toSpec)
    (hr : 0 < r) (hd : topologicalKrullDim X.S = topologicalKrullDim Z.S + r) :
    ∃ (W V : Variety k) (a : Modification W X) (b : Modification V Z) (g : W.S ⟶ V.S),
      Regular W ∧ Regular V ∧ Contraction g ∧ g ≫ b.f = a.f ≫ f ∧
      ∀ P H : Divisor W, ClosedMovable P → TrivialOnOpen g P → VeryAmple H →
        ∃ (B : Divisor V) (E L : Divisor W), ClosedMovable B ∧ FibreAverage g r P H B ∧
          Restricts g B L ∧ FieldTrivial (P - (L-E)) ∧ 0 ≤ E ∧
          ∀ F ∈ E.support, Exceptional a F ∧ 2 ≤ Order.coheight (g F.val) := by
  obtain ⟨D⟩ := prepareDescent hp hb f hf hx hz hpx hpz
  exact ⟨D.W,D.V,D.old,D.base,D.g,D.regW,D.regV,D.contraction,D.comm,
    descendAverage D hx r hr hd⟩

/-! ## Uniform comparison of base ideals -/

-- @proof nv:lem:grob | 11547 | research
/-- A single effective multiple of the base polarization controls the base ideals
for every Cartier twist on the base and every sufficiently large multiple of
the source polarization, without a separability hypothesis. -/
theorem baseIdealComparison (f : W.S ⟶ V.S) (ζ : V.S ⟶ U.S) (hu : IsAffine U.S)
    (hf : ProjectiveOver f) (hz : ProjectiveOver ζ) (hs : Function.Surjective f)
    (hw : IsNormal W.S) (hv : IsNormal V.S)
    (A : Divisor W) (H : Divisor V) (ha : VeryAmple A) (hh : VeryAmple H) :
    ∃ (c d₀ : ℕ) (G : Divisor V), 0 < c ∧ Cartier G ∧ 0 ≤ G ∧ LinEq G (c • H) ∧
      IdealComparison f A G d₀ := by
  obtain ⟨c,d₀,G,hc,hg,hp,he,h⟩ := twistedExpansion f ζ hu hf hz hs hw hv A H ha hh
  exact ⟨c,d₀,G,hc,hg,hp,he,compareFromExpansion hs hw hv h⟩

-- The comparison of parts is in Session5.PartsComparison. The moving
-- argument uses the single-place tilt in Session5.Tilt.

/-! ## The single-place comparison -/

-- @proof nv:eq:order | 10995 | hard
/-- On a common local contraction with a rational Cartier divisor supported
exactly on the reduced special fibre, a fixed multiple controls the order of
the point on every parametrized curve upstairs. The multiplier is independent
of the choice of further model. -/
theorem uniformOrder [IsAlgClosed k] (f : W.S ⟶ Z.S) (hf : ProjectiveOver f)
    (hw : IsNormal W.S) (z : Z.S) (hz : IsClosed ({z} : Set Z.S))
    (T : Divisor W) (ht : QCartier T) (he : 0 ≤ T) (hb : support T = f ⁻¹' {z}) :
    ∃ e : ℕ, 0 < e ∧ ∀ (Y : Variety k) (a : Y.S ⟶ W.S), IsNormal Y.S →
      ProjectiveOver a → Function.Surjective a → ∀ S : Divisor Y, ProperRestriction a T S →
      ∀ (C : Curve Y) (D : Curve Z) (h : C.T.S ≅ D.T.S),
        C.f ≫ a ≫ f = h.hom ≫ D.f → ∀ m, pointOrder D z m → (m : ℝ) ≤ e * degree C S := by
  exact boundPointOrder f hw z hz T ht he hb

-- @proof nv:eq:compare | 11021 | hard
/-- On the comparison graph an effective difference missing the chosen
fibre bounds the old moving degree by the new degree plus the scaled H degree
on every curve meeting the fibre. -/
theorem compareAlongFibre [IsAlgClosed k] (f : W.S ⟶ Z.S) (z : Z.S)
    (Pt Ps H : Divisor W) (s t : ℝ) (hw : IsNormal W.S)
    (hp : RCartier Pt) (hq : RCartier Ps) (hh : RCartier H)
    (he : Pt ≤ Ps + (t-s) • H)
    (ho : Disjoint (support (Ps + (t-s) • H - Pt)) (f ⁻¹' {z}))
    (C : Curve W) (hc : ∃ y, f (C.f y) = z) :
    degree C Pt ≤ degree C Ps + (t-s) * degree C H := by
  obtain ⟨y,hy⟩ := hc
  let D := Ps + (t-s) • H
  have hd := Session1.realAdd hq (Session1.realSmul hh (t-s))
  have hclosed : IsClosed (support (D-Pt)) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  let O : W.S.Opens := ⟨(support (D-Pt))ᶜ,hclosed.isOpen_compl⟩
  have hm : C.f y ∈ O := fun h => Set.disjoint_left.mp ho h hy
  have hη := ((genericPoint_specializes y).map C.f.continuous).mem_open O.isOpen hm
  have h := degreeOffOpen hw C (Session1.realSub hd hp) (sub_nonneg.mpr he) O hη
    (fun P hP => by
      by_contra hn
      exact hP (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hn,
        subset_closure (Set.mem_singleton _)⟩))
  have e : degree C (D-Pt) = degree C D - degree C Pt := by
    simpa [sub_eq_add_neg] using linearDegree hw C D Pt (-1) hd hp
  rw [e,sub_nonneg] at h
  exact h.trans_eq (linearDegree hw C Ps H (t-s) hq hh)

/-! ## Limit of the movable traces -/

variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

-- @proof nv:eq:desc | 11842 | frontier
/-- After modifying the null quotient and resolving the source, the limiting
movable part is numerically a pullback minus an effective exceptional divisor
over a dense open of the original base. -/
theorem descendLimit [IsAlgClosed k] [Uncountable k] {p : ℕ} [CharP k p] [InductionBound.{u} p]
    (hp : p.Prime) (hr : InScope p X) (hπ : Function.Surjective π)
    (P : LimitProblem π ζ) (S : MovingSequence P)
    (Q : MapGraph π) (hq : NullQuotient S.total Q) :
    ∃ (Y V : Variety k) (a : Modification Y X) (b : Modification V Q.Y) (g : Y.S ⟶ V.S)
      (L : LimitingPart S a) (T : Divisor V) (E D : Divisor Y),
      Regular Y ∧ Regular V ∧ Contraction g ∧ Resolves Q a (g ≫ b.f) ∧
      0 ≤ E ∧ (∀ F ∈ E.support, Exceptional a F) ∧ RCartier T ∧
      ProperRestriction g T D ∧ TrivialOnOpen (a.f ≫ π) (L.D - L.limit - (D-E)) := by
  obtain ⟨D⟩ := descendFreeLimit hp hr hπ P S Q hq
  refine ⟨D.W,D.V,D.a,D.b,D.g,D.L,D.B,D.E,D.N,D.regW,D.regV,D.contraction,D.resolves,D.eff,
    D.exceptional,D.closed.1,D.pull,⊤,top_ne_bot,fun C hv _ => ?_⟩
  have hn := normalOfRegular D.regW
  have hm := D.correction
  rw [NumEq,sub_zero] at hm
  let R := D.L.D - D.L.limit - (D.N-D.E)
  have hR := Dilution.realCartierOnRegular hn D.regW R
  have hz' := zeroOnDegree hn C (D.num.2 C)
  rw [show D.L.D-D.L.limit+D.M-(D.N-D.E) = R+D.M by unfold R; abel] at hz'
  apply zeroOnOfDegree hn C hR
  simpa only [one_smul,one_mul,hm.2 C hv,add_zero,hz'] using
    (linearDegree hn C R D.M 1 hR hm.1).symm

/-! ## Separation of very general fibres -/

-- @proof nv:separate | 11890 | research
/-- For polarizations dominating t times a fixed very ample class on their
graphs, positive limiting lower degree on every curve through a very general
point allows any prescribed Seshadri bound at arbitrarily small total cost. -/
theorem smallCost [IsAlgClosed k] [Uncountable k] (hf : ProjectiveOver π)
    (hx : IsNormal X.S) (A : Divisor X) (ha : VeryAmple A)
    (G : ℕ → Polarized π) (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0))
    (htp : ∀ i, 0 < t i) (htq : ∀ i, ∃ q : ℚ, t i = q)
    (hdom : ∀ i, ∃ L H : Divisor (G i).W, Restricts (G i).b (G i).L L ∧
      PullsTo (G i).a A H ∧ Nef ((G i).a.f ≫ π) (L - t i • H))
    (hpos : VeryGeneral X fun x => ∀ C : Curve X, C.Vertical π → Meets C x →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∃ d, GraphDegree (G i) C d ∧ δ ≤ d)
    (R ε : ℝ) (hr : 0 < R) (he : 0 < ε) :
    ∃ (n : ℕ) (i : Fin n → ℕ) (m : Fin n → ℚ), (∀ j, 0 < m j) ∧
      ∑ j, (m j : ℝ) * t (i j) < ε ∧
      VeryGeneral X (fun x => ∀ C : Curve X, C.Vertical π → Meets C x →
        ∀ r : ℕ, pointOrder C x r → ∃ d : Fin n → ℝ, (∀ j, GraphDegree (G (i j)) C (d j)) ∧
          R*r < ∑ j, (m j : ℝ) * d j) := by
  exact MovingJet.smallCost hf hx A ha G t ht htp htq hdom hpos R ε hr he

-- @proof nv:eq:uniform | 11928 | standard
/-- Summing the fixed-part comparisons with total perturbation cost below ε
bounds the combined divisor by the free contribution plus the common late
error and ε times the fixed allowance, on each dominating graph. -/
theorem uniformComparison {n : ℕ} (m t : Fin n → ℝ) (ε : ℝ)
    (hm : ∀ i, 0 < m i) (ht : ∀ i, 0 < t i) (hc : ∑ i, m i * t i < ε)
    (F E : Fin n → Divisor W) (J N D G A : Divisor W)
    (hg : 0 ≤ G) (he : ∀ i, E i ≤ A)
    (hb : ∀ i, F i + N ≤ D + E i + t i • G) :
    (∑ i, m i) • (N-D) + (J + ∑ i, m i • F i) ≤ J + (∑ i, m i) • A + ε • G := by
  have h (i : Fin n) : m i • (N-D) + m i • F i ≤ m i • A + (m i * t i) • G := by
    rw [← smul_add, mul_smul, ← smul_add]
    apply smul_le_smul_of_nonneg_left _ (hm i).le
    rw [sub_add_eq_add_sub, add_comm N, sub_le_iff_le_add, add_comm _ D, ← add_assoc]
    exact (hb i).trans (add_le_add_left (add_le_add_right (he i) D) _)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul,
    ← Finset.sum_smul] at hs
  rw [add_left_comm, add_assoc J]
  exact add_le_add_right (hs.trans (add_le_add_right
    (smul_le_smul_of_nonneg_right hc.le hg) _)) _

-- @proof nv:eq:cost | 11948 | research
/-- A fixed very ample boundary reserve pays for a sufficiently small
finite-dimensional numerical error. An effective correction in the actual
linear class preserves sub-klt on the regular model, including the prescribed
small positive allowance. -/
theorem payForError [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hr : InRange p X) (hf : ProjectiveOver π) (a : Modification W X)
    (hw : Regular W) (K B I : Divisor X) (hk : KltPair K B) (hi : VeryAmple I)
    (he : 0 ≤ I) (hrsv : ∃ t : ℝ, 0 < t ∧ t • I ≤ B)
    (L Γ D H G : Divisor W) (hl : IsCanonical L) (hc : PushesTo a L K)
    (hg : 0 ≤ G) (hd : PullsTo a (K+B) D) (hb : L+Γ = D) (hh : PullsTo a I H)
    (n : ℕ) (R : Fin n → Divisor W) (hR : ∀ i, RCartier (R i)) :
    ∃ α δ : ℝ, 0 < α ∧ α • I ≤ B ∧ 0 < δ ∧
      ∀ (m ε : ℝ) (r : Fin n → ℝ) (M : Divisor W),
        0 < m → 0 < ε → ε < δ → (∀ i, |r i| < δ) →
        NumEq (a.f ≫ π) M (m • D + ∑ i, r i • R i) →
        ∃ J : Divisor W, 0 ≤ J ∧ RelLinEq (a.f ≫ π) (M+J) (m • D + α • H) ∧
          Klt L (Γ - α • H + J + ε • G) := by
  exact paySmallError hp hf a hw K B I hk hi he hrsv L Γ D H G hl hc hg hd hb hh n R hR

-- @proof nv:twoFibres | 11987 | frontier
/-- For all sufficiently late good models, the transported null quotient has
disjoint closures of the fibres of every two distinct individually very general
points. The exceptional countable union is fixed before choosing the points. -/
theorem separateFibres [IsAlgClosed k] [Uncountable k] {p : ℕ} [CharP k p] [InductionBound.{u} p]
    (hp : p.Prime) (hr : InScope p X) (hπ : Function.Surjective π)
    (P : LimitProblem π ζ) (S : MovingSequence P)
    (Q : MapGraph π) (hq : NullQuotient S.total Q)
    (hd : topologicalKrullDim U.S < topologicalKrullDim Q.Y.S) :
    ∀ᶠ i in atTop, ∃ R : MapGraph (S.T i).φ.ρ,
      Transports Q (S.T i).φ R ∧ Contraction R.b ∧ DisjointFibres R := by
  filter_upwards [fibreWitnesses hp hr hπ P S Q hq hd] with i hi
  obtain ⟨R,ht,hc⟩ := transportQuotient Q hq.1 (S.T i).φ
  obtain ⟨A,hA,hw⟩ := hi R ht hc
  refine ⟨R,ht,hc,A,hA,fun v w hne hv hw' hgen => ?_⟩
  obtain ⟨D⟩ := hw v w hne hv hw' hgen
  have hr' : InScope p (S.T i).φ.Y := by
    refine ⟨hr.1,?_⟩
    rw [← Session4.dimensionOfModification (S.T i).φ.b,
      Session4.dimensionOfModification (S.T i).φ.a]
    exact hr.2
  exact disjointFromConnected R v w hne hv hw' D
    (BPF.birationalConnectedness hp hr' (S.T i).model.1 D.klt D.B D.eff D.a D.logRes
      D.L D.Γ D.can D.push D.pull)

-- @proof nv:properOpen | 12050 | hard
/-- Pairwise disjointness of very general fibre images gives a representative
of the rational quotient which is proper over a dense open of the base. -/
theorem properQuotient [IsAlgClosed k] [Uncountable k]
    (hx : IsNormal X.S) (Q : MapGraph π) (hc : Contraction Q.b) (h : DisjointFibres Q) :
    ∃ R : MapGraph π, ProperOverOpen R ∧ Contraction R.b ∧
      ∃ (u : R.Y.S ≅ Q.Y.S) (Y : Variety k) (a : Modification Y Q.W)
        (b : Modification Y R.W),
        a.f ≫ Q.a.f = b.f ≫ R.a.f ∧ a.f ≫ Q.b = b.f ≫ R.b ≫ u.hom := by
  obtain ⟨R,b,u,hb,hfin,ha,he,_,hd⟩ := finiteGraph Q hc
  exact ⟨R,properFiniteGraph hx R hb hfin (hd h),hb,u,Q.W,Modification.identity Q.W,b,
    (Category.id_comp _).trans ha,(Category.id_comp _).trans he⟩

set_option maxHeartbeats 1600000 in
-- @proof nv:drop | 12066 | frontier
/-- A nonbig limiting base class either gives linear effectivity directly or
leads to a big-boundary klt problem on the same total dimension with smaller
base. The old adjoint dominates the new one on a graph modulo effective old
exceptional terms and relative real linear equivalence. -/
theorem dropBase [IsAlgClosed k] [Uncountable k] {p : ℕ} [CharP k p] [InductionBound.{u} p]
    (hp : p.Prime) (hr : InScope p X) (hπ : Function.Surjective π)
    (P : LimitProblem π ζ) (hb : ¬ Big ζ P.M) :
    EffectiveOver π (P.K+P.B) ∨
      ∃ (Y V T : Variety k) (ρ : Y.S ⟶ U.S) (β : V.S ⟶ U.S)
        (P' : LimitProblem ρ β) (a : Modification T X) (b : Modification T Y)
        (D D' E F : Divisor T), IsNormal T.S ∧ a.f ≫ π = b.f ≫ ρ ∧
        topologicalKrullDim V.S < topologicalKrullDim Z.S ∧
        PullsTo a (P.K+P.B) D ∧ PullsTo b (P'.K+P'.B) D' ∧
        0 ≤ E ∧ 0 ≤ F ∧ (∀ G ∈ F.support, Exceptional a G) ∧
        RelLinEq (a.f ≫ π) (D + F) (D' + E) := by
  obtain ⟨S⟩ := chooseSequence hp hr P
  obtain ⟨Q,hq,hd⟩ := smallerQuotient hp hr P S hb
  rcases le_or_gt (topologicalKrullDim Q.Y.S) (topologicalKrullDim U.S) with h|h
  · exact .inl (finiteQuotient hp hr hπ P S Q hq h)
  obtain ⟨i,⟨R,ht,hc,hdis⟩,hzero⟩ :=
    ((separateFibres hp hr hπ P S Q hq h).and (lateTriviality hπ P S Q hq)).exists
  obtain ⟨R',ht',hc',ho,he⟩ := properTransport Q (S.T i).φ R ht hc hdis
  obtain ⟨W,a,g,L,Λ,hw,hk,hg,hcomp,hbig,hpe,⟨A⟩,hle⟩ :=
    (S.T i).raise hp R' hc' ho (hzero R' ht' hc' ho)
  have hr' : InScope p W := ⟨hr.1,by rw [Session4.dimensionOfModification a]; exact hr.2⟩
  have hdim : topologicalKrullDim R'.Y.S < topologicalKrullDim W.S := by
    rw [he,Session4.dimensionOfModification a]
    exact hq.2.1
  obtain ⟨φ,V,β,P',M,hV,hn,hlin⟩ :=
    modelOnIntermediate hp hr' hg R'.projective (hw.factorial hk.1.1)
      (modifiedProjective a P.totalProjective) hdim L Λ hk hbig hpe A
  obtain ⟨D,D',E,F,heq,hrest⟩ := compareNewModel P a hk.1.1 hcomp hk.1.2.2 hle φ hn P' hlin
  exact .inr ⟨φ.Y,V,φ.W,φ.ρ ≫ R'.ρ,β,P',chainMod φ.a a,φ.b,D,D',E,F,φ.normalW,
    heq,(hV.trans he).trans_lt hd,hrest⟩

private theorem finiteDimBelow {d : ℕ} {Y : Variety k}
    (h : topologicalKrullDim Y.S < d) :
    ∃ r : ℕ, topologicalKrullDim Y.S = r := by
  have h₀ : Nonempty (IrreducibleCloseds Y.S) :=
    ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ Y.S, isClosed_univ⟩⟩
  obtain ⟨q, hq⟩ := WithBot.ne_bot_iff_exists.mp (Order.krullDim_ne_bot_iff.mpr h₀)
  change (q : WithBot ℕ∞) = topologicalKrullDim Y.S at hq
  rw [← hq] at h ⊢
  have h' : q < (d : ℕ∞) := WithBot.coe_lt_coe.mp h
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp h'.ne_top
  exact ⟨r, by rw [← hr, WithBot.coe_natCast]⟩

private theorem changeRepresentative {D A G : Divisor X}
    (hd : RelLinEq π A D) (he : RelLinEq π A G) : RelLinEq π D G := by
  obtain ⟨m, c, B, hb, hc⟩ := hd
  obtain ⟨n, e, L, hl, he⟩ := he
  refine ⟨n+m, Fin.append e (fun i => -c i), Fin.append L B, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i => simpa using hl i
    | right i => simpa using hb i
  · rw [Fin.sum_univ_add (a := n) (b := m)]
    simp only [Fin.append_left, Fin.append_right, neg_smul, Finset.sum_neg_distrib, ← he, ← hc]
    abel

-- @supports nv:theorem
-- @proof drop:induction | 11741 | hard
/-- Induct on the dimension bound for the auxiliary base, allowing the
total variety and the contraction to change at each step. -/
theorem byBaseDimension [IsAlgClosed k] [Uncountable k] {p : ℕ} [CharP k p] [InductionBound.{u} p]
    (hp : p.Prime) (hr : InScope p X) (hπ : Function.Surjective π)
    (d : ℕ) (P : LimitProblem π ζ) (hd : topologicalKrullDim Z.S ≤ d) :
    EffectiveOver π (P.K+P.B) := by
  induction d using Nat.strong_induction_on generalizing X Z with
  | ind d ih =>
    by_cases hbig : Big ζ P.M
    · exact bigBase P hbig
    rcases dropBase hp hr hπ P hbig with he | hstep
    · exact he
    obtain ⟨Y, V, T, ρ, β, P', a, b, D, D', E, F, ht, hc, hl, hD, hD', hE, hF, hexc, heq⟩ :=
      hstep
    have hr' : InScope p Y := by
      refine ⟨hr.1, ?_⟩
      rw [← Session4.dimensionOfModification b, Session4.dimensionOfModification a]
      exact hr.2
    have hs : Function.Surjective ρ := by
      intro u
      obtain ⟨x, rfl⟩ := hπ u
      obtain ⟨t, rfl⟩ := Resolution.surjective a x
      exact ⟨b.f t, congrArg (fun f : T.S ⟶ U.S => f t) hc.symm⟩
    obtain ⟨r, hrV⟩ := finiteDimBelow (hl.trans_le hd)
    have hlr : r < d := by
      have hlt := hl.trans_le hd
      rw [hrV] at hlt
      exact Nat.cast_lt.mp hlt
    exact returnEffective P.projective P.normal P'.normal a b ht hc _ _ D D' E F hD hD'
      hE hF hexc heq (ih r hlr hr' hs P' hrV.le)

-- @proof nv:theorem | 10643 | frontier
/-- In the manuscript characteristic range, a pseudo-effective adjoint of a
rationally factorial klt pair with relatively big effective real boundary is
relatively real linearly equivalent to an effective divisor. The pair has a
strict good model over the original quasi-projective base. -/
theorem nonvanishing [IsAlgClosed k] {p : ℕ} [CharP k p] [InductionBound.{u} p] (hp : p.Prime)
    (hr : InScope p X) (hπ : ProjectiveOver π) (hq : QFactorial X)
    (K B : Divisor X) (hk : KltPair K B) (hb : Big π B)
    (hd : PseudoEffective π (K+B)) :
    EffectiveOver π (K+B) ∧ ∃ φ : BirationalContraction π, GoodModel φ K B := by
  have he : EffectiveOver π (K+B) := by
    refine reduceField hp hr.inRange hπ hq K B hk hb hd ?_
    intro L _ _ _ _ _ T V f ht hT hf hs hq' A G hkg hbg hpe
    refine CompactPair.reduce hp ht hf hq' hkg hbg hpe ?_
    intro W Y g hw hWdim hg hsur hproj hW A' G' hk' hb' hd'
    obtain ⟨P, _, hlin⟩ := identityProblem hp hw hg hW A' G' hk' hb' hd' hproj
    have hscope : InScope p W := ⟨hr.1, (hWdim.trans hT).trans_lt hr.2⟩
    obtain ⟨M, hm, hM⟩ := byBaseDimension hp hscope hsur p P hw.2.le
    exact ⟨M, hm, changeRepresentative hlin hM⟩
  refine ⟨he, ?_⟩
  obtain ⟨M, hm, hM⟩ := he
  have hec : EffectiveClass π (K+B) :=
    ⟨M, hm, realCartierOfFactorial hq M, numericalOfLinear π hπ hk.1.1 _ _ hM⟩
  obtain ⟨φ, hφ⟩ := effectiveModel hπ hp hr hq K B hk hb hec
  obtain ⟨n, hn⟩ := finiteDimBelow hr.2
  refine ⟨φ, effectiveGood hπ hp hr K B hk hb n hn ?_ φ hφ⟩
  intro T V f hf ht _ A G D hkg _ hqc hn' _ ha
  have hr' : InScope p T := ⟨hr.1, by rw [ht, ← hn]; exact hr.2⟩
  apply (BPF.relativeBasePointFree hp hr' f hf A G D ?_).1
  refine ⟨hkg, hqc, hn', 1, one_pos, ?_⟩
  rw [one_smul]
  exact ⟨Session5.nefOfAmple ha, _, ha, le_rfl⟩

end BCHM.NV
end
end
