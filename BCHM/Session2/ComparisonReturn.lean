module

public import BCHM.Types.Induction
public import BCHM.Session2.ComparisonSides
public import BCHM.Session2.ResolutionCrossing
import BCHM.Session2.SectorConclusion
import BCHM.Session2.ResolutionReturn
import BCHM.Session2.FiniteCover
import BCHM.Session2.ResolutionPencilSwap
import BCHM.Session2.ResolutionPencilConclusion
import BCHM.Session2.ResolutionPencilDenominator
import BCHM.Session2.ResolutionCutBridge
import BCHM.Session2.ResolutionLocal
import BCHM.Session3.GMainConnected
import BCHM.Session2.Shifts
import BCHM.Session2.LeadingMap
import BCHM.Bridge
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Descent of flips from the fan and the pencil. This module comes after
the trace construction used by the negative-floor generation theorem. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W} {C : Crossing D}
variable {m : ℕ} {F : Fan m} {J : PencilWeights C}

section FanSteps
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (hr : RankOne D.f.f) (pos : 0 ≤ D.ρ)
include alg ch hp dim prior hd hn hr pos

-- @supports fan:theorem
-- @proof fan:return | 5158 | hard
/-- Semiampleness on the final model gives the original flip by invariance
of divisible sections under pullback and the intermediate small steps. -/
theorem returnFromFan (hc : Retained C) (T : FanModel F W)
    (ht : Reached C (Fin.last m) T) (hs : SemiampleQ T.f.f T.total) : HasFlip D := by
  obtain ⟨R,h0,rfl,hnorm,ha⟩ := ht
  exact FanDescent.fromLastFG hp dim prior hd hr R h0 (fun i => ha i (Fin.castSucc_lt_last i))
    (semiampleAlgebra (R (Fin.last m)).f.projective (hnorm _ le_rfl) _ hs)

end FanSteps

-- @proof cmp:collapsed | 4148 | hard
/-- For two negative floors a contracted crossing gives the flip by the
nowhere vanishing leading section on the first target. -/
theorem contractedCrossing [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (neg : D.ρ < 0) (C : Crossing D) (hc : ¬ Retained C) : HasFlip D := by
  obtain ⟨R,U,hr,_,⟨b,hb,hb'⟩,_⟩ := lostCrossing hp dim prior range hd C hc
  have hl : C.l < 0 := by
    rw [C.slope] at neg
    have hn : (C.l : ℚ) < 0 :=
      neg_of_div_neg_left neg (Nat.cast_nonneg _)
    exact_mod_cast hn
  let m := (-C.l).toNat
  have hm : 0 < m := by unfold m; omega
  have he (Y : Variety k) (G : Divisor Y) : C.l • G = -(m • G) := by
    have h : (m : ℤ) = -C.l := Int.toNat_of_nonneg (neg_nonneg.mpr hl.le)
    rw [← neg_neg C.l,← h,neg_smul,natCast_zsmul]
  have hP : IntegralDiv C.P := by
    intro P
    obtain ⟨a,ha⟩ := primeIntegral D.S P
    have h := C.divt.2 P
    rw [Finsupp.sub_apply,ha] at h
    exact ⟨a - ord P C.t,by rw [Int.cast_sub]; linarith⟩
  apply FanDescent.flipOfFG hp dim prior range D rank C.P hP ⟨C.t,C.divt⟩
  apply Leading.side R hr m hm
  obtain ⟨z,hz,hz'⟩ := hr.2.2.2.1
  have hf := principalMul (principalPow C.divu C.h) C.divz
  rw [smul_sub,he] at hf
  have hsec : C.u^C.h*C.z ∈ Sections (m • C.P) := by
    intro x
    apply localMono _ (negativeLocal hf x)
    have h : 0 ≤ C.h • D.A.divisor := smul_nonneg (Nat.zero_le _) (primeEffective D.A)
    rw [show -(C.h • D.A.divisor - C.h • C.Q + (C.h • C.Q + -(m • C.P))) =
      m • C.P - C.h • D.A.divisor by abel]
    exact sub_le_self _ h
  have ht := principalMul (principalPow hb' C.h) hz'
  simp only [Side.weight,zero_smul,one_smul,zero_add,zero_sub,smul_neg,he,neg_add_cancel_left] at ht
  intro x
  refine ⟨R.field (b^C.h*z),⟨_,⟨_,?_,restrictMul (restrictPow hb C.h) hz⟩,rfl⟩,?_⟩
  · simpa [Weight] using hsec
  · rw [map_mul,map_pow]
    refine ⟨ht.1,⊤,trivial,fun P _ => ?_⟩
    rw [← ht.2,Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul,neg_add_cancel]

-- @supports pen:thm
-- @proof pen:crossing | 5413 | hard
/-- Under failure of the flip the unique local crossing of two negative
components cannot be contracted to smaller dimension. -/
theorem failureRetains [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S) (hr : RankOne D.f.f)
    (C : Crossing D) (hs : D.ρ < 0) (hf : ¬ HasFlip D) :
    Order.coheight (D.f.f C.x) = 2 := by
  exact of_not_not (fun h => hf (contractedCrossing hp dim prior hd hn hr hs C h) : ¬¬ Retained C)

-- @proof fan:theorem | 4434 | frontier
/-- For a rational dlt rank-one small contraction with two floors, if the
second floor has opposite or zero sign the flip exists. In the zero case
one assumes the flip away from the image of the second floor. -/
theorem oppositeOrZero [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (D : TwoFloors X W)
    (rank : RankOne D.f.f) (pos : 0 ≤ D.ρ) (off : D.ρ = 0 → OffSecond D) :
    HasFlip D := by
  exact CrossingLocal.fromUniqueCut hp dim prior range hd D rank pos off
    (fun y _ => CrossingLocal.cutOverFibre hp dim prior range D y
      (Session3.connected_singleton D.contr y))

-- @proof pen:torusDenominator | 5600 | research
/-- If the torus flip exists, a single power of the pencil coordinate clears
denominators on the finite chart for a full generating set on the cut. -/
theorem torusDenominator [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (hc : Retained C) (B : Pencil J) (hb : B.Properties) (G : Cut C) (hg : G.Valid)
    (T : PencilModel B G) (ht : T.Compares) (h : LocalFG B.f.f B.P B.torus) :
    ∃ (l d r : ℕ) (f : Fin r → G.G.F), 0 < l ∧ Cartier (l • G.H) ∧
      (∀ i, f i ∈ Sections (l • G.H)) ∧ (∀ x, ∃ i, GeneratesAt G.H l (f i) x) ∧
      ∀ i, ∃ (F : B.Y.F) (t : T.U.F),
        (∀ y : B.Y.S, B.f.f y ∈ B.regular → Local (l • B.P) y F) ∧
        RestrictsFunction T.ν.ι F t ∧ T.field t = ((T.R.ι T.z)⁻¹ * T.R.ζ ^ J.g)^d * T.R.ι (f i) := by
  exact PencilReturn.denominator hp range hd rank hc B hb G hg T ht h

-- @supports pen:charts pen:thm
-- @proof pen:oneEndpoint | 5651 | research
/-- The regular subdivision on the finite chart, with its distant first
neighbour and sufficiently fine later walls, extends finite generation
across the zero endpoint of the pencil. -/
theorem finiteChart [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S) (hr : RankOne D.f.f)
    (hc : Retained C) (B : Pencil J) (hb : B.Properties)
    (h : LocalFG B.f.f B.P B.torus) : LocalFG B.f.f B.P B.regular := by
  exact Sector.finite hp dim prior hd hn hr hc B hb h

-- @supports pen:charts pen:thm
-- @proof pen:otherEndpoint | 5660 | hard
/-- Exchanging the two negative components and changing the polarization
by the principal relation extends finite generation across infinity. -/
theorem infiniteChart [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S) (hr : RankOne D.f.f)
    (hc : Retained C) (B : Pencil J) (hb : B.Properties)
    (h : LocalFG B.f.f B.P B.torus) :
    LocalFG B.f.f B.P {x | Reg x (B.s.pull (D.f.pull.symm J.μ))⁻¹} := by
  exact PencilSwap.infinite B hb h (fun h' hr' U hU hT =>
    finiteChart hp dim prior hd hn hr' h' U hU hT) hc hr

-- @proof pen:charts | 5644 | frontier
/-- Solving the two endpoint wall sequences extends finite generation from
the open torus to the entire normalized pencil. -/
theorem extendPencil [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (hc : Retained C) (B : Pencil J) (hb : B.Properties)
    (h : LocalFG B.f.f B.P B.torus) : FinitelyGeneratedOver B.f.f B.P := by
  let z := B.s.pull (D.f.pull.symm J.μ)
  apply FiniteCover.glue B.gx.1
  intro x
  rcases B.gw.2.1 x with hx | hx
  · exact ⟨⟨B.regular, FiniteCover.regOpen z⟩, hx,
      finiteChart hp dim prior range hd rank hc B hb h⟩
  · exact ⟨⟨{y | Reg y z⁻¹}, FiniteCover.regOpen z⁻¹⟩, hx,
      infiniteChart hp dim prior range hd rank hc B hb h⟩

-- @proof pen:return | 5667 | research
/-- A flip of the entire normalized pencil yields the original flip by
descending powers from the normalized transformed floor and extending sections. -/
theorem returnFromPencil [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (hc : Retained C) (B : Pencil J) (hb : B.Properties)
    (h : FinitelyGeneratedOver B.f.f B.P) : HasFlip D := by
  exact PencilReturn.returnPencil hp dim prior range hd rank hc B hb h

-- @proof pen:thm | 5400 | frontier
/-- For two negative floors, locally around a single crossing, failure of the
old flip forces retention of the crossing and failure of finite generation
over the open torus of the normalized pencil. -/
theorem pencilFailure [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (neg : D.ρ < 0) (C : Crossing D) (fail : ¬ HasFlip D) :
    Retained C ∧ ∀ J : PencilWeights C, ∃ B : Pencil J,
      B.Properties ∧ ¬ LocalFG B.f.f B.P B.torus := by
  have hc : Retained C := failureRetains hp dim prior range hd rank C neg fail
  refine ⟨hc, fun J => ?_⟩
  obtain ⟨B, hb⟩ := pencilGraph hp range hd rank neg hc J
  exact ⟨B, hb, fun h => fail (returnFromPencil hp dim prior range hd rank hc B hb
    (extendPencil hp dim prior range hd rank hc B hb h))⟩

end BCHM.Comparison
end
end
