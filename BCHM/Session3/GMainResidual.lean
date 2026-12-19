module
import BCHM.Session3.ValDiagonal
public import BCHM.Session3.GMainMarked
public import BCHM.Session3.GMainStrict
public import BCHM.Session3.GMainPerturb
import BCHM.Session3.GMainSaturation
public import BCHM.GraphsSteps
public import BCHM.Session3.CharacterCharts
import Mathlib.Tactic.Linarith

/-! Isolated residual sequences on the subtree of charts that admit a
bad character over the specified point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
variable {T : Variety k} {Z : Chart T}

namespace WideTower

structure ResidualFacts (T : Variety k) : Prop where
  fixed (W : Chart T) : W.Q W.v W.q
  restore (W : Chart T) : ∃ f ∈ W.C, W.v f = -1
  weight {W : Chart T} {u : T.F → ℝ} {d : ℝ} : W.Q u d → Weight T u
  nonnegative {W : Chart T} {u : T.F → ℝ} {d : ℝ} : W.Q u d → NonnegativeOn W.A u
  cluster {Z : Chart T} (R : WideTower Z) :
    ∃ v : T.F → ℝ, MapClusterPt v atTop R.orderAt ∧ (R.Y 0).Q v 1 ∧
      NonnegativeOn (R.Y 0).C v ∧
      (∀ i, idealOrder (R.I i) v = 1/(R.c 0:ℝ)) ∧
      (∀ i, v (R.f i) = ((R.c i:ℝ)-R.c (i+1)) / ((R.e i:ℝ)*R.c 0)) ∧
      ∀ i, (R.P i).AtPoint v
  equality : EqualityInput T
  smooth {X : Variety k} {K : Divisor X} : IsCanonical K → Regular X →
    ∀ {J : Prime X}, SmoothPrime J → SubLC K J.divisor
  dilute {X : Variety k} : Regular X → ∀ J : Prime X, SmoothPrime J → DilutesAt J
  perturb : ∀ c η C L b g u m n d : ℝ, 0 < c → 0 < η →
      0 < u → 0 < m → 0 < n → n*u = m/c → d ≤ n*g →
      η*b ≤ (C+η)*L + (η/m)*d → -c*(1+C/η)*u*L ≤ g-c*u*b

lemma ResidualFacts.sampleFacts (F : ResidualFacts T) : SampleFacts T := by
  refine ⟨F.fixed,F.restore,F.weight,F.nonnegative,?_⟩
  intro Z D
  obtain ⟨v,hv,hq,hc,_,hf,hat⟩ := F.cluster D
  exact ⟨v,hv,hq,hc,hf,hat⟩

set_option maxHeartbeats 900000 in
theorem build (hp : p.Prime) (F : ResidualFacts T)
    {l : ℕ} (hden : DenominatorInput.{u} p l) (hstrict : StrictInput T p l)
    (R : WideTower Z) (href : Marking.Refined R (SystemSet.{u} p l))
    (hfull : R.Complete) (hR : Marking.Restartable R) :
    ∃ (Y : Chart T) (M : Variety k) (a : Modification M Y.W) (J : Prime M)
      (Θ : Divisor M) (H : ResidualData J Θ (Complement a Y.D)),
      Descendant Z Y ∧ Regular M ∧ SmoothPrime J ∧
      (∀ f ∈ Complement a Y.D, ∃ t : k,
        f = scalar M t ∨ 0 < primeWeight J Θ (f - scalar M t)) ∧
      ∀ w q l, SameResidue (Complement a Y.D) (primeWeight J Θ) w →
        Scores J Θ w q l → 0 < q → (∀ i, q ≤ evaluate (H.rows i) w) →
        Proportional w (primeWeight J Θ) := by
  obtain ⟨v,hu,hq,hC,hi,hf,hAt⟩ := F.cluster R
  have hrec := R.recorded hfull (F.weight hq) hu
    (fun i => F.weight (Chart.normalized (F.fixed (R.P i)))) hq hf
  have hprime := R.divisorial_cluster hp F.fixed href hden hstrict F.equality
    (F.weight hq) hq hu hC hi hf hAt hrec
  obtain ⟨X,b,J,L,Θ,H,n,G,hx,hj,hL,hpush,hpull,hv,hres,hb,hiso,hforce,
      hc,_,hz,hspan,hrows⟩ :=
    R.profile_data hp hprime hq hC hi hf hAt hrec
  have hprefix : Nonempty (Prefix R b J Θ H) := by
    refine ⟨⟨⟨L,hx,hL,hpush,hpull⟩,hj,n,v,hq,hf,hv,hb,hc,hiso,?_⟩⟩
    intro i
    obtain ⟨j,hle,g,hg,he⟩ := hrows i
    exact ⟨j,hle,g,(hspan _ hg).2,fun e => hz (e ▸ hg),he⟩
  obtain ⟨A⟩ := hprefix
  obtain ⟨B,hB,hS⟩ := A.samples hp F.sampleFacts hR
    (F.smooth A.model.canonical hx hj) (F.dilute hx J hj) F.perturb
  have := (R.Y 0).affine
  have hspan := Wide.complement_span (Resolution.compose (R.Y 0).a b)
    (R.Y 0).data.2.2.2.2.2.2.1.2.1 (R.Y 0).D
  obtain ⟨D,_,_,hD⟩ := diagonalSequenceSpan H hspan B hB hS
  refine ⟨R.Y 0,X,Resolution.compose (R.Y 0).a b,J,Θ,D,R.start,hx,hj,hres,
    fun w q l h hs hq hrows => hforce w q l h hs hq ?_⟩
  intro i
  have hi : H.P i ∈ Set.range D.rows := hD.symm ▸ Set.mem_range_self i
  obtain ⟨j,hj⟩ := hi
  rw [← hj]
  exact hrows j

end WideTower

theorem marked_residual (hp : p.Prime)
    (hk : LargeConstants k) (Z : Chart T) (hZ : MarkedTree.Live Z)
    {l : ℕ} (I : MarkedTree.Inputs T (l+1))
    (A : MarkedTree.Facts T) (G : MarkedTree.Gap T) (F : WideTower.ResidualFacts T)
    (hg : Marking.HasGap (WideTower.SystemSet.{u} p l))
    (hden : WideTower.DenominatorInput.{u} p l)
    (hs : WideTower.StrictInput T p l) :
    ∃ (Y : Chart T) (M : Variety k) (a : Modification M Y.W) (J : Prime M)
      (Θ : Divisor M) (H : ResidualData J Θ (Complement a Y.D)),
      Descendant Z Y ∧ Regular M ∧ SmoothPrime J ∧
      (∀ f ∈ Complement a Y.D, ∃ t : k,
        f = scalar M t ∨ 0 < primeWeight J Θ (f - scalar M t)) ∧
      ∀ w q l, SameResidue (Complement a Y.D) (primeWeight J Θ) w →
        Scores J Θ w q l → 0 < q → (∀ i, q ≤ evaluate (H.rows i) w) →
        Proportional w (primeWeight J Θ) := by
  obtain ⟨R,hR,hfull,hr⟩ := MarkedTree.restartable hk I A G hg Z hZ
  exact WideTower.build hp F hden hs R hR hfull hr

end BCHM.Graphs
end
