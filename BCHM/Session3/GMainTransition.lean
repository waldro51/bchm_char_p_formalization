module
public import BCHM.Types.Induction
import BCHM.Session4.ExDimension
public import BCHM.Session3.GMainInitiate
public import BCHM.Session3.GMainRemembered
import BCHM.Session3.CoordinateConstruction
import BCHM.Session3.ValTransfer
import BCHM.Session3.ValPencilTorus
import BCHM.Session3.GraphAvoid
import BCHM.Session3.GraphPrepare
import BCHM.Session3.GraphContract
import BCHM.Session3.ZeroCase
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session5.Vertices

/-! Graph changes with a marked point. The two-floor inputs are separated
from the dimension induction. Every invocation of a pencil or the
rank-one descent theorem preserves the given total dimension. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison Session3 CoordinateGraph.MarkedOpen
variable {k : Type u} [Field k] [IsAlgClosed k] {T : Variety k}
    {p n : ℕ} [CharP k p]

structure Comparisons (k : Type u) [Field k] (p : ℕ) (δ : WithBot ℕ∞) : Prop where
  lower : ∀ {n : ℕ}, δ = n → 3 ≤ n → BCHM.Through.{u} p (n-1)
  nonnegative : ∀ {X W : Variety k}, topologicalKrullDim X.S = δ → InRange p X → 3 ≤ topologicalKrullDim X.S →
    ∀ D : TwoFloors X W, RankOne D.f.f → 0 ≤ D.ρ →
      (D.ρ = 0 → OffSecond D) → HasFlip D
  negative : ∀ {X W : Variety k} {D : TwoFloors X W}, topologicalKrullDim X.S = δ → InRange p X →
    3 ≤ topologicalKrullDim X.S → RankOne D.f.f → D.ρ < 0 →
    ∀ C : Crossing D, ¬ HasFlip D → ∀ J : PencilWeights C,
      ∃ g : Pencil J, g.Properties ∧ ¬ LocalFG g.f.f g.P g.torus

variable {δ : WithBot ℕ∞}

theorem Comparisons.atDim {δ' : WithBot ℕ∞} (h : Comparisons k p δ)
    (e : δ' = δ) : Comparisons k p δ' := e.symm ▸ h

theorem Comparisons.zero (h : Comparisons k p δ) : ZeroFloorInput k p δ :=
  fun _ _ e hd hn D hr he hoff => h.nonnegative e hd hn D hr he.ge (fun _ => hoff)

theorem Comparisons.positive (h : Comparisons k p δ) (X W : Variety k)
    (e : topologicalKrullDim X.S = δ)
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S) (D : TwoFloors X W)
    (hr : RankOne D.f.f) (hs : 0 < D.ρ) : HasFlip D :=
  h.nonnegative e hd hn D hr hs.le (fun hz => (hs.ne' hz).elim)

theorem Comparisons.reduction (h : Comparisons k p δ)
    (desc : ∀ {Y W : Variety k} {a : Modification Y W} {K B : Divisor Y},
      topologicalKrullDim Y.S = δ → Reduction.Data p a K B →
      ∀ S : Prime Y, B S = 1 → Ample a.f (-S.divisor) →
      ∀ A, QCartier A → NumEq a.f A 0 → Descends a.f A) : Reduction.Input k p δ :=
  ⟨desc,h.negative,fun {_ _ _ _ _} g hg {_} hs ha {_} hG y ht hx =>
    g.sncAt_torus hg hs ha hG y ht hx⟩

structure PointRules (T : Variety k) : Prop where
  dim : ∀ Z : Chart T, topologicalKrullDim Z.Y.S = topologicalKrullDim T.S
  fixed : ∀ Z : Chart T, Z.PrimeOrder Z.v ∧ Z.Q Z.v Z.q ∧ 0 < Z.q
  ideal : ∀ Y : Chart T, 0 ∈ Y.m ∧ (1 : T.F) ∉ Y.m ∧
    (∀ f ∈ Y.m, ∀ g ∈ Y.m, f - g ∈ Y.m) ∧
    (∀ f ∈ Y.A, ∀ g ∈ Y.m, f * g ∈ Y.m)
  residue : ∀ Z : Chart T, ∀ f ∈ Z.A, ∃ c : k, f - scalar T c ∈ Z.m
  unit : ∀ Y : Chart T, ∀ {g}, g ∈ Y.A → g ∉ Y.m → Y.v g = 0

private theorem positive_min {Y Z : Chart T} (h : ∀ f ∈ Z.m, f ≠ 0 → 0 < Y.v f)
    {I : Finset T.F} (hi : I.Nonempty) (hz : 0 ∉ I) (hm : (I : Set T.F) ⊆ Z.m) :
    0 < idealOrder I Y.v := by
  obtain ⟨u,hu,hmin⟩ := I.exists_min_image Y.v hi
  have h₀ : u ≠ 0 := fun e => hz (e ▸ hu)
  refine (h u (hm hu) h₀).trans_le (le_csInf ⟨_,u,hu,h₀,rfl⟩ ?_)
  rintro _ ⟨g,hg,_,rfl⟩
  exact hmin g hg

open Session1 Session4 Session3.Zero Filter
set_option maxHeartbeats 4000000 in
theorem marked_of_programs
    (hp : p.Prime) (hd : InRange p T)
    (hr : PointRules T) (hn : topologicalKrullDim T.S = n)
    (red : Reduction.Input k p n) (wall : GraphWallInput k p n) (zero : ZeroFloorInput k p n)
    (large : LargerBases k n 0)
    (stop : ∀ {U W : Variety k} (f : U.S ⟶ W.S) (z : W.S), Discard.Terminates f z p n)
    (Z : Chart T) (χ : T.F → k) (hc : BadCharacter Z χ)
    (F : Finset T.F) (hF : (F : Set T.F) ⊆ Z.C) (B : Marks Z)
    (I : Finset T.F) (hi : I.Nonempty) (hz : 0 ∉ I) (hm : (I : Set T.F) ⊆ Z.m)
    (t : ℚ) (ht : 0 < t) (h : Positive Z B.val I t) :
    ∃ Y : Chart T, Y.Failed ∧ Transition Z Y ∧ MarkedPair Y B I t ∧
      (∀ f ∈ F, f ∈ Y.A ∧ f - scalar T (χ f) ∈ Y.m) ∧
      0 < idealOrder I Y.v ∧ B.val Y.v + (t:ℝ) * idealOrder I Y.v < Y.q := by
  have hd' : InRange p Z.Y := ⟨hd.1,(hr.dim Z).trans_lt hd.2⟩
  have d := Reduction.negative_data hp hd' Z.data
  have hneg := Z.data.2.2.2.2.2.2.2.2.1
  have desc := red.descend ((hr.dim Z).trans hn) d Z.S (by simp [Prime.divisor,Z.data.2.2.2.1]) hneg
  have hF' : (F.image Z.ι : Set Z.Y.F) ⊆ Complement Z.a Z.D := by
    intro g hg
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hg
    exact hF hu
  obtain ⟨J,hJ,hJ',⟨E⟩⟩ := slope_equations hp Z.affine Z.data Z.image desc _ hF'
  obtain ⟨G⟩ := coordinate_graph Z.affine Z.a d.contraction Z.D J hJ'
  obtain ⟨D⟩ := G.marked_open hc
  obtain ⟨R⟩ := D.weighted_resolution B hp hc hi hz hm
  obtain ⟨N⟩ := R.charged_boundary hp ht h hz
  have fail := N.failure ht hz hm hc hp wall zero large hd' ((hr.dim Z).trans hn) stop
  have hdim : topologicalKrullDim Z.W.S = n :=
    (Session4.dimensionOfModification Z.a).symm.trans ((hr.dim Z).trans hn)
  obtain ⟨V,hV,⟨R'⟩,hreg,hC⟩ := fail.localized hp (zero.atDim hdim)
    (show Reduction.Input k p (topologicalKrullDim Z.W.S) by rw [hdim];exact red) E desc
  let Y := reindex Z V
  have R₁ : Saved D B I t N.g Y.K Y.S Y.ι := R'
  have hu : ∀ {g}, g ∈ Y.A → g ∉ Y.m → Y.v g = 0 := hr.unit Y
  have hp' := R₁.positive hc
  have := Open.dominant R₁.i
  have hbar := transfer_bare hp Z Y (Resolution.compose G.b R₁.d) R₁.normal R₁.i R₁.hi
    R₁.field R₁.ordinary (fun P => G.not_pole Z.data.2.2.2.2.2.2.1.2.1 R₁.d _
      (R₁.clear P.val))
  obtain ⟨hv,hq,_⟩ := hr.fixed Y
  refine ⟨Y,hV,⟨R₁.old_ring,R₁.point hc hu (hr.residue Z) (hr.ideal Y).2,
    inverse_on_reindex V hC,hp',hbar⟩,MarkOrders.pair (Y:=Y) R₁.orders R₁.dlt R₁.one R₁.unique hi hq,
    ?_,positive_min hp' hi hz hm,h _ (hbar.1 _ hv) _ (hbar.2 _ _ hq)⟩
  intro g hg
  have hJg := hJ (Finset.mem_image_of_mem Z.ι hg)
  have hy : g ∈ Y.A := hreg hJg
  exact ⟨hy,R₁.marked hu (hF hg) (G.contains hJg) hy⟩

end BCHM.Graphs
end
