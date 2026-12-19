module

public import BCHM.Session3.GStepsCutScaling
import BCHM.Session3.GStepsDilutedLimit
import BCHM.Session5.MovNef
import BCHM.Session4.DirShiftBase
import BCHM.Session4.FibreDimensions
import BCHM.Session4.ExDimension
import Mathlib.Topology.Order.MonotoneConvergence
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-!
# Stopping on the vertical marked fibre

The only geography and small modification inputs concern varieties
strictly smaller than the original ambient dimension. The projectivity
and markings of the cuts are over the unchanged base, despite the
ambient open immersions.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session3 Session4 Directed SmallModels
variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]
    {U V W : Variety k} {s : Stage V} {P : Prime s.X} {N : PrimeNormalization P}
    {A : OpenReplacement s P}

theorem tail_stops (hp : p.Prime) (cover : CoverBelow W n) (S : ℕ → CutModel W)
    (r : ℕ → ℝ) {x : ℝ} (hx : Tendsto r atTop (𝓝 x)) (changes : ℕ → Prop)
    (hd : ∀ i, topologicalKrullDim (S i).X.S < n)
    (rep : ∀ i, ∃ L Θ, KltPair L Θ ∧ Big (S i).π Θ ∧
      NumEq (S i).π (L+Θ) ((S i).D+x • (S i).C))
    (hn : ∀ i, Nef (S i).π ((S i).D + r i • (S i).C))
    (step : ∀ᶠ i in atTop, Nonempty (Forward (S i) (S (i+1)) (changes i))) :
    ∀ᶠ i in atTop, ¬changes i := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp (links S changes step)
  obtain ⟨K,B,hk,hb,he⟩ := rep j
  have shift : Tendsto (fun i : ℕ => j+i) atTop atTop := by
    simpa only [Nat.add_comm _ j] using tendsto_add_atTop_nat j
  have h := stops_of_links hp (fun i => S (j+i)) K B
    (cover (hd j) _ (S j).proj (S j).fac K) hk hb
    (fun i => r (j+i)) x (hx.comp shift) he (fun i => hn _) (fun i => changes (j+i))
    (fun i => hj _ (Nat.le_add_right _ _))
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨j+m,fun i hi => ?_⟩
  have hle : j ≤ i := by omega
  simpa only [Nat.add_sub_of_le hle] using hm (i-j) (by omega)

variable {f : W.S ⟶ U.S} {D : OpenSteps f} {z : U.S}
    {R : ∀ i, Prime (D.S i).stage.X}

theorem cutoff (hp : p.Prime) (small : ∀ d < n, SmallFactorializations k d)
    (cover : CoverBelow W n) (hd : InRange p (D.S 0).stage.X)
    (dim : topologicalKrullDim (D.S 0).stage.X.S = n)
    (hm : D.Marked z) (h : D.PrimeTrack z R)
    (B : ∀ i, OpenReplacement (D.S i).stage (R i))
    (step : ∀ i, Nonempty (OpenSteps.SingleStep (z := z) D R i (B i) (B (i+1))))
    (hz : (D.S 0).stage.C (R 0) = 0)
    {x : ℝ} (hx : Tendsto D.r atTop (𝓝 x))
    (hc : ∀ i, Nonempty (Reserve (D.S i).stage (R i) x)) : False := by
  choose N _ _ hdim using fun i => normalizeFloor (R i)
  obtain ⟨X,hX⟩ := trajectory hp hd hm h B step N hz
  let l (i : ℕ) := Classical.choice (hX i)
  have hπ (i : ℕ) : ProjectiveOver (base D i (N i)) :=
    h.normalized_projective hm _ _
  choose d hd' using fun i => dimensionNatural (N i).T
  have hlt (i : ℕ) : d i < n := by
    have hh := (D.dimension_le i).trans_eq dim
    rw [hdim,hd'] at hh
    exact_mod_cast (show d i + 1 ≤ n by exact_mod_cast hh)
  let Y (i : ℕ) : Lift (X i).toCut.pair (base D i (N i)) (X i).C :=
    Classical.choice (lift_exists (X := (X i).toCut.pair) (small _ (hlt i))
      (hπ i) (hd' i) (X i).cartier)
  have hstop : ∀ᶠ i in atTop, ¬changes D R i := by
    refine tail_stops hp cover (fun i => (Y i).model) D.r hx (changes D R) ?_ ?_ ?_ ?_
    · intro i
      change topologicalKrullDim (Y i).Y.S < _
      rw [dimensionOfModification (Y i).m]
      change topologicalKrullDim (N i).T.S < _
      rw [hd']
      exact_mod_cast hlt i
    · intro i
      have := (D.S i).openImage
      obtain ⟨F⟩ := hc i
      obtain ⟨K,Θ,hk,hb,he⟩ := F.on_cut hp ⟨hd.1,(D.dimension_le i).trans_lt hd.2⟩
        (X i) (D.S i).j (hπ i)
      exact (Y i).representative hk hb he
    · intro i
      have := (D.S i).openImage
      exact (Y i).nef ((X i).nef (D.S i).j (hπ i) (D.w i).nef)
    · have hw := cut_wf B step hp hd N (fun i => (X i).toCut)
      filter_upwards [eventually_equal (fun i => (X i).toCut.pair)
        (fun i => (l i).g) hp hw] with i hi
      obtain ⟨hr,ht,hs⟩ := (l i).transform hi
      exact forward (l i).g (Y i) (Y (i+1)) (l i).over hr ht hs
        (X i).cartier (X (i+1)).cartier (l i).change
  obtain ⟨i,hi,hni⟩ := (h.changes.and_eventually hstop).exists
  exact hni hi

theorem terminates (hp : p.Prime) (small : ∀ d < n, SmallFactorializations k d)
    (cover : CoverBelow W n) (D : OpenSteps f) (hm : D.Marked z)
    (_ : ∀ i, (D.w i).FloorNegative) (hd : InRange p (D.S 0).stage.X)
    (dim : topologicalKrullDim (D.S 0).stage.X.S = n)
    (hc : 0 ≤ (D.S 0).stage.C)
    (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • (D.S 0).stage.C ≤ Fraction (D.S 0).stage.B)
    (ha : AmpleCartier (D.S 0).stage.π (D.S 0).stage.C)
    (hf : AmpleFraction (D.S 0).stage.π (D.S 0).stage.B) : False := by
  obtain ⟨R,h⟩ := D.marked_prime z hp hd hm
  obtain ⟨B,_,_,step⟩ := h.replace hp hf
  have hz : (D.S 0).stage.C (R 0) = 0 := by
    obtain ⟨δ,hδ,hctl⟩ := hδ
    have hh := hctl (R 0)
    simp only [Fraction,Finsupp.filter_apply,h.unit 0,ne_eq,not_true_eq_false,
      ite_false,Finsupp.smul_apply,smul_eq_mul] at hh
    exact le_antisymm (nonpos_of_mul_nonpos_right hh hδ) (hc _)
  let x := ⨅ i, D.r i
  have hb : BddBelow (Set.range D.r) :=
    ⟨0,by rintro _ ⟨i,rfl⟩; exact (D.pos i).le⟩
  have hx : 0 ≤ x := le_ciInf fun i => (D.pos i).le
  obtain ⟨G,hG,he,hu,hA⟩ := scaling_limit_representative hp _ ha hf x hx
  exact cutoff hp small cover hd dim hm h B step hz (tendsto_atTop_ciInf D.mono hb)
    (reserve_all hp h (ciInf_le hb) (reserve hp hG he (hu _ (h.unit 0)) hA))

end BCHM.Graphs.Cuts
end
