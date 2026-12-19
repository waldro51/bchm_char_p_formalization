module

public import BCHM.Session4.InductionBound
public import BCHM.Session5.MovFitAt
public import BCHM.Moving
import BCHM.Session5.MovChoices
import BCHM.Session5.MovConcavity
import BCHM.Session5.MovGeneral
import Mathlib.Tactic.Linarith

/-! Choose a single slope for the whole tail by moving all the
polarized graphs and the distinguished point simultaneously. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] [Uncountable k] {X U Z : Variety k}
    {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}

set_option maxHeartbeats 2500000 in
theorem pointwise {p : ℕ} [CharP k p] [InductionBound.{u} p] (hp : p.Prime) (hr : InScope p X)
    (S : MovingSequence P) (h : ¬ NullFamily S.G)
    (hd : topologicalKrullDim U.S < topologicalKrullDim Z.S) :
    VeryGeneral Z fun z => ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, UniformSlope (S.G j) z c := by
  obtain ⟨i,η,hη,hi⟩ := choosePlace hp hr.inRange P S h hd
  obtain ⟨d,hX⟩ := positiveDimensions P hd
  have hc := charts (S.T i) (S.G i) (S.map i) hi
  have hj : VeryGeneral Z fun z => ∀ j, Nonempty (Chart (S.T j) (S.G j) z) := by
    apply VeryGeneral.forallNat
    intro j
    have he : VeryGeneral (S.T j).C (fun _ => True) :=
      (VeryGeneral.ofOpen ⊤ Set.univ_nonempty).imp fun _ _ => trivial
    exact (charts _ _ (S.map j) he).imp fun _ h => ⟨h.choose⟩
  have hcl : VeryGeneral Z fun z => IsClosed ({z} : Set Z.S) :=
    ⟨fun _ => ∅,fun _ => ⟨isClosed_empty,Set.empty_ne_univ⟩,fun _ h _ => h⟩
  refine ((hc.inter hj).inter hcl).imp ?_
  rintro z ⟨⟨⟨D,hb,K,B,v,hframe,ha,hbig,ho,hv,hrl⟩,hcharts⟩,hz⟩
  by_cases hgen : z = genericPoint Z.S
  · refine ⟨1,one_pos,Eventually.of_forall fun j C _ _ => ?_⟩
    have hall (x : Z.S) : x = z := by
      have hg : z ⤳ x := by rw [hgen];exact genericPoint_specializes _
      exact hg.mem_closed hz (Set.mem_singleton _)
    obtain ⟨x,y,hxy⟩ := C.nonconstant
    exact (hxy ((hall _).trans (hall _).symm)).elim
  let m := 1+η/S.t i
  have hk : η/S.t i < m := lt_add_of_pos_left _ one_pos
  have hm : 0 < m := (div_pos hη (S.T i).pos).trans hk
  have hb' : BoundAt (S.T i).b (S.T i).L D.y (6*(↑(d+1 : ℕ):ℝ)*S.t i/η) := by
    have hn : ((topologicalKrullDim X.S).unbotD 0).toNat = d+1 := by
      exact_mod_cast ((dimensionNat X).symm.trans hX)
    rwa [hn,div_mul_eq_mul_div] at hb
  obtain ⟨ε,hε,he⟩ := onlySmall hp (S.T i).model.1 ho (modelEffective _) (D.misses _ hv)
  have ht : Tendsto (fun j => m * S.t j) atTop (𝓝 0) := by
    simpa only [mul_zero] using S.tends.const_mul m
  have hfit : ∀ᶠ j in atTop, Nonempty (Fitted D v m η (2*(m+m)) (S.T j) (S.G j)) := by
    filter_upwards [eventually_gt_atTop i,ht.eventually (gt_mem_nhds hε)] with j hij he'
    obtain ⟨N⟩ := hcharts j
    obtain ⟨q⟩ := transition S i j hij.le
    exact fitAt hp hr hX (Nat.succ_pos _) hgen D N (S.map j) hη hm hk hb' v hv hframe ha hbig
      ho (he _ (mul_nonneg hm.le (S.T j).pos.le) he'.le) hrl q (S.decreasing hij)
  obtain ⟨j,⟨Q⟩⟩ := hfit.exists
  obtain ⟨c,hc,hq⟩ := Q.positive hz (by positivity)
  exact ⟨c,hc,hfit.mono fun i hi => hq hi.some⟩

theorem commonTail (S : MovingSequence P)
    (h : VeryGeneral Z fun z => ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, UniformSlope (S.G j) z c) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, VeryGeneral Z fun z => UniformSlope (S.G j) z c := by
  let I := {c : ℝ // 0 < c} × ℕ
  let Q : I → ℕ → (ℕ → ℝ) → Prop := fun i m d => ∀ j, i.2 ≤ j → i.1.val*m < d j
  have h' : VeryGeneral Z fun z => ∃ i, ∀ C : Curve Z, C.Vertical ζ → Meets C z →
      ∀ m, pointOrder C z m → ∀ d, (∀ j, GraphDegree (S.G j) C (d j)) → Q i m d := by
    apply h.imp
    rintro z ⟨c,hc,h⟩
    obtain ⟨i,hi⟩ := eventually_atTop.1 h
    exact ⟨(⟨c,hc⟩,i),fun C hv hm n hn d hd j hj => hi j hj C hv hm n hn _ (hd j)⟩
  obtain ⟨i,hi⟩ := uniformChoices P.base S.G Q h'
  refine ⟨i.1.val,i.1.property,?_⟩
  filter_upwards [eventually_ge_atTop i.2] with j hj
  apply (hi.inter (degreeMonotonicity P S)).imp
  rintro z ⟨h₁,h₂⟩ C hv hm n hn e he
  obtain ⟨d,hd,_⟩ := h₂ C hv hm
  rw [GraphDegree.unique P.base P.contraction.2.1 he (hd j).1]
  exact h₁ C hv hm n hn d (fun l => (hd l).1) j hj

end BCHM.NV.MovingPlace
end
