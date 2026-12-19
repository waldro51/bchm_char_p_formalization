module

public import BCHM.Types.Graphs
public import BCHM.Valuations
public import BCHM.Session3.ValShift
import BCHM.Session3.ValCanonical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compactness for the fixed subboundary of a bare chart. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {T : Variety k}

namespace Chart

def bareBoundary (Z : Chart T) := (1-(Z.q:ℝ)) • Z.S.divisor

lemma barePair (Z : Chart T) : SubPair Z.K Z.bareBoundary :=
  ⟨Z.data.2.1.1.2.1.1, Z.data.2.1.1.2.1.2.1, realCartierOfFactorial Z.data.1 _⟩

lemma bareKlt [PerfectField k] (Z : Chart T) : Klt Z.K Z.bareBoundary := by
  have hplt : Plt Z.K Z.S.divisor := by simpa using Z.data.2.1
  have hx := Z.barePair.1
  have hq : 0 < (Z.q : ℝ) := by exact_mod_cast Z.slope.1
  have hc := realCartierOfFactorial Z.data.1
  intro W hw a
  obtain ⟨L,⟨hL,hK⟩,-⟩ := canonicalLift a hx hw Z.K Z.barePair.2.1
  obtain ⟨G,hG,_,hg⟩ := pullbackExists hx hw a _ Z.barePair.2.2
  obtain ⟨H,hH,-⟩ := pullbackExists hx hw a Z.S.divisor (hc _)
  have hn := effectivePullback a hx hw _ _ (hc _) hplt.1.1 hH
  refine ⟨L,hL,hK,fun E => ⟨G E,hG E,?_⟩⟩
  by_cases he : Order.coheight (a.f E.val) = 1
  · let P : Prime Z.Y := ⟨a.f E.val,he⟩
    rw [hg P E rfl,hK P E rfl,Finsupp.add_apply]
    have hB : Z.bareBoundary P < 1 := by
      by_cases h : Z.S = P <;> simp [bareBoundary,Prime.divisor,h,hq]
    linarith
  have hh := pullbackLinear a _ _ _ _ hG hH (Z.q:ℝ)
  rw [add_assoc,bareBoundary,← add_smul,sub_add_cancel,one_smul] at hh
  have hd : LogDiscrepancy a Z.K Z.S.divisor E (1 + L E - (G + (Z.q:ℝ) • H) E) :=
    ⟨L,hL,hK,by rw [sub_sub_cancel]; exact hh E⟩
  have hp := hplt.2 W hw a E he _ hd
  rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hp
  linarith [mul_nonneg hq.le (show 0 ≤ H E from hn E)]

lemma q_iff [PerfectField k] (Z : Chart T) (u : T.F → ℝ) (a : ℝ) :
    Z.Q u a ↔ PairDiscrepancy Z.K Z.bareBoundary (u ∘ Z.ι.symm) a := by
  have hc := realCartierOfFactorial Z.data.1
  constructor
  · rintro ⟨b,s,hb,hs,rfl⟩
    have h0 : SubPair Z.K 0 := ⟨Z.barePair.1,Z.barePair.2.1,hc _⟩
    apply (Discrepancy.pair_zero hb h0).shift_factorial Z.data.1
    rw [sub_zero]
    exact hs.boundary_smul _
  · intro ha
    obtain ⟨s,hs⟩ := RCartier.value_exists Z.S.divisor (hc _) ha.2.1
    have hneg : Value (u ∘ Z.ι.symm) (0 - Z.bareBoundary) (-(1-(Z.q:ℝ))*s) := by
      rw [zero_sub,bareBoundary,← neg_smul]
      exact hs.boundary_smul _
    exact ⟨_,s,⟨Z.K,ha.shift_factorial Z.data.1 hneg⟩,hs,by ring⟩

lemma normalized {Z : Chart T} (h : Z.Q Z.v Z.q) :
    Z.Q (fun f => Z.v f / Z.q) 1 := by
  obtain ⟨a,s,⟨K,ha⟩,hs,hq⟩ := h
  have hp : 0 < (Z.q:ℝ) := by exact_mod_cast Z.slope.1
  have he : (fun f => Z.v f / Z.q) ∘ Z.ι.symm =
      fun f => (Z.q:ℝ)⁻¹ * (Z.v ∘ Z.ι.symm) f := by
    funext f
    simp [div_eq_inv_mul]
  unfold Q
  rw [he]
  refine ⟨_,_,⟨K,ha.rescale (inv_pos.mpr hp)⟩,hs.rescale (inv_pos.mpr hp),?_⟩
  calc
    (1:ℝ) = (Z.q:ℝ)⁻¹ * (a - (1-(Z.q:ℝ))*s) := by rw [← hq,inv_mul_cancel₀ hp.ne']
    _ = _ := by ring

lemma compact_Q [IsAlgClosed k] {p : ℕ} [CharP k p] (Z : Chart T) (hp : p.Prime) :
    IsCompact {u : T.F → ℝ | ∃ a ≤ 1, Z.Q u a} := by
  let e : (Z.Y.F → ℝ) → T.F → ℝ := fun w => w ∘ Z.ι
  have hc : Continuous e := continuous_pi fun f => continuous_apply (Z.ι f)
  have h := compactPairSublevel hp Z.a Z.affine Z.K _ Z.barePair Z.bareKlt 1
  have he : {u : T.F → ℝ | ∃ a ≤ 1, Z.Q u a} =
      e '' {w | ∃ a ≤ 1, PairDiscrepancy Z.K Z.bareBoundary w a} := by
    ext u
    constructor
    · rintro ⟨a,ha,hq⟩
      exact ⟨u ∘ Z.ι.symm,⟨a,ha,(Z.q_iff u a).mp hq⟩,by ext f; simp [e]⟩
    · rintro ⟨w,⟨a,ha,hq⟩,rfl⟩
      refine ⟨a,ha,(Z.q_iff _ a).mpr ?_⟩
      rwa [show (e w ∘ Z.ι.symm) = w by ext f; simp [e]]
  rw [he]
  exact h.image hc

end Chart
end BCHM.Graphs
end
end
