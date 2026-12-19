module

public import BCHM.BasePointFreeStages
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
variable {K Δ L J : Divisor X}

/-- The part of the crepant boundary in excess of one, on the fixed
resolution at the selected positive threshold. -/
def Thresholds.remainder (T : Thresholds K Δ L J π) (E : Prime T.W) : Divisor T.W :=
  Finsupp.onFinset T.E
    (fun P => if P ∈ T.E then max (T.G P + T.level E * T.v P - T.a P) 0 else 0)
    (by intro P hp; by_contra hn; simp [hn] at hp)

theorem Thresholds.remainder_nonnegative (T : Thresholds K Δ L J π) (E : Prime T.W) :
    0 ≤ T.remainder E := by
  intro P
  simp only [Thresholds.remainder,Finsupp.onFinset_apply,Finsupp.zero_apply]
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem Thresholds.remainder_support (T : Thresholds K Δ L J π)
    (E : Prime T.W) (he : E ∈ T.E) (hv : 0 < T.v E) (P : Prime T.W) :
    P ∈ (T.remainder E).support ↔ P ∈ T.E ∧ 0 < T.v P ∧ T.level P < T.level E := by
  have hpos : 0 < T.level E := div_pos (sub_pos.mpr (T.small.2.2 E he).2) hv
  by_cases hP : P ∈ T.E
  · simp only [Finsupp.mem_support_iff,Thresholds.remainder,Finsupp.onFinset_apply,
      if_pos hP,hP,if_true,true_and]
    constructor
    · intro h
      have h' : 0 < T.G P + T.level E * T.v P - T.a P := by
        by_contra! h'
        exact h (max_eq_right h')
      have hv' : 0 < T.v P := by
        by_contra! hv'
        have hmul := mul_nonpos_of_nonneg_of_nonpos hpos.le hv'
        linarith only [(T.small.2.2 P hP).2,h',hmul]
      refine ⟨hv', (div_lt_iff₀ hv').mpr ?_⟩
      linarith only [h']
    · rintro ⟨hv',hl⟩
      have h' := (div_lt_iff₀ hv').mp hl
      rw [max_eq_left (by linarith only [h'])]
      exact ne_of_gt (by linarith only [h'])
  · simp [Thresholds.remainder,hP]

theorem Thresholds.remainderImage (T : Thresholds K Δ L J π)
    (E : Prime T.W) (he : E ∈ T.E) (hv : 0 < T.v E) :
    T.w.f '' support (T.remainder E) = T.before (T.level E) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨P,hP,hyP⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨hp,hv',hl⟩ := (T.remainder_support E he hv P).mp hP
    exact Set.mem_iUnion₂.mpr ⟨P,hp,Set.mem_iUnion₂.mpr ⟨hv',hl,⟨y,hyP,rfl⟩⟩⟩
  · intro hx
    obtain ⟨P,hp,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hv',hl,y,hy,rfl⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨y,Set.mem_iUnion₂.mpr ⟨P,(T.remainder_support E he hv P).mpr ⟨hp,hv',hl⟩,hy⟩,rfl⟩

end BCHM.BPF
end
