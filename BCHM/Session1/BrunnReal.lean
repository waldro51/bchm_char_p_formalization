module

public import BCHM.Session1.BrunnGrowth
public import BCHM.Session1.BrunnSeries
public import BCHM.Session1.TopApprox
import BCHM.Session1.AmpleTwist
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real log concavity by simultaneous rational approximation. The
perturbation result used here follows directly from ample twisting. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.Session1.Brunn
open BCHM.Session1.Top Session5
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {n : ℕ} {I : (Fin n → Divisor X) → ℝ} {H D : Divisor X}

theorem ProductBound.integral (hp : ProductBound k X.F n)
    (hx : IsNormal X.S) (hx' : IsHProjective X.toSpec) (hu : IsIso U.toSpec)
    (hπ : ProjectiveOver π) (dx : topologicalKrullDim X.S = n)
    (hi : Degree.Normalized π I) (hh : IntegralAmple π H) (hd : IntegralAmple π D) :
    4^n * diag I H * diag I D ≤ diag I (H+D)^2 := by
  have hv := hp.volume hx hx' hu hπ dx hh hd
  unfold diag
  rw [hi.diagonal _ hh,hi.diagonal _ hd,hi.diagonal _ (hh.add hd)]
  convert mul_le_mul_of_nonneg_left hv (sq_nonneg (n.factorial : ℝ)) using 1 <;> ring

theorem ProductBound.real (hp : ProductBound k X.F n)
    (hx : IsNormal X.S) (hx' : IsHProjective X.toSpec) (hu : IsIso U.toSpec)
    (hπ : ProjectiveOver π) (dx : topologicalKrullDim X.S = n)
    (hi : Degree.Normalized π I) (hh : Ample π H) (hd : Ample π D) :
    4^n * diag I H * diag I D ≤ diag I (H+D)^2 := by
  obtain ⟨A,hA,gA⟩ := approximation hi.linear hh
  obtain ⟨B,hB,gB⟩ := approximation hi.linear hd
  obtain ⟨C,hC,gC⟩ := approximation hi.linear (add_ample hh hd)
  obtain ⟨φ,d,he,hφ⟩ := approximate (A ∪ B ∪ C) (by
    intro x h
    simp only [Finset.mem_union] at h
    exact h.elim (fun h => h.elim (hA _) (hB _)) (hC _))
  have a := gA φ d he (fun x hx => hφ x (by simp [hx]))
  have b := gB φ d he (fun x hx => hφ x (by simp [hx]))
  have c := gC φ d he (fun x hx => hφ x (by simp [hx]))
  have fa := a.2 0 realZero
  have fb := b.2 0 realZero
  have fc := c.2 0 realZero
  simp only [smul_zero,add_zero,map_add] at fa fb fc
  apply le_of_tendsto_of_tendsto ((fa.const_mul ((4:ℝ)^n)).mul fb) (fc.pow 2)
  filter_upwards with m
  rw [← mul_div_assoc ((4:ℝ)^n),div_mul_div_comm,div_pow,sq ((d m : ℝ)^n)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact hp.integral hx hx' hu hπ dx hi (a.1 m).1 (b.1 m).1

private lemma ample_shift (hx : IsNormal X.S) (hu : IsIso U.toSpec)
    (hh : IntegralAmple π H) (hd : RCartier D) :
    ∃ r : ℝ, Ample π (r • H + D) := by
  have aux {A : Divisor X} (ha : Cartier A) (c : ℝ) :
      ∃ r : ℝ, Ample π (r • H + c • A) := by
    rcases lt_trichotomy 0 c with hc|hc|hc
    · obtain ⟨m,hm⟩ := (ample_twists hx hu hh ha).exists
      refine ⟨c*m,?_⟩
      rw [mul_smul,Nat.cast_smul_eq_nsmul,← smul_add,add_comm]
      exact pos_ample hm.2 hc
    · exact ⟨1,by simpa [← hc] using hh.2⟩
    obtain ⟨m,hm⟩ := (ample_twists hx hu hh (cartier_neg ha)).exists
    refine ⟨-c*m,?_⟩
    have h := pos_ample hm.2 (neg_pos.mpr hc)
    rwa [mul_smul,Nat.cast_smul_eq_nsmul,add_comm,
      show c • A = (-c) • (-A) by simp,← smul_add]
  obtain ⟨r,x,A,ha,rfl⟩ := hd
  suffices ∀ s : Finset (Fin r), ∃ t : ℝ, Ample π (t • H + ∑ i ∈ s, x i • A i)
    from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simpa using hh.2⟩
  | @insert j s hj ih =>
    obtain ⟨a,h⟩ := aux (ha j) (x j)
    obtain ⟨b,h'⟩ := ih
    refine ⟨a+b,?_⟩
    rw [Finset.sum_insert hj,add_smul,add_add_add_comm]
    exact add_ample h h'

theorem perturb (hx : IsNormal X.S) (hu : IsIso U.toSpec) (hh : IntegralAmple π H)
    (hd : RCartier D) : ∀ᶠ t : ℝ in 𝓝 0, Ample π (H + t • D) := by
  obtain ⟨a,ha⟩ := ample_shift hx hu hh hd
  have hn : RCartier (-D) := by simpa using realSub realZero hd
  obtain ⟨b,hb⟩ := ample_shift hx hu hh hn
  have aux {E : Divisor X} {x y : ℝ} (h : Ample π (x • H + E))
      (hy : 0 < y) (hxy : y*x < 1) : Ample π (H + y • E) := by
    have hg := add_ample (pos_ample hh.2 (sub_pos.mpr hxy)) (pos_ample h hy)
    rwa [smul_add,smul_smul,← add_assoc,← add_smul,sub_add_cancel,one_smul] at hg
  have h : Tendsto (fun t : ℝ => t*a) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const a)
  have h' : Tendsto (fun t : ℝ => -t*b) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).neg.mul_const b)
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),h'.eventually (gt_mem_nhds zero_lt_one)]
    with t ht ht'
  rcases lt_trichotomy 0 t with ht0|ht0|ht0
  · exact aux ha ht0 ht
  · simpa [← ht0] using hh.2
  simpa using aux hb (neg_pos.mpr ht0) ht'

end BCHM.Session1.Brunn
end
