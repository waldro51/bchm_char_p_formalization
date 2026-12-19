module
public import BCHM.Session3.GraphPerturbation
import BCHM.Session3.ZeroSlopes
import BCHM.Session3.AmpleModels
import BCHM.Session2.DilutionDescent
import BCHM.Session4.ExPullback
import BCHM.Session5.Vertices
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! The horizontal upper bound can be chosen before the first program.
Move the polarization once, with enough room for this upper bound, and
reserve a positive part in the fractional boundary. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison Dilution Session1 Session3.Zero Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W : Variety k}
  {D H K B : Divisor X} {p : ℕ} [CharP k p]

theorem graph_free (a : Modification X Y) (b : Modification Y W)
    (hw : IsAffine W.S) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {L : Divisor Y} (hl : AmpleCartier b.f L) (hh : PullsTo a L H)
    (n : ℕ) (hn : 0 < n) : FreeRational (n • H) := by
  have ha := Session3.Models.natAmpleCartier hl hn
  have hr := ratOfQC (show QCartier (n • L) from ⟨1,one_pos,by simpa using ha.1⟩)
  obtain ⟨m,M,hm,hM⟩ := Completion.free_ample b hw hy hr (ampleOfCartier ha)
  have h' : PullsTo a M.D (m • n • H) := by
    rw [hM,← Nat.cast_smul_eq_nsmul ℝ m,← Nat.cast_smul_eq_nsmul ℝ m,
      ← Nat.cast_smul_eq_nsmul ℝ n,← Nat.cast_smul_eq_nsmul ℝ n]
    exact Session4.pullsSmul a (Session4.pullsSmul a hh n) m
  have := M.finite
  obtain ⟨V,hv,hs,hf⟩ := pullSystem a hy h' M.V M.sections M.free
  obtain ⟨P,hP,hc⟩ := M.cartier.pull hy a
  have he : P = m • n • H := by
    ext Q
    exact (hP Q).unique (h' Q) hy
  exact ⟨m,⟨_,he ▸ hc,V,hv,hs,hf⟩,hm,rfl⟩

theorem graph_scaling (hp : p.Prime) (hf : QFactorial X) (h : Dlt K B)
    (hh : ∀ n : ℕ, 0 < n → FreeRational (n • H)) (v : ℝ) :
    ∃ G : Divisor X, 0 ≤ G ∧ RationalDiv G ∧ QPrincipal (G-H) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ v → Dlt K (B+t • G) ∧
        (∀ P : Prime X, (B+t • G) P = 1 ↔ B P = 1) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 v)
  have hn' : 0 < (n : ℝ) := (le_max_left _ _).trans_lt hn
  obtain ⟨J,hJ,hq,he,hlt⟩ :=
    graph_perturbation hp hf h (hh n (by exact_mod_cast hn'))
  let G := (n : ℝ)⁻¹ • J
  refine ⟨G,smul_nonneg (inv_nonneg.mpr hn'.le) hJ,?_,?_,fun t ht hv => ?_⟩
  · simpa only [Rat.cast_inv,Rat.cast_natCast] using rat_scale hq (n : ℚ)⁻¹
  · have hc := qprincipal_scale he (n : ℚ)⁻¹
    rw [Rat.cast_inv,Rat.cast_natCast,smul_sub,← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ hn'.ne'] at hc
    exact hc
  · have htn : t / (n : ℝ) < 2 := (div_lt_iff₀ hn').mpr (by
      linarith [(le_max_right (0:ℝ) v).trans_lt hn])
    rw [show t • G = (t / (n:ℝ)) • J by rw [div_eq_mul_inv]; exact smul_smul _ _ _]
    exact hlt _ (div_nonneg ht hn'.le) htn

theorem positive_perturbation (E A : Divisor X)
    (ha : ∀ P, A P ≠ 0 → 0 < E P) :
    ∃ r : ℚ, 0 < r ∧ (∀ P : Prime X, 0 < E P → 0 < (E+(r:ℝ) • A) P) ∧
      ∀ P : Prime X, E P = 0 → (E+(r:ℝ) • A) P = 0 := by
  have hδ : ∀ P ∈ A.support, ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℝ, 0 ≤ s → s < δ → 0 < E P + s * A P := by
    intro P hP
    have h₀ := ha P (Finsupp.mem_support_iff.mp hP)
    by_cases h : 0 ≤ A P
    · exact ⟨1,one_pos,fun s hs _ => add_pos_of_pos_of_nonneg h₀ (mul_nonneg hs h)⟩
    have hn := neg_pos.mpr (lt_of_not_ge h)
    exact ⟨E P / (-A P),div_pos h₀ hn,fun s _ hs =>
      by linarith [(lt_div_iff₀ hn).mp hs]⟩
  choose δ hd hsmall using hδ
  let d : {P // P ∈ A.support} → ℝ := fun i => δ i.val i.property
  let T : Finset ℝ := insert 1 (A.support.attach.image d)
  have ht : T.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  have hp : 0 < T.min' ht := by
    rcases Finset.mem_insert.mp (T.min'_mem ht) with h|h
    · rw [h];exact one_pos
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
    exact (show 0 < d i from hd i.val i.property).trans_eq e
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hp
  have hr0 : 0 < r := by exact_mod_cast hr
  refine ⟨r,hr0,fun P hP => ?_,fun P hP => ?_⟩
  · by_cases h : P ∈ A.support
    · have hm : d ⟨P,h⟩ ∈ T := Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem d (Finset.mem_attach _ _))
      have hl : T.min' ht ≤ δ P h := Finset.min'_le T _ hm
      exact hsmall P h r hr.le (hr'.trans_le hl)
    · simpa [Finsupp.notMem_support_iff.mp h] using hP
  · have hz : A P = 0 := by_contra fun hn => (ha P hn).ne' hP
    simp [hz,hP]

private theorem scaled_ample {π : X.S ⟶ W.S} (h : Ample π D)
    {r : ℝ} (hr : 0 < r) : Ample π (r • D) := by
  obtain ⟨n,c,L,hL,rfl⟩ := h
  exact ⟨n,fun i => r*c i,L,fun i => ⟨mul_pos hr (hL i).1,(hL i).2⟩,
    by simp only [Finset.smul_sum,smul_smul]⟩

private theorem lies_in_fraction {A : Divisor X} (ha : 0 ≤ A)
    (hle : A ≤ B) (hfl : ∀ P, B P = 1 → A P = 0) : A ≤ Fraction B := by
  intro P
  rw [Fraction,Finsupp.filter_apply]
  split
  · exact hle P
  · exact (hfl P (by tauto)).le

/-- Initial data for both programs, with an arbitrary prescribed upper
parameter for the second program. -/
structure GraphStart (a : Modification X W) (K B H : Divisor X) (v : ℝ) where
  G : Divisor X
  E : Divisor X
  C : Divisor X
  A : Divisor X
  pair : Dlt K G
  rat : RationalDiv G
  adjoint : GraphAdjoint a K G E
  floors : ∀ P, G P = 1 ↔ B P = 1
  ample : Ample a.f A
  positive : 0 ≤ A
  small : A ≤ Fraction G
  rational : RationalDiv A
  scaling : QPrincipal (C-H)
  effective : 0 ≤ C
  rc : RationalDiv C
  reserve : ∃ t : ℝ, 0 < t ∧ t • C ≤ Fraction G
  upper : Dlt K (G+v • C)
  upper_small : A ≤ Fraction (G+v • C)

/-- The same construction when the support is prescribed before changing
the base. Some of its primes may dominate divisors of the new base. -/
structure FloorStart (a : Modification X W) (K B H E₀ : Divisor X) (v : ℝ) where
  G : Divisor X
  E : Divisor X
  C : Divisor X
  A : Divisor X
  pair : Dlt K G
  rat : RationalDiv G
  principal : QPrincipal (K+G-E)
  nonneg : 0 ≤ E
  support : ∀ P, 0 < E P ↔ 0 < E₀ P
  base : B ≤ G
  floors : ∀ P, G P = 1 ↔ B P = 1
  ample : Ample a.f A
  positive : 0 ≤ A
  small : A ≤ Fraction G
  rational : RationalDiv A
  scaling : QPrincipal (C-H)
  effective : 0 ≤ C
  rc : RationalDiv C
  reserve : ∃ t : ℝ, 0 < t ∧ t • C ≤ Fraction G
  upper : Dlt K (G+v • C)
  upper_small : A ≤ Fraction (G+v • C)

theorem floor_start (hp : p.Prime) (a : Modification X W) (hw : IsAffine W.S)
    (hf : QFactorial X) (h : Dlt K B) (hb : RationalDiv B)
    {E : Divisor X} (he : QPrincipal (K+B-E)) (he' : 0 ≤ E)
    (A : Divisor X) (ha : AmpleCartier a.f A)
    (ha' : ∀ P, A P ≠ 0 → 0 < E P) (hH : Cartier H)
    (hh : ∀ n : ℕ, 0 < n → FreeRational (n • H)) (v : ℝ) (hv : 0 ≤ v) :
    Nonempty (FloorStart a K B H E v) := by
  have hx := h.1.2.1.1
  obtain ⟨r,hr,hpos,hzero⟩ := positive_perturbation E A ha'
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  obtain ⟨δ,hδ,hamp⟩ := ampleOpen a.f a.projective hx _ (-H)
    (scaled_ample (ampleOfCartier ha) hr') (realCartierOfFactorial hf _)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hδ
  let D := (r:ℝ) • A - (q:ℝ) • H
  have hd : Ample a.f D := by
    simpa only [smul_neg,← sub_eq_add_neg] using hamp q (by rwa [abs_of_pos hq])
  have hrat {L : Divisor X} (hL : Cartier L) : RationalDiv L :=
    ratOfQC ⟨1,one_pos,by simpa using hL⟩
  have hD : RationalDiv D := rat_sub (rat_scale (hrat ha.1) r) (rat_scale (hrat hH) q)
  obtain ⟨U,hU,hu,hcor,hall⟩ := graph_perturbation hp hf h
    (Completion.free_ample a hw hx hD hd)
  have hd' := qprincipal_ample a.f a.projective hx hf hd hcor
  obtain ⟨h₁,hf₁⟩ := hall 1 zero_le_one one_lt_two
  rw [one_smul] at h₁ hf₁
  obtain ⟨C,hC,hc,hC',ht⟩ := graph_scaling hp hf h₁ hh ((q:ℝ)+v)
  obtain ⟨h₂,hf₂⟩ := ht q hq.le (le_add_of_nonneg_right hv)
  obtain ⟨h₃,hf₃⟩ := ht _ (add_nonneg hq.le hv) le_rfl
  let G := B+U+(q:ℝ) • C
  let F := E+(r:ℝ) • A
  have floor (P) : G P = 1 ↔ B P = 1 := (hf₂ P).trans (hf₁ P)
  have hflat (P) (hP : B P = 1) : U P = 0 ∧ C P = 0 := by
    have h1 := (hf₁ P).mpr hP
    have h2 := (hf₂ P).mpr h1
    rw [Finsupp.add_apply,h1,Finsupp.smul_apply,smul_eq_mul] at h2
    rw [Finsupp.add_apply,hP] at h1
    exact ⟨by linarith,(mul_eq_zero.mp (show (q:ℝ)*C P = 0 by linarith)).resolve_left hq.ne'⟩
  have hpos' (P) : 0 < F P ↔ 0 < E P := by
    refine ⟨fun hP => ?_,hpos P⟩
    exact lt_of_le_of_ne (he' P) (fun e => hP.ne' (hzero P e.symm))
  have hprincipal : QPrincipal (K+G-F) := by
    have hh' := qprincipal_sum (qprincipal_sum he hcor) (qprincipal_scale hC' q)
    rwa [show K+G-F = K+B-E+(U-D)+(q:ℝ) • (C-H) by unfold G F D; module]
  have hF : 0 ≤ F := by
    intro P
    by_cases hP : 0 < E P
    · exact ((hpos' P).mpr hP).le
    exact (hzero P (le_antisymm (le_of_not_gt hP) (he' P))).symm.le
  have hu' : U ≤ B+U := le_add_of_nonneg_left h.1.1
  have hqC := smul_nonneg hq.le hC
  have huG : U ≤ G := hu'.trans (le_add_of_nonneg_right hqC)
  have huv : G+v • C = B+U+((q:ℝ)+v) • C := by rw [add_smul,← add_assoc]
  refine ⟨⟨G,F,C,U,h₂,ratAdd (ratAdd hb hu) (rat_scale hc q),hprincipal,hF,hpos',
    (le_add_of_nonneg_right hU).trans (le_add_of_nonneg_right hqC),floor,hd',hU,
    lies_in_fraction hU huG (fun P hP => (hflat P ((floor P).mp hP)).1),hu,hC',hC,hc,
    ⟨q,hq,?_⟩,huv.symm ▸ h₃,?_⟩⟩
  · refine lies_in_fraction hqC (le_add_of_nonneg_left h₁.1.1) (fun P hP => ?_)
    rw [Finsupp.smul_apply,(hflat P ((floor P).mp hP)).2,smul_zero]
  · refine lies_in_fraction hU (huG.trans (le_add_of_nonneg_right (smul_nonneg hv hC))) ?_
    intro P hP
    rw [huv,hf₃,hf₁] at hP
    exact (hflat P hP).1

theorem graph_start (hp : p.Prime) (a : Modification X W) (hw : IsAffine W.S)
    (hf : QFactorial X) (h : Dlt K B) (hb : RationalDiv B)
    {E : Divisor X} (he : GraphAdjoint a K B E)
    (A : Divisor X) (ha : AmpleCartier a.f A)
    (ha' : ∀ P, A P ≠ 0 → Exceptional a P) (hH : Cartier H)
    (hh : ∀ n : ℕ, 0 < n → FreeRational (n • H)) (v : ℝ) (hv : 0 ≤ v) :
    Nonempty (GraphStart a K B H v) := by
  obtain ⟨g⟩ := floor_start hp a hw hf h hb he.principal he.effective A ha
    (fun P hP => (he.positive P).mpr (ha' P hP)) hH hh v hv
  exact ⟨⟨g.G,g.E,g.C,g.A,g.pair,g.rat,
    ⟨g.principal,g.nonneg,fun P => (g.support P).trans (he.positive P),
      fun P hP => (g.floors P).mpr (he.reduced P hP)⟩,g.floors,g.ample,g.positive,
    g.small,g.rational,g.scaling,g.effective,g.rc,g.reserve,g.upper,g.upper_small⟩⟩

end BCHM.Graphs
end
