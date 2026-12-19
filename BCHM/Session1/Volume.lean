module

public import BCHM.Session1.HilbertDegree
public import BCHM.Session1.MultiGrowth
public import BCHM.Session1.PositiveGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The leading coefficient of section growth on the ample semigroup. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Pointwise Topology
universe u
namespace BCHM.Session1
attribute [local instance] Variety.scalars

lemma polynomial_limit (P : Polynomial ℚ) :
    Tendsto (fun m : ℕ => ((P.eval (m : ℚ) : ℚ) : ℝ) / (m : ℝ)^P.natDegree)
      atTop (𝓝 (P.leadingCoeff : ℝ)) := by
  let c (i : ℕ) (m : ℕ) := (P.coeff i : ℝ) * (m : ℝ)^i
  have h (i : ℕ) : Tendsto (fun m : ℕ => c i m / (m : ℝ)^i) atTop (𝓝 (P.coeff i : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact (mul_div_cancel_right₀ _ (pow_ne_zero i (Nat.cast_ne_zero.mpr hm.ne'))).symm
  have he (i : ℕ) (hi : i ∈ Finset.range P.natDegree) :=
    Multi.lower_degree (h i) (Finset.mem_range.mp hi)
  have hh := (tendsto_finsetSum _ he).add (h P.natDegree)
  rw [Finset.sum_const_zero,zero_add,Polynomial.coeff_natDegree] at hh
  refine hh.congr' ?_
  filter_upwards with m
  simp only [Polynomial.eval_eq_sum_range,Rat.cast_add,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,
    Finset.sum_range_succ,add_div,Finset.sum_div,c]

variable {k : Type u} [Field k] {X U : Variety k} {D H : Divisor X}
  {π : X.S ⟶ U.S} {n : ℕ}

def IntegralAmple (π : X.S ⟶ U.S) (D : Divisor X) := Cartier D ∧ Ample π D

lemma add_ample (ha : Ample π D) (hb : Ample π H) : Ample π (D+H) := by
  obtain ⟨m,c,F,hF,rfl⟩ := ha
  obtain ⟨n,d,G,hG,rfl⟩ := hb
  refine ⟨m+1+n,Fin.append (m := m+1) (n := n+1) c d,
    Fin.append (m := m+1) (n := n+1) F G,?_,?_⟩
  · intro i
    induction i using Fin.addCases (m := m+1) (n := n+1) with
    | left j => simpa only [Fin.append_left] using hF j
    | right j => simpa only [Fin.append_right] using hG j
  · erw [Fin.sum_univ_add (a := m+1) (b := n+1)]
    simp only [Fin.append_left,Fin.append_right]

lemma pos_ample (ha : Ample π D) {t : ℝ} (ht : 0 < t) : Ample π (t • D) := by
  obtain ⟨n,c,B,hB,rfl⟩ := ha
  exact ⟨n,fun i => t*c i,B,fun i => ⟨mul_pos ht (hB i).1,(hB i).2⟩,
    by simp only [Finset.smul_sum,mul_smul]⟩

lemma IntegralAmple.add (hd : IntegralAmple π D) (hh : IntegralAmple π H) :
    IntegralAmple π (D+H) := ⟨cartier_add hd.1 hh.1,add_ample hd.2 hh.2⟩

lemma IntegralAmple.multiple (hd : IntegralAmple π D) {m : ℕ} (hm : 0 < m) :
    IntegralAmple π (m • D) := by
  induction m, hm using Nat.le_induction with
  | base => simpa
  | succ m _ ih => rw [succ_nsmul]; exact ih.add hd

lemma IntegralAmple.sum {ι : Type*} (E : ι → Divisor X)
    (he : ∀ i, IntegralAmple π (E i)) (s : Finset ι) (h : s.Nonempty) :
    IntegralAmple π (∑ i ∈ s, E i) := by
  induction s using Finset.induction_on with
  | empty => simp at h
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simpa using he a
    exact (he a).add (ih hs)

def volume (n : ℕ) (D : Divisor X) : ℝ :=
  limUnder atTop (fun m : ℕ => (Module.finrank k (sections D m) : ℝ) / (m : ℝ)^n)

theorem volume_spec (hx : IsNormal X.S) (hu : IsIso U.toSpec) (hπ : ProjectiveOver π)
    (hd : topologicalKrullDim X.S = n) (h : IntegralAmple π D) :
    0 < volume n D ∧ Tendsto
      (fun m : ℕ => (Module.finrank k (sections D m) : ℝ) / (m : ℝ)^n)
      atTop (𝓝 (volume n D)) := by
  obtain ⟨P,he,hp,hP⟩ := sections_hilbert hx hu hπ h.1 h.2 hd
  have hl : Tendsto (fun m : ℕ => (Module.finrank k (sections D m) : ℝ) / (m : ℝ)^n)
      atTop (𝓝 (P.leadingCoeff : ℝ)) := by
    rw [← he]
    refine (polynomial_limit P).congr' ?_
    filter_upwards [hP] with m hm
    rw [hm,Rat.cast_natCast]
  unfold volume
  rw [hl.limUnder_eq]
  exact ⟨by exact_mod_cast hp,hl⟩

theorem volume_scale (hx : IsNormal X.S) (hu : IsIso U.toSpec) (hπ : ProjectiveOver π)
    (hd : topologicalKrullDim X.S = n) (h : IntegralAmple π D) {r : ℕ} (hr : 0 < r) :
    volume n (r • D) = volume n D * (r : ℝ)^n := by
  have hl := growth_multiple hr (volume_spec hx hu hπ hd h).2
  unfold volume
  refine Tendsto.limUnder_eq (hl.congr' ?_)
  filter_upwards with m
  have he : sections (r • D) m = sections D (m*r) := by
    rw [← section_scale,smul_smul,section_scale]
  rw [he]

theorem positive_grid (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hu : IsIso U.toSpec) (hπ : ProjectiveOver π) (hd : topologicalKrullDim X.S = n)
    {r : ℕ} [NeZero r] (E : Fin r → Divisor X) (he : ∀ i, IntegralAmple π (E i)) :
    Multi.Positive n (fun p : Fin r → ℕ => volume n (∑ i, p i • E i)) := by
  choose b hb A ha using fun i => ample_generating hx hu hπ (he i).1 (he i).2
  let d := ∏ i, b i
  have hd' : 0 < d := Finset.prod_pos fun i _ => hb i
  choose c hc using fun i => Finset.dvd_prod_of_mem b (Finset.mem_univ i)
  let B (i : Fin r) : Submodule k X.F := A i ^ c i
  have hB (i : Fin r) : Generating (d • E i) (B i) := by
    have hd'' : d = b i * c i := hc i
    have hci : 0 < c i := Nat.pos_of_ne_zero fun e => hd'.ne' (by rw [hd'',e,mul_zero])
    rw [hd'',Nat.mul_comm,mul_smul]
    exact (ha i).pow hci
  let H := fun p : Fin r → ℕ => ∑ i, p i • E i
  have hh (p : Fin r → ℕ) (h : ∀ i, 0 < p i) : IntegralAmple π (H p) :=
    IntegralAmple.sum _ (fun i => (he i).multiple (h i)) _ Finset.univ_nonempty
  have hl : Multi.Positive n (fun p => volume n (d • H p)) := by
    refine Multi.positive_product B (fun i => (hB i).fg) _ fun p hp' => ?_
    have hg : Generating (d • H p) (∏ i, B i ^ p i) := by
      unfold H
      rw [Finset.smul_sum]
      simp_rw [smul_comm d]
      exact generating_product _ _ (fun i => (hB i).pow (hp' i)) _ Finset.univ_nonempty
    exact hg.growth hx hp hu hπ (volume_spec hx hu hπ hd ((hh p hp').multiple hd')).2
  refine (hl.scale (inv_nonneg.mpr (show 0 ≤ (d : ℝ)^n by positivity))).congr ?_
  intro p h
  change volume n (H p) = _ * volume n (d • H p)
  rw [volume_scale hx hu hπ hd (hh p h) hd',mul_comm (volume n (H p)),inv_mul_cancel_left₀ (by positivity)]

end BCHM.Session1
end
