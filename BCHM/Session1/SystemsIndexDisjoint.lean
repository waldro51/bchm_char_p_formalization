module

public import BCHM.Session1.SystemsIndexProjection
import BCHM.Session1.BrunnSeries
import BCHM.Session1.Pencil
import BCHM.Session1.JetLength
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Two effective divisors with disjoint divisorial supports intersect
nonnegatively against powers of an ample divisor. The comparison is
a second difference of Hilbert growth using the two defining sections.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Bounded.Index
open Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {W Z : Variety k} {π : W.S ⟶ Z.S}
    {H A B D : Divisor W} {n : ℕ}

private theorem sections_mono (hw : IsNormal W.S) (h : A ≤ B) :
    sections A 1 ≤ sections B 1 := by
  intro t ht
  by_cases hn : t = 0
  · rw [hn];exact zero_mem _
  exact (Session1.Top.mem hw hn).mpr fun P =>
    ((Session1.Top.mem hw hn).mp ht P).trans (add_le_add le_rfl (h P))

private theorem sections_bound (hw : IsNormal W.S) (hz : IsIso Z.toSpec)
    (hπ : ProjectiveOver π) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : ∀ Q, A Q = 0 ∨ B Q = 0) (D : Divisor W) :
    hZero (A+D) + hZero (B+D) ≤ hZero (A+B+D) + hZero D := by
  let V := sections (A+D) 1
  let U := sections (B+D) 1
  let T := sections (A+B+D) 1
  let M := sections D 1
  have : Module.Finite k V := Module.Finite.of_fg (sections_finite hw hz hπ _ _)
  have : Module.Finite k U := Module.Finite.of_fg (sections_finite hw hz hπ _ _)
  have : Module.Finite k T := Module.Finite.of_fg (sections_finite hw hz hπ _ _)
  have : Module.Finite k M := Module.Finite.of_fg (sections_finite hw hz hπ _ _)
  have hs : V ⊔ U ≤ T := sup_le
    (sections_mono hw (add_le_add_left (le_add_of_nonneg_right hb) _))
    (sections_mono hw (add_le_add_left (le_add_of_nonneg_left ha) _))
  have hi : V ⊓ U ≤ M := by
    rintro t ⟨ht,ht'⟩
    by_cases hn : t = 0
    · rw [hn];exact zero_mem _
    apply (Session1.Top.mem hw hn).mpr
    intro P
    rcases hd P with h|h
    · simpa [h] using (Session1.Top.mem hw hn).mp ht P
    · simpa [h] using (Session1.Top.mem hw hn).mp ht' P
  change Module.finrank k V + Module.finrank k U ≤ Module.finrank k T + Module.finrank k M
  rw [← Submodule.finrank_sup_add_finrank_inf_eq V U]
  exact Nat.add_le_add (Submodule.finrank_mono hs) (Submodule.finrank_mono hi)

private theorem diag_bound (hw : IsNormal W.S) (hz : IsIso Z.toSpec)
    (hπ : ProjectiveOver π) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : ∀ Q, A Q = 0 ∨ B Q = 0)
    (I : IntersectionForm W n)
    (ha' : IntegralAmple π (A+D)) (hb' : IntegralAmple π (B+D))
    (hc' : IntegralAmple π (A+B+D)) (hd' : IntegralAmple π D) :
    I.value (fun _ => A+D) + I.value (fun _ => B+D) ≤
      I.value (fun _ => A+B+D) + I.value (fun _ => D) := by
  have h (L : Divisor W) (hl : IntegralAmple π L) :=
    I.normalized L hl.1 ⟨Z,π,hz,hπ,hl.2⟩
  apply le_of_tendsto_of_tendsto ((h _ ha').add (h _ hb')) ((h _ hc').add (h _ hd'))
  filter_upwards with m
  have h' := sections_bound hw hz hπ (nsmul_nonneg ha m) (nsmul_nonneg hb m)
    (fun Q => by simp only [Finsupp.smul_apply,nsmul_eq_mul];rcases hd Q with h|h <;> simp [h])
    (m • D)
  rw [← add_div,← add_div,← mul_add,← mul_add]
  simp only [smul_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h')
    (Nat.cast_nonneg _)) (by positivity)


private theorem normalize_diag (I : IntersectionForm W (n+2))
    (hh : RCartier H) (ha : RCartier A) {m : ℕ} (hm : 0 < m) :
    I.value (fun _ => A + m • H) =
      (m:ℝ)^(n+2) * I.value (fun _ => H + (m:ℝ)⁻¹ • A) := by
  have hi : Brunn.Form I.value := ⟨I.linear,I.symmetric⟩
  have he : A+m • H = (m:ℝ) • (H+(m:ℝ)⁻¹ • A) := by
    rw [smul_add,smul_smul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),
      one_smul,Nat.cast_smul_eq_nsmul,add_comm]
  rw [he]
  exact hi.linear.smul _ (fun _ => realAdd hh (realSmul ha _)) _

private theorem pair_nonnegative (hw : Graphs.Regular W) (I : IntersectionForm W (n+2))
    (he : ∀ᶠ m : ℕ in atTop, I.value (fun _ => A+m • H) + I.value (fun _ => B+m • H) ≤
      I.value (fun _ => A+B+m • H) + I.value (fun _ => m • H)) :
    0 ≤ I.pair H A B := by
  have hi : Brunn.Form I.value := ⟨I.linear,I.symmetric⟩
  obtain ⟨f,hf,ef⟩ := hi.second (hw.realCartier H) (hw.realCartier A)
  obtain ⟨g,hg,eg⟩ := hi.second (hw.realCartier H) (hw.realCartier B)
  obtain ⟨r,hr,er⟩ := hi.second (hw.realCartier H) (hw.realCartier (A+B))
  have hlim : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h : ∀ᶠ m : ℕ in atTop, f (m:ℝ)⁻¹ + g (m:ℝ)⁻¹ ≤ r (m:ℝ)⁻¹ := by
    filter_upwards [he,eventually_gt_atTop 0] with m hm hm'
    have h0 := normalize_diag I (hw.realCartier H) (hw.realCartier 0) hm'
    simp only [zero_add,smul_zero,add_zero] at h0
    rw [normalize_diag I (hw.realCartier H) (hw.realCartier A) hm',
      normalize_diag I (hw.realCartier H) (hw.realCartier B) hm',
      normalize_diag I (hw.realCartier H) (hw.realCartier (A+B)) hm',h0,
      ← mul_add,← mul_add] at hm
    have hh := (mul_le_mul_iff_right₀ (show 0 < (m:ℝ)^(n+2) by positivity)).mp hm
    change Brunn.diag I.value _ + Brunn.diag I.value _ ≤
      Brunn.diag I.value _ + Brunn.diag I.value _ at hh
    rw [ef,eg,er] at hh
    have hlin : Brunn.diag (Brunn.fix I.value (A+B)) H =
        Brunn.diag (Brunn.fix I.value A) H + Brunn.diag (Brunn.fix I.value B) H :=
      map_add (slice hw I H) A B
    rw [hlin] at hh
    apply (mul_le_mul_iff_right₀ (show 0 < ((m:ℝ)⁻¹)^2 by positivity)).mp
    linarith only [hh]
  have hc := le_of_tendsto_of_tendsto ((hf.add hg).comp hlim) (hr.comp hlim) h
  let c := ((n:ℝ)+2)*(n+1)/2
  change c * I.pair H A A + c * I.pair H B B ≤ c * I.pair H (A+B) (A+B) at hc
  have hlin (D : Divisor W) :
      I.pair H (A+B) D = I.pair H A D + I.pair H B D := by
    simpa using I.pair_linear (hw.realCartier H) (hw.realCartier A)
      (hw.realCartier B) (hw.realCartier D) 1
  rw [hlin, I.pair_comm H A (A+B),I.pair_comm H B (A+B),hlin,hlin,I.pair_comm H B A] at hc
  apply nonneg_of_mul_nonneg_right _ (show 0 < c by unfold c;positivity)
  linarith only [hc]

theorem disjoint_positive (hw : Graphs.Regular W)
    (I : IntersectionForm W (n+2)) (hh : AbsAmple H) (hc : Cartier H)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : ∀ Q, A Q = 0 ∨ B Q = 0)
    (ha' : Cartier A) (hb' : Cartier B) : 0 ≤ I.pair H A B := by
  obtain ⟨Z,π,hz,hπ,h⟩ := hh
  have hh : IntegralAmple π H := ⟨hc,h⟩
  apply pair_nonnegative hw I
  filter_upwards [ample_twists hw.normal hz hh ha',ample_twists hw.normal hz hh hb',
    ample_twists hw.normal hz hh (cartier_add ha' hb'),eventually_gt_atTop 0]
      with m h₁ h₂ h₃ h₄
  exact diag_bound hw.normal hz hπ ha hb hd I h₁ h₂ h₃ (hh.multiple h₄)

end BCHM.Bounded.Index
end
