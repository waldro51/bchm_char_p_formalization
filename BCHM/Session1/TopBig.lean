module

public import BCHM.Session1.TopOrder
public import BCHM.Session1.IntersectionOrder
import BCHM.Session1.BirationalBig
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bigness of nef divisors via growth of sections and an ample pencil. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.Session1.Top
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {n : ℕ} {D H : Divisor X}

variable [IsAlgClosed k] {I : (Fin n → Divisor X) → ℝ}

omit [IsAlgClosed k] in
lemma big_descend {m : ℕ} (hm : 0 < m) (h : Big π (m • D)) : Big π D := by
  obtain ⟨A,ha,he⟩ := h
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨_,pos_ample ha (inv_pos.mpr hm'),fun P => ?_⟩
  rw [Finsupp.smul_apply,smul_eq_mul,inv_mul_le_iff₀ hm']
  simpa only [Finsupp.smul_apply,nsmul_eq_mul] using he P

private lemma big_section (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    {A : Divisor X} (ha : Ample π (D - A)) {m : ℕ} (hm : 0 < m)
    {t : X.F} (ht : t ≠ 0) (hs : IsSection (m • A) ⊤ 1 t) : Big π D := by
  obtain ⟨G,hg,_⟩ := principalExists t ht
  have hz : TrivialOnCurves π G := TrivialOnCurves.of_principal hg
  have he : NumEq π (m • D + G) (m • D) := by
    rw [NumEq,add_sub_cancel_left]
    exact ⟨realCartier hz.1,fun C hc => hz.degree_eq_zero hx C hc⟩
  apply big_descend hm
  apply bigOfNumerical π hπ hx _ _ he
  refine ⟨m • (D-A),?_,fun P => ?_⟩
  · rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact pos_ample ha (Nat.cast_pos.mpr hm)
  have hp := (order ht).mp hs P
  rw [← hg.2] at hp
  rw [smul_sub,Finsupp.sub_apply,Finsupp.add_apply]
  linarith

private lemma no_section_bound (hx : IsNormal X.S) (hu : IsIso U.toSpec)
    (hπ : ProjectiveOver π) (dx : topologicalKrullDim X.S = n) (hi : Degree.Normalized π I)
    (hh : IntegralAmple π H) (hp : Pencil H) (ha : Ample π (D+H)) (hnb : ¬ Big π D) :
    2 * I (fun _ => D+H) ≤ I (fun _ => D+(H+H)) := by
  obtain ⟨S,hS,hD⟩ := approximation hi.linear ha
  obtain ⟨φ,d,hd,h⟩ := approximate S hS
  obtain ⟨he,ht⟩ := hD φ d hd h
  have h₁ := ht 0 realZero
  simp only [smul_zero,add_zero] at h₁
  rw [← add_assoc]
  apply le_of_tendsto_of_tendsto (h₁.const_mul 2) (ht _ (realCartier hh.1))
  filter_upwards with r
  let E : Divisor X := Session5.mapped (φ r) (D+H)
  have hE : IntegralAmple π E := (he r).1
  have hF : Ample π (d r • D - (E - d r • H)) := by
    rw [sub_sub_eq_add_sub,← smul_add]
    exact (he r).2
  have hm := hh.multiple (hd r)
  have hb := volume_estimate hx hu hπ dx hE hm (hp.multiple _) (fun m hm z hz hs =>
    hnb (big_descend (hd r) (big_section hx hπ hF hm hz hs)))
  rw [← mul_div_assoc,hi.diagonal _ hE,hi.diagonal _ (hE.add hm),mul_left_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)

theorem criterion (hx : IsNormal X.S) (hu : IsIso U.toSpec)
    (hπ : ProjectiveOver π) (dx : topologicalKrullDim X.S = n) (hi : Degree.Normalized π I)
    (hm : ∀ A, (∀ i, Ample π (A i)) → 0 ≤ I A) (hd : Nef π D) :
    Big π D ↔ 0 < I (fun _ => D) := by
  obtain ⟨H,hh,hp⟩ := choose_pencil hx hu hπ
  have ha (p : ℕ) (h : 0 < p) : Ample π (p • D + H) := by
    have hp' := Nat.cast_pos (α := ℝ) |>.mpr h
    have he := pos_ample (hd.2 H hh.2 _ (inv_pos.mpr hp')) hp'
    rwa [smul_add,smul_smul,mul_inv_cancel₀ hp'.ne',one_smul,Nat.cast_smul_eq_nsmul] at he
  have ht := hi.linear.ray hd.1 (realCartier hh.1)
  constructor
  · rintro ⟨A,hA,he⟩
    apply (ample_pos hx hu hπ dx hi hm hA).trans_le
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    filter_upwards [eventually_gt_atTop 0] with p h
    have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr h
    have he' : (p : ℝ) • A ≤ p • D + H := by
      rw [Nat.cast_smul_eq_nsmul]
      exact (nsmul_le_nsmul_right he p).trans (le_add_of_nonneg_right hp.1)
    have hg := ample_mono hx hu hπ dx hi (pos_ample hA hp') (ha p h) he'
    rw [hi.linear.smul (fun _ => A) (fun _ => ampleReal hA),mul_comm] at hg
    exact (le_div_iff₀ (by positivity : 0 < (p : ℝ)^n)).mpr hg
  intro hpos
  by_contra hnb
  have h₂ := hi.linear.ray hd.1 (realCartier (hh.add hh).1)
  have hb : 2 * I (fun _ => D) ≤ I (fun _ => D) := by
    apply le_of_tendsto_of_tendsto (ht.const_mul 2) h₂
    filter_upwards [eventually_gt_atTop 0] with p h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (no_section_bound hx hu hπ dx hi hh hp (ha p h) (fun g => hnb (big_descend h g)))
      (by positivity)
  linarith

end BCHM.Session1.Top
end
