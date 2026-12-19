module

public import BCHM.Session1.HilbertSections
public import BCHM.Session1.HilbertBounds
import BCHM.Session1.ChartClearing
import BCHM.Session5.AmpleSums
import BCHM.Session3.Frames
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Clearing a transcendence basis on an affine chart gives a matching
lower bound. The degree estimate also includes the case of a point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X U : Variety k} {H : Divisor X} {π : X.S ⟶ U.S}

lemma extend_chart {s : X.F} {V : X.S.Opens} [Nonempty V]
    (h : BB.Chart H s V) {z : X.F}
    (hz : ∃ t : Γ(X.S,V), algebraMap Γ(X.S,V) X.S.functionField t = z) :
    ∀ᶠ n : ℕ in atTop, IsSection H ⊤ n (z*s^n) := by
  by_cases h0 : z = 0
  · exact Eventually.of_forall fun _ => Or.inl (by simp [h0])
  obtain ⟨t,ht⟩ := hz
  have ht0 : t ≠ 0 := fun e => h0 (by rw [← ht,e,map_zero])
  obtain ⟨hs,hs',_,he⟩ := h
  obtain ⟨n,hn⟩ := clear_poles (V := V) (W := ⊤) 0 H z s h0 hs
    (fun Q hq => by
      rw [← ht,Finsupp.zero_apply,add_zero]
      exact Int.cast_nonneg (Scheme.ord_algebraMap_section_nonneg (⟨Q.val,hq⟩ : V) ht0))
    (fun Q hq => by
      obtain ⟨_,W,hw,hh⟩ := (he _).mp hq
      simpa using hh Q hw)
    (fun Q hq hu => by
      simpa using generator_boundary hs hs' Q hq (fun g => hu ((he _).mpr g)))
  filter_upwards [eventually_ge_atTop n] with m hm
  induction m,hm using Nat.le_induction with
  | base =>
    apply (unroundedSectionTest _ _ _ _ (mul_ne_zero h0 (pow_ne_zero _ hs))).mpr
    simpa [Finsupp.smul_apply,nsmul_eq_mul] using hn
  | succ m _ ih =>
    rw [pow_succ,← mul_assoc]
    exact sectionMul H _ _ _ _ _ ih hs'

lemma clear_family (hu : IsIso U.toSpec) (hc : Cartier H) (ha : Ample π H)
    {n : ℕ} (y : Fin n → X.F) :
    ∃ (a : ℕ) (w : X.F), 0 < a ∧ w ≠ 0 ∧ IsSection H ⊤ a w ∧
      ∀ i, IsSection H ⊤ a (w*y i) := by
  obtain ⟨r,hr,h⟩ := Session5.ampleMultiple
    (Session5.ratOfQC ⟨1,one_pos,by simpa using hc⟩) ha
  obtain ⟨l,hl,hh⟩ := BB.affinePower hu h
  obtain ⟨s,V,hv,hs⟩ := hh.2 (genericPoint X.S)
  have : Nonempty V := ⟨⟨_,hv⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X.S V hs.2.2.1
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors Γ(X.S,V)) y
  let z : X.F := algebraMap Γ(X.S,V) X.S.functionField b.val
  have hz : z ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ X.S.functionField)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
  have hw := extend_chart hs (z := z) ⟨b.val,rfl⟩
  have hy (i : Fin n) : ∀ᶠ m : ℕ in atTop,
      IsSection (l • r • H) ⊤ m (z*y i*s^m) := by
    apply extend_chart hs
    simpa [Algebra.smul_def,z,IsLocalization.IsInteger] using hb i
  obtain ⟨m,hm,hm',hm''⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hw.and (eventually_all.mpr hy))).exists
  refine ⟨m*l*r,z*s^m,by positivity,mul_ne_zero hz (pow_ne_zero _ hs.1),?_,fun i => ?_⟩
  · simpa [IsSection,Finsupp.smul_apply,nsmul_eq_mul,mul_assoc] using hm'
  · rw [mul_right_comm z (s^m) (y i)]
    simpa [IsSection,Finsupp.smul_apply,nsmul_eq_mul,mul_assoc] using hm'' i

lemma section_power {w : X.F} {a : ℕ} (hw : IsSection H ⊤ a w) (n : ℕ) :
    IsSection H ⊤ (n*a) (w^n) := by
  induction n with
  | zero => exact Or.inr (by simp [ord,Scheme.ord_one])
  | succ n ih =>
    rw [Nat.succ_mul,pow_succ]
    exact sectionMul H _ _ _ _ _ ih hw

private lemma word_section {a : ℕ} {w : X.F} (hw : IsSection H ⊤ a w)
    {n : ℕ} {y : Fin n → X.F} (hy : ∀ i, IsSection H ⊤ a (w*y i))
    {m : ℕ} (e : Fin n → Fin (m+1)) :
    IsSection H ⊤ (m*((n+1)*a)) (w^(m*(n+1)) * Series.word y e) := by
  have h (i : Fin n) : IsSection H ⊤ (m*a) (w^m * y i ^ (e i).val) := by
    have he : m-(e i).val+(e i).val = m := by omega
    have h' := sectionMul H _ _ _ _ _ (section_power hw (m-(e i).val))
      (section_power (hy i) (e i).val)
    rwa [← Nat.add_mul,he,mul_pow,← mul_assoc,← pow_add,he] at h'
  have hp (S : Finset (Fin n)) : IsSection H ⊤ (S.card*(m*a))
      (∏ i ∈ S, (w^m * y i ^ (e i).val)) := by
    induction S using Finset.induction_on with
    | empty => exact Or.inr (by simp [ord,Scheme.ord_one])
    | @insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi,Finset.prod_insert hi,Nat.succ_mul,Nat.add_comm]
      exact sectionMul H _ _ _ _ _ (h i) ih
  have h' := sectionMul H _ _ _ _ _ (hp Finset.univ) (section_power hw m)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← pow_mul,mul_right_comm,← pow_add] at h'
  rw [show m*((n+1)*a) = n*(m*a)+m*a by ring,
    show m*(n+1) = m*n+m by ring]
  exact h'

theorem dimension_trdeg {n : ℕ} (hd : topologicalKrullDim X.S = n) :
    Algebra.trdeg k X.F = n := by
  obtain ⟨hft,h⟩ := X.genericDimension
  have he : Cardinal.toNat (Algebra.trdeg k X.F) = n := by exact_mod_cast h.symm.trans hd
  rw [← he,Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k X.F)]

theorem sections_lower (hx : IsNormal X.S) (hu : IsIso U.toSpec)
    (hπ : ProjectiveOver π) (hc : Cartier H) (ha : Ample π H) {n : ℕ}
    (hd : topologicalKrullDim X.S = n) :
    ∃ r > 0, ∀ m : ℕ, (m+1)^n ≤ Module.finrank k (sections H (m*r)) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis k X.F
  have h := hs.cardinalMk_eq_trdeg.trans (dimension_trdeg hd)
  have hfin : s.Finite := Cardinal.lt_aleph0_iff_finite.mp (h.trans_lt Cardinal.natCast_lt_aleph0)
  let := hfin.fintype
  have hcard : Fintype.card s = n := by simpa using h
  let g := (Fintype.equivFinOfCardEq hcard).symm
  let y := (Subtype.val : s → X.F) ∘ g
  have hy : AlgebraicIndependent k y := hs.1.comp g g.injective
  obtain ⟨a,w,ha,hw,hs,ht⟩ := clear_family hu hc ha y
  refine ⟨(n+1)*a,by positivity,fun m => ?_⟩
  let V := sections H (m*((n+1)*a))
  have : Module.Finite k V := Module.Finite.iff_fg.mpr (sections_finite hx hu hπ _ _)
  let v (e : Fin n → Fin (m+1)) : V :=
    ⟨_,Submodule.subset_span (word_section hs ht e)⟩
  have hi : LinearIndependent k v := by
    apply LinearIndependent.of_comp V.subtype
    exact (Series.independent_words hy m).map' (LinearMap.mulLeft k (w^(m*(n+1))))
      (LinearMap.ker_eq_bot.mpr fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ hw) h)
  simpa [Fintype.card_fun] using hi.fintype_card_le_finrank

end BCHM.Session1
