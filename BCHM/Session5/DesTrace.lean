module

public import BCHM.Session5.DesModels
import Mathlib.Tactic.Linarith

/-! A generating section near the image of an upstairs valuation gives a
principal lower bound on the trace that is exact at this valuation. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Y U : Variety k}
variable {π : X.S ⟶ U.S} {a : Modification Y X} {E : Prime Y}

private def LocalLower (a : Modification Y X) (E : Prime Y) (D : Divisor Y) : Prop :=
  ∃ (O : X.S.Opens) (B : Divisor X), a.f E.val ∈ O ∧ PullbackCoeff a B E (D E) ∧
    ∀ (P : Prime X) (F : Prime Y), a.f F.val = P.val → P.val ∈ O → B P ≤ D F

private lemma localZero (a : Modification Y X) (E : Prime Y) : LocalLower a E 0 :=
  ⟨⊤, 0, trivial, pullsZero a E, fun _ _ _ _ => le_rfl⟩

private lemma localCombine {D H : Divisor Y} (hd : LocalLower a E D)
    (hh : LocalLower a E H) (r : ℝ) (hr : 0 ≤ r) : LocalLower a E (D + r • H) := by
  obtain ⟨O, B, ho, hb, h⟩ := hd
  obtain ⟨V, G, hv, hg, h'⟩ := hh
  refine ⟨O ⊓ V, B + r • G, ⟨ho, hv⟩, hb.add_smul hg r, ?_⟩
  intro P F he hp
  exact add_le_add (h P F he hp.1) (mul_le_mul_of_nonneg_left (h' P F he hp.2) hr)

private lemma localSum {ι : Type*} (s : Finset ι) (D : ι → Divisor Y)
    (h : ∀ i, LocalLower a E (D i)) : LocalLower a E (∑ i ∈ s, D i) := by
  induction s using Finset.induction_on with
  | empty => simpa using localZero a E
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    simpa using localCombine (h i) ih 1 zero_le_one

private lemma localPrincipal (hx : IsNormal X.S) {D : Divisor Y} (O : X.S.Opens)
    (ho : a.f E.val ∈ O) (s : Y.F) (hs : s ≠ 0) (r : ℝ)
    (hE : D E = r * (ord E s : ℝ))
    (h : ∀ F : Prime Y, a.f F.val ∈ O → r * (ord F s : ℝ) ≤ D F) :
    LocalLower a E D := by
  let t := a.pull.symm s
  have ht : t ≠ 0 := (map_ne_zero a.pull.symm).mpr hs
  obtain ⟨B, hb, _⟩ := principalExists t ht
  refine ⟨O, r • B, ho, ⟨⊤, 1, fun _ => r, fun _ => t, trivial, fun _ => ht, ?_, ?_⟩, ?_⟩
  · intro P _
    simp [hb.2 P]
  · simpa [t] using hE
  intro P F hf hp
  have he : ord F s = ord P t := by
    have h' := Resolution.ord_pull a hx F.val (by rw [hf, P.property]) t
    rw [hf, show a.pull t = s from a.pull.apply_symm_apply s] at h'
    exact h'
  rw [Finsupp.smul_apply, smul_eq_mul, hb.2 P, ← he]
  exact h F (hf.symm ▸ hp)

private lemma localTwist (hx : IsNormal X.S) {D : Divisor Y}
    (h : BaseTwist (a.f ≫ π) D) (r : ℝ) : LocalLower a E (r • D) := by
  obtain ⟨_, I, V, t, hV, ht, _⟩ := h
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp
    (show π (a.f E.val) ∈ iSup V by rw [hV]; trivial)
  refine localPrincipal hx (π ⁻¹ᵁ V i) hi (t i) (ht i).1 r ?_ ?_
  · rw [Finsupp.smul_apply, smul_eq_mul, (ht i).2 E hi]
  intro F hf
  rw [Finsupp.smul_apply, smul_eq_mul, (ht i).2 F hf]

private lemma localFree (hx : IsNormal X.S) {D : Divisor Y}
    (h : SemiampleQ (a.f ≫ π) D) : LocalLower a E D := by
  obtain ⟨m, hm, _, h⟩ := h
  obtain ⟨V, hV, hxV, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (π (a.f E.val)))
  obtain ⟨s, hs, hs0, O, ho, hgen⟩ := h ⟨V, hV⟩ E.val hxV
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine localPrincipal hx (π ⁻¹ᵁ V) hxV s hs0 (-(m : ℝ)⁻¹) ?_ ?_
  · have he := hgen E ho
    simp only [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_one, one_mul] at he
    rw [neg_mul, ← mul_neg, inv_mul_eq_div, eq_div_iff hm'.ne']
    linarith
  intro F hF
  have ht := (unroundedSectionTest _ _ _ _ hs0).mp hs F hF
  simp only [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_one, one_mul] at ht
  rw [neg_mul, ← mul_neg, inv_mul_eq_div, div_le_iff₀ hm']
  linarith

private lemma localSemiample (hx : IsNormal X.S) {D : Divisor Y}
    (h : Semiample (a.f ≫ π) D) : LocalLower a E D := by
  obtain ⟨n, c, A, hc, m, d, B, hd, he⟩ := h
  have hA : LocalLower a E (∑ i, c i • A i) := by
    apply localSum
    intro i
    simpa using localCombine (localZero a E) (localFree hx (hc i).2) (c i) (hc i).1.le
  have hB : LocalLower a E (∑ i, d i • B i) := localSum _ _ fun i => localTwist hx (hd i) (d i)
  rw [sub_eq_iff_eq_add.mp he]
  simpa using localCombine hB hA 1 zero_le_one

lemma semiampleTrace (hx : IsNormal X.S) {D : Divisor Y} {B : Divisor X}
    (hs : Semiample (a.f ≫ π) D) (hb : PushesTo a D B) (G : Divisor Y)
    (hg : PullsTo a B G) : D ≤ G := by
  intro E
  obtain ⟨O, L, ho, hl, h⟩ := localSemiample (E := E) hx hs
  have hprod : PullbackCoeff a (B - L) E (G E - D E) := by
    simpa only [neg_one_smul, neg_one_mul, sub_eq_add_neg] using (hg E).add_smul hl (-1)
  have hp : PullbackCoeff a ((B-L) ⊔ 0) E (G E - D E) := by
    obtain ⟨V, n, c, f, hv, hf, hV, he⟩ := hprod
    refine ⟨V ⊓ O, n, c, f, ⟨hv, ho⟩, hf, ?_, he⟩
    intro P hP
    obtain ⟨F, hF⟩ := liftPrime a hx P
    have he : L P ≤ B P := (h P F hF hP.2).trans_eq (hb P F hF)
    exact (sup_eq_left.mpr (sub_nonneg.mpr he)).trans (hV P hP.1)
  exact sub_nonneg.mp (hp.nonneg hx le_sup_right)

end BCHM.NV
end
end
