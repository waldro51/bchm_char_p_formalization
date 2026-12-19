module

public import BCHM.Session4.Separate
public import BCHM.Session4.ParameterBound
public import BCHM.Session4.Places
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {K B : Divisor X} {L G : Divisor W} {a : Modification W X}

private theorem countDown (h : SubPair K B) (h' : SubPair L G)
    (hL : PushesTo a L K) (hG : PullsTo a (K+B) (L+G))
    (he : {E : Prime W | Exceptional a E}.Finite)
    (hf : (Place.value '' {w | LowPlace L G w}).Finite) :
    (Place.value '' {v | LowPlace K B v}).Finite := by
  apply ((hf.image (fun f => f ∘ a.pull)).union
    (he.image (fun E => ord E ∘ a.pull))).subset
  rintro _ ⟨v,⟨hv,d,hd,hd'⟩,rfl⟩
  obtain ⟨T,r,s,ht,hcomm⟩ := commonModel h.1 a v.a
  obtain ⟨F,hF⟩ := (s.primeOver v.normal v.E).exists
  have hlog := (crepantDiscrepancy a r (composeModification s v.a) hcomm ht K B L G
    h h' hL hG F d).mpr (discrepancyOver h hd s ht F hF)
  let w : Place W := ⟨T,ht,r,F⟩
  have hall : w.value ∘ a.pull = v.value := by
    funext z
    change ord F (r.pull (a.pull z)) = ord v.E (v.a.pull z)
    rw [a.pull_comp r (composeModification s v.a) hcomm]
    exact s.ord_pull v.normal ht F v.E hF _
  by_cases hex : Exceptional r F
  · exact Or.inl ⟨w.value,⟨w,⟨hex,d,hlog,hd'⟩,rfl⟩,hall⟩
  let E : Prime W := ⟨_,not_not.mp hex⟩
  have he' : Exceptional a E := by
    change Order.coheight (a.f (r.f F.val)) ≠ 1
    rw [← Scheme.Hom.comp_apply,hcomm,Scheme.Hom.comp_apply,hF]
    exact hv
  exact Or.inr ⟨E,he',(funext fun z => (r.ord_pull h'.1 ht F E rfl (a.pull z)).symm).trans hall⟩

private theorem improveWeights {p : ℕ} [CharP k p] (hp : p.Prime)
    {δ b : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hb : b ≤ 1) (hb' : 0 ≤ b)
    (h : SubPair K B) (hs : ∀ x, SNCAt B x) (hw : SeparatedWeights B δ b)
    (h' : SubPair L G) (hL : PushesTo a L K) (hG : PullsTo a (K+B) (L+G))
    (hi : ∀ E F : Prime W, E ≠ F → G E ≠ 0 → G F ≠ 0 → ¬ Disjoint E.locus F.locus →
        Exceptional a E ∨ Exceptional a F) :
    SeparatedWeights G δ (min 1 (b + δ)) := by
  have hnew (E) (he : Exceptional a E) : b + δ ≤ 1 - G E :=
    lowBound hp h hs h'.1 he ⟨L,h'.2.1,hL,by
      rw [show 1+L E-(1-G E) = (L+G) E by rw [Finsupp.add_apply]; ring]
      exact hG E⟩ hδ.le hδ' hb hw
  constructor
  · intro E
    by_cases he : Exceptional a E
    · exact (le_add_of_nonneg_left hb').trans (hnew E he)
    let P : Prime X := ⟨_,not_not.mp he⟩
    have ht := hG.pushesTo h.1 h'.1 P E rfl
    rw [Finsupp.add_apply,Finsupp.add_apply,hL P E rfl,add_right_inj] at ht
    rw [ht]
    exact hw.1 P
  intro E F hne hE hF hinter
  exact (hi E F hne hE hF hinter).imp (fun he => (min_le_right ..).trans (hnew E he))
    (fun hf => (min_le_right ..).trans (hnew F hf))

private theorem sncCount {p : ℕ} [CharP k p] (hp : p.Prime) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (n : ℕ) :
    ∀ {X : Variety k} {K B : Divisor X} {b : ℝ}, 0 ≤ b → b ≤ 1 →
      1 < b + (n:ℝ)*δ + δ →
      SubPair K B → (∀ x, SNCAt B x) → SeparatedWeights B δ b →
      (Place.value '' {v | LowPlace K B v}).Finite := by
  induction n with
  | zero =>
    intro X K B b hb hb' hgt h hs hw
    simp only [Nat.cast_zero,zero_mul,add_zero] at hgt
    refine Set.finite_empty.subset ?_
    rintro _ ⟨v,⟨he,d,hd,hle⟩,_⟩
    exact (hgt.not_ge ((lowBound hp h hs v.normal he hd hδ.le hδ' hb' hw).trans hle)).elim
  | succ n ih =>
    intro X K B b hb hb' hgt h hs hw
    obtain ⟨Y,a,L,G,h',hL,hG,hs',he,hi⟩ := separateResolution hp h
    refine countDown h h' hL hG he (ih (b := min 1 (b+δ))
      (le_min zero_le_one (add_nonneg hb hδ.le)) (min_le_left ..) ?_ h' hs'
      (improveWeights hp hδ hδ' hb' hb h hs hw h' hL hG hi))
    rw [Nat.cast_succ] at hgt
    rcases le_total 1 (b+δ) with hle|hle
    · rw [min_eq_left hle]
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ.le]
    · rw [min_eq_right hle]
      linarith

/-- Separate successive generations of boundary components. The new
exceptional discrepancies grow by at least the original minimum at every
stage, so after finitely many stages no unseen low place remains. -/
theorem finiteLow {p : ℕ} [CharP k p] (hp : p.Prime) (h : KltPair K B) :
    (Place.value '' {v | LowPlace K B v}).Finite := by
  obtain ⟨W,a,L,G,h',hL,hG,hs,he,_⟩ := separateResolution hp h.1
  have hlt := Klt.bound h.1 h.2.2 a h'.1 L G h'.2.1 hL hG
  let S := insert 1 (G.support.image (fun E => 1-G E))
  have hn : S.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  let δ := S.min' hn
  have hδ : 0 < δ := by
    unfold δ
    rcases Finset.mem_insert.mp (S.min'_mem hn) with h1|h1
    · exact h1.symm ▸ zero_lt_one
    obtain ⟨P,_,hP⟩ := Finset.mem_image.mp h1
    exact hP ▸ sub_pos.mpr (hlt P)
  have hd : δ ≤ 1 := S.min'_le _ (Finset.mem_insert_self ..)
  have hall (P) : δ ≤ 1 - G P := by
    by_cases hz : G P = 0
    · simpa [hz] using hd
    exact S.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨P,Finsupp.mem_support_iff.mpr hz,rfl⟩))
  obtain ⟨n,hn'⟩ := exists_nat_gt (1 / δ)
  refine countDown h.1 h' hL hG he
    (sncCount hp hδ hd n hδ.le hd ?_ h' hs ⟨hall,fun P _ _ _ _ _ => Or.inl (hall P)⟩)
  linarith [(div_lt_iff₀ hδ).mp hn']

end BCHM.Session4
end
end
