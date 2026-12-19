module

public import BCHM.Session4.ExRationalLC
public import BCHM.Types.Steps
public import BCHM.Session2.DilutionRegular
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X W T : Variety k}
  {K B : Divisor X} {L G : Divisor W}

theorem discrepancyUnique (h : SubPair K B) {a : Modification T X} (ht : IsNormal T.S)
    {E : Prime T} {c d : ℝ} (hc : LogDiscrepancy a K B E c)
    (hd : LogDiscrepancy a K B E d) : c = d := by
  obtain ⟨M, hm, hp, hc⟩ := hc
  obtain ⟨N, hn, hq, hd⟩ := hd
  have he := (canonicalLift a h.1 ht K h.2.1).unique ⟨hm,hp⟩ ⟨hn,hq⟩
  rw [he] at hc
  linarith [hc.unique hd h.1]

/-- Transport the discrepancy to the strict transform of the place on a
common model. Only the value at the chosen prime is needed. -/
theorem discrepancyOver (h : SubPair K B) {v : Place X} {d : ℝ}
    (hd : LogDiscrepancy v.a K B v.E d)
    (s : Modification T v.T) (ht : IsNormal T.S) (F : Prime T) (hf : s.f F.val = v.E.val) :
    LogDiscrepancy (composeModification s v.a) K B F d := by
  obtain ⟨M, hm, hp, hc⟩ := hd
  obtain ⟨N, ⟨hn, hq⟩, _⟩ := canonicalLift s v.normal ht M hm
  obtain ⟨D, hD, hr, _⟩ := pullbackExists h.1 v.normal v.a _ h.2.2
  obtain ⟨J, hJ, _, hj⟩ := pullbackExists v.normal ht s _ hr
  refine ⟨N, hn, pushesComposite s v.a h.1 hq hp, ?_⟩
  rw [hq v.E F hf, hc.unique (hD v.E) h.1, ← hj v.E F hf]
  exact pullbackComposite _ _ _ rfl h.1 v.normal ht _ _ _ h.2.2 hD hJ F

/-- A sub-lc coefficient test is local on the model about the centre.
This form avoids requiring the whole crepant transform to be sub-lc. -/
private theorem boundAtCentre (r : Modification T W) (ht : IsNormal T.S)
    (h : SubPair L G) (hs : ∀ x, SNCAt G x) (F : Prime T) {d : ℝ}
    (hd : LogDiscrepancy r L G F d)
    (hb : ∀ E : Prime W, r.f F.val ∈ E.locus → G E ≤ 1) : 0 ≤ d := by
  let D := G.mapRange (fun x => min x 1) (min_eq_left zero_le_one)
  have he (E) : D E = min (G E) 1 := rfl
  have hr := Dilution.realCartierOnRegular h.1 (fun x => (hs x).1)
  have hD : SubPair L D := ⟨h.1, h.2.1, hr _⟩
  have hsnc : ∀ x, SNCAt D x :=
    fun x => snc_of_subset D G (fun E hE hG => hE (by rw [he, hG, min_eq_left zero_le_one]))
      x (hs x)
  have hsub := (sncSubLC L D hD hsnc).mpr (fun E => by rw [he]; exact min_le_right _ _)
  obtain ⟨c, hc, hc'⟩ := hsub.2 T ht r F
  suffices hl : LogDiscrepancy r L D F d by rwa [← discrepancyUnique hD ht hc hl]
  let V : W.S.Opens := ⟨(support (G-D))ᶜ, (supportClosed _).isOpen_compl⟩
  have hm : r.f F.val ∈ V := by
    intro hm
    obtain ⟨E, he', hm'⟩ := Set.mem_iUnion₂.mp hm
    exact Finsupp.mem_support_iff.mp he'
      (by rw [Finsupp.sub_apply, he, min_eq_left (hb E hm'), sub_self])
  obtain ⟨N, hn, hpush, U, n, c', t, hu, hne, hEq, he'⟩ := hd
  refine ⟨N, hn, hpush, U ⊓ V, n, c', t, ⟨hu, hm⟩, hne, fun E hE => ?_, he'⟩
  have hz : (G-D) E = 0 := by
    by_contra h'
    exact hE.2 (Set.mem_iUnion₂.mpr ⟨E, Finsupp.mem_support_iff.mpr h',
      subset_closure (Set.mem_singleton _)⟩)
  rw [← hEq E hE.1, Finsupp.add_apply, Finsupp.add_apply,
    show G E = D E from sub_eq_zero.mp hz]

theorem nonLocusOnResolution (h : SubPair K B) (a : Modification W X)
    (hw : IsNormal W.S) (hl : IsCanonical L) (hp : PushesTo a L K)
    (hg : PullsTo a (K+B) (L+G)) (hs : ∀ x, SNCAt G x)
    {x : X.S} (hx : x ∈ NonLocus K B) :
    ∃ E : Prime W, 1 < G E ∧ x ∈ closure {a.f E.val} := by
  obtain ⟨v,d,hd,hn,hx⟩ := hx
  obtain ⟨R,r,s,hr,he⟩ := commonModel h.1 a v.a
  obtain ⟨F,hF⟩ := (s.primeOver v.normal v.E).exists
  have hL : SubPair L G := ⟨hw,hl,pullRCartier a h.1 hw h.2.2 hg⟩
  have hlog := (crepantDiscrepancy a r (composeModification s v.a) he hr K B L G
    h hL hp hg F d).mpr (discrepancyOver h hd s hr F hF)
  have hn' : ¬ ∀ E : Prime W, r.f F.val ∈ E.locus → G E ≤ 1 :=
    fun hb => hn.not_ge (boundAtCentre r hr hL hs F hlog hb)
  push Not at hn'
  obtain ⟨E, hm, hgt⟩ := hn'
  refine ⟨E, hgt, closure_minimal (Set.singleton_subset_iff.mpr ?_) isClosed_closure hx⟩
  have hsp := (specializes_iff_mem_closure.mpr hm).map a.f.continuous
  have heq : a.f (r.f F.val) = v.center := by
    rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply, hF]
    rfl
  rw [heq] at hsp
  exact hsp.mem_closure

end BCHM.Session4
end
end
