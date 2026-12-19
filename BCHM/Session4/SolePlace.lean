module

public import BCHM.Session4.FiniteLow
public import BCHM.Session4.NonLocus
public import BCHM.Types.BasePointFree
public import BCHM.Dilution
public import BCHM.Session2.DilutionDescent
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X W T : Variety k}
    {K B : Divisor X} {L G J : Divisor W} {a : Modification W X}

/-- With at most one unit coefficient, every exceptional place of a
sub-lc SNC pair has positive log discrepancy. -/
private theorem noExceptionalZero {p : ℕ} [CharP k p] (hp : p.Prime)
    (h : SubLC L G) (hs : ∀ x, SNCAt G x) {E : Prime W}
    (hu : ∀ P, G P = 1 ↔ P = E)
    {r : Modification T W} (ht : IsNormal T.S) {F : Prime T}
    (hd : LogDiscrepancy r L G F 0) : r.f F.val = E.val := by
  have hn : ¬ Exceptional r F := by
    intro he
    let S := insert 1 ((G.support.erase E).image (fun P => 1-G P))
    have hS : S.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
    let b := S.min' hS
    have hb : 0 < b := by
      unfold b
      rcases Finset.mem_insert.mp (S.min'_mem hS) with h1|h1
      · exact h1.symm ▸ zero_lt_one
      obtain ⟨P,hP,hP'⟩ := Finset.mem_image.mp h1
      exact hP' ▸ sub_pos.mpr (lt_of_le_of_ne (h.bound P)
        (mt (hu P).mp (Finset.mem_erase.mp hP).1))
    have hmin (P) (hn : P ≠ E) (hw : G P ≠ 0) : b ≤ 1-G P :=
      S.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨P,Finset.mem_erase.mpr ⟨hn,Finsupp.mem_support_iff.mpr hw⟩,rfl⟩))
    have hw : SeparatedWeights G 0 b := by
      refine ⟨fun P => sub_nonneg.mpr (h.bound P),fun P Q hne hP hQ _ => ?_⟩
      by_cases hpe : P = E
      · exact Or.inr (hmin Q (fun hh => hne (hpe.trans hh.symm)) hQ)
      · exact Or.inl (hmin P hpe hP)
    have hl := lowBound hp h.1 hs ht he hd le_rfl zero_le_one
      (S.min'_le _ (Finset.mem_insert_self ..)) hw
    exact hb.not_ge (by simpa using hl)
  let P : Prime W := ⟨_,not_not.mp hn⟩
  obtain ⟨M,_,hm,hc⟩ := hd
  obtain ⟨D,hD,_,hj⟩ := pullbackExists h.1.1 ht r _ h.1.2.2
  have he := hc.unique (hD F) h.1.1
  rw [hm P F rfl,hj P F rfl,Finsupp.add_apply] at he
  have he' : P = E := (hu P).mp (by linarith)
  exact congrArg Subtype.val he'

theorem solePlace {p : ℕ} [CharP k p] (hp : p.Prime)
    (h : SubPair K B) (he : 0 ≤ B)
    (hg : SubLC L G) (hs : ∀ x, SNCAt G x) {E : Prime W}
    (hu : ∀ P, G P = 1 ↔ P = E)
    (hJ : 0 ≤ J) (hlc : SubLC L (G+J)) (hn : Dilution.NoNewPlaces L G J)
    (hl : PushesTo a L K) (hpull : PullsTo a (K+B) (L+(G+J))) :
    BPF.OnlyPlace K B (⟨W,hg.1.1,a,E⟩ : Place X) := by
  have hw := hg.1.1
  have hone : (G+J) E = 1 :=
    le_antisymm (hlc.bound E) (by rw [Finsupp.add_apply,(hu E).mpr rfl]; exact le_add_of_nonneg_right (hJ E))
  refine ⟨⟨he,(Dilution.subLcCrepant a h hlc.1 hl hpull).mpr hlc⟩,
    ⟨L,hg.1.2.1,hl,?_⟩,fun v hd z => ?_⟩
  · have hc := hpull E
    rw [Finsupp.add_apply,hone,add_comm (L E) 1] at hc
    simpa only [sub_zero] using hc
  obtain ⟨T,r,s,ht,hcomm⟩ := commonModel h.1 a v.a
  obtain ⟨F,hF⟩ := (s.primeOver v.normal v.E).exists
  have hlog := (crepantDiscrepancy a r (composeModification s v.a) hcomm ht K B L (G+J)
    h hlc.1 hl hpull F 0).mpr (discrepancyOver h hd s ht F hF)
  have hE := noExceptionalZero hp hg hs hu ht (hn T ht r F hlog)
  change ord E (a.pull z) = ord v.E (v.a.pull z)
  rw [← r.ord_pull hw ht F E hE,a.pull_comp r (composeModification s v.a) hcomm]
  exact s.ord_pull v.normal ht F v.E hF _

end BCHM.Session4
end
end
