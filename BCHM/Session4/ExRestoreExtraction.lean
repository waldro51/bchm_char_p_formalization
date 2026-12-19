module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.ExFloorExtraction
import BCHM.Session4.ExRestoreCentre
import BCHM.Session4.ExDltRestoration
import BCHM.Session4.Places
import BCHM.Session4.NonLocus
import BCHM.Session4.ExDimension
import BCHM.Session2.ResolutionStalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}

/-- Places with the same normalized orders have the same centre and
log discrepancy. Compare both strict transforms on a common model. -/
theorem compareMarkedPlace {Y : Variety k} (a : Modification Y X) (hy : IsNormal Y.S) (Q : Prime Y)
    (v : Place X) (hVal : ∀ t, ord Q (a.pull t) = v.value t) {K B : Divisor X}
    (h : SubPair K B) {d e : ℝ} (hd : LogDiscrepancy a K B Q d)
    (he : LogDiscrepancy v.a K B v.E e) : a.f Q.val = v.center ∧ d = e := by
  obtain ⟨R,r,s,hR,hComm⟩ := commonModel h.1 a v.a
  obtain ⟨F,hF⟩ := (s.primeOver v.normal v.E).exists
  have hOrd (t : X.F) : ord F (r.pull (a.pull t)) = v.value t := by
    rw [Resolution.pull_comp a r (composeModification s v.a) hComm]
    exact s.ord_pull v.normal hR F v.E hF _
  have hOrd' (t : Y.F) : ord F (r.pull t) = ord Q t := by
    obtain ⟨z,rfl⟩ := a.pull.surjective t
    exact (hOrd z).trans (hVal z).symm
  have hC := centreOfEqualOrder hy ⟨R,hR,r,F⟩ Q hOrd'
  have hCentre : a.f Q.val = v.center := by
    change r.f F.val = Q.val at hC
    rw [← hC,← Scheme.Hom.comp_apply,hComm,Scheme.Hom.comp_apply,hF]
    rfl
  have hd' := discrepancyOver h (v := ⟨Y,hy,a,Q⟩) hd r hR F hC
  have he' := discrepancyOver h he s hR F hF
  rw [← modificationEqOfMap (composeModification r a) (composeModification s v.a) hComm] at he'
  exact ⟨hCentre,discrepancyUnique h hR hd' he'⟩

/-- Extract a finite list of places with discrepancies strictly between
zero and one from a dlt pair, and restore the crepant boundary. -/
theorem extractDltBelowOne {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) (hr : InScope p X)
    (hfac : QFactorial X) {K B : Divisor X} (h : Dlt K B) (F : Finset (Place X))
    (hF : ∀ v ∈ F, Exceptional v.a v.E ∧ ∃ d, LogDiscrepancy v.a K B v.E d ∧ 0 < d ∧ d < 1)
    (hFlip : FloorFlipInput (p := p) X) :
    ∃ (Y : Variety k) (a : Modification Y X) (L G : Divisor Y), QFactorial Y ∧ Dlt L G ∧
      PushesTo a L K ∧ PushesTo a G B ∧ PullsTo a (K+B) (L+G) ∧ Extracts a F := by
  obtain ⟨B',hB',hLow⟩ := lowerDltForPlaces hp hfac h F fun v hv => by
    obtain ⟨he,d,hd,_,hlt⟩ := hF v hv
    exact ⟨he,d,hd,hlt⟩
  obtain ⟨Y,a,L,G',hy,hKlt,hl,_,_,hExtract⟩ := extractModelByFloor hp hr hB' F hLow hFlip
  have hx := h.1.2.1.1
  have hyN := hKlt.1.1
  obtain ⟨D,hD,_,hDP⟩ := pullbackExists hx hyN a (K+B) h.1.2.1.2.2
  let G := D-L
  have hPull : PullsTo a (K+B) (L+G) := by simpa [G] using hD
  have hGPush : PushesTo a G B := fun P Q hP => by simp [G,hDP P Q hP,hl P Q hP]
  have hLog (Q : Prime Y) : LogDiscrepancy a K B Q (1-G Q) := by
    exact ⟨L,hKlt.1.2.1,hl,by
      simpa only [Finsupp.add_apply,show 1+L Q-(1-G Q) = L Q+G Q by ring] using hPull Q⟩
  have hMarks (Q : Prime Y) (hQ : Exceptional a Q) :
      ∃ v ∈ F, a.f Q.val = v.center ∧ LogDiscrepancy v.a K B v.E (1-G Q) ∧ 0 < 1-G Q ∧ 1-G Q < 1 := by
    obtain ⟨v,hv,hVal⟩ := hExtract.2 Q hQ
    obtain ⟨_,d,hd,hd₀,hd₁⟩ := hF v hv
    obtain ⟨hCentre,hEq⟩ := compareMarkedPlace a hyN Q v hVal h.1.2.1 (hLog Q) hd
    exact ⟨v,hv,hCentre,hEq.symm ▸ hd,hEq.symm ▸ hd₀,hEq.symm ▸ hd₁⟩
  have hG₀ : 0 ≤ G := by
    intro Q
    by_cases hQ : Exceptional a Q
    · obtain ⟨_,_,_,_,_,hQ₀⟩ := hMarks Q hQ
      have hq₀ : 0 < G Q := by linarith only [hQ₀]
      exact hq₀.le
    · let P : Prime X := ⟨a.f Q.val,Classical.not_not.mp hQ⟩
      rw [hGPush P Q rfl]
      exact h.1.1 P
  have hSub : SubPair L G := ⟨hyN,hKlt.1.2.1,realCartierOfFactorial hy _⟩
  have hIso (T : Variety k) (ht : IsNormal T.S) (g : Modification T X) (E : Prime T)
      (hZero : LogDiscrepancy g K B E 0) : IsoAt a.f (g.f E.val) := by
    apply isoAtPlaceOutsideExceptional a hx hyN hfac g ht E
    intro Q hQ hMem
    obtain ⟨v,hv,hCentre,hvLog,hv₀,hv₁⟩ := hMarks Q hQ
    obtain ⟨x,hx',he⟩ := hMem
    have hSpec := (specializes_iff_mem_closure.mpr hx').map a.f.continuous
    rw [he,hCentre] at hSpec
    exact fractionalDiscrepancyAvoidsZeroCentre hp hfac h v.a v.normal v.E hvLog hv₀ hv₁ g ht E hZero hSpec
  exact ⟨Y,a,L,G,hy,dltCrepantNearZeros a h hSub hG₀ hl hGPush hPull hIso,hl,hGPush,hPull,hExtract⟩

end BCHM.Session4
end
end
