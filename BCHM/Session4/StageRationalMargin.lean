module

public import BCHM.Session4.DirRepresentative
import BCHM.Session4.ExPullback
import BCHM.Session5.Ample
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {π : X.S ⟶ U.S} {K B D : Divisor X}

/-- Round the coefficients down individually while retaining the floor and
the ample gap from the comparison boundary. -/
theorem rationalLowerKeepingMargin (hπ : ProjectiveOver π) (hfac : QFactorial X)
    (h : Dlt K D) (ha : Ample π (B-D)) :
    ∃ G : Divisor X, Dlt K G ∧ G ≤ D ∧ RationalDiv G ∧ Floor G = Floor D ∧
      Ample π (B-G) := by
  have hx := h.1.2.1.1
  have approx (I : Finset (Prime X)) :
      ∃ G : Divisor X, Dlt K G ∧ G ≤ D ∧ Floor G = Floor D ∧ Ample π (B-G) ∧
        ∀ P ∈ I, ∃ r : ℚ, (r : ℝ) = G P := by
    induction I using Finset.induction_on with
    | empty =>
      exact ⟨D,h,le_rfl,rfl,ha,by simp⟩
    | @insert P I hP ih =>
      obtain ⟨G,hG,hGD,hFloor,hAmp,hRat⟩ := ih
      by_cases hr : ∃ r : ℚ, (r : ℝ) = G P
      · exact ⟨G,hG,hGD,hFloor,hAmp,fun Q hQ => by
          rcases Finset.mem_insert.mp hQ with rfl|hQ
          · exact hr
          · exact hRat Q hQ⟩
      have hpos : 0 < G P := lt_of_le_of_ne (hG.1.1 P)
        (fun he => hr ⟨0,by simp [← he]⟩)
      have hlt : G P < 1 := lt_of_le_of_ne (hG.1.2.bound P)
        (fun he => hr ⟨1,by simp [he]⟩)
      obtain ⟨ε,hε,hopen⟩ := ampleOpen π hπ hx _ P.divisor hAmp
        (realCartierOfFactorial hfac _)
      obtain ⟨q,hq₀,hq₁⟩ := exists_rat_btwn (max_lt hpos (sub_lt_self _ hε))
      let e := G P - (q : ℝ)
      have he : 0 < e := sub_pos.mpr hq₁
      have he' : e < ε := by dsimp [e]; linarith only [(le_max_right _ _).trans_lt hq₀]
      let F := G - e • P.divisor
      have hFP : F P = (q : ℝ) := by
        rw [show F P = G P - e * 1 by simp [F,Prime.divisor,Finsupp.sub_apply,
          Finsupp.smul_apply,smul_eq_mul]]
        dsimp [e]
        ring
      have hFQ (Q : Prime X) (hQ : Q ≠ P) : F Q = G Q := by
        simp [F,Finsupp.sub_apply,Finsupp.smul_apply,Prime.divisor,Ne.symm hQ]
      have hFG : F ≤ G := sub_le_self _ (smul_nonneg he.le (Comparison.primeEffective P))
      have hF₀ : 0 ≤ F := by
        intro Q
        rw [Finsupp.zero_apply]
        by_cases hQ : Q = P
        · subst Q
          rw [hFP]
          exact le_max_left (0:ℝ) _ |>.trans hq₀.le
        · rw [hFQ Q hQ]
          exact hG.1.1 Q
      have hFA : Ample π (B-F) := by
        rw [show B-F = (B-G)+e • P.divisor by dsimp [F]; abel]
        exact hopen e (by rwa [abs_of_pos he])
      refine ⟨F,Directed.dlt_lower hG (realCartierOfFactorial hfac _) hF₀ hFG,
        hFG.trans hGD,?_,hFA,?_⟩
      · rw [← hFloor]
        ext Q
        by_cases hQ : Q = P
        · subst Q
          have hq : (q : ℝ) ≠ 1 := (hq₁.trans hlt).ne
          simp [Floor,hFP,hq,hlt.ne]
        · simp [Floor,hFQ Q hQ]
      · intro Q hQ
        rcases Finset.mem_insert.mp hQ with rfl|hQ
        · exact ⟨q,hFP.symm⟩
        · rw [hFQ Q (fun heq => hP (heq ▸ hQ))]
          exact hRat Q hQ
  obtain ⟨G,hG,hGD,hF,hA,hq⟩ := approx D.support
  refine ⟨G,hG,hGD,fun P => ?_,hF,hA⟩
  by_cases hP : P ∈ D.support
  · obtain ⟨r,hr⟩ := hq P hP
    exact ⟨r,hr.symm⟩
  · refine ⟨0,?_⟩
    rw [Rat.cast_zero]
    exact (le_antisymm ((hGD P).trans_eq (Finsupp.notMem_support_iff.mp hP))
      (hG.1.1 P))

/-- A rational comparison boundary admits an ample rational gap after
rounding the smaller dlt boundary without changing its floor. -/
theorem rationalAmpleGap (hπ : ProjectiveOver π) (hfac : QFactorial X)
    (hD : Dlt K D) (hB : RationalDiv B) (hFloor : Floor D = Floor B)
    (hAmp : Ample π (B-D)) :
    ∃ G : Divisor X, Dlt K G ∧ Floor G = Floor B ∧ Ample π (B-G) ∧ RationalDiv (B-G) := by
  obtain ⟨G,hG,_,hGr,hFG,hGA⟩ := rationalLowerKeepingMargin hπ hfac hD hAmp
  refine ⟨G,hG,hFG.trans hFloor,hGA,fun P => ?_⟩
  obtain ⟨b,hb⟩ := hB P
  obtain ⟨g,hg⟩ := hGr P
  exact ⟨b-g,by rw [Rat.cast_sub,Finsupp.sub_apply,hb,hg]⟩

end BCHM.BPF.Face
end
