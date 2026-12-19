module

public import BCHM.Session4.StageEquivalence
public import BCHM.Session4.DirRepresentative
public import BCHM.Session4.DirAmple
public import BCHM.Session4.ExRationalLC
public import BCHM.Session4.Lengths
public import BCHM.Bridge
public import BCHM.Dilution
import BCHM.Session5.Vertices
import BCHM.Session5.Relative
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S} {K Δ : Divisor X}

/-- First remove the given ample part. One general representative of that part
can then be used throughout the whole prescribed interval. -/
theorem reserveWithClass [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hπ : ProjectiveOver π)
    (h : Dlt K Δ) (hq : RationalDiv Δ) (A : Divisor X) (hA : QCartier A)
    (ha : Ample π A) (hposA : 0 ≤ A) (hsmall : A ≤ Δ - Floor Δ) (a : ℚ) (hpos : 0 < a) :
    ∃ B H : Divisor X, RationalDiv B ∧ RelLinEq π B Δ ∧ RelLinEq π H A ∧ QCartier H ∧ 0 ≤ H ∧
      Ample π H ∧ (1/2 : ℝ) • H ≤ B - Floor B ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ a → Dlt K (B + t • H) ∧ Floor (B + t • H) = Floor Δ := by
  have hx := h.1.2.1.1
  let D := Δ - A
  have hfloor : Floor Δ ≤ D := le_sub_iff_add_le.mpr
    ((add_comm _ _).le.trans (le_sub_iff_add_le.mp hsmall))
  have hD : 0 ≤ D := le_trans (by
    intro P
    simp only [Floor,Finsupp.mapRange_apply,Finsupp.zero_apply]
    split <;> norm_num) hfloor
  have hle : D ≤ Δ := sub_le_self _ hposA
  have hd : Dlt K D := Directed.dlt_lower h (by
    rw [show K + D = K + Δ - A by unfold D; abel]
    exact realSub h.1.2.1.2.2 (realOfQ hA)) hD hle
  have hsame (P : Prime X) : D P = 1 ↔ Δ P = 1 := by
    refine ⟨fun he => le_antisymm (h.1.2.bound P) (he ▸ hle P),fun he => ?_⟩
    exact le_antisymm ((hle P).trans_eq he) (by simpa [Floor,he] using hfloor P)
  have hsemi := Directed.semiample_of_ample hx A ha
  obtain ⟨G,hG,hlin,hrat,_,hfamily⟩ := Dilution.dltPerturbation hp π hπ K D A hd
    hsemi (1+a) (by positivity)
  have hGr := hrat (clearSemiample hπ hx _ hA hsemi)
  have hbefore := hfamily 1 zero_le_one (by push_cast; linarith [show 0 < (a : ℝ) by positivity])
  have hRG : RCartier G := by
    have hr := realSub hbefore.1.1.2.1.2.2 hd.1.2.1.2.2
    simpa only [one_smul,← add_assoc,add_sub_cancel_left] using hr
  have hBG : RationalDiv (D+G) := by
    apply ratAdd _ hGr
    intro P
    obtain ⟨q,hq⟩ := hq P
    obtain ⟨r,hr⟩ := ratOfQC hA P
    exact ⟨q-r, by simp [D,hq,hr]⟩
  have hf : Floor (D+G) = Floor Δ := by
    ext P
    have hit : (D+G) P = 1 ↔ Δ P = 1 := by
      simpa only [one_smul] using (hbefore.2.2 P).trans (hsame P)
    simp only [Floor,Finsupp.mapRange_apply,hit]
  refine ⟨D+G,G,hBG,?_,hlin,rationalCartierOfReal hRG hGr,hG,
    ampleOfRealEquivalent hx hπ hRG ha hlin,?_,?_⟩
  · apply hlin.congrDiff
    dsimp only [D]
    abel
  · rw [hf,le_sub_iff_add_le,add_comm]
    refine add_le_add hfloor ?_
    intro P
    have hp : 0 ≤ G P := hG P
    rw [Finsupp.smul_apply,smul_eq_mul]
    linarith
  · intro t ht hta
    rw [add_assoc,← show (1+t) • G = G + t • G by rw [add_smul,one_smul]]
    obtain ⟨hd',_,he⟩ := hfamily (1+t) (by positivity) (by push_cast; linarith)
    refine ⟨hd',?_⟩
    ext P
    simp only [Floor,Finsupp.mapRange_apply,he P,hsame P]

theorem reserveProof [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hπ : ProjectiveOver π)
    (h : Dlt K Δ) (hq : RationalDiv Δ) (ha : HasAmplePart π Δ) (a : ℚ) (hpos : 0 < a) :
    ∃ B H : Divisor X, RationalDiv B ∧ QRel π Δ B ∧ QCartier H ∧ 0 ≤ H ∧
      Ample π H ∧ (1/2 : ℝ) • H ≤ B - Floor B ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ a → Dlt K (B + t • H) ∧ Floor (B + t • H) = Floor Δ := by
  obtain ⟨A,hA,ha,hposA,hsmall⟩ := ha
  obtain ⟨B,H,hB,hlin,_,hH,he,ha,hr,ht⟩ :=
    reserveWithClass hp hπ h hq A hA ha hposA hsmall a hpos
  exact ⟨B,H,hB,qRelOfReal hq hB hlin.symm,hH,he,ha,hr,ht⟩

end BCHM.BPF
end
end
