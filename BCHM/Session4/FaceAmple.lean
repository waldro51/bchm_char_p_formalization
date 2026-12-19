module

public import BCHM.Session4.SmallNegative
public import BCHM.Session4.FaceStart
public import BCHM.Session4.Rational
import BCHM.Session5.Principal
import BCHM.Session5.Vertices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k}
    {K B : Divisor X} {L G : Divisor Y} {π : X.S ⟶ U.S} {p : ℕ} [CharP k p]

theorem floorNonneg (D : Divisor X) : 0 ≤ Floor D := by
  intro P
  change (0 : ℝ) ≤ if D P = 1 then 1 else 0
  split <;> simp

/-- On the small source, remove the pullback of the original ample
summand. A small effective correction makes the difference ample and
does not change the reduced floor. -/
theorem ampleGap (hp : p.Prime) (hπ : ProjectiveOver π) (hu : IsAffine U.S)
    (h : Dlt K B) (ha : HasAmplePart π B)
    (a : Modification Y X) (hs : Small a) (hy : IsNormal Y.S) (hfac : QFactorial Y)
    (hl : PushesTo a L K) (hg : Dlt L G) (hpull : PullsTo a (K+B) (L+G))
    (hproj : ProjectiveOver (a.f ≫ π)) :
    ∃ D, Dlt L D ∧ Floor D = Floor G ∧ Ample (a.f ≫ π) (G-D) ∧ RationalDiv (G-D) := by
  have hx := h.1.2.1.1
  obtain ⟨A,hA,ha,he,hsub⟩ := ha
  obtain ⟨J,hJ,_,hpush⟩ := pullbackExists hx hy a _ (realOfQ hA)
  have hrat : RationalDiv J := fun E => by
    rw [hpush ⟨_,hs E⟩ E rfl]; exact ratOfQC hA _
  have hj : 0 ≤ J := effectivePullback a hx hy _ _ (realOfQ hA) he hJ
  have hJle : J + Floor G ≤ G := by
    intro E
    let P : Prime X := ⟨_,hs E⟩
    have hG : G E = B P := by
      have hz := pullPush a hx hy h.1.2.1.2.2 hpull P E rfl
      rw [Finsupp.add_apply,Finsupp.add_apply,hl P E rfl] at hz
      exact add_left_cancel hz
    rw [Finsupp.add_apply,hpush P E rfl,hG]
    change A P + (if G E = 1 then (1:ℝ) else 0) ≤ B P
    rw [hG]
    exact le_sub_iff_add_le.mp hsub P
  have hn : Nef (a.f ≫ π) J :=
    NV.nefAlong a hx hy _ hproj _ hπ (𝟙 _) (Category.comp_id _) (nefOfAmple ha) hJ
  obtain ⟨H,hH,_⟩ := effectiveAmple hy hproj
  obtain ⟨m,F,hF,hc,he,havoid⟩ := ampleMemberOnSmall hp hπ hu h (ratOfQC hA) ha
    a hs hy hl hg hpull hJ H hH.1
  obtain ⟨t,ht,hlt⟩ := lcInterval hp hfac hg havoid
  obtain ⟨q,hq₀,hq₁⟩ := exists_rat_btwn (lt_min ht (show (0:ℝ) < 1 / ((m:ℝ)+1) by positivity))
  have hqt := hq₁.trans_le (min_le_left ..)
  have hqm : (q : ℝ) * m ≤ 1 := by
    have hlt' := (lt_div_iff₀ (by positivity : (0:ℝ) < (m:ℝ)+1)).mp (hq₁.trans_le (min_le_right ..))
    linarith
  let D := G+(q:ℝ) • F-J
  have hd : Dlt L (G+(q:ℝ) • F) := Directed.dlt_interior hfac hg hF hlt hq₀.le hqt
  have hfloor : Floor G ≤ D := le_sub_iff_add_le.mpr
    ((add_comm _ _).le.trans (hJle.trans (le_add_of_nonneg_right (smul_nonneg hq₀.le hF))))
  have hle : D ≤ G+(q:ℝ) • F := sub_le_self _ hj
  have heq : G-D = J-(q:ℝ) • F := by unfold D; abel
  refine ⟨D,Directed.dlt_lower hd (realCartierOfFactorial hfac _) ((floorNonneg _).trans hfloor) hle,
    ?_,by rw [heq]; exact ampleDifference hy hproj hn hH he hq₀ hqm,?_⟩
  · ext P
    have hit : D P = 1 ↔ G P = 1 := by
      rw [← preserveUnits hg hF hq₀ hqt hlt P]
      constructor
      · intro h
        exact le_antisymm (hd.1.2.bound P) (h ▸ hle P)
      · intro h
        have h₀ := (preserveUnits hg hF hq₀ hqt hlt P).mp h
        exact le_antisymm ((hle P).trans_eq h) (by simpa [Floor,h₀] using hfloor P)
    simp only [Floor,Finsupp.mapRange_apply,hit]
  · rw [heq]
    intro P
    obtain ⟨d,hd⟩ := hrat P
    obtain ⟨r,hr⟩ := ratOfQC (D := F) ⟨1,one_pos,by simpa using hc⟩ P
    exact ⟨d-q*r, by simp [hd,hr]⟩

/-- Fill an ample gap by a general member, keeping a rational boundary
in the same rational relative class and fixing its floor. -/
theorem restoreAmple (hp : p.Prime) (hπ : ProjectiveOver π)
    (hf : QFactorial X) {D : Divisor X} (hd : Dlt K D) (hr : RationalDiv B)
    (he : Floor D = Floor B) (ha : Ample π (B-D)) (hq : RationalDiv (B-D)) :
    ∃ G, Dlt K G ∧ RationalDiv G ∧ Floor G = Floor B ∧ HasAmplePart π G ∧ QRel π G B := by
  have hx := hd.1.2.1.1
  have hs := Directed.semiample_of_ample hx _ ha
  obtain ⟨J,hJ,hl,hrat,_,ht⟩ := Dilution.dltPerturbation hp π hπ K D _ hd hs 1 one_pos
  have hJr := hrat (clearSemiample hπ hx _ (qcOfRat hf hq) hs)
  obtain ⟨h,_,hh⟩ := ht 1 zero_le_one (by simp)
  rw [one_smul] at h
  have hD : RationalDiv D := by
    intro P
    obtain ⟨b,hb⟩ := hr P
    obtain ⟨d,hd⟩ := hq P
    exact ⟨b-d,by rw [Rat.cast_sub,← hb,← hd,Finsupp.sub_apply,sub_sub_cancel]⟩
  have hR := ratAdd hD hJr
  have hfl : Floor (D+J) = Floor D := by
    ext P
    simpa only [Floor,Finsupp.mapRange_apply,one_smul,hh P] using
      (congrArg (fun z : Prop => if z then (1 : ℝ) else 0) (propext (hh P)))
  refine ⟨D+J,h,hR,hfl.trans he,⟨J,qcOfRat hf hJr,
    ampleOfRealEquivalent hx hπ (realCartierOfFactorial hf _) ha hl,hJ,?_⟩,
    qRelOfReal hR hr (hl.congrDiff (by abel))⟩
  rw [hfl,le_sub_iff_add_le,add_comm]
  exact add_le_add (show Floor D ≤ D by
    intro P
    change (if D P = 1 then (1:ℝ) else 0) ≤ D P
    split
    · exact le_of_eq (Eq.symm ‹D P = 1›)
    exact hd.1.1 P) le_rfl

end BCHM.BPF.Face
end
