module

public import BCHM.Session4.DirRestart
public import BCHM.Session4.ZeroFinite
public import BCHM.Session4.StageRestrict
public import BCHM.Session5.Ample
public import BCHM.Session5.DesNef
public import BCHM.Session5.Box
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {K B F : Divisor X} {π : X.S ⟶ U.S}

/-- A positive lc interval exists whenever the perturbation misses the
centres of all zero discrepancy places. -/
theorem lcInterval {p : ℕ} [CharP k p] (hp : p.Prime) (hf : QFactorial X)
    (h : Dlt K B) (hav : ∀ (W : Variety k), IsNormal W.S → ∀ (a : Modification W X)
      (E : Prime W), LogDiscrepancy a K B E 0 → a.f E.val ∉ support F) :
    ∃ t : ℝ, 0 < t ∧ SubLC K (B+t • F) := by
  have hx := h.1.2.1
  obtain ⟨W,a,L,G,H,hw,hl,hpush,hg,hh,hs⟩ :=
    Session3.resolvePencil hp hx F (realCartierOfFactorial hf _)
  obtain ⟨t,ht,hup⟩ := upperPerturbation G H
  have hsub : SubPair K (B+t • F) :=
    ⟨hx.1,hx.2.1,realCartierOfFactorial hf _⟩
  have hs' : SubPair L (G+t • H) :=
    ⟨hw,hl,Dilution.realCartierOnRegular hw (fun x => (hs t x).1) _⟩
  have he : PullsTo a (K+(B+t • F)) (L+(G+t • H)) := by
    simpa only [add_assoc] using pullbackLinear a _ _ _ _ hg hh t
  refine ⟨t,ht,subLCDescends a hw K _ L _ hsub hpush he
    ((sncSubLC L _ hs' (hs t)).mpr (fun E => ?_))⟩
  have hb := Directed.lc_bound h.1.2 hw hl hpush (hg E)
  rw [Finsupp.add_apply] at hb
  rcases (show G E ≤ 1 by linarith only [hb]).eq_or_lt with hu | hu
  · have hz := hav W hw a E ⟨L,hl,hpush,by
      have hpull := hg E
      rw [Finsupp.add_apply,hu,add_comm (L E)] at hpull
      simpa only [sub_zero] using hpull⟩
    have hzero : PullbackCoeff a F E 0 := by
      let O : X.S.Opens := ⟨_,(supportClosed F).isOpen_compl⟩
      refine ⟨O,0,Fin.elim0,Fin.elim0,hz,fun i => i.elim0,fun P hP => ?_,by simp⟩
      have hzP : F P = 0 := by
        by_contra hn
        exact hP (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hn,subset_closure rfl⟩)
      simp [hzP]
    simp [hu,(hh E).unique hzero hx.1]
  exact (hup E hu).le

/-- Replace a nef divisor by a positive ample component plus a nef
remainder, tracking the principal correction by its degree. -/
theorem ampleDifference (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    {D A : Divisor X} (hn : Nef π D) (ha : AmpleCartier π A)
    {m : ℕ} (hl : LinEq F (-A + m • D)) {s : ℝ}
    (hs : 0 < s) (hm : s * m ≤ 1) : Ample π (D - s • F) := by
  obtain ⟨z,hz⟩ := hl
  let J := F - (-A + m • D)
  have hj : RCartier J := realCartier (BPF.cartierPrincipal hz)
  let t := 1 - s * m
  have ht : 0 ≤ t := sub_nonneg.mpr hm
  have htn : Nef π (t • D) := by
    apply (nefCurveCriterion π hπ hx _ (realSmul hn.1 t)).mpr
    intro C hv
    rw [degree_smul hx C hn.1]
    exact mul_nonneg ht ((nefCurveCriterion π hπ hx D hn.1).mp hn C hv)
  have hjn : Nef π ((-s) • J) := by
    apply (nefCurveCriterion π hπ hx _ (realSmul hj (-s))).mpr
    intro C _
    rw [degree_smul hx C hj,show degree C J = 0 from BPF.degreePrincipal hx C hz,mul_zero]
  have ha' := ampleAddNef π hπ hx _ _
    (ampleAddNef π hπ hx _ _ (Session5.scaleAmple (ampleOfCartier ha) hs) htn) hjn
  rwa [show s • A + t • D + (-s) • J = D - s • F by
    unfold J t
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    module] at ha'

theorem preserveUnits (h : Dlt K B) (he : 0 ≤ F)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : SubLC K (B+t • F)) (P : Prime X) :
    (B+s • F) P = 1 ↔ B P = 1 := by
  have hb := h.1.2.bound P
  have hu := ht.bound P
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hu ⊢
  rcases (show 0 ≤ F P from he P).eq_or_lt with hz|hz
  · simp [← hz]
  constructor
  · intro h1
    linarith [mul_lt_mul_of_pos_right hst hz]
  · intro h1
    linarith [mul_pos (hs.trans hst) hz]

end BCHM.Session4
end
end
