module

public import BCHM.Session1.SystemsProgram
import BCHM.Session1.SystemsModification
public import BCHM.Session1.SystemsUnit
public import BCHM.Session1.SystemsPush
import BCHM.Session1.SystemsGap
import BCHM.Session1.SystemsPrimitive
import BCHM.Session5.MovContractions
import BCHM.Session4.FibreDimensions
import BCHM.Steps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The marked data survive the initial dlt modification. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Marked
variable {k : Type u} [Field k] {X W U : Variety k} {f : X.S ⟶ U.S} {a : Modification W X}
  {p d m : ℕ} {ls : ℕ → ℚ} {e : ℕ → ℕ → ℚ}
  {K B D F : Divisor X} {R : Fin m → Divisor X}
  {J G H A : Divisor W} {S : Fin m → Divisor W}

theorem qClass (hq : QCartier D) (h : QRel f D F) : QCartier F := by
  obtain ⟨m,hm,hc,_⟩ := h
  have he := Branch.addQ hq
    (rationalCartierScale (show QCartier (D-F) from ⟨m,hm,hc⟩) (-1))
  rwa [Rat.cast_neg,Rat.cast_one,neg_one_smul,← sub_eq_add_neg,sub_sub_cancel] at he

theorem qAdj {s : ℚ} (hs : 0 < s) (hq : QCartier D) (h : QRel f D ((s : ℝ) • (-F))) :
    QCartier F := by
  have h' := rationalCartierScale (qClass hq h) (-(s⁻¹))
  rwa [Rat.cast_neg,Rat.cast_inv,smul_smul,neg_mul,inv_mul_cancel₀
    (by exact_mod_cast hs.ne' : (s : ℝ) ≠ 0),neg_one_smul,neg_neg] at h'

private theorem pullQ (hx : IsNormal X.S) (hq : QCartier D) (hp : PullsTo a D A) :
    QCartier A := by
  obtain ⟨m,hm,hc⟩ := hq
  obtain ⟨T,ht,ht'⟩ := hc.pull hx a
  have he : m • A = T := by
    ext E
    have h := coeffSmul (hp E) (m : ℝ)
    rw [Nat.cast_smul_eq_nsmul] at h
    rw [Finsupp.smul_apply,nsmul_eq_mul]
    exact h.unique (ht E) hx
  exact ⟨m,hm,he.symm ▸ ht'⟩

private theorem pullRows (hR : ∀ i, PullsTo a (R i) (S i)) (j : Fin m) :
    PullsTo a (row e j R) (row e j S) := by
  intro E
  rw [row_eq,row_eq]
  simp only [Finset.sum_apply',Finsupp.smul_apply,smul_eq_mul]
  exact coeffSum Finset.univ (fun i => coeffSmul (hR i E) _)


private theorem pushFractions (hk : PushesTo a J K) (hb : PushesTo a G B)
    (he : ∀ E, Exceptional a E → G E = 1)
    (hR : ∀ i, PushesTo a (S i) (R i)) (hf : Fractions B (-(K+B)) R) :
    Fractions G (-(J+G)) S := by
  intro m z E
  by_cases h : Order.coheight (a.f E.val) = 1
  · let P : Prime X := ⟨_,h⟩
    simpa only [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.neg_apply,Finset.sum_apply',
      hk P E rfl,hb P E rfl,hR _ P E rfl] using hf m z P
  exact (Int.fract_lt_one _).le.trans (he E h).ge


/-- Marked lc completions on a rationally factorial dlt model. -/
def DltRows (p d m : ℕ) (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) : Prop :=
  ∃ (k : Type u) (_ : Field k), ∃ (_ : IsAlgClosed k) (_ : CharP k p)
    (X U : Variety k) (f : X.S ⟶ U.S) (K B : Divisor X) (R : Fin m → Divisor X),
    topologicalKrullDim X.S ≤ d ∧ topologicalKrullDim U.S < topologicalKrullDim X.S ∧
    Contraction f ∧ QFactorial X ∧ Dlt K B ∧ RationalDiv B ∧
    (∃ D : Divisor X, RationalDiv D ∧ 0 ≤ D ∧ QRel f (-(K+B)) D ∧
        ∃ P : Prime X, Horizontal f P ∧ 0 < D P) ∧
    (∀ i, 0 ≤ R i ∧ QCartier (R i) ∧ QRel f (R i) ((ls i.val : ℝ) • (-(K+B))) ∧
      LC K (B + row e i R)) ∧ Fractions B (-(K+B)) R

set_option maxHeartbeats 1200000 in
theorem modifyRows (hp : p.Prime) (hr : max 5 d < p) (pr : Through.{u} p d) (ht : Triangular ls e)
    (hpos : ∀ i, 0 < ls i) (hm : 0 < m)
    (h : DivisorRows.{u} p d m ls e) : DltRows.{u} p d m ls e := by
  obtain ⟨k,hk,halg,hchar,X,U,f,K,B,L,R,hd,hrel,hf,hl,hB,rfl,
    ⟨D,_,hn,hD,P,hP,hpos'⟩,hR,hfr⟩ := h
  have hX : InRange p X := ⟨(max_lt_iff.mp hr).1,
    hd.trans_lt (by exact_mod_cast (max_lt_iff.mp hr).2)⟩
  let i : Fin m := ⟨0,hm⟩
  have hq := qAdj (hpos _) (hR i).2.1 (hR i).2.2.1
  obtain ⟨W,a,J,G,hqW,hg,hJ,hb,he,hpull⟩ :=
    markedModification hp hX pr hd hl hB hq
  have hx := hl.2.1.1
  have hw := hg.1.2.1.1
  have hdW := Meeting.modificationDim a
  have hc := NV.contractionComp (NV.contractionOfModification a hx) hf
  have hrat := Computing.rationalBoundary hg.1.2.1.2.1 (pullQ hx hq hpull)
  have hq' : QCartier (-(K+B)) := by simpa only [Rat.cast_neg,Rat.cast_one,neg_one_smul] using rationalCartierScale hq (-1)
  have hD' := qClass hq' hD
  obtain ⟨A,ha,_,ha'⟩ := pullbackExists hx hw a D (qCartierReal hD')
  choose S hs _ hs' using fun i => pullbackExists hx hw a (R i) (qCartierReal (hR i).2.1)
  have hS (j) : 0 ≤ S j := fun E =>
    coeffNonneg hx hw (qCartierReal (hR j).2.1) (hR j).1 (hs j E)
  have hpull' : PullsTo a (-(K+B)) (-(J+G)) := by
    intro E
    simpa only [neg_one_smul,neg_one_mul,Finsupp.neg_apply] using coeffSmul (hpull E) (-1)
  refine ⟨k,hk,halg,hchar,W,U,a.f ≫ f,J,G,S,hdW.le.trans hd,hrel.trans_le hdW.ge,hc,hqW,hg,
    hrat,?_,fun j => ⟨hS j,pullQ hx (hR j).2.1 (hs j),?_,?_⟩,
    pushFractions hJ hb he hs' hfr⟩
  · obtain ⟨E,hE⟩ := (a.primeOver hx P).exists
    refine ⟨A,rationalOfQCartier (pullQ hx hD' ha),
      fun Q => coeffNonneg hx hw (qCartierReal hD') hn (ha Q),
      pullClass hx hw hf hD hpull' ha,E,?_,by rwa [ha' P E hE]⟩
    exact (congrArg f hE).trans hP
  · apply pullClass hx hw hf (hR j).2.2.1 (hs j)
    intro E
    rw [Finsupp.smul_apply,smul_eq_mul]
    exact coeffSmul (hpull' E) _
  · apply Computing.crepantLC (hR j).2.2.2 hw hqW hg.1.2.1.2.1 hJ
      (add_nonneg hg.1.1 (rowNonneg ht hS _))
    intro E
    rw [← add_assoc,← add_assoc,Finsupp.add_apply]
    exact coeffAdd (hpull E) (pullRows hs j E)

end BCHM.Bounded.Marked
end
