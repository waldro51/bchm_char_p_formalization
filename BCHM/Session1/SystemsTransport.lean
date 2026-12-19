module

public import BCHM.Session1.SystemsProgram
public import BCHM.Session1.SystemsDlt
public import BCHM.Session1.SystemsPush
public import BCHM.Session1.SystemsMori
import BCHM.Session1.SystemsNegative
import BCHM.Session1.SystemsGap
import BCHM.Session4.StagePoint
import BCHM.Session4.FibreDimensions
import BCHM.Session4.DirRepresentative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Ordinary marks and the final contraction of the scaling program. -/


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Marked
variable {k : Type u} [Field k] {U : Variety k} {s t : Stage U} {v : ℝ}
    {m : ℕ} {ls : ℕ → ℚ} {e : ℕ → ℕ → ℚ}
    (w : Wall s t v)

def MarkRows {X : Variety k} (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ)
    (f : X.S ⟶ U.S) (K B : Divisor X) (R : Fin m → Divisor X) : Prop :=
  Contraction f ∧ RationalDiv B ∧
    (∀ i, 0 ≤ R i ∧ QCartier (R i) ∧ QRel f (R i) ((ls i.val : ℝ) • (-(K+B))) ∧
      LC K (B + row e i R)) ∧ Fractions B (-(K+B)) R


include w in
set_option maxHeartbeats 1100000 in
theorem crossWall [IsAlgClosed k] (ht : Triangular ls e)
    {B : Divisor s.X} {G : Divisor t.X} (hBG : SameTransform w.a w.b B G)
    {R : Fin m → Divisor s.X} (h : MarkRows ls e s.π s.K B R) :
    ∃ S : Fin m → Divisor t.X, MarkRows ls e t.π t.K G S := by
  have hx := s.pair.1.2.1.1
  let φ := wallMap w
  choose S hS _ using fun i => transformUnique hx φ (R i)
  have hD : TransformsTo φ (-(s.K+B)) (-(t.K+G)) := by
    obtain ⟨_,_,ha,hb⟩ := w.canonical
    intro E P Q hp hq
    rw [Finsupp.neg_apply,Finsupp.neg_apply,
      Finsupp.add_apply,Finsupp.add_apply,hBG E P Q hp hq,← ha P E hp,← hb Q E hq]
  refine ⟨S,transportedContraction φ hx h.1,transportedRational φ h.2.1 hBG,fun i =>
    ⟨transportedNonneg φ (h.2.2.1 i).1 (hS i),
    Gap.qWeil t.fac (transportedRational φ (rationalOfQCartier (h.2.2.1 i).2.1) (hS i)),
    transportedRelation φ hx h.1 (hS i) ?_ (h.2.2.1 i).2.2.1,?_⟩,?_⟩
  · intro E P Q hp hq
    rw [Finsupp.smul_apply,Finsupp.smul_apply,hD E P Q hp hq]
  · have hc := completion ht h.2.1 (fun j => ⟨(h.2.2.1 j).2.1,(h.2.2.1 j).2.2.1⟩) i
      (h.2.2.1 i).2.2.2
    refine (transportedCompletion φ h.1 t.fac t.pair.1.2.1.2.1 w.canonical ?_ hc).2.1
    intro E P Q hp hq
    rw [Finsupp.add_apply,Finsupp.add_apply,hBG E P Q hp hq,row_eq,row_eq]
    simp only [Finsupp.smul_apply,Finset.sum_apply',hS _ E P Q hp hq]
  · intro n z Q
    obtain ⟨E,P,hp,hq⟩ := lifted φ Q
    simpa only [Finsupp.add_apply,Finsupp.smul_apply,Finset.sum_apply',hD E P Q hp hq,
      hS _ E P Q hp hq,hBG E P Q hp hq] using h.2.2.2 n z P


variable {d p : ℕ}

def MoriRows (p d m : ℕ) (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) : Prop :=
  ∃ (k : Type u) (_ : Field k), ∃ (_ : IsAlgClosed k) (_ : CharP k p)
    (X Z : Variety k) (f : X.S ⟶ Z.S) (K B : Divisor X) (R : Fin m → Divisor X),
    topologicalKrullDim X.S ≤ d ∧ topologicalKrullDim Z.S < topologicalKrullDim X.S ∧
    QFactorial X ∧ Dlt K B ∧ RankOne f ∧ Ample f (-(K+B)) ∧ MarkRows ls e f K B R

set_option maxHeartbeats 1000000 in
theorem moriRows (hp : p.Prime) (hr : max 5 d < p) (pr : Through.{u} p d)
    (ht : Triangular ls e) (h : DltRows.{u} p d m ls e) :
    MoriRows.{u} p d m ls e := by
  obtain ⟨k,hk,halg,hchar,X,U,f,K,B,R,hd,_,hf,hq,hl,hB,⟨D,hrat,he,hQ,P,hP,hpos⟩,hR,hfr⟩ := h
  have hX : InRange p X := ⟨(max_lt_iff.mp hr).1,
    hd.trans_lt (by exact_mod_cast (max_lt_iff.mp hr).2)⟩
  let C (Y : Variety k) (ρ : Y.S ⟶ U.S) (J G : Divisor Y) :=
    topologicalKrullDim Y.S ≤ d ∧ ∃ S : Fin m → Divisor Y, MarkRows ls e ρ J G S
  have hi : C X f K B := ⟨hd,R,hf,hB,hR,hfr⟩
  have step {s t : Stage U} {u : ℝ} (w : Wall s t u) (_ : 0 < u)
      (_ : Dlt s.K (s.B-s.C)) (_ : Dlt t.K (t.B-t.C))
      (hh : C s.X s.π s.K (s.B-s.C)) : C t.X t.π t.K (t.B-t.C) := by
    obtain ⟨hd,S,hS⟩ := hh
    refine ⟨?_,crossWall w ht ?_ hS⟩
    · rw [← Meeting.modificationDim w.b,Meeting.modificationDim w.a]
      exact hd
    intro E P Q hp hq
    rw [Finsupp.sub_apply,Finsupp.sub_apply,w.boundary E P Q hp hq,w.scaling E P Q hp hq]
  have hn := antiHorizontal hl.1.2.1.1 hf hrat he hQ hP hpos
  obtain ⟨Y,Z,ρ,g,q,J,G,hg,hRk,_,heq,hlt,ha,hY,hJ,hdY,S,hS⟩ :=
    moriProgram hp hX pr hd hf.1 hq hl hn C hi step
  refine ⟨k,hk,halg,hchar,Y,Z,g,J,G,S,hdY,hlt,hY,hJ,hRk,ha,hg,hS.2.1,fun i =>
    ⟨(hS.2.2.1 i).1,(hS.2.2.1 i).2.1,?_,(hS.2.2.1 i).2.2.2⟩,hS.2.2.2⟩
  exact twistOverFactor hJ.1.2.1.1 hg heq (hS.2.2.1 i).2.2.1


/-- The case requiring specialization of the Mori base. -/
def RelativeRows (p d m : ℕ) (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) : Prop :=
  ∃ (k : Type u) (_ : Field k), ∃ (_ : IsAlgClosed k) (_ : CharP k p)
    (X Z : Variety k) (f : X.S ⟶ Z.S) (K B : Divisor X) (R : Fin m → Divisor X),
    topologicalKrullDim X.S ≤ d ∧ 0 < topologicalKrullDim Z.S ∧
    topologicalKrullDim Z.S + 1 < topologicalKrullDim X.S ∧
    QFactorial X ∧ KltPair K B ∧ RankOne f ∧ Ample f (-(K+B)) ∧ MarkRows ls e f K B R

set_option maxHeartbeats 1100000 in
theorem analyzeMori (hp : p.Prime) (hr : max 5 (d+1) < p) (pr : Through.{u} p (d+1))
    (ht : Triangular ls e) (hpos : ∀ i, 0 < ls i) (hm : 0 < m)
    (h : DivisorRows.{u} p (d+1) m ls e) :
    TerminalRows.{u} p (d+1) m ls e ∨
      DivisorRows.{u} p d m ls e ∨ RelativeRows.{u} p (d+1) m ls e := by
  obtain ⟨k,hk,halg,hchar,X,Z,f,K,B,R,hd,hlt,hq,hl,hRk,ha,hrows⟩ :=
    moriRows hp hr pr ht (modifyRows hp hr pr ht hpos hm h)
  obtain ⟨hf,hB,hR,hfr⟩ := hrows
  have hx := hl.1.2.1.1
  let i : Fin m := ⟨0,hm⟩
  have hq' := qAdj (hpos _) (hR i).2.1 (hR i).2.2.1
  have he : ∃ D, RationalDiv D ∧ 0 ≤ D ∧ QRel f (-(K+B)) D ∧
      ∃ P, Horizontal f P ∧ 0 < D P := by
    obtain ⟨P,hP,hP'⟩ := horizontalOfAmple hx hf hlt (hR i).1 ha
      (Rat.cast_pos.mpr (hpos _)) (hR i).2.2.1
    have hc := rationalCartierScale (hR i).2.1 (ls i.val)⁻¹
    refine ⟨_,rationalOfQCartier hc,smul_nonneg ?_ (hR i).1,
      QRel.reciprocal (hpos _) (hR i).2.2.1,P,hP,?_⟩
    · exact Rat.cast_nonneg.mpr (inv_pos.mpr (hpos _)).le
    rw [Finsupp.smul_apply,smul_eq_mul]
    exact mul_pos (Rat.cast_pos.mpr (inv_pos.mpr (hpos _))) hP'
  by_cases hdim : topologicalKrullDim X.S = topologicalKrullDim Z.S+1
  · exact Or.inl ⟨k,hk,halg,hchar,X,Z,f,K,B,R,hd,hf,hl.1,hB,he,hR,hfr,Or.inl hdim⟩
  have hrel : topologicalKrullDim Z.S + 1 < topologicalKrullDim X.S := by
    obtain ⟨a,ha⟩ := Session4.dimensionNatural X
    obtain ⟨b,hb⟩ := Session4.dimensionNatural Z
    rw [ha,hb] at hlt hdim ⊢
    have hd' : b < a := by exact_mod_cast hlt
    have he : a ≠ b + 1 := by exact_mod_cast hdim
    exact_mod_cast (show b + 1 < a by omega)
  by_cases hu : ∃ P, B P = 1
  · obtain ⟨P,hP⟩ := hu
    exact Or.inr (Or.inl (unitRows hp hr hd ht hpos hm hf hl.1 hq' hR hfr
      (P := P) ⟨hP,Or.inl ⟨hrel,ha⟩⟩))
  have hklt := Directed.klt_empty_floor hp hl (not_exists.mp hu)
  by_cases hz : 0 < topologicalKrullDim Z.S
  · exact Or.inr (Or.inr ⟨k,hk,halg,hchar,X,Z,f,K,B,R,hd,hz,hrel,hq,hklt,hRk,ha,
      hf,hB,hR,hfr⟩)
  have hi : IsIso Z.toSpec := by
    apply BPF.pointStructureIso
    obtain ⟨b,hb⟩ := Session4.dimensionNatural Z
    exact le_antisymm (le_of_not_gt hz) (by rw [hb];exact Nat.cast_nonneg _)
  have hK := bareAmple hx hi hf hq hRk ha hl.1.1 hB
  exact Or.inl ⟨k,hk,halg,hchar,X,Z,f,K,B,R,hd,hf,hl.1,hB,he,hR,hfr,
    Or.inr ⟨hi,hRk,hq,hK,hklt⟩⟩

end BCHM.Bounded.Marked
end
