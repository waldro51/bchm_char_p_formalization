module

public import BCHM.Session1.SystemsProgram
import BCHM.Session1.SystemsModification
public import BCHM.Session1.SystemsMori
public import BCHM.Session1.SystemsPush
import BCHM.Session1.SystemsNegative
import BCHM.Session1.SystemsHorizontal
import BCHM.Session1.SystemsTwists
import BCHM.Session4.DirRepresentative
import BCHM.Session5.MovContractions
import BCHM.Steps
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity


/-! Run the program for a completion with the marked coefficient deleted.
A binary condition at each prime remembers exactly which components were
deleted. It is inherited by every strict transform. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Marked

variable {k : Type u} [Field k] [IsAlgClosed k] {U X : Variety k}
    {K B C : Divisor X} {π : X.S ⟶ U.S} {P : Prime X}
    {p : ℕ} [CharP k p] {v : ℚ} {I : Set ℚ}

/-- The original pair and the lowered pair agree away from marked components. -/
def Lowered (v : ℚ) (I : Set ℚ) (π : X.S ⟶ U.S) (K B C : Divisor X) : Prop :=
  Contraction π ∧ Completion π K C ∧ Coefficients C (insert 1 I) ∧
    ∀ Q, C Q = B Q ∨ B Q = 0 ∧ C Q = (v : ℝ)

private theorem carryLowered {s t : Stage U} {u : ℝ} (w : Wall s t u)
    {B C : Divisor s.X} {D : Divisor t.X} (hb : SameTransform w.a w.b B D)
    (hl : Lowered v I s.π s.K B C) :
    ∃ G, Lowered v I t.π t.K D G := by
  let φ := wallMap w
  have hx := s.pair.1.2.1.1
  obtain ⟨G,hG,_⟩ := transformUnique hx φ C
  refine ⟨G,transportedContraction φ hx hl.1,
    transportedCompletion φ hl.1 t.fac t.pair.1.2.1.2.1 w.canonical hG hl.2.1,?_,?_⟩
  · intro Q
    obtain ⟨E,P,hp,hq⟩ := lifted φ Q
    rw [hG E P Q hp hq]
    exact hl.2.2.1 P
  intro Q
  obtain ⟨E,P,hp,hq⟩ := lifted φ Q
  rw [hG E P Q hp hq,hb E P Q hp hq]
  exact hl.2.2.2 P

theorem classLowered (h : Completion π K C) :
    QRel π (C-B) (-(K+B)) := by
  change _ ∈ rationalTwists π
  have he : K+C-0 ∈ rationalTwists π := h.2.2
  rwa [show C-B-(-(K+B)) = K+C-0 by abel]

theorem effectiveLowered (hv : 0 < v) (h : Lowered v I π K B C) : 0 ≤ C-B := by
  intro Q
  rw [Finsupp.zero_apply,Finsupp.sub_apply]
  rcases h.2.2.2 Q with he|⟨hb,hc⟩
  · rw [he,sub_self]
  rw [hb,hc,sub_zero]
  exact Rat.cast_nonneg.mpr hv.le


set_option maxHeartbeats 900000 in
private theorem lowerModification (hp : p.Prime) (hr : InRange p X)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim X.S ≤ n₀)
    (hπ : Contraction π) (hc : Completion π K C)
    (hI : Coefficients C I) (hP : Horizontal π P) (hv : 0 < v) (he : C P = (v : ℝ)) :
    ∃ (W : Variety k) (a : Modification W X) (J D G : Divisor W),
      QFactorial W ∧ Dlt J D ∧ Lowered v I (a.f ≫ π) J D G ∧
        ¬ PseudoEffective (a.f ≫ π) (J+D) := by
  have hl := hc.2.1
  have hq : QCartier (K+C) := by
    obtain ⟨n,hn,ht,_⟩ := hc.2.2
    exact ⟨n,hn,by rwa [sub_zero] at ht⟩
  obtain ⟨W,a,J,G,hqW,hg,hJ,hb,hE,hpull⟩ :=
    markedModification hp hr pr hd₀ hl hc.1 hq
  have hx := hl.2.1.1
  have hw := hg.1.2.1.1
  have hf := NV.contractionComp (NV.contractionOfModification a hx) hπ
  have hcoef : Coefficients G (insert 1 I) := by
    intro Q hn
    by_cases h : Order.coheight (a.f Q.val) = 1
    · let R : Prime X := ⟨_,h⟩
      rw [hb R Q rfl] at hn ⊢
      obtain ⟨b,hb',he'⟩ := hI R hn
      exact ⟨b,Set.mem_insert_of_mem _ hb',he'⟩
    exact ⟨1,Set.mem_insert _ _,by rw [hE Q h,Rat.cast_one]⟩
  have hc' : Completion (a.f ≫ π) J G := by
    refine ⟨fun Q => ?_,hg.1,pullClass hx hw hπ hc.2.2 hpull ?_⟩
    · by_cases h : G Q = 0
      · exact ⟨0,by simp [h]⟩
      obtain ⟨b,_,he'⟩ := hcoef Q h
      exact ⟨b,he'⟩
    intro Q
    simpa only [zero_smul,zero_mul,Finsupp.zero_apply] using coeffSmul (hpull Q) 0
  obtain ⟨R,hR⟩ := (a.primeOver hx P).exists
  have hval : G R = (v : ℝ) := (hb P R hR).trans he
  let D := G - (v : ℝ) • R.divisor
  have hR' : 0 ≤ (v : ℝ) • R.divisor := by
    apply smul_nonneg (Rat.cast_nonneg.mpr hv.le)
    intro Q
    simp [Prime.divisor,Finsupp.single_apply]
    split <;> simp
  have hd : D R = 0 := by simp [D,hval,Prime.divisor]
  have hother (Q) (h : Q ≠ R) : D Q = G Q := by simp [D,Prime.divisor,h,h.symm]
  have hD : 0 ≤ D := by
    intro Q
    by_cases h : Q = R
    · rw [h,hd,Finsupp.zero_apply]
    rw [hother Q h]
    exact hg.1.1 Q
  have hl' : Lowered v I (a.f ≫ π) J D G := by
    refine ⟨hf,hc',hcoef,fun Q => ?_⟩
    by_cases h : Q = R
    · exact Or.inr (h.symm ▸ And.intro hd hval)
    exact Or.inl (hother Q h).symm
  refine ⟨W,a,J,D,G,hqW,Directed.dlt_lower hg (realCartierOfFactorial hqW _)
    hD (sub_le_self _ hR'),hl',?_⟩
  have hr' : RationalDiv (G-D) := by
    rw [show G-D = (v : ℝ) • R.divisor from sub_sub_cancel ..]
    intro Q
    by_cases h : R = Q
    · exact ⟨v,by simp [Prime.divisor,h]⟩
    exact ⟨0,by simp [Prime.divisor,h]⟩
  have hrel : QRel (a.f ≫ π) (-(J+D)) (G-D) := by
    have hr : G-D-(-(J+D)) ∈ rationalTwists (a.f ≫ π) := classLowered hc'
    have hh := (rationalTwists (a.f ≫ π)).neg_mem hr
    rwa [neg_sub] at hh
  exact antiHorizontal hw hf hr' (effectiveLowered hv hl') hrel (P := R)
    ((congrArg π hR).trans hP) (by rw [Finsupp.sub_apply,hval,hd,sub_zero];exact_mod_cast hv)


set_option maxHeartbeats 1000000 in
/-- Produce a relative rank one model carrying the chosen coefficient.
No klt assumption is made on the completed pair at the output. -/
theorem coefficientMori (hp : p.Prime) (hr : InRange p X)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim X.S ≤ n₀)
    (hπ : Contraction π) (hc : Completion π K C)
    (hI : Coefficients C I) (hP : Horizontal π P) (hv : 0 < v) (he : C P = (v : ℝ)) :
    ∃ (Y Z : Variety k) (f : Y.S ⟶ Z.S) (J G F : Divisor Y) (Q : Prime Y),
      topologicalKrullDim Y.S = topologicalKrullDim X.S ∧
      topologicalKrullDim Z.S < topologicalKrullDim Y.S ∧
      QFactorial Y ∧ Dlt J G ∧ RankOne f ∧ Ample f (-(J+G)) ∧
      Lowered v I f J G F ∧ Horizontal f Q ∧ G Q = 0 ∧ F Q = (v : ℝ) := by
  obtain ⟨W,a,L,D,H,hq,hL,hl,hn⟩ := lowerModification hp hr pr hd₀ hπ hc hI hP hv he
  have hW := Meeting.modificationDim a
  have hr' : InRange p W := ⟨hr.1,hW.trans_lt hr.2⟩
  let A (Y : Variety k) (ρ : Y.S ⟶ U.S) (J G : Divisor Y) :=
    topologicalKrullDim Y.S = topologicalKrullDim X.S ∧ ∃ F, Lowered v I ρ J G F
  have hi : A W (a.f ≫ π) L D := ⟨hW,H,hl⟩
  have step {s t : Stage U} {u : ℝ} (w : Wall s t u) (_ : 0 < u)
      (_ : Dlt s.K (s.B-s.C)) (_ : Dlt t.K (t.B-t.C))
      (hh : A s.X s.π s.K (s.B-s.C)) : A t.X t.π t.K (t.B-t.C) := by
    obtain ⟨hd,S,hS⟩ := hh
    refine ⟨?_,carryLowered w ?_ hS⟩
    · rw [← Meeting.modificationDim w.b,Meeting.modificationDim w.a]
      exact hd
    intro E P Q hp hq
    rw [Finsupp.sub_apply,Finsupp.sub_apply,w.boundary E P Q hp hq,w.scaling E P Q hp hq]
  obtain ⟨Y,Z,ρ,f,q,J,G,hf,hR,_,heq,hlt,ha,hY,hJ,hd,F,hS⟩ :=
    moriProgram hp hr' pr (hW.le.trans hd₀) hl.1.1 hq hL hn A hi step
  have hx := hJ.1.2.1.1
  have hF : Lowered v I f J G F :=
    ⟨hf,⟨hS.2.1.1,hS.2.1.2.1,twistOverFactor hx hf heq hS.2.1.2.2⟩,hS.2.2⟩
  obtain ⟨Q,hQ,hpos⟩ := horizontalOfAmple hx hf hlt (effectiveLowered hv hF) ha one_pos
    (by rw [one_smul];exact classLowered hF.2.1)
  refine ⟨Y,Z,f,J,G,F,Q,hd,hlt,hY,hJ,hR,ha,hF,hQ,?_⟩
  exact (hF.2.2.2 Q).resolve_left (fun h => by
    rw [Finsupp.sub_apply,h,sub_self] at hpos
    exact lt_irrefl _ hpos)

end BCHM.Bounded.Marked
end
