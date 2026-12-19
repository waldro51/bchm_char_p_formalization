module

public import BCHM.Session1.SystemsMeeting
public import BCHM.Session1.SystemsProgram

/-! Apply the program in the dimension of the marked pair. The
incidence and pullback constructions used in the induction remain
upstream of this application. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Bounded
variable {k : Type u} [Field k] {X W : Variety k} {p : ℕ}

theorem markedModification [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hr : InRange p X)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim X.S ≤ n₀)
    {K B : Divisor X} (h : LC K B) (hb : RationalDiv B) (hq : QCartier (K+B)) :
    ∃ (Y : Variety k) (a : Modification Y X) (L G : Divisor Y),
      QFactorial Y ∧ Dlt L G ∧ PushesTo a L K ∧ PushesTo a G B ∧
      (∀ E, Exceptional a E → G E = 1) ∧ PullsTo a (K+B) (L+G) := by
  exact markedModificationOfThrough pr hd₀ h hb hq

namespace Meeting
set_option maxHeartbeats 1200000 in
/-- The exposed marking contributes positively to a horizontal coefficient
of a normalized different one dimension lower. -/
theorem lower [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hr : InRange p X)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim X.S ≤ n₀)
    {K C D : Divisor X} (hx : QFactorial X) (hc : LC K C)
    (hd : KltPair K (C-D)) (hs : ∀ P, D P ≠ 0 → C P ≠ 0)
    (hlt : ∀ P, C P < 1) (hrat : RationalDiv C) (hq : QCartier (K+C))
    (hw : IsNormal W.S) (b : Modification W X) (E : Prime W)
    (h : LogDiscrepancy b K C E 0) :
    ∃ (Y T Z : Variety k) (π : T.S ⟶ Z.S) (J Θ : Divisor T) (Q : Prime T)
      (B : Divisor Y) (F : Prime Y) (P : Prime X),
      topologicalKrullDim X.S = topologicalKrullDim T.S + 1 ∧ Contraction π ∧
      LC J Θ ∧ QRel π (J+Θ) 0 ∧ Horizontal π Q ∧
      (∀ R ∈ B.support, B R = 1 ∨ ∃ P : Prime X, B R = C P) ∧
      F ∈ B.support ∧ B F = C P ∧ D P ≠ 0 ∧
      ∀ R : Prime T, ∃ (m : ℕ) (l : Prime Y → ℕ), 0 < m ∧ (R = Q → 0 < l F) ∧
        Θ R = 1 - (1 - ∑ A ∈ B.support, (l A : ℝ) * B A) / m := by
  obtain ⟨Y,a,L,G,hf,hg,hl,hb,hex,ha⟩ := markedModification hp hr pr hd₀ hc hrat hq
  exact lowerOfExtraction hp (.inl hx) hc hd hs hlt hq hw b E h hf hg hl hb hex ha

end Meeting
end BCHM.Bounded
end
