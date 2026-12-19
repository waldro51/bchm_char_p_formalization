module

import BCHM.Session1.SystemsPush

public import BCHM.Session4.StageRationalMargin
public import BCHM.Session4.FaceAmple
import BCHM.Session4.DirRestart
import BCHM.Session4.StageRelativePull
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 Session4 Session5 Bounded
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {π : X.S ⟶ U.S} {p : ℕ} [CharP k p]

theorem restoreRationalFraction (hp : p.Prime) (φ : BirationalContraction π)
    (hπ : ProjectiveOver π) (hf : QFactorial X) (hf' : QFactorial φ.Y)
    {K B : Divisor X} {K' B' : Divisor φ.Y} (hB : Dlt K B) (hB' : Dlt K' B')
    (htK : TransformsTo φ K K') (htB : TransformsTo φ B B')
    (hr : RationalDiv B') (ha : HasAmplePart π B)
    (hn : Negative φ (K+B) (K'+B')) :
    ∃ G, Dlt K' G ∧ RationalDiv G ∧ Floor G = Floor B' ∧
      HasAmplePart φ.ρ G ∧ QRel φ.ρ G B' := by
  obtain ⟨A,hA,hAm,hA0,hAf⟩ := ha
  have hx := hB.1.2.1.1
  obtain ⟨A',hA',_⟩ := transformUnique hx φ A
  have hF : ∀ {Y : Variety k} (D : Divisor Y), Fraction D = D-Floor D := by
    intro Y D
    ext P
    by_cases he : D P = 1 <;> simp [Fraction,Floor,he]
  have hsub : A' ≤ Fraction B' := by
    intro Q
    obtain ⟨I,P,hI,hQ⟩ := Bounded.Marked.lifted φ Q
    rw [hA' I P Q hI hQ]
    have hp := hAf P
    rw [← hF] at hp
    simpa only [Fraction,Finsupp.filter_apply,htB I P Q hI hQ] using hp
  obtain ⟨M,hM,_,_⟩ := pullbackExists hx φ.normalW φ.a (K+B) hB.1.2.1.2.2
  obtain ⟨N,hN,_,_⟩ := pullbackExists φ.normal φ.normalW φ.b (K'+B') hn.1.1
  have hle : N ≤ M := by
    intro E
    obtain ⟨a,b,ha,hb,hab,_⟩ := hn.1.2 E
    simpa only [ha.unique (hM E) hx,hb.unique (hN E) φ.normal] using hab
  obtain ⟨D,hD,hlin,hfloor,J,hJ,hJamp,hJD⟩ := Directed.restore_fraction_iff hp φ hπ hf hB
    hf' hB' htK (C := 0) le_rfl hM (by simpa using hN) hle hA0 hAm hA' hsub
  let D₀ := D-J
  have h0 : Floor D ≤ D₀ := by
    rw [hF D] at hJD
    exact le_sub_comm.mp hJD
  have hd0 : Dlt K' D₀ :=
    Directed.dlt_lower hD (realCartierOfFactorial hf' _) ((floorNonneg _).trans h0) (sub_le_self _ hJ)
  have hfloor₀ : Floor D₀ = Floor B' := by
    have hunit (Q : Prime φ.Y) : D₀ Q = 1 ↔ B' Q = 1 := by
      rw [hfloor Q]
      refine ⟨fun he => le_antisymm (hD.1.2.bound Q) (he ▸ sub_le_self D hJ Q),fun he => ?_⟩
      exact le_antisymm (hd0.1.2.bound Q) (by simpa [Floor,he] using h0 Q)
    ext Q
    simp only [Floor,Finsupp.mapRange_apply,hunit]
  have ham : Ample φ.ρ (B'-D₀) :=
    ampleOfRealEquivalent φ.normal φ.projective (realCartierOfFactorial hf' _) hJamp
      (hlin.symm.congrDiff (show (B'-D₀)-J = B'-D by dsimp [D₀]; abel))
  obtain ⟨V,hV,hVf,hVa,hVr⟩ := rationalAmpleGap φ.projective hf' hd0 hr hfloor₀ ham
  exact restoreAmple hp φ.projective hf' hV hr hVf hVa hVr

end BCHM.BPF.Face
end
