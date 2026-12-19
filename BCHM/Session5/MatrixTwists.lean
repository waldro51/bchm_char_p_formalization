module

public import BCHM.Session5.MatrixBasis
public import BCHM.Session5.DimCurve
import BCHM.Numerical
import BCHM.Session1.BoundedHilbert
import BCHM.Session1.Linear
import BCHM.Session2.Sections
import Mathlib.Tactic.Abel

/-! Uniform generation on the two numerical rays gives the same matrix
size for every pair of opposite powers. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Matrices
open NV Session1 Bounded Dimension.CurveTheory
variable {k : Type u} [Field k] {X : Variety k} {H L : Divisor X}
attribute [local instance] Variety.scalars

theorem amplePoint (hh : VeryAmple H) : AmpleCartier (U := point k) X.toSpec H := by
  obtain ⟨hc,n,s,hs,hg,he⟩ := hh
  refine ⟨hc,fun V x hx => ?_⟩
  obtain ⟨i,hi⟩ := hg x
  obtain ⟨A,_,ha,hgen,_⟩ := he i
  have hv (y : X.S) : X.toSpec y ∈ V.val := by
    rwa [Subsingleton.elim (α := PrimeSpectrum k) (X.toSpec y) (X.toSpec x)]
  refine ⟨1,s i,A,one_pos,?_,(hgen x).mpr hi,ha,fun y => ?_⟩
  · exact (hs i).2.imp_right fun h P _ => h P trivial
  · exact (hgen y).trans ⟨fun h => ⟨hv y,h⟩,fun h => h.2⟩

theorem freePoint (hg : Generated (U := point k) X.toSpec H) : Free H := by
  refine ⟨hg.1,fun x => ?_⟩
  let V : (point k).S.affineOpens := ⟨⊤,isAffineOpen_top (Spec (.of k))⟩
  obtain ⟨t,ht,hx⟩ := hg.2 V x trivial
  exact ⟨t,ht.imp_right fun h P _ => h P trivial,hx⟩

theorem fromUniform [IsAlgClosed k] (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hh : VeryAmple H) (hc : Cartier L) (hz : AbsTrivial L)
    (hu : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ D : Divisor X, Cartier D →
      Nef (U := point k) X.toSpec D → Free (m • H + D)) :
    ∃ m : ℕ, 0 < m ∧
      let D := m • H + m • H
      ∀ j : ℕ, ∃ M : Fin (hZero D) → Fin (hZero D) → X.F,
        RankOneMatrix D M ∧ Factors M (m • H + j • L) (m • H - j • L) := by
  obtain ⟨m,hm⟩ := hu
  have hπ : ProjectiveOver (U := point k) X.toSpec := ⟨hp,Category.comp_id _⟩
  have hnef (D : Divisor X) (hD : RCartier D) (t : ℝ) (he : D = t • L) :
      Nef (U := point k) X.toSpec D := by
    apply (nefCurveCriterion _ hπ hn _ hD).mpr
    intro C _
    rw [he,degree_smul hn C hz.1,hz.2,mul_zero]
  refine ⟨m+1,Nat.succ_pos _,fun j => ?_⟩
  have hj := Comparison.cartierNat hc j
  have ha := hm (m+1) (Nat.le_succ _) _ hj
    (hnef _ (realCartier hj) j (Nat.cast_smul_eq_nsmul ℝ _ _).symm)
  have hb := hm (m+1) (Nat.le_succ _) _ (cartier_neg hj)
    (hnef _ (realCartier (cartier_neg hj)) (-(j : ℝ)) (by rw [neg_smul,Nat.cast_smul_eq_nsmul]))
  rw [← sub_eq_add_neg] at hb
  apply matrix hn ha hb (by abel)
  obtain ⟨hH,n,s,hs,hg,he⟩ := hh
  exact GrowthBound.finite_all hn hp (H := H) (s := s) ⟨hH,hs,hg,he⟩ _

end BCHM.NR.Matrices
end
