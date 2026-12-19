module
public import BCHM.Session3.RankCurves
import BCHM.Session3.NormalBase
import BCHM.Session1.FrameRelations
import BCHM.Session1.RealDegree
import BCHM.Session1.ProjectiveAmple
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! For preservation of rank one we only have to specialize a single
Cartier divisor with degrees of opposite signs. No prescribed values for
the degrees, or even preservation of the individual curves, are needed. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session3.Rank
open Session1
variable {k K : Type u} [Field k] [Field K] {X W : Variety k} {Y Z : Variety K}
  {π : X.S ⟶ W.S} {ρ : Y.S ⟶ Z.S}

def Mixed (π : X.S ⟶ W.S) : Prop :=
  ∃ (D : Divisor X) (C E : Curve X), Cartier D ∧ C.Vertical π ∧ E.Vertical π ∧
    0 < degree C D ∧ degree E D < 0

theorem no_mixed [IsAlgClosed k] (hx : IsNormal X.S) (hp : ProjectiveOver π)
    (hr : RankOne π) : ¬Mixed π := by
  obtain ⟨H,hH,_⟩ := effectiveAmple hx hp
  rintro ⟨D,C,E,hD,hc,he,h₁,h₂⟩
  have h := proportional hx hr D H hD hH.1 C E hc he
  exact (mul_pos h₁ (ample_degree hx hH he)).not_ge
    (h.trans_le (mul_neg_of_neg_of_pos h₂ (ample_degree hx hH hc)).le)

private theorem integer [IsAlgClosed k] (hx : IsNormal X.S) (C : Curve X)
    {D : Divisor X} (hD : Cartier D) : ∃ z : ℤ, degree C D = z := by
  obtain ⟨G,h⟩ := restrictCartier_exists hx C.f hD
  rw [degree_cartier hx C h]
  exact total_integer h.2.1

private theorem determinant [IsAlgClosed k] (hx : IsNormal X.S)
    (D H : Divisor X) (hD : Cartier D) (hH : Cartier H) (C E : Curve X) :
    ∃ L : Divisor X, Cartier L ∧
      degree C L = degree C D * degree E H - degree E D * degree C H ∧
      degree E L = degree E D * degree C H - degree C D * degree E H := by
  obtain ⟨a,ha⟩ := integer hx C hD
  obtain ⟨b,hb⟩ := integer hx C hH
  obtain ⟨c,hc⟩ := integer hx E hD
  obtain ⟨d,hd⟩ := integer hx E hH
  obtain ⟨_,h₁⟩ := restrictCartier_exists hx C.f hD
  obtain ⟨_,h₂⟩ := restrictCartier_exists hx C.f hH
  let L := (b+d) • D + (-(a+c)) • H
  have hL : Cartier L := cartier_add (restrict_int h₁ (b+d)).1 (restrict_int h₂ (-(a+c))).1
  have heq (F : Curve X) : degree F L =
      (b+d : ℤ) * degree F D + (-(a+c) : ℤ) * degree F H := by
    unfold L
    rw [← Int.cast_smul_eq_zsmul ℝ,← Int.cast_smul_eq_zsmul ℝ,
      linearDegree hx F _ _ _ (realSmul (realCartier hD) _) (realCartier hH),
      degree_smul hx F (realCartier hD)]
  refine ⟨L,hL,?_,?_⟩ <;> rw [heq,ha,hb,hc,hd] <;> push_cast <;> ring

theorem proportional_of_no_mixed [IsAlgClosed k] (hx : IsNormal X.S)
    (h : ¬Mixed π) : Proportional π := by
  intro D H hD hH C E hc he
  obtain ⟨L,hL,hc',he'⟩ := determinant hx D H hD hH C E
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt|hgt
  · exact h ⟨L,E,C,hL,he,hc,he'.symm ▸ sub_pos.mpr hlt,hc'.symm ▸ sub_neg.mpr hlt⟩
  · exact h ⟨L,C,E,hL,hc,he,hc'.symm ▸ sub_pos.mpr hgt,he'.symm ▸ sub_neg.mpr hgt⟩

theorem extend_of_specialization [IsAlgClosed k] [IsAlgClosed K]
    (hπ : ProjectiveOver π) (hx : IsNormal X.S) (hr : RankOne π)
    (e : k →+* K) (i : Y.S ⟶ X.S) (j : Z.S ⟶ W.S)
    (hi : IsPullback i Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom e)))
    (hj : IsPullback j Z.toSpec W.toSpec (Spec.map (CommRingCat.ofHom e)))
    (he : i ≫ π = ρ ≫ j) (hp : ProjectiveOver ρ)
    (h : Mixed ρ → Mixed π) : RankOne ρ := by
  have hy := Specialization.normal_base e i hi hx
  exact rank hy hp (vertical hπ hr e i j hi hj he hp)
    (proportional_of_no_mixed hy fun hm => no_mixed hx hπ hr (h hm))

end BCHM.Session3.Rank
end
