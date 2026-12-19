module

public import BCHM.Types.Comparison
public import BCHM.Numerical
import BCHM.Session1.ProjectiveAmple
import BCHM.Session1.CurveBounds
import BCHM.Session4.ExPullback
import BCHM.Session5.Principal
import BCHM.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Detect positivity by one vertical curve on a rank-one contraction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilNumerical
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
    {π : X.S ⟶ W.S} {C : Curve X} {A H : Divisor X}

theorem vertical (h : RankOne π) : ∃ C : Curve X, C.Vertical π := by
  obtain ⟨D,hd,hn,_⟩ := h
  by_contra! hc
  exact hn ⟨by simpa using hd,fun C hv => (hc C hv).elim⟩

theorem positive (hx : IsNormal X.S) (h : Ample π A)
    (hv : C.Vertical π) : 0 < degree C A := by
  obtain ⟨n,c,L,hL,rfl⟩ := h
  rw [degree_sum hx C _ _ (fun i => realSmul (realCartier (hL i).2.1) _)]
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  rw [degree_smul hx C (realCartier (hL i).2.1)]
  exact mul_pos (hL i).1 (ample_degree hx (hL i).2 hv)

theorem proportional (hx : IsNormal X.S) (hr : RankOne π) (hv : C.Vertical π)
    (hH : RCartier H) (hn : degree C H ≠ 0) (hA : RCartier A) :
    ∃ t : ℝ, ∀ E : Curve X, E.Vertical π → degree E A = t * degree E H := by
  obtain ⟨L,hL,_,hs⟩ := hr
  obtain ⟨a,ha⟩ := hs A hA
  obtain ⟨b,hb⟩ := hs H hH
  have h₁ (E : Curve X) (he : E.Vertical π) :
      degree E H = b * degree E L :=
    (degree_eq hx hH (realSmul hL _) hb he).trans (degree_smul hx E hL _)
  have h0 : b ≠ 0 := fun e => hn (by rw [h₁ C hv,e,zero_mul])
  refine ⟨a/b,fun E he => ?_⟩
  rw [degree_eq hx hA (realSmul hL _) ha he,degree_smul hx E hL,h₁ E he,
    ← mul_assoc,div_mul_cancel₀ _ h0]

theorem ample (hx : IsNormal X.S) (hp : ProjectiveOver π) (hr : RankOne π)
    (hv : C.Vertical π) (hA : RCartier A) (ha : 0 < degree C A) : Ample π A := by
  obtain ⟨H,hH,_⟩ := effectiveAmple hx hp
  have hh := realCartier hH.1
  have hd := ample_degree hx hH hv
  obtain ⟨t,ht⟩ := proportional hx hr hv hh hd.ne' hA
  have hpos : 0 < t := pos_of_mul_pos_left ((ht C hv) ▸ ha) hd.le
  have hsum : Ample π (t • H) :=
    ⟨0,fun _ => t,fun _ => H,fun _ => ⟨hpos,hH⟩,by simp⟩
  apply (ampleConeCriterion π hp hx _ hA).mpr
  intro α hα hne
  rw [cone_eq hA (realSmul hh t) (fun E hE => (ht E hE).trans
    (degree_smul hx E hh _).symm) hα]
  exact (ampleConeCriterion π hp hx _ (realSmul hh t)).mp hsum _ hα hne

theorem qdegree (hx : IsNormal X.S) (hp : ProjectiveOver π) (hv : C.Vertical π)
    (h : QPrincipal A) : degree C A = 0 := by
  obtain ⟨n,s,hn,hs⟩ := h
  have he : RelLinEq π A 0 := by
    refine ⟨1,fun _ => (n:ℝ)⁻¹,fun _ => n • A,fun _ => Session5.principalTwist hs π,?_⟩
    rw [sub_zero,Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀
      (Nat.cast_pos.mpr hn).ne']
  simpa using (numericalOfLinear π hp hx _ _ he).2 C hv

theorem principalDegree (hx : IsNormal X.S) (hp : ProjectiveOver π) (hv : C.Vertical π)
    {f : X.F} (h : Principal A f) : degree C A = 0 :=
  qdegree hx hp hv ⟨1,f,one_pos,by simpa using h⟩

theorem addDegree (hx : IsNormal X.S) (C : Curve X) (hA : RCartier A) (hH : RCartier H) :
    degree C (A+H) = degree C A + degree C H := by
  simpa using linearDegree hx C A H 1 hA hH

end BCHM.Comparison.PencilNumerical
end
