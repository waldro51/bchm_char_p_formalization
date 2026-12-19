module

public import BCHM.Session5.MovCovers
public import BCHM.Session5.MovStrict
public import BCHM.Session5.DimCurve
public import BCHM.Intersection
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Ring

/-! A point of the normalization of the base detects every horizontal
curve. The index argument uses only its effective pullback. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.FibreIndex
open NV Session1 Dimension.CurveTheory
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}

theorem compare (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (C : Curve X) {L : Divisor X} (hl : RCartier L) :
    ∃ d : ℕ, 0 < d ∧ degree C L = (d : ℝ) * degree (asCurve hp hd hn) L := by
  let B := asCurve hp hd hn
  obtain ⟨hf,hs⟩ := curveCoverOfNonconstant C B C.f C.overK C.nonconstant
  have : AlgebraicGeometry.IsFinite C.f := hf
  obtain ⟨d,e,hd',he,h⟩ := coverDegree C.f hs
  exact ⟨d,hd',degreeCover hn B C C.f (Category.comp_id _) d e he h L hl⟩

theorem one (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) {L : Divisor X} (hl : RCartier L)
    (M : Curve X) (h0 : degree M L = 0) : AbsTrivial L := by
  obtain ⟨d,hd',hm⟩ := compare hn hp hd M hl
  have hz := (mul_eq_zero.mp (hm.symm.trans h0)).resolve_left (Nat.cast_ne_zero.mpr hd'.ne')
  refine ⟨hl,fun C => ?_⟩
  obtain ⟨m,_,he⟩ := compare hn hp hd C hl
  rw [he,hz,mul_zero]

theorem pointDegree (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (P : Prime X) (C : Curve X) :
    0 < degree C P.divisor := by
  have hc := realCartier (primeCartier hd hn P)
  obtain ⟨d,hd',he⟩ := compare hn hp hd C hc
  have h := clsTotal hp hd hn _ hc
  rw [Curve.cls,ite_eq_left hc,primeTotal] at h
  rw [he,h,mul_one]
  exact Nat.cast_pos.mpr hd'

theorem pullDegree (hn : IsNormal X.S) (hy : IsNormal Y.S) (hp : IsHProjective Y.toSpec)
    (hd : topologicalKrullDim Y.S = 1) (P : Prime Y) {F : Divisor X}
    {f : X.S ⟶ Y.S} (hk : f ≫ Y.toSpec = X.toSpec) (hr : Restricts f P.divisor F)
    (C : Curve X) :
    (C.Vertical f ∧ degree C F = 0) ∨ (¬ C.Vertical f ∧ 0 < degree C F) := by
  have he : degree C F = mapDeg C (C.f ≫ f) P.divisor :=
    mapDegRestriction hn hn hy C C.overK hk hr
  by_cases h : C.Vertical f
  · left
    refine ⟨h,he.trans ?_⟩
    unfold mapDeg
    rw [mapDegConst hn C (f := C.f ≫ f) h (realCartier (primeCartier hd hy P)),csInf_singleton]
  · right
    have hne : ∃ x y, (C.f ≫ f) x ≠ (C.f ≫ f) y := by
      by_contra! hh
      exact h hh
    exact ⟨h,he.symm ▸ pointDegree hy hp hd P ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ f,
      by rw [Category.assoc,hk,C.overK],hne⟩⟩

theorem proportional (hn : IsNormal X.S) (hp : IsHProjective X.toSpec) {n : ℕ}
    (I : IntersectionForm X (n+2)) {F D H : Divisor X} (hh : AbsAmple H)
    (hc : Cartier H) (hhn : AbsNef H) (hf : AbsNef F) (hd : AbsNef D)
    (hff : I.pair H F F = 0) (hfd : I.pair H F D = 0)
    (M : Curve X) (hm : 0 < degree M F) :
    ∃ t : ℝ, ∀ C : Curve X, degree C D + t * degree C F = 0 := by
  have hm' : 0 ≤ I.value (Fin.cons F fun _ => H) :=
    mixedNef hn hp I _ (by simp [Fin.forall_fin_succ,hf,hhn])
  have hnz : I.value (Fin.cons F fun _ => H) ≠ 0 :=
    fun he => hm.ne' ((nefMixedZero hn hp I H F hh hf he).2 M)
  have he : (Fin.cons H (fun _ : Fin n => H) : Fin (n+1) → Divisor X) = fun _ => H := by
    funext i
    cases i using Fin.cases <;> simp
  have hpos : 0 < I.pair H F H := by
    rw [IntersectionForm.pair,he]
    exact lt_of_le_of_ne hm' hnz.symm
  have hdd : 0 ≤ I.pair H D D := mixedNef hn hp I _
    (by simp [Fin.forall_fin_succ,hd,hhn])
  let t := -(I.pair H D H / I.pair H F H)
  have hw := realAdd hd.1 (realSmul hf.1 t)
  have ho : I.pair H H (D + t • F) = 0 := by
    rw [I.pair_comm,I.pair_linear hhn.1 hd.1 hf.1 hhn.1,
      show t = -(I.pair H D H / I.pair H F H) from rfl,
      neg_mul,div_mul_cancel₀ _ hpos.ne',add_neg_cancel]
  have hb : I.pair H (D + t • F) (D + t • F) = I.pair H D D := by
    rw [I.pair_linear hhn.1 hd.1 hf.1 hw,I.pair_comm H D _,I.pair_comm H F _,
      I.pair_linear hhn.1 hd.1 hf.1 hd.1,I.pair_linear hhn.1 hd.1 hf.1 hf.1,
      I.pair_comm H D F,hfd,hff]
    ring
  obtain ⟨hle,htr⟩ := numericalIndex hn hp I H _ hh hc hw ho
  have htriv := htr.mp (le_antisymm hle (by rw [hb]; exact hdd))
  exact ⟨t,fun C => (linearDegree hn C D F t hd.1 hf.1).symm.trans (htriv.2 C)⟩

end BCHM.NR.FibreIndex
end
