module

public import BCHM.Session2.ResolutionPencilStrict
public import BCHM.Session2.ResolutionFanLiftSNC
import BCHM.Session3.ParameterForms
import BCHM.Session3.Projective
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-! The open locus off the two lowered components is covered by
unimodular charts. The first coordinate cuts out the exceptional prime. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.Divisors
open scoped Classical
universe u
namespace BCHM.Comparison.PencilBlowup

open FanBlowup
variable {k : Type u} [Field k] {X Y W Z : Variety k}
    {a : Modification Y X} {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}


variable {B : Pencil J} {S A : Prime B.Y}

theorem pull_off_axis {P : Prime X} {n : ℕ}
    (h : PullsTo B.r P.divisor (S.divisor + n • B.E.divisor)) {y : B.Y.S}
    (hy : y ∉ S.locus) {s : X.S.presheaf.stalk (B.r.f y)}
    (hs : LocalEquation P.divisor (B.r.f y) (atField X (B.r.f y) s))
    (T : Prime B.Y) (ht : T.val ⤳ y) :
    (ord T (atField B.Y y ((B.r.f.stalkMap y).hom s)) : ℝ) = n * B.E.divisor T := by
  have hn : S ≠ T := fun e => hy (e.symm ▸ specializes_iff_mem_closure.mp ht)
  obtain ⟨U,hU,he⟩ := hs
  have hm := he.pullCoeff B.r T ((ht.map B.r.f.continuous).mem_open U.isOpen hU)
  have he' := hm.unique (h T) D.dlt.1.2.1.1
  rw [Finsupp.add_apply,show S.divisor T = 0 by simp [Prime.divisor,hn],
    zero_add,Finsupp.smul_apply,nsmul_eq_mul] at he'
  unfold atField at *
  rw [← B.r.pull_stalk] at he'
  exact he'

theorem equal_divides {y : Y.S} {u v : Y.S.presheaf.stalk y}
    (hy : IsNormal Y.S) (hu : u ≠ 0) (hv : v ≠ 0)
    (he : ∀ P : Prime Y, P.val ⤳ y → ord P (atField Y y u) = ord P (atField Y y v)) :
    u ∣ v ∧ v ∣ u := by
  have hu' := Scheme.algebraMap_functionField_ne_zero hu
  have hv' := Scheme.algebraMap_functionField_ne_zero hv
  obtain ⟨U,hU,h⟩ := equation_of_generization (0 : Divisor Y) y (div_ne_zero hu' hv')
    (by intro P hp
        have he' := he P hp
        unfold ord atField at he'
        rw [ord,Scheme.ord_div _ hu' hv',he']
        simp)
  obtain ⟨w,hw,hw'⟩ := Session3.ChartDivisor.germ_unit_of_order_zero hy hU _ h.1
    (fun Q hQ => by simpa using (h.2 Q hQ).symm)
  have he' : u = v*w := by
    apply IsFractionRing.injective _ Y.S.functionField
    rw [map_mul,hw',mul_div_cancel₀ _ hv']
  exact ⟨by rw [he'];exact hw.mul_right_dvd.mpr dvd_rfl,⟨w,he'⟩⟩

theorem local_axis (h : Blown J B.r)
    (hs : PullsTo B.r D.S.divisor (S.divisor + J.a • B.E.divisor))
    (ha : PullsTo B.r D.A.divisor (A.divisor + J.b • B.E.divisor))
    {y : B.Y.S} (hy : y ∉ S.locus ∪ A.locus)
    {s t : X.S.presheaf.stalk (B.r.f y)}
    (hs' : LocalEquation D.S.divisor (B.r.f y) (atField X (B.r.f y) s))
    (ht' : LocalEquation D.A.divisor (B.r.f y) (atField X (B.r.f y) t))
    (hm : s ∈ maximalIdeal _) :
    let f := (B.r.f.stalkMap y).hom
    ∃ u v, Coordinates f u v ∧ u ∈ maximalIdeal _ ∧
      (∃ i j : ℕ, f s = u^i*v^j) ∧ (∃ i j : ℕ, f t = u^i*v^j) ∧
      LocalEquation B.E.divisor y (atField B.Y y u) := by
  let f := (B.r.f.stalkMap y).hom
  have := B.gx.1.stalk_normal y
  have hi := h.charts y _ _ (powers hs' J.m) (powers ht' J.l)
  have hsn : f s ≠ 0 := by
    obtain ⟨_,_,hn,_⟩ := hs'
    exact (map_ne_zero_iff _ (stalk_injective B.r y)).mpr (fun e => hn (by rw [e,map_zero]))
  have htn : f t ≠ 0 := by
    obtain ⟨_,_,hn,_⟩ := ht'
    exact (map_ne_zero_iff _ (stalk_injective B.r y)).mpr (fun e => hn (by rw [e,map_zero]))
  have hs0 := pull_off_axis hs (y := y) (fun e => hy (Or.inl e)) hs'
  have ht0 := pull_off_axis ha (y := y) (fun e => hy (Or.inr e)) ht'
  have hd : f s^J.m ∣ f t^J.l ∧ f t^J.l ∣ f s^J.m := by
    refine equal_divides B.gx.1 (pow_ne_zero _ hsn) (pow_ne_zero _ htn) (fun P hp => ?_)
    have hs1 := hs0 P hp
    have ht1 := ht0 P hp
    apply Int.cast_injective (α := ℝ)
    unfold atField ord f at *
    rw [map_pow,map_pow,Scheme.ord_pow,Scheme.ord_pow,Int.cast_mul,Int.cast_mul,hs1,ht1,
      Int.cast_natCast,Int.cast_natCast,← first J,← second J,Nat.cast_mul,Nat.cast_mul]
    ring
  obtain ⟨p,hp⟩ := neighbour J
  obtain ⟨u,v,_,_,hu,hv,he,he',hc⟩ := coordinates hi hp hsn htn
    (fun h => hm ((isUnit_map_iff f _).mp h)) hd
  have hu0 : u ≠ 0 := fun e => hsn (by rw [he,e,zero_pow (aPos J).ne',zero_mul])
  have hu' := Scheme.algebraMap_functionField_ne_zero hu0
  have hv' := Scheme.algebraMap_functionField_ne_zero hv.ne_zero
  refine ⟨u,v,hc,hu,⟨_,_,he⟩,⟨_,_,he'⟩,equation_of_generization _ _ hu' ?_⟩
  intro P hP
  have he0 := hs0 P hP
  have hv0 : ord P (atField B.Y y v) = 0 := by
    unfold atField ord
    rw [← sp_comm (X := B.Y) hP v,
      Scheme.ord_algebraMap_eq_zero_of_isUnit (hv.map (B.Y.S.presheaf.stalkSpecializes hP).hom)]
  unfold atField ord f at *
  rw [he,map_mul,map_pow,map_pow,Scheme.ord_mul (pow_ne_zero _ hu') (pow_ne_zero _ hv'),
    Scheme.ord_pow,Scheme.ord_pow,hv0,mul_zero,add_zero,Int.cast_mul,Int.cast_natCast] at he0
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (aPos J).ne') he0).symm

end BCHM.Comparison.PencilBlowup
end
end

