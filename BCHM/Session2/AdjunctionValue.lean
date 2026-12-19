module
public import BCHM.Session2.AdjunctionPositive
public import BCHM.Session2.AdjunctionChart
import BCHM.Session3.Crossings
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! The maximum pole order of the residue image. Opposite values sum
to zero precisely when two optimal sections multiply to a unit. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction.Duality
open Comparison Comparison.Frobenius
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X}
  {ν : Normalization P Y} {Q : Prime Y} {D E : Divisor X} {x : X.S}
  {z w : Y.F} {i j l : ℤ}

theorem imageProduct (hz : z ∈ LocalImage ν D x) (hw : w ∈ LocalImage ν E x) :
    z*w ∈ LocalImage ν (D+E) x := by
  obtain ⟨t,ht,ht'⟩ := hz
  obtain ⟨u,hu,hu'⟩ := hw
  exact ⟨t*u,localMul ht hu,restrictMul ht' hu'⟩

theorem imageZero (hx : IsNormal X.S) (hz : z ∈ LocalImage ν 0 (ν.ι Q.val)) (hz0 : z ≠ 0) :
    0 ≤ ord Q z := by
  obtain ⟨u,h,h'⟩ := hz
  obtain ⟨a,ha⟩ := regOfLocal hx h
  have hr := Session1.restrict_germ ν.ι Q.val a
  rw [ha] at hr
  have he := restrictUnique h' hr
  have ha' : ν.ι.stalkMap Q.val a ≠ 0 := fun ha => hz0 (by rw [he,ha,map_zero])
  rw [he]
  exact Scheme.ord_algebraMap_nonneg ha'

theorem unitOfImage (hx : IsNormal X.S) {t : X.F}
    (ht : Local 0 (ν.ι Q.val) t) (hr : RestrictsFunction ν.ι t z)
    (hz : z ≠ 0) (h : ord Q z = 0) :
    ∃ a : X.S.presheaf.stalk (ν.ι Q.val), IsUnit a ∧
      algebraMap _ X.S.functionField a = t := by
  obtain ⟨a,ha⟩ := regOfLocal hx ht
  have hr' := Session1.restrict_germ ν.ι Q.val a
  rw [ha] at hr'
  have he := restrictUnique hr hr'
  have ha' : ν.ι.stalkMap Q.val a ≠ 0 := fun ha => hz (by rw [he,ha,map_zero])
  have := primeStalkDVR ν.normal Q
  refine ⟨a,?_,ha⟩
  rw [he,ord] at h
  by_contra hn
  have hl := (Scheme.mem_maximalIdeal_iff_one_le_ord ha').mp
    (fun hi => hn ((isUnit_map_iff (ν.ι.stalkMap Q.val).hom _).mp hi))
  exact (show ¬ (1 : ℤ) ≤ 0 by decide) (hl.trans_eq h)

def Value (ν : Normalization P Y) (Q : Prime Y) (D : Divisor X) (i : ℤ) : Prop :=
  (∃ z : Y.F, z ∈ LocalImage ν D (ν.ι Q.val) ∧ z ≠ 0 ∧ ord Q z = -i) ∧
  ∀ z : Y.F, z ∈ LocalImage ν D (ν.ι Q.val) → z ≠ 0 → -i ≤ ord Q z

theorem valueExists (hx : IsNormal X.S) (ν : Normalization P Y) (Q : Prime Y)
    (D : Divisor X) (hd : D P = 0) : ∃ i : ℤ, Value ν Q D i := by
  have hp : P.val ⤳ ν.ι Q.val := by
    rw [← ν.generic]
    exact (genericPoint_specializes Q.val).map ν.ι.continuous
  obtain ⟨z,hz,hz'⟩ := avoidingLocal ν hx _ hp D hd
  obtain ⟨w,hw,hw'⟩ := avoidingLocal ν hx _ hp (-D) (by simp [hd])
  let S (i : ℤ) := ∃ v : Y.F, v ∈ LocalImage ν D (ν.ι Q.val) ∧ v ≠ 0 ∧ ord Q v = i
  have hb (i : ℤ) (hi : S i) : -ord Q w ≤ i := by
    obtain ⟨v,hv,hv',rfl⟩ := hi
    have hu := imageProduct hw' hv
    rw [neg_add_cancel] at hu
    have h := imageZero hx hu (mul_ne_zero hw hv')
    unfold ord at *
    rw [Scheme.ord_mul hw hv'] at h
    omega
  obtain ⟨i,hi,hi'⟩ := Int.exists_least_of_bdd (P := S) ⟨_,hb⟩ ⟨_,z,hz',hz,rfl⟩
  exact ⟨-i,by rw [Value,neg_neg]; exact ⟨hi,fun v hv hv' => hi' _ ⟨v,hv,hv',rfl⟩⟩⟩

theorem Value.zero (hx : IsNormal X.S) (h : Value ν Q 0 i) : i = 0 := by
  obtain ⟨z,hz,hz',he⟩ := h.1
  have h₁ := imageZero hx hz hz'
  have h₂ := h.2 1 ⟨1,.inr (fun _ _ => by simp [ord]),1,map_one _,map_one (ν.ι.stalkMap _).hom⟩
    one_ne_zero
  rw [show ord Q (1 : Y.F) = 0 from by simp [ord]] at h₂
  omega

theorem Value.super (h : Value ν Q D i) (h' : Value ν Q E j) (g : Value ν Q (D+E) l) :
    i+j ≤ l := by
  obtain ⟨z,hz,hz',he⟩ := h.1
  obtain ⟨w,hw,hw',he'⟩ := h'.1
  have ht := g.2 _ (imageProduct hz hw) (mul_ne_zero hz' hw')
  unfold ord at ht he he'
  rw [Scheme.ord_mul hz' hw',he,he'] at ht
  omega

theorem Value.equation (hx : IsNormal X.S) (h : Value ν Q D i) (h' : Value ν Q (-D) j)
    (he : i+j=0) :
    ∃ (t : X.F) (s : Y.F), LocalEquation D (ν.ι Q.val) t ∧ RestrictsFunction ν.ι t s ∧
      s ≠ 0 ∧ ord Q s = i := by
  obtain ⟨z,⟨u,hu,hz⟩,hz',ho⟩ := h.1
  obtain ⟨w,⟨v,hv,hw⟩,hw',ho'⟩ := h'.1
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hz' (restrictUnique hz ⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩)
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hw' (restrictUnique hw ⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩)
  obtain ⟨a,ha,ha'⟩ := unitOfImage hx (Q := Q) (by simpa using localMul hu hv)
    (restrictMul hz hw) (mul_ne_zero hz' hw') (by
      unfold ord at *
      rw [Scheme.ord_mul hz' hw',ho,ho']; omega)
  refine ⟨v,w,equation_of_generization _ _ hv0 (fun R hR => ?_),hw,hw',by omega⟩
  have h0 := Scheme.ord_algebraMap_eq_zero_of_isUnit (X := X.S) (x := R.val)
    (ha.map (X.S.presheaf.stalkSpecializes hR).hom)
  rw [Session3.compatibleGerm R hR,ha',Scheme.ord_mul hu0 hv0] at h0
  have h₁ := hu.resolve_left hu0 R hR
  have h₂ := hv.resolve_left hv0 R hR
  rw [Finsupp.neg_apply] at h₂
  unfold ord at *
  linarith only [h₁,h₂,show (Scheme.ord u R.val : ℝ) + Scheme.ord v R.val = 0 by exact_mod_cast h0]

end BCHM.Adjunction.Duality
end
