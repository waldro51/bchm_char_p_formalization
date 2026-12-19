module

public import BCHM.Session1.SystemsIndexReduction
import BCHM.Session1.BoundedHilbert
import BCHM.Session1.DegreeForm
import BCHM.Session1.BaseEquations
import BCHM.Session1.Linear
import BCHM.Numerical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
/-!
Top self-intersections of rationally Cartier divisors and the
normalization of volume used for complete section rings.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.Bounded.Index
open Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X Z : Variety k}
    {D A M : Divisor X} {n r : ℕ} {v : ℝ}

omit [IsAlgClosed k] in
theorem hzero_equiv (h : LinEq D A) : hZero D = hZero A := by
  obtain ⟨f,hf,h⟩ := h
  let e := GrowthBound.shift k f hf
  have he : (e.toLinearMap '' complete D 1) = complete A 1 := by
    ext z
    obtain ⟨z,rfl⟩ := e.surjective z
    rw [show e z ∈ e.toLinearMap '' complete D 1 ↔ z ∈ complete D 1 from
      ⟨by rintro ⟨z',hz',he⟩; exact e.injective he ▸ hz',fun hz => ⟨z,hz,rfl⟩⟩]
    by_cases hz : z = 0
    · exact iff_of_true (Or.inl hz) (Or.inl (by rw [hz,map_zero]))
    change IsSection _ _ _ _ ↔ IsSection _ _ _ (f*z)
    rw [unroundedSectionTest _ _ _ _ hz,unroundedSectionTest _ _ _ _ (mul_ne_zero hf hz)]
    apply forall_congr'
    intro Q
    apply forall_congr'
    intro _
    have hh := h Q
    rw [Finsupp.sub_apply,ord] at hh
    rw [Nat.cast_one,one_mul,one_mul,ord,ord,Scheme.ord_mul hf hz,Int.cast_add]
    constructor <;> intro h₁ <;> linarith
  have hh := e.finrank_map_eq (Submodule.span k (complete D 1))
  rw [Submodule.map_span,he] at hh
  exact hh.symm

omit [IsAlgClosed k] in
theorem growth_scaled (hv : Volume D n v) (hr : 0 < r) :
    Growth (fun j => hZero ((j*r) • D)) n ((r:ℝ)^n*v) := by
  have ht : Tendsto (fun j : ℕ => j*r) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right j hr) tendsto_id
  unfold Volume Growth at hv
  refine ((hv.comp ht).const_mul ((r:ℝ)^n)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  change (r:ℝ)^n * ((n.factorial:ℝ) *
    Module.finrank k (Submodule.span k (complete D (j*r))) / ((j*r:ℕ):ℝ)^n) = _
  rw [← GrowthBound.nsmul_complete]
  change (r:ℝ)^n * ((n.factorial:ℝ) * hZero ((j*r) • D) / ((j*r:ℕ):ℝ)^n) = _
  rw [Nat.cast_mul,mul_pow]
  field_simp

omit [IsAlgClosed k] in
theorem ample_multiple (ha : AbsAmple D) (hr : 0 < r) : AbsAmple (r • D) := by
  obtain ⟨Z,π,hZ,hπ,m,c,B,hB,he⟩ := ha
  refine ⟨Z,π,hZ,hπ,m,fun i => (r:ℝ)*c i,B,fun i =>
    ⟨mul_pos (by positivity) (hB i).1,(hB i).2⟩,?_⟩
  rw [he,← Nat.cast_smul_eq_nsmul ℝ,Finset.smul_sum]
  simp only [mul_smul]

theorem ample_equiv (hx : IsNormal X.S) (ha : AbsAmple D) (h : LinEq M D) : AbsAmple M := by
  obtain ⟨Z,π,hZ,hπ,ha⟩ := ha
  obtain ⟨u,hu⟩ := h
  have ht := TrivialOnCurves.of_principal (π := π) hu
  have hn := (nefCurveCriterion _ hπ hx _ (realCartier ht.1)).mpr
    (fun C hv => (ht.degree_eq_zero hx C hv).ge)
  exact ⟨Z,π,hZ,hπ,by simpa using ampleAddNef _ hπ hx _ _ ha hn⟩

theorem ample_nef (hx : IsNormal X.S) (ha : AbsAmple D) : AbsNef D := by
  obtain ⟨Z,π,hZ,hπ,ha⟩ := ha
  have hc := ampleReal ha
  refine ⟨hc,fun C => ?_⟩
  have hv : C.Vertical π := fun _ _ => Z.toSpec.homeomorph.injective (Subsingleton.elim _ _)
  by_cases he : C.cls = 0
  · exact (show degree C D = 0 by simpa [Curve.cls,hc] using congrFun he D).ge
  simpa [Curve.cls,hc] using (ample_positive π hπ hx ha C.cls (curve_mem hv) he).le

theorem volume_equiv (hx : IsNormal X.S) (I : IntersectionForm X n)
    (ha : AbsAmple D) (hv : Volume D n v)
    (hr : 0 < r) (h : LinEq M (r • D)) (hc : QCartier M) :
    I.value (fun _ => M) = (r:ℝ)^n*v := by
  have hM := ample_equiv hx (ample_multiple ha hr) h
  obtain ⟨l,hl,hl'⟩ := hc
  have hv' := growth_scaled hv (mul_pos hl hr)
  have he : I.value (fun _ => l • M) = ((l*r:ℕ):ℝ)^n * v := by
    refine tendsto_nhds_unique (I.normalized _ hl' (ample_multiple hM hl)) ?_
    apply Tendsto.congr' _ hv'
    filter_upwards with j
    rw [← mul_smul j l M]
    have h' := scale_linear h (j*l)
    rw [← mul_smul,Nat.mul_assoc] at h'
    rw [hzero_equiv h']
  have hi : Degree.LinearSlots I.value := I.linear
  have hs := hi.smul (fun _ => M) (fun _ => (ample_nef hx hM).1) (l:ℝ)
  simp only [Nat.cast_smul_eq_nsmul,he,Nat.cast_mul,mul_pow,mul_assoc] at hs
  exact mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hl.ne')) hs.symm

end BCHM.Bounded.Index
end
