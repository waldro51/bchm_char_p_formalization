module

public import BCHM.Session1.LayerLimit
public import BCHM.Session1.LayerGenerators
import Mathlib.Tactic.Ring

/-! The linear coefficient of the rank loss for a fixed power of the
ideal of a curve. It is the product of the local colength and the
growth rate of the sections restricted to the curve. -/
@[expose] public noncomputable section
open Module Submodule Filter IsLocalRing
open scoped Pointwise Classical Topology
universe u
namespace BCHM.Session1.Loss
variable {k R K : Type u} [Field k] [CommRing R] [Field K] [Algebra k R] [Algebra k K]
  {A U V W Y Z : Submodule k R} {p : R →ₐ[k] K}

lemma product_in (I : Ideal R) (h : ∀ z ∈ Z, z ∈ I) {x} (hx : x ∈ U*Z) : x ∈ I := by
  refine Submodule.mul_induction_on hx (fun a _ b hb => I.mul_mem_left a (h b hb)) ?_
  exact fun _ _ => add_mem

lemma ideal_of_power (V : Submodule k R) (i : ℕ) :
    Ideal.span (↑(V^i : Submodule k R) : Set R) = Ideal.span (↑V : Set R)^i := by
  rw [show (V^i : Submodule k R) = span k ((↑V : Set R)^i)
    by rw [← Submodule.span_pow,Submodule.span_eq]]
  have he (s : Set R) : Ideal.span (↑(span k s) : Set R) = Ideal.span s := by
    apply le_antisymm _ (Ideal.span_mono subset_span)
    apply Ideal.span_le.mpr
    exact (show span k s ≤ (Ideal.span s).restrictScalars k from
      span_le.mpr (fun x hx => Ideal.subset_span hx))
  rw [he]
  induction i with
  | zero =>
    rw [pow_zero,pow_zero,Ideal.one_eq_top]
    exact Ideal.span_singleton_eq_top.mpr isUnit_one
  | succ i ih => rw [pow_succ,pow_succ,← Ideal.span_mul_span,ih]

variable [IsLocalRing R] [IsNoetherianRing R]

def colength (R : Type u) [CommRing R] [IsLocalRing R] (i : ℕ) :=
  (Module.length R (R ⧸ maximalIdeal R ^ i)).toNat

lemma length_finite (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (i : ℕ) :
    Module.length R (R ⧸ maximalIdeal R ^ i) ≠ ⊤ := by
  induction i with
  | zero =>
    rw [pow_zero,Ideal.one_eq_top,Module.length_eq_zero]
    exact ENat.zero_ne_top
  | succ i ih =>
    obtain ⟨d,b,_,h,hi⟩ := generators (↑(maximalIdeal R ^ i) : Set R)
    rw [Ideal.span_eq] at h hi
    rw [pow_succ',length_step _ _ h hi]
    rw [← ENat.coe_toNat ih,← Nat.cast_add]
    exact ENat.coe_ne_top _

lemma power_limit (ha : A.FG) (h : Clears p A) (hw : W.FG) (hv : V ≤ W)
    (hw' : 1 ∈ W) (hi : Ideal.span (↑V : Set R) = maximalIdeal R)
    (hr : ∀ x ∈ maximalIdeal R, p x = 0)
    (hk : ∀ᶠ m : ℕ in atTop, vanish p (A^m) * W ≤ A^m*V)
    {v : ℝ} (hl : Tendsto (fun m : ℕ => (imageRank p (A^m) : ℝ) / m) atTop (𝓝 v))
    (i l : ℕ) :
    Tendsto (fun m : ℕ => gap A (W^(i+l)) (V^i*W^l) m / m)
      atTop (𝓝 (colength R i * v)) := by
  induction i generalizing l with
  | zero =>
    rw [zero_add,pow_zero,one_mul]
    have hz : colength R 0 = 0 := by
      unfold colength
      rw [pow_zero,Ideal.one_eq_top,Module.length_eq_zero,ENat.toNat_zero]
    rw [hz,Nat.cast_zero,zero_mul]
    simp only [gap,sub_self,zero_div]
    exact (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))
  | succ i ih =>
    let Z := V^i*W^(l+1)
    let Y := V^(i+1)*W^l
    have hy : Y ≤ Z := by
      unfold Y Z
      rw [pow_succ,pow_succ' W,mul_assoc]
      exact mul_mono le_rfl (mul_mono hv le_rfl)
    have hz : Z.FG := ((finite_of_le hw hv).pow i).mul (hw.pow (l+1))
    have hI (i) : Ideal.span (↑(V^i : Submodule k R) : Set R) = maximalIdeal R ^ i :=
      (ideal_of_power V i).trans (by rw [hi])
    obtain ⟨d,b,hb,he,hind⟩ := generators (↑(V^i : Submodule k R) : Set R)
    rw [hI] at he hind
    have hmem (j) : b j ∈ Z := by
      simpa only [one_pow,mul_one] using
        (mul_mem_mul (hb j) (Submodule.pow_mem_pow W hw' (l+1)) :
          b j * (1:R)^(l+1) ∈ Z)
    have hpow (i a : ℕ) : ∀ z ∈ V^i * W^a, z ∈ maximalIdeal R ^ i := by
      rw [mul_comm,← hI i]
      exact fun _ h => product_in _ (fun _ hx => Ideal.subset_span hx) h
    have hsp : ∀ z ∈ Z, z ∈ span R (Set.range b) := by
      change ∀ z ∈ Z, z ∈ Ideal.span (Set.range b)
      rw [he]
      exact hpow i (l+1)
    have hi' (m : ℕ) (c : Fin d → R) (hc : ∑ j, c j*b j ∈ A^m*Y) : ∀ j, p (c j) = 0 := by
      have h' := product_in _ (hpow (i+1) l) hc
      rw [pow_succ'] at h'
      exact fun j => hr _ (hind _ h' j)
    have hk' : ∀ᶠ m : ℕ in atTop, vanish p (A^m) * Z ≤ A^m*Y := by
      filter_upwards [hk] with m hm
      unfold Z Y
      rw [pow_succ' W,pow_succ' V]
      rw [mul_left_comm (V^i) W,← mul_assoc,mul_assoc V,← mul_assoc (A^m) V]
      exact mul_mono hm le_rfl
    have hstep := layer_limit ha h hz hy b hmem hsp hi' hk' hl
    have hc : colength R (i+1) = d + colength R i := by
      unfold colength
      rw [pow_succ',length_step _ b he hind,ENat.toNat_add (ENat.coe_ne_top _) (length_finite R i),
        ENat.toNat_coe]
    rw [hc,Nat.cast_add,add_mul]
    refine (hstep.add (ih (l+1))).congr fun m => ?_
    unfold gap Y Z
    rw [← add_div,Nat.succ_add,show i+(l+1) = (i+l).succ from rfl]
    ring

end BCHM.Session1.Loss
end
