module

public import BCHM.Session2.Shifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-! Finitely many representatives for an integral lattice of shifts modulo
principal corrections and a fixed Cartier multiple of the ample weight. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
namespace LatticeShifts
variable {k : Type u} [Field k] {X : Variety k} {n r : ℕ} {A : Setup k n}
  {T : Target A}

def weight (D : Fin r → Shift A) (a : Fin r → ℤ) : ℚ := ∑ i, (a i : ℚ) * (D i).θ
def total (D : Fin r → Shift A) (a : Fin r → ℤ) : Divisor A.X := ∑ i, a i • (D i).J
def delta (D : Fin r → Shift A) (a : Fin r → ℤ) : Divisor A.X :=
  total D a - (weight D a : ℝ) • A.P

theorem principalSum (F : Fin r → Divisor X) (h : ∀ i, ∃ t, Principal (F i) t)
    (s : Finset (Fin r)) : ∃ t, Principal (∑ i ∈ s, F i) t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by rw [Finset.sum_empty]; exact principalUnit⟩
  | @insert i s hi ih =>
    obtain ⟨f, hf⟩ := h i
    obtain ⟨g, hg⟩ := ih
    exact ⟨f*g, by rw [Finset.sum_insert hi]; exact principalMul hf hg⟩

theorem denominator (D : Fin r → Shift A) :
    ∃ h : ℕ, 0 < h ∧ ∀ a : Fin r → ℤ, ∃ (z : ℤ) (f : A.X.F),
      (z : ℚ) = h * weight D a ∧ Principal (h • delta D a) f := by
  choose d b hd hb using fun i => (D i).rel
  let h := ∏ i, d i * (D i).θ.den
  have hh : 0 < h := Finset.prod_pos (fun i _ => Nat.mul_pos (hd i) (D i).θ.den_pos)
  have dvd (i : Fin r) : d i * (D i).θ.den ∣ h := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have coeff (i : Fin r) : ∃ z : ℤ, (z : ℚ) = h * (D i).θ := by
    obtain ⟨l, hl⟩ := (dvd_mul_left (D i).θ.den (d i)).trans (dvd i)
    refine ⟨(D i).θ.num * l, ?_⟩
    rw [hl]
    push_cast
    have hnum := (div_eq_iff (by positivity : ((D i).θ.den : ℚ) ≠ 0)).mp
      (Rat.num_div_den (D i).θ)
    rw [hnum]
    ring
  choose z hz using coeff
  refine ⟨h, hh, fun a => ?_⟩
  have eq : h • delta D a = ∑ i, a i • (h • ((D i).J - ((D i).θ : ℝ) • A.P)) := by
    unfold delta total weight
    rw [Rat.cast_sum, Finset.sum_smul, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Rat.cast_mul, Rat.cast_intCast, mul_smul, Int.cast_smul_eq_zsmul, ← smul_sub,
      smul_comm]
  have he (i : Fin r) : ∃ f, Principal (a i • (h • ((D i).J - ((D i).θ : ℝ) • A.P))) f := by
    obtain ⟨l, hl⟩ := (dvd_mul_right (d i) (D i).θ.den).trans (dvd i)
    rw [hl, mul_comm, mul_smul]
    exact ⟨_, principalZPow (principalPow (hb i) l) _⟩
  obtain ⟨f, hf⟩ := principalSum _ he Finset.univ
  refine ⟨∑ i, a i * z i, f, ?_, eq.symm ▸ hf⟩
  simp only [weight, Int.cast_sum, Int.cast_mul, hz, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem totalAvoids (D : Fin r → Shift A) (a : Fin r → ℤ) : total D a A.L = 0 := by
  simp [total, Finset.sum_apply', Shift.avoids]

theorem shiftExists (D : Fin r → Shift A) (a : Fin r → ℤ) :
    ∃ J : Shift A, J.J = total D a ∧ J.θ = weight D a := by
  obtain ⟨h, hh, H⟩ := denominator D
  obtain ⟨_, f, _, hf⟩ := H a
  refine ⟨⟨total D a, weight D a, fun E => ?_, totalAvoids D a,
    ⟨h, f, hh, hf⟩⟩, rfl, rfl⟩
  choose w hw using fun i => (D i).integral E
  exact ⟨∑ i, a i * w i, by simp [total, Finset.sum_apply', zsmul_eq_mul, hw]⟩

/-- The correction for a difference of two representatives. -/
theorem residue (D : Fin r → Shift A) (d : ℕ) (hd : 0 < d) :
    ∃ (ι : Type) (_ : Fintype ι) (J : ι → Shift A),
      ∀ a : Fin r → ℤ, ∃ (i : ι) (z : ℤ) (f : A.X.F),
        weight D a = (J i).θ + z * d ∧
        Principal (delta D a - ((J i).J - ((J i).θ : ℝ) • A.P)) f := by
  obtain ⟨h, hh, H⟩ := denominator D
  let l := d*h
  have hl : 0 < l := Nat.mul_pos hd hh
  let ι := Fin r → Fin l
  let b (i : ι) := fun j => ((i j).val : ℤ)
  choose J hJ hθ using fun i => shiftExists D (b i)
  refine ⟨ι, inferInstance, J, fun a => ?_⟩
  let i : ι := fun j => ⟨(a j % (l : ℤ)).toNat, by
    have := Int.emod_lt_of_pos (a j) (by omega : (0 : ℤ) < l)
    omega⟩
  let q := fun j => a j / (l : ℤ)
  have he (j) : a j = b i j + (l : ℤ) * q j := by
    simp only [b, i, q, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (l : ℤ) ≠ 0))]
    exact (Int.emod_add_mul_ediv _ _).symm
  have hw : weight D a = weight D (b i) + l * weight D q := by
    unfold weight
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [he]
    push_cast
    ring
  have ht : total D a = total D (b i) + l • total D q := by
    unfold total
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [he, add_smul, mul_smul]
    simp only [natCast_zsmul]
  obtain ⟨z, f, hz, hf⟩ := H q
  refine ⟨i, z, f^d, ?_, ?_⟩
  · rw [hw, hθ, hz]
    unfold l
    push_cast
    ring
  · rw [hJ, hθ]
    have eq : delta D a - delta D (b i) = d • (h • delta D q) := by
      rw [← mul_smul]
      change _ = l • delta D q
      unfold delta
      rw [ht, hw, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, add_smul, mul_smul (l : ℝ),
        Nat.cast_smul_eq_nsmul, smul_sub]
      abel
    rw [show total D (b i) - (weight D (b i) : ℝ) • A.P = delta D (b i) from rfl, eq]
    exact principalPow hf d

theorem commonIdeal {ι : Type*} (P : X.S → Prop) (I : ι → X.S.IdealSheafData)
    (h : ∀ i x, P x → x ∉ (I i).support) (s : Finset ι) :
    ∃ J : X.S.IdealSheafData, (∀ x, P x → x ∉ J.support) ∧ ∀ i ∈ s, J ≤ I i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, fun x _ => by rw [Scheme.IdealSheafData.support_top]; exact fun h => h, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨J, hJ, hh⟩ := ih
    refine ⟨I i * J, fun x hx => ?_, fun j hj => ?_⟩
    · rw [Scheme.IdealSheafData.support_mul]
      exact fun hm => Or.elim hm (h i x hx) (hJ x hx)
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact fun U => Ideal.mul_le_left
      · exact le_trans (show I i * J ≤ J from fun U => Ideal.mul_le_right) (hh _ hj)

theorem multiple {I J : X.S.IdealSheafData} (hIJ : I ≤ J) {D H : Divisor X}
    {f : X.F} (hf : Principal (D-H) f) {s : X.F} (hs : s ∈ IdealSections I D) :
    s*f ∈ IdealSections J H := by
  intro x
  obtain ⟨r, a, b, ha, he⟩ := hs x
  refine ⟨r, a, fun i => b i * f, fun i => ⟨?_, principalTransfer hf (ha i).2⟩, ?_⟩
  · obtain ⟨V, hv, u, hu, hg⟩ := (ha i).1
    exact ⟨V, hv, u, hIJ V hu, hg⟩
  · rw [he, Finset.sum_mul]
    simp only [mul_assoc]

theorem returnSection {D H : Divisor A.X} {f : A.X.F} {s : A.S.F}
    (hf : Principal (D-H) f) (hs : RestrictsFunction A.ν.ι f s)
    (hD : D A.L = 0) (hH : H A.L = 0) {u : T.T.F}
    (hu : u * T.transport s ∈ T.transport '' Image A.ν H) :
    u ∈ T.transport '' Image A.ν D := by
  have hz : ord A.L f = 0 := by simpa [hD, hH] using (hf.2 A.L).symm
  obtain ⟨hs0, hi⟩ := restrictInvOfOrdZero A.normalX hf.1 hz hs
  obtain ⟨v, ⟨b, hb, hv⟩, he⟩ := hu
  refine ⟨v*s⁻¹, ⟨b/f, fun x => principalReturn hf (hb x),
    by rw [div_eq_mul_inv]; exact restrictMul hv hi⟩, ?_⟩
  rw [map_mul, he, map_inv₀, mul_inv_cancel_right₀ ((map_ne_zero _).mpr hs0)]

theorem lower {P : T.T.S → Prop} (d : ℕ) (hd : 0 < d)
    (h : ∀ J : Shift A, ∃ (G : Divisor T.T) (I : T.T.S.IdealSheafData) (N : ℕ),
      Shifted T J.J J.θ G ∧ (∀ x, P x → x ∉ I.support) ∧
      ∀ m : ℕ, N ≤ m → IdealSections I ((m*d) • T.H + G) ⊆ Restricted T J.J (m*d : ℕ))
    (D : Fin r → Shift A) :
    ∃ (I : T.T.S.IdealSheafData) (N : ℕ), (∀ x, P x → x ∉ I.support) ∧
      ∀ (a : Fin r → ℤ) (G : Divisor T.T), Corresponds T (delta D a)
        (G - (weight D a : ℝ) • T.H) → (N : ℚ) ≤ weight D a →
        IdealSections I G ⊆ T.transport '' Image A.ν (total D a) := by
  obtain ⟨ι, inst, J, hj⟩ := residue D d hd
  choose B I N hb hi hN using fun i => h (J i)
  obtain ⟨L, hl, hL⟩ := commonIdeal P I hi Finset.univ
  choose K hK using fun i => exists_nat_gt ((J i).θ + N i * (d : ℚ))
  let R := Finset.univ.sup K
  refine ⟨L, R, hl, fun a G hG hw u hu => ?_⟩
  obtain ⟨i, z, f, he, hf⟩ := hj a
  have hzi : (N i : ℤ) ≤ z := by
    have hi' : (K i : ℚ) ≤ R := by exact_mod_cast (show K i ≤ R from
      Finset.le_sup (f := K) (Finset.mem_univ i))
    have hj' := (hK i).trans_le (hi'.trans hw)
    rw [he, add_lt_add_iff_left] at hj'
    exact_mod_cast (lt_of_mul_lt_mul_right hj' (Nat.cast_nonneg d)).le
  let l := z.toNat * d
  have hz : weight D a = (J i).θ + l := by
    rw [he]
    unfold l
    rw [Nat.cast_mul, show (z.toNat : ℚ) = z by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ z)]
  let Q := (l : ℤ) • A.P + (J i).J
  have hQ : Q A.L = 0 := by simp [Q, A.Pavoids, (J i).avoids]
  have heq : delta D a - ((J i).J - ((J i).θ : ℝ) • A.P) = total D a - Q := by
    unfold delta Q
    rw [hz, Rat.cast_add, Rat.cast_natCast, add_smul, Nat.cast_smul_eq_nsmul, natCast_zsmul]
    abel
  rw [heq] at hf
  obtain ⟨s, hs, hs0⟩ := restrictUnitOrder A _ (by simp [totalAvoids, hQ]) f hf
  have ht := hG.sub (corresponding (hb i))
  rw [heq] at ht
  have htr := ht.equation hf hs hs0
  have eq : G - (weight D a : ℝ) • T.H - (B i - ((J i).θ : ℝ) • T.H) =
      G - (l • T.H + B i) := by
    rw [hz, Rat.cast_add, Rat.cast_natCast, add_smul, Nat.cast_smul_eq_nsmul]
    abel
  rw [eq] at htr
  exact returnSection (T := T) hf hs (totalAvoids D a) hQ (hN i z.toNat (by omega)
    (multiple (hL i (Finset.mem_univ _)) htr hu))

end LatticeShifts
end BCHM.Comparison
end
end

