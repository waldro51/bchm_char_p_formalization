module
public import BCHM.Session1.FrameRelations
public import BCHM.Session5.Vertices
import BCHM.Session3.Rational
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convert rational Cartier divisors in the positive real ample cone
to ample Cartier multiples. Products of generating sections cut out
intersections of the corresponding affine opens. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session5
open Session1
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
variable {D E : Divisor X}

theorem addAmpleCartier (hd : AmpleCartier π D) (he : AmpleCartier π E) :
    AmpleCartier π (D+E) := by
  have hsep : X.S.IsSeparated := by
    have := X.quasiProjective.isSeparated
    rw [Scheme.isSeparated_iff, ← CategoryTheory.Limits.terminal.comp_from X.toSpec]
    infer_instance
  refine ⟨cartier_add hd.1 he.1,fun V x hx => ?_⟩
  obtain ⟨m,f,A,hm,hf,hxA,ha,hA⟩ := hd.2 V x hx
  obtain ⟨n,g,B,hn,hg,hxB,hb,hB⟩ := he.2 V x hx
  have hf0 := ((hA x).mp hxA).2.1
  have hg0 := ((hB x).mp hxB).2.1
  have ht0 := mul_ne_zero (pow_ne_zero n hf0) (pow_ne_zero m hg0)
  have heq (P : Prime X) :
      (ord P (f^n*g^m) : ℝ) + ((m*n : ℕ) : ℝ)*(D+E) P =
        n * ((ord P f : ℝ) + m*D P) + m * ((ord P g : ℝ) + n*E P) := by
    simp only [ord, Scheme.ord_mul (pow_ne_zero n hf0) (pow_ne_zero m hg0),
      Scheme.ord_pow, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Nat.cast_mul, Finsupp.add_apply]
    ring
  have h₁ := (unroundedSectionTest D _ _ _ hf0).mp hf
  have h₂ := (unroundedSectionTest E _ _ _ hg0).mp hg
  refine ⟨m*n,f^n*g^m,A ⊓ B,mul_pos hm hn,?_,⟨hxA,hxB⟩,ha.inf hb,fun y => ?_⟩
  · refine (unroundedSectionTest _ _ _ _ ht0).mpr fun P hp => ?_
    rw [heq]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (h₁ P hp))
      (mul_nonneg (Nat.cast_nonneg _) (h₂ P hp))
  · constructor
    · rintro ⟨hyA,hyB⟩
      obtain ⟨hy,_,L,hL,hl⟩ := (hA y).mp hyA
      obtain ⟨_,_,M,hM,hr⟩ := (hB y).mp hyB
      refine ⟨hy,ht0,L ⊓ M,⟨hL,hM⟩,fun P hp => ?_⟩
      rw [heq, hl P hp.1, hr P hp.2, mul_zero, mul_zero, add_zero]
    · rintro ⟨hy,_,L,hL,hl⟩
      let M := L ⊓ π ⁻¹ᵁ V.1
      have hzero (P : Prime X) (hp : P.val ∈ M) :
          (ord P f : ℝ)+m*D P = 0 ∧ (ord P g : ℝ)+n*E P = 0 := by
        have e := (heq P).symm.trans (hl P hp.1)
        have hnn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (h₁ P hp.2)
        have hnn' := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (h₂ P hp.2)
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have hm' : (0 : ℝ) < m := by exact_mod_cast hm
        exact ⟨(mul_eq_zero.mp (show (n : ℝ)*((ord P f : ℝ)+m*D P) = 0 from
          by linarith)).resolve_left hn'.ne', (mul_eq_zero.mp (show
            (m : ℝ)*((ord P g : ℝ)+n*E P) = 0 from by linarith)).resolve_left hm'.ne'⟩
      exact ⟨(hA y).mpr ⟨hy,hf0,M,⟨hL,hy⟩,fun P hp => (hzero P hp).1⟩,
        (hB y).mpr ⟨hy,hg0,M,⟨hL,hy⟩,fun P hp => (hzero P hp).2⟩⟩

theorem natAmpleCartier (h : AmpleCartier π D) {n : ℕ} (hn : 0 < n) :
    AmpleCartier π (n • D) := by
  induction n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n ih =>
    by_cases he : n = 0
    · simpa [he]
    rw [succ_nsmul]
    exact addAmpleCartier (ih (Nat.pos_of_ne_zero he)) h

theorem sumAmpleCartier {ι : Type*} (s : Finset ι) (A : ι → Divisor X)
    (ha : ∀ i, AmpleCartier π (A i)) (hs : s.Nonempty) :
    AmpleCartier π (∑ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rcases s.eq_empty_or_nonempty with he|he
    · simpa [he] using ha i
    exact addAmpleCartier (ha i) (ih he)

/-- A single functional can make finitely many weights integral while
preserving any specified finite list of strict positivity conditions. -/
theorem integerWeights (S T : Finset ℝ) (hs : ∀ x ∈ S, 0 < x) :
    ∃ φ : ℝ →ₗ[ℚ] ℚ, (∀ x ∈ S, 0 < φ x) ∧ (∀ x ∈ T, ∃ z : ℤ, φ x = z) := by
  let e := (Fintype.equivFin T).symm
  obtain ⟨φ,n,hφ,hn⟩ := integerFunctional (fun i => (e i).val) S hs
  refine ⟨φ,hφ,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
  exact ⟨n i,by simpa [hi] using hn i⟩

/-- Apply a rational functional coefficientwise to a real Weil divisor. -/
def mapped (φ : ℝ →ₗ[ℚ] ℚ) : Divisor X →+ Divisor X where
  toFun A := A.mapRange (fun x => (φ x : ℝ)) (by simp)
  map_zero' := by ext; simp
  map_add' := by intro A B; ext; simp

theorem mappedApply (φ : ℝ →ₗ[ℚ] ℚ) (A : Divisor X) (P : Prime X) :
    mapped φ A P = (φ (A P) : ℝ) := rfl

theorem mappedCartier (φ : ℝ →ₗ[ℚ] ℚ) (h : Cartier D) {c : ℝ} {z : ℤ}
    (he : φ c = z) : mapped φ (c • D) = z • D := by
  ext P
  obtain ⟨V,t,hp,_,ht⟩ := h P.val
  rw [mappedApply, Finsupp.smul_apply, Finsupp.smul_apply, zsmul_eq_mul, smul_eq_mul,
    ht P hp, mul_comm c, ← zsmul_eq_mul, map_zsmul, he, zsmul_eq_mul]
  simp [mul_comm]

theorem mappedRational (φ : ℝ →ₗ[ℚ] ℚ) (h : RationalDiv D) {m : ℕ}
    (he : φ 1 = m) : mapped φ D = m • D := by
  ext P
  obtain ⟨q,hq⟩ := h P
  have he' : φ (q : ℝ) = q * m := by
    simpa [Rat.smul_def,he] using φ.map_smul q (1 : ℝ)
  rw [mappedApply, Finsupp.smul_apply, nsmul_eq_mul, hq, he']
  simp [mul_comm]

theorem positiveIndex (φ : ℝ →ₗ[ℚ] ℚ) {x : ℝ} (hp : 0 < φ x)
    (hi : ∃ z : ℤ, φ x = z) : ∃ n : ℕ, 0 < n ∧ φ x = n := by
  obtain ⟨z,hz⟩ := hi
  have hz' : 0 < z := by exact_mod_cast hz ▸ hp
  exact ⟨z.toNat,by omega,hz.trans (by exact_mod_cast (Int.toNat_of_nonneg hz'.le).symm)⟩

theorem ampleMultiple (hd : RationalDiv D) (ha : Ample π D) :
    ∃ m : ℕ, 0 < m ∧ AmpleCartier π (m • D) := by
  obtain ⟨n,c,A,hA,hD⟩ := ha
  let S := insert 1 (Finset.univ.image c)
  have hs : ∀ x ∈ S, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact one_pos
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact (hA i).1
  obtain ⟨φ,hp,hi⟩ := integerWeights S S hs
  obtain ⟨m,hm,hφ⟩ := positiveIndex φ (hp _ (Finset.mem_insert_self ..)) (hi _ (Finset.mem_insert_self ..))
  have hc (i : Fin (n+1)) : c i ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ _))
  choose l hl hl' using fun i => positiveIndex φ (hp _ (hc i)) (hi _ (hc i))
  refine ⟨m,hm,?_⟩
  rw [← mappedRational φ hd hφ,hD,map_sum]
  refine sumAmpleCartier _ _ (fun i => ?_) Finset.univ_nonempty
  rw [mappedCartier φ (hA i).2.1 (show φ (c i) = ((l i : ℤ) : ℚ) by simpa using hl' i), natCast_zsmul]
  exact natAmpleCartier (hA i).2 (hl i)

end BCHM.Session5
end
end
