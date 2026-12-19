module

public import BCHM.Session5.TwistDescent
public import BCHM.Session5.AmpleSums
public import BCHM.Session5.Relative

/-!
Clear the coefficients of all three expressions at once. Restriction
uses integral sums of Cartier frames, ampleness uses positivity of the
chosen ample weights, and the base twists are descended term by term.
-/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session5
open Session1
variable {k : Type u} [Field k] {X Z U : Variety k}

theorem restrictWeighted {ι : Type*} (s : Finset ι) {g : X.S ⟶ Z.S}
    {L : ι → Divisor Z} {A : ι → Divisor X} (h : ∀ i, Restricts g (L i) (A i)) (c : ι → ℝ) :
    Restricts g (∑ i ∈ s, c i • L i) (∑ i ∈ s, c i • A i) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0,0,0,0,fun i => Fin.elim0 i, by simp, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm, add_comm (c i • A i)]
    exact restrictLinear ih (h i) _

theorem mappedRestriction {g : X.S ⟶ Z.S} {n : ℕ} (L : Fin n → Divisor Z)
    (A : Fin n → Divisor X) (d : Fin n → ℝ) (hd : ∀ i, RestrictsCartier g (L i) (A i))
    (φ : ℝ →ₗ[ℚ] ℚ) (hi : ∀ i, ∃ z : ℤ, φ (d i) = z) :
    RestrictsCartier g (mapped φ (∑ i, d i • L i)) (mapped φ (∑ i, d i • A i)) := by
  rw [map_sum, map_sum]
  refine restrict_sum _ _ _ (fun i => ?_)
  obtain ⟨z,hz⟩ := hi i
  rw [mappedCartier φ (hd i).1 hz, mappedCartier φ (hd i).2.1 hz]
  exact restrict_int (hd i) z

theorem mappedTwists {g : X.S ⟶ Z.S} (q : Z.S ⟶ U.S) (hg : Function.Surjective g)
    {n : ℕ} (T : Fin n → Divisor X) (b : Fin n → ℝ) (ht : ∀ i, BaseTwist (g ≫ q) (T i))
    (φ : ℝ →ₗ[ℚ] ℚ) (hi : ∀ i, ∃ z : ℤ, φ (b i) = z) :
    ∃ M, RestrictsCartier g M (mapped φ (∑ i, b i • T i)) ∧ RelLinEq q M 0 := by
  choose F hf he using fun i => descendTwist g q hg (ht i)
  refine ⟨_, mappedRestriction F T b he φ hi, ?_⟩
  rw [map_sum]
  have h (i : Fin n) : RelLinEq q (mapped φ (b i • F i)) 0 := by
    obtain ⟨z,hz⟩ := hi i
    rw [mappedCartier φ (hf i).1 hz]
    simpa only [Int.cast_smul_eq_zsmul,smul_zero] using
      (RelLinEq.ofTwist (hf i)).smul (z : ℝ)
  simpa using RelLinEq.sum Finset.univ h

theorem ampleOfTwists [IsAlgClosed k] {q : Z.S ⟶ U.S} (hq : ProjectiveOver q)
    (hz : IsNormal Z.S) {H M : Divisor Z} (hH : Ample q H) (hM : RelLinEq q M 0)
    (hc : Cartier (H+M)) : Ample q (H+M) := by
  have he : RelLinEq q (H+M) H := hM.congrDiff (by rw [add_sub_cancel_left, sub_zero])
  have hnum := numericalOfLinear q hq hz _ _ he
  have hr := realCartier hc
  have hh := ampleReal hH
  refine (ampleConeCriterion q hq hz _ hr).mpr fun α hα hne => ?_
  rw [cone_eq hr hh (fun _ hv => degree_eq hz hr hh hnum hv) hα]
  exact (ampleConeCriterion q hq hz _ hh).mp hH α hα hne

theorem jointMultiple [IsAlgClosed k] {g : X.S ⟶ Z.S} {q : Z.S ⟶ U.S}
    (hg : Contraction g) (hq : ProjectiveOver q) {L : Divisor Z} {A D : Divisor X}
    (hl : Restricts g L A) (ha : Ample q L) (hd : QCartier D)
    (he : RelLinEq (g ≫ q) D A) :
    ∃ (m : ℕ) (H : Divisor Z), 0 < m ∧ AmpleCartier q H ∧ RestrictsCartier g H (m • D) := by
  obtain ⟨r,c,B,hB,hL⟩ := ha
  obtain ⟨n,d,P,Q,hP,hp,hQ⟩ := hl
  obtain ⟨e,b,T,hT,hE⟩ := he
  let S := insert 1 (Finset.univ.image c)
  let I := S ∪ Finset.univ.image d ∪ Finset.univ.image b
  have hS : ∀ x ∈ S, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact one_pos
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (hB i).1
  obtain ⟨φ,hφ,hi⟩ := integerWeights S I hS
  have hI (x : ℝ) (hx : x ∈ S) : ∃ z : ℤ, φ x = z :=
    hi _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  obtain ⟨m,hm,hφm⟩ := positiveIndex φ (hφ _ (Finset.mem_insert_self ..))
    (hI _ (Finset.mem_insert_self ..))
  have hr : RestrictsCartier g (mapped φ L) (mapped φ A) := by
    rw [hp,hQ]
    exact mappedRestriction P Q d hP φ fun i => hi _
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem d (Finset.mem_univ i))))
  obtain ⟨M,hM,ht⟩ := mappedTwists q hg.2.2.1 T b hT φ fun i => hi _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ i)))
  rw [← hE,map_sub] at hM
  have he' := restrict_add hr hM
  rw [add_comm (mapped φ A), sub_add_cancel, mappedRational φ (ratOfQC hd) hφm] at he'
  have hA : Ample q (mapped φ L) := by
    refine ⟨r,fun i => (φ (c i) : ℝ),B,?_,?_⟩
    · intro i
      have h := hφ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i)))
      exact ⟨by dsimp only; exact_mod_cast h, (hB i).2⟩
    · rw [hL,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨z,hz⟩ := hI _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i)))
      dsimp only
      rw [mappedCartier φ (hB i).2.1 hz, hz, Rat.cast_intCast, Int.cast_smul_eq_zsmul]
  have hD := ampleOfTwists hq hg.2.1 hA ht he'.1
  obtain ⟨n,hn,hN⟩ := ampleMultiple (ratOfQC ⟨1,one_pos,by simpa using he'.1⟩) hD
  exact ⟨n*m,_,mul_pos hn hm,hN,by rw [mul_smul]; exact restrict_nat he' n⟩

end BCHM.Session5
end
end
