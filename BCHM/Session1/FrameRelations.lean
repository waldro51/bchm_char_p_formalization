module

public import BCHM.Session1.Restriction
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Integer relations between the chosen Cartier frames pull back to principal
divisors. Separating real coefficients over the rationals then suffices. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session1
variable {k : Type u} [Field k] {X Y : Variety k} {f : Y.S ⟶ X.S}
    {D E : Divisor X} {G H : Divisor Y} {a b : X.F} {s : Y.F} {x : X.S}

theorem frame_mul (ha : LocalEquation D x a) (hb : LocalEquation E x b) :
    LocalEquation (D+E) x (a*b) := by
  obtain ⟨V, hv, h0, h⟩ := ha
  obtain ⟨W, hw, g0, g⟩ := hb
  refine ⟨V ⊓ W, ⟨hv,hw⟩, mul_ne_zero h0 g0, fun P hP => ?_⟩
  rw [Finsupp.add_apply, h P hP.1, g P hP.2, ord, ord, ord, Scheme.ord_mul h0 g0, Int.cast_add]

theorem frame_inv (ha : LocalEquation D x a) : LocalEquation (-D) x a⁻¹ := by
  obtain ⟨V, hv, h0, h⟩ := ha
  refine ⟨V, hv, inv_ne_zero h0, fun P hP => ?_⟩
  simp [h P hP, ord]

theorem restrict_inv (h : RestrictsFunction f a s) (hs : s ≠ 0) :
    RestrictsFunction f a⁻¹ s⁻¹ := by
  obtain ⟨u, rfl, rfl⟩ := h
  let φ := (f.stalkMap (genericPoint Y.S)).hom
  have hu := (isUnit_map_iff φ u).mp (isUnit_iff_ne_zero.mpr hs)
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  refine ⟨v, ?_, ?_⟩
  · apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, hv, map_one]
  · change φ v = (φ u)⁻¹
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, hv, map_one]

theorem cartier_of_frames (hd : ∀ x : X.S, ∃ a, LocalEquation D x a) : Cartier D := by
  intro x
  obtain ⟨a, V, hv, h⟩ := hd x
  exact ⟨V, a, hv, h⟩

theorem frames_of_cartier (hd : Cartier D) (x : X.S) : ∃ a, LocalEquation D x a := by
  obtain ⟨V, a, hv, h⟩ := hd x
  exact ⟨a, V, hv, h⟩

theorem cartier_neg (hd : Cartier D) : Cartier (-D) := by
  apply cartier_of_frames
  intro y
  obtain ⟨a, h⟩ := frames_of_cartier hd y
  exact ⟨_, frame_inv h⟩

theorem cartier_add (hd : Cartier D) (he : Cartier E) : Cartier (D+E) := by
  apply cartier_of_frames
  intro y
  obtain ⟨a, h⟩ := frames_of_cartier hd y
  obtain ⟨b, h'⟩ := frames_of_cartier he y
  exact ⟨_, frame_mul h h'⟩

theorem restrict_zero (f : Y.S ⟶ X.S) : RestrictsCartier f 0 0 := by
  have z {T : Variety k} (y : T.S) : LocalEquation (0 : Divisor T) y 1 :=
    ⟨⊤, trivial, one_ne_zero, fun P _ => by simp [ord]⟩
  exact ⟨cartier_of_frames (fun y => ⟨_, z y⟩), cartier_of_frames (fun y => ⟨_, z y⟩),
    1, 1, z _, one_ne_zero, fun P => ⟨1, 1, z _, ⟨1, by simp, map_one (f.stalkMap _).hom⟩,
      one_ne_zero, by simp [ord]⟩⟩

theorem restrict_add (h : RestrictsCartier f D G) (g : RestrictsCartier f E H) :
    RestrictsCartier f (D+E) (G+H) := by
  obtain ⟨hd, hg, t, r, ht, hr, h⟩ := h
  obtain ⟨he, hh, u, v, hu, hv, g⟩ := g
  refine ⟨cartier_add hd he, cartier_add hg hh, _, _, frame_mul ht hu, mul_ne_zero hr hv,
    fun P => ?_⟩
  obtain ⟨a,b,ha,hb,h0,hP⟩ := h P
  obtain ⟨c,d,hc,hf,h1,hQ⟩ := g P
  refine ⟨_, _, frame_mul ha hc, ?_, mul_ne_zero h0 h1, ?_⟩
  · rw [mul_div_mul_comm]
    exact restrict_mul hb hf
  · rw [mul_mul_mul_comm r v b d, Finsupp.add_apply, hP, hQ, ord, ord, ord,
      Scheme.ord_mul (mul_ne_zero hr h0) (mul_ne_zero hv h1), Int.cast_add]

theorem restrict_neg (h : RestrictsCartier f D G) : RestrictsCartier f (-D) (-G) := by
  obtain ⟨hd,hg,t,r,ht,hr,h⟩ := h
  refine ⟨cartier_neg hd, cartier_neg hg, _, _, frame_inv ht, inv_ne_zero hr, fun P => ?_⟩
  obtain ⟨a,b,ha,hb,h0,hP⟩ := h P
  refine ⟨_, _, frame_inv ha, ?_, inv_ne_zero h0, ?_⟩
  · simpa [div_eq_mul_inv, mul_comm] using restrict_inv hb h0
  · rw [← mul_inv, Finsupp.neg_apply, hP, ord, ord, Scheme.ord_inv, Int.cast_neg]

theorem restrict_nat (h : RestrictsCartier f D G) (n : ℕ) :
    RestrictsCartier f (n • D) (n • G) := by
  induction n with
  | zero => simpa using restrict_zero f
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact restrict_add ih h

theorem restrict_int (h : RestrictsCartier f D G) (n : ℤ) :
    RestrictsCartier f (n • D) (n • G) := by
  cases n with
  | ofNat n => simpa using restrict_nat h n
  | negSucc n =>
    change RestrictsCartier f (-((↑(n+1 : ℕ)) : ℤ) • D) (-((↑(n+1 : ℕ)) : ℤ) • G)
    rw [neg_smul, neg_smul, natCast_zsmul, natCast_zsmul]
    exact restrict_neg (restrict_nat h (n+1))

theorem restrict_sum {ι : Type*} (s : Finset ι) (A : ι → Divisor X) (B : ι → Divisor Y)
    (h : ∀ i, RestrictsCartier f (A i) (B i)) :
    RestrictsCartier f (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  induction s using Finset.induction_on with
  | empty => simpa using restrict_zero f
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact restrict_add (h a) ih

theorem restrict_principal (hx : IsNormal X.S) (h : RestrictsCartier f 0 G) :
    ∃ t, Principal G t := by
  obtain ⟨_, _, u, v, hu, hv, h⟩ := h
  have h1 (x : X.S) : LocalEquation (0 : Divisor X) x 1 :=
    ⟨⊤, trivial, one_ne_zero, fun P _ => by simp [ord]⟩
  obtain ⟨b, hb, hb0⟩ := restrict_ratio hx (h1 _) hu
  refine ⟨v*b, mul_ne_zero hv hb0, fun Q => ?_⟩
  obtain ⟨a, c, ha, hc, hc0, he⟩ := h Q
  have ho := order_agreement hx Q ha (h1 _) one_ne_zero hc hb hb0
  simp only [ord] at ho
  rw [he, ord, ord, Scheme.ord_mul hv hc0, Scheme.ord_mul hv hb0, ho]

end BCHM.Session1
end
end
