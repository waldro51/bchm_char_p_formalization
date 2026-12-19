module

public import BCHM.Session1.SystemsIndexDisjoint
public import BCHM.Session1.SystemsIndexPair
public import BCHM.Types.Bounded
import BCHM.Session1.FrameRelations
import BCHM.Session1.BaseEquations
import BCHM.Session1.SystemsPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
A single adjunction inequality per exceptional prime suffices to bound
the intersection matrix. Write R = K + (d+1)H. On each prime E we
have E.(R+E) ≥ 0 because the logarithmic adjoint has a section
missing E. Applying the index inequality to R+E bounds R.E above,
so the self-intersection of E is bounded below.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Index
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {W : Variety k}
    {H A B D L R : Divisor W} {n c : ℕ} {C : ℝ}

theorem adjoint_prime (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (hh : AbsAmple H) (hc : Cartier H)
    (hd : Cartier D) (Q : Prime W) (h : ∃ z ∈ complete D 1, GeneratesAt D 1 z Q.val) :
    0 ≤ row hw I H Q.divisor D := by
  obtain ⟨z,hz,hz',V,hV,he⟩ := h
  obtain ⟨G,hG,_⟩ := principalExists z hz'
  have hq : 0 ≤ Q.divisor := by
    intro P
    simp [Prime.divisor,Finsupp.single_apply];split <;> simp
  have hpos : 0 ≤ D+G := by
    intro P
    have h := (unroundedSectionTest _ _ _ _ hz').mp hz P trivial
    simpa [hG.2,add_comm] using h
  have hn (P : Prime W) : (D+G) P = 0 ∨ Q.divisor P = 0 := by
    by_cases e : P = Q
    · subst P
      exact Or.inl (by simpa [hG.2,add_comm] using he Q hV)
    exact Or.inr (by simp [Prime.divisor,e,Ne.symm e])
  have htr : AbsTrivial G := by
    obtain ⟨Z,π,hZ,_,_⟩ := hh
    have ht := TrivialOnCurves.of_principal (π := π) hG
    exact ⟨realCartier ht.1,fun T => ht.degree_eq_zero hw.normal T
      (fun _ _ => Z.toSpec.homeomorph.injective (Subsingleton.elim _ _))⟩
  have hQ := hw.integralCartier _ (integralPrime Q)
  have hG' : Cartier G := fun _ => ⟨⊤,z,trivial,hz',fun P _ => hG.2 P⟩
  have hbound : 0 ≤ row hw I H Q.divisor (D+G) :=
    mul_nonneg (Nat.cast_nonneg _) (disjoint_positive hw I hh hc hpos hq hn
      (cartier_add hd hG') hQ)
  rwa [map_add,row_trivial hw hp I hh hc hQ htr,add_zero] at hbound

theorem hodge_upper (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (hh : AbsAmple H) (hc : Cartier H)
    (hv : 1 ≤ row hw I H H H) (D : Divisor W) :
    row hw I H D D ≤ (row hw I H H D)^2 := by
  let p := row hw I H
  have hv' : 1 ≤ p H H := hv
  have hv0 := zero_lt_one.trans_le hv'
  let t := p H D / p H H
  have he : p H (D-t • H) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv0.ne',sub_self]
  have ho : I.pair H H (D-t • H) = 0 := by
    rw [I.pair_comm]
    exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
  have hn : p (D-t • H) (D-t • H) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg _) (numericalIndex hw.normal hp I H _ hh hc (hw.realCartier _) ho).1
  have hcomm (A B) : p A B = p B A := row_comm hw I H A B
  rw [map_sub,map_smul,smul_eq_mul,hcomm _ H,he,mul_zero,sub_zero,hcomm,
    map_sub,map_smul,smul_eq_mul,hcomm D H] at hn
  have hle : p H D / p H H * p H D ≤ (p H D)^2 := by
    rw [div_mul_eq_mul_div,← pow_two]
    exact div_le_self (sq_nonneg _) hv'
  exact (sub_nonpos.mp hn).trans hle


theorem self_lower {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : V → V →ₗ[ℝ] ℝ) (H R : V) (hs : ∀ X Y, p X Y = p Y X)
    (hu : ∀ X, p X X ≤ (p H X)^2) (hr : 0 ≤ p R R) (hr' : |p H R| ≤ C)
    (A : V) (ha : 0 ≤ p A (R+A)) (ha' : |p H A| ≤ C) :
    -(2*C)^2 ≤ p A A := by
  have h : p (R+A) (R+A) ≤ (2*C)^2 :=
    (hu _).trans (sq_le_sq.mpr (by
      rw [map_add]
      exact (abs_add_le _ _).trans ((add_le_add hr' ha').trans (by
        rw [two_mul];exact le_abs_self _))))
  rw [map_add,hs _ R,hs _ A,map_add,map_add,hs R A] at h
  rw [map_add] at ha
  linarith only [h,ha,hr]

theorem pair_estimate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : V → V →ₗ[ℝ] ℝ) (H R : V) (hs : ∀ X Y, p X Y = p Y X)
    (hu : ∀ X, p X X ≤ (p H X)^2) (hr : 0 ≤ p R R) (hr' : |p H R| ≤ C)
    (A B : V) (ha : 0 ≤ p A (R+A)) (ha' : |p H A| ≤ C)
    (hb : 0 ≤ p B (R+B)) (hb' : |p H B| ≤ C) :
    |p A B| ≤ 6*C^2 := by
  have h₁ := self_lower p H R hs hu hr hr' A ha ha'
  have h₂ := self_lower p H R hs hu hr hr' B hb hb'
  have h₃ : p (A+B) (A+B) ≤ (2*C)^2 :=
    (hu _).trans (sq_le_sq.mpr (by
      rw [map_add]
      exact (abs_add_le _ _).trans ((add_le_add ha' hb').trans (by
        rw [two_mul];exact le_abs_self _))))
  have h₄ : p (A-B) (A-B) ≤ (2*C)^2 :=
    (hu _).trans (sq_le_sq.mpr (by
      rw [map_sub]
      exact (abs_sub _ _).trans ((add_le_add ha' hb').trans (by
        rw [two_mul];exact le_abs_self _))))
  rw [map_add,hs _ A,hs _ B,map_add,map_add,hs B A] at h₃
  rw [map_sub,hs _ A,hs _ B,map_sub,map_sub,hs B A] at h₄
  exact abs_le.mpr ⟨by linarith only [h₁,h₂,h₄],by linarith only [h₁,h₂,h₃]⟩

theorem translate_estimate {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : V → Prop} (p : V → V →ₗ[ℝ] ℝ) (H R : V)
    (hs : ∀ X Y, p X Y = p Y X) (hH : S H) (hR : S R)
    (hb : ∀ X Y, S X → S Y → |p X Y| ≤ C)
    {X L : V} (hl : R = L + c • H)
    (hx : S X) (A : V) (ha : S A ∨ A = L) :
    |p X A| ≤ (1+c:ℝ)*C := by
  have hc := mul_nonneg (Nat.cast_nonneg (α := ℝ) c)
    ((abs_nonneg _).trans (hb H H hH hH))
  rw [add_mul,one_mul]
  rcases ha with h | rfl
  · exact (hb X A hx h).trans (le_add_of_nonneg_right hc)
  rw [show A = R-c • H by rw [hl,add_sub_cancel_right],map_sub,map_nsmul,nsmul_eq_mul]
  have h := abs_sub (p X R) (c*p X H)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) c)] at h
  exact h.trans (add_le_add (hb X R hx hR) (mul_le_mul_of_nonneg_left
    (hb X H hx hH) (Nat.cast_nonneg _)))

theorem translate_estimates {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : V → Prop} (p : V → V →ₗ[ℝ] ℝ) (H R : V)
    (hs : ∀ X Y, p X Y = p Y X) (hH : S H) (hR : S R)
    (hb : ∀ X Y, S X → S Y → |p X Y| ≤ C)
    {L : V} (hl : R = L + c • H)
    (A B : V) (ha : S A ∨ A = L) (hb' : S B ∨ B = L) :
    |p A B| ≤ (1+c:ℝ)^2*C := by
  have h₁ (X : V) (hx : S X) : |p B X| ≤ (1+c:ℝ)*C := by
    rw [hs]
    exact translate_estimate p H R hs hH hR hb hl hx B hb'
  have hc := mul_nonneg (Nat.cast_nonneg (α := ℝ) c)
    ((abs_nonneg _).trans (h₁ H hH))
  rw [hs,pow_two,mul_assoc,add_mul 1 (c:ℝ),one_mul]
  rcases ha with h | rfl
  · exact (h₁ A h).trans (le_add_of_nonneg_right hc)
  rw [show A = R-c • H by rw [hl,add_sub_cancel_right],map_sub,map_nsmul,nsmul_eq_mul]
  have h := abs_sub (p B R) (c*p B H)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) c)] at h
  exact h.trans (add_le_add (h₁ R hR) (mul_le_mul_of_nonneg_left
    (h₁ H hH) (Nat.cast_nonneg _)))


omit [IsAlgClosed k] in
theorem row_slice (hw : Graphs.Regular W) (I : IntersectionForm W (n+2)) (H D : Divisor W) :
    row hw I H H D = ((n+2).factorial:ℝ) * slice hw I H D := by
  have e : Fin.cons H (fun _ : Fin n => H) = fun _ => H := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp
  change _ * I.value (Fin.cons D (Fin.cons H (fun _ : Fin n => H))) = _
  rw [e]
  rfl

omit [IsAlgClosed k] in
theorem square_row (hw : Graphs.Regular W) (I : IntersectionForm W (n+2)) (H : Divisor W) :
    row hw I H H H = ((n+2).factorial:ℝ) * I.value (fun _ => H) := by
  rw [row_slice]
  have e : Fin.cons H (fun _ : Fin (n+1) => H) = fun _ => H := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp
  change _ * I.value (Fin.cons H (fun _ : Fin (n+1) => H)) = _
  rw [e]

theorem positive_row (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (hh : AbsNef H)
    (ha : AbsNef A) (hb : AbsNef B) : 0 ≤ row hw I H A B := by
  apply mul_nonneg (Nat.cast_nonneg _)
  exact mixedNef hw.normal hp I (Fin.cons B (Fin.cons A (fun _ => H))) (by
    simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
    exact ⟨hb,ha,fun _ => hh⟩)

set_option maxHeartbeats 800000 in
theorem row_bounds (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (hh : AbsAmple H) (hc : Cartier H) (hn : AbsNef H)
    (hv : 1 ≤ I.value (fun _ => H)) (hv' : I.value (fun _ => H) ≤ C)
    (hR : R = L + c • H) (hr : AbsNef R) (hr' : slice hw I H R ≤ C)
    (E : Finset (Prime W))
    (hE : ∀ Q ∈ E, |slice hw I H Q.divisor| ≤ C ∧
      0 ≤ row hw I H Q.divisor (R + Q.divisor))
    (A B : Divisor W) (ha : A ∈ ({H,L} ∪ E.image Prime.divisor : Finset (Divisor W)))
    (hb : B ∈ ({H,L} ∪ E.image Prime.divisor : Finset (Divisor W))) :
    |row hw I H A B| ≤ (1+c:ℝ)^2 * (6 * (((n+2).factorial:ℝ)*C)^2) := by
  let p := row hw I H
  let S := fun D : Divisor W => D = H ∨ D = R ∨ ∃ Q ∈ E, D = Q.divisor
  have hH : S H := .inl rfl
  have hR' : S R := .inr (.inl rfl)
  have h (D : Divisor W)
      (hd : D ∈ ({H,L} ∪ E.image Prime.divisor : Finset (Divisor W))) : S D ∨ D = L := by
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image] at hd
    rcases hd with (rfl|rfl)|⟨Q,hQ,rfl⟩
    · exact .inl hH
    · exact .inr rfl
    exact .inl (.inr (.inr ⟨Q,hQ,rfl⟩))
  have h1 : 1 ≤ p H H := by
    rw [show p H H = _ from square_row hw I H]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos (n+2)) hv
  have h₂ : |p H R| ≤ ((n+2).factorial:ℝ)*C := by
    rw [abs_of_nonneg (positive_row hw hp I hn hn hr),show p H R = _ from row_slice hw I H R]
    exact mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg _)
  have hrr : 0 ≤ p R R := positive_row hw hp I hn hr hr
  have he (D) (hd : S D) : 0 ≤ p D (R+D) ∧ |p H D| ≤ ((n+2).factorial:ℝ)*C := by
    rcases hd with rfl|rfl|⟨Q,hQ,rfl⟩
    · refine ⟨?_,?_⟩
      · rw [map_add]
        exact add_nonneg (positive_row hw hp I hn hn hr) (zero_le_one.trans h1)
      rw [abs_of_nonneg (zero_le_one.trans h1),show p D D = _ from square_row hw I D]
      exact mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg _)
    · exact ⟨by rw [map_add]; exact add_nonneg hrr hrr,h₂⟩
    refine ⟨(hE Q hQ).2,?_⟩
    rw [show p H Q.divisor = _ from row_slice hw I H Q.divisor,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hE Q hQ).1 (Nat.cast_nonneg _)
  refine translate_estimates p H R (row_comm hw I H) hH hR' (fun X Y hx hy => ?_)
    hR A B (h A ha) (h B hb)
  exact pair_estimate p H R (row_comm hw I H) (hodge_upper hw hp I hh hc h1) hrr h₂ X Y
    (he X hx).1 (he X hx).2 (he Y hy).1 (he Y hy).2

end BCHM.Bounded.Index
end
