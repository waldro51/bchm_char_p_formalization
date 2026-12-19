module

public import BCHM.Types.NefReduction
import BCHM.Session1.FrameRelations
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! The first line bundle of a rank-one matrix in local coordinates. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Matrices
open Session1
variable {k : Type u} [Field k] {X W : Variety k} {n : ℕ}
  {M : Fin n → Fin n → W.F} {N : Fin n → Fin n → X.F}

/-- A nonzero entry of smallest order throughout a neighbourhood. -/
def Pivot (M : Fin n → Fin n → W.F) (x : W.S) (i j : Fin n) : Prop :=
  M i j ≠ 0 ∧ ∃ V : W.S.Opens, x ∈ V ∧
    ∀ P : Prime W, P.val ∈ V → ∀ a b, M a b ≠ 0 → ord P (M i j) ≤ ord P (M a b)

def Rank (M : Fin n → Fin n → W.F) : Prop :=
  (∀ i j a b, M i j * M a b = M i b * M a j) ∧ ∀ x : W.S, ∃ i j, Pivot M x i j

def SpecializesTo (M : Fin n → Fin n → W.F) (p : X.S ⟶ W.S)
    (N : Fin n → Fin n → X.F) (D : Divisor X) : Prop :=
  (∀ i j, RestrictsFunction p (M i j) (N i j)) ∧
    ∀ (x : X.S) i j, GeneratesAt D 1 (N i j) x → Pivot M (p x) i j

theorem column (h : Rank M) :
    ∃ (b : Fin n) (E : Divisor W), Cartier E ∧ ∀ (x : W.S) i j, Pivot M x i j →
      M i b ≠ 0 ∧ LocalEquation E x (M i b)⁻¹ := by
  obtain ⟨a,b,hab⟩ := h.2 (genericPoint W.S)
  have aux (x : W.S) (i j) (hp : Pivot M x i j) :
      M i b ≠ 0 ∧ ∃ V : W.S.Opens, x ∈ V ∧ ∀ P : Prime W, P.val ∈ V →
        ∀ r, M r b ≠ 0 → ord P (M i b) ≤ ord P (M r b) := by
    have hi : M i b ≠ 0 := fun hz => mul_ne_zero hp.1 hab.1
      (by rw [h.1 i j a b,hz,zero_mul])
    obtain ⟨V,hv,hV⟩ := hp.2
    refine ⟨hi,V,hv,fun P hP r hr => ?_⟩
    have e := h.1 i j r b
    have hrj : M r j ≠ 0 := fun hz => mul_ne_zero hp.1 hr (by rw [e,hz,mul_zero])
    have H := congrArg (ord P) e
    have hl := hV P hP r j hrj
    unfold ord at H
    rw [Scheme.ord_mul hp.1 hr, Scheme.ord_mul hi hrj] at H
    unfold ord at *
    omega
  choose i j hij using h.2
  let d (P : Prime W) := (ord P (M (i P.val) b)⁻¹ : ℝ)
  have hf : (Function.support d).Finite := by
    refine (Set.finite_iUnion fun r => finiteOrderSupport (M r b)⁻¹).subset ?_
    intro P hP
    exact Set.mem_iUnion.mpr ⟨i P.val,fun h => hP (by simp [d,h])⟩
  let E : Divisor W := Finsupp.ofSupportFinite d hf
  have he (x : W.S) (s t) (hp : Pivot M x s t) :
      M s b ≠ 0 ∧ LocalEquation E x (M s b)⁻¹ := by
    obtain ⟨hs,V,hx,hV⟩ := aux x s t hp
    refine ⟨hs,V,hx,inv_ne_zero hs,fun P hP => ?_⟩
    obtain ⟨hu,U,hu',hU⟩ := aux _ _ _ (hij P.val)
    have eq := le_antisymm (hU P hu' s hs) (hV P hP _ hu)
    change (ord P (M (i P.val) b)⁻¹ : ℝ) = _
    simp only [ord,Scheme.ord_inv] at eq ⊢
    rw [eq]
  exact ⟨b,E,cartier_of_frames (fun x => ⟨_,(he x _ _ (hij x)).2⟩),he⟩

private theorem entry {D A B : Divisor X} (he : A+B = D) {s t : X.F} {x : X.S}
    (hs : GeneratesAt A 1 s x) (ht : GeneratesAt B 1 t x) : GeneratesAt D 1 (s*t) x := by
  obtain ⟨hs,U,hx,hU⟩ := hs
  obtain ⟨ht,V,hy,hV⟩ := ht
  refine ⟨mul_ne_zero hs ht,U ⊓ V,⟨hx,hy⟩,fun P hp => ?_⟩
  rw [← he,Finsupp.add_apply,ord,Scheme.ord_mul hs ht,Int.cast_add]
  have hu := hU P hp.1
  have hv := hV P hp.2
  simp only [ord,Nat.cast_one,one_mul] at hu hv ⊢
  linarith

private theorem nonzero {p : X.S ⟶ W.S} {u : W.F} {v : X.F}
    (h : RestrictsFunction p u v) (hv : v ≠ 0) : u ≠ 0 := by
  rintro rfl
  obtain ⟨a,ha,he⟩ := h
  have hz := IsFractionRing.injective _ W.S.functionField (ha.trans (map_zero _).symm)
  apply hv
  rw [← he,hz,map_zero]
  
set_option maxHeartbeats 750000 in
theorem firstFactor (h : Rank M) {b : Fin n} {E : Divisor W} (he : Cartier E)
    (hcol : ∀ (x : W.S) i j, Pivot M x i j → M i b ≠ 0 ∧ LocalEquation E x (M i b)⁻¹)
    {p : X.S ⟶ W.S} {A B D : Divisor X} (hd : A+B = D)
    (hp : SpecializesTo M p N D) (hf : Factors N A B) : RestrictsCartier p E A := by
  obtain ⟨s,t,hs,ht,hst⟩ := hf
  have hi (x : X.S) (r : Fin n) (hr : GeneratesAt A 1 (s r) x) :
      M r b ≠ 0 ∧ LocalEquation E (p x) (M r b)⁻¹ := by
    obtain ⟨j,hj⟩ := ht.2.2 x
    exact hcol _ _ _ (hp.2 x r j (by rw [hst]; exact entry hd hr hj))
  let η := genericPoint X.S
  obtain ⟨a,ha⟩ := hs.2.2 η
  obtain ⟨j,hj⟩ := ht.2.2 η
  refine ⟨he,hs.1,_,(s a)⁻¹,(hi _ _ ha).2,inv_ne_zero ha.1,fun P => ?_⟩
  obtain ⟨i,hg⟩ := hs.2.2 P.val
  refine ⟨_,s a / s i,(hi _ _ hg).2,?_,div_ne_zero ha.1 hg.1,?_⟩
  · have hm (r) : RestrictsFunction p (M r j) (s r * t j) := hst r j ▸ hp.1 r j
    have h₁ := mul_ne_zero hg.1 hj.1
    have h₂ := restrict_mul (hm a) (restrict_inv (hm i) h₁)
    rw [← div_eq_mul_inv,← div_eq_mul_inv,mul_div_mul_right _ _ hj.1] at h₂
    have eq : (M i b)⁻¹ / (M a b)⁻¹ = M a j / M i j := by
      rw [inv_div_inv]
      exact (div_eq_div_iff (hi _ _ hg).1 (nonzero (hm i) h₁)).mpr (h.1 a b i j)
    rw [eq]
    exact h₂
  · rw [div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ ha.1,one_mul,ord,Scheme.ord_inv,Int.cast_neg]
    obtain ⟨_,V,hV,hg⟩ := hg
    have hv := hg P hV
    simp only [ord,Nat.cast_one,one_mul] at hv
    linarith

end BCHM.NR.Matrices
end
