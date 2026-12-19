module

public import BCHM.Session1.SystemsIndexGraph
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.SystemsOrders
import BCHM.Session3.ValRegular
import BCHM.Numerical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Missing valuations can be included as extra rows of the index
calculation. This avoids extracting them all on a single bounded model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Index
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W T Z : Variety k}
    {a : Modification T X} {b : Modification T W}
    {S : Divisor T} {K : Divisor X} {L : Divisor W}
    {π : X.S ⟶ Z.S} {w : Divisor X →ₗ[ℝ] ℝ}
    {f : Divisor W →ₗ[ℝ] Divisor T} {E : Finset (Prime W)}

def Missing (a : Modification T X) (b : Modification T W) :=
  {Q : Prime T // ¬Exceptional a Q ∧ Exceptional b Q}

theorem independent (hx : IsNormal X.S) (hw : Graphs.Regular W)
    (ht : IsNormal T.S) (hX : IsHProjective X.toSpec)
    (hq : QFactorial X) (ha : PushesTo a S K) (hb : PushesTo b S L)
    (he : ExceptionalSet a b E) (h : PrimitiveDegree π w) (hpos : 0 < w (-K))
    (hf : ∀ M, PullsTo b M (f M))
    (t : ℝ) (c : E → ℝ) (htr : AbsTrivial (t • L + ∑ i, c i • i.val.divisor))
    (hmiss : ∀ Q : Missing a b, f (t • L + ∑ i, c i • i.val.divisor) Q.val = t * S Q.val) :
    t = 0 := by
  let M := t • L + ∑ i, c i • i.val.divisor
  have hp : PushesTo a (f M) (t • K) := by
    intro P Q hQ
    have hn : ¬Exceptional a Q := fun h => h (by rw [hQ,P.property])
    rw [Finsupp.smul_apply,← ha P Q hQ,smul_eq_mul]
    by_cases hq : Exceptional b Q
    · exact hmiss ⟨Q,hn,hq⟩
    let R : Prime W := ⟨_,not_not.mp hq⟩
    have hR : R ∉ E := mt ((he R Q rfl).mp) hn
    rw [(hf M).pushesTo hw.normal ht R Q rfl,hb R Q rfl]
    unfold M
    rw [Finsupp.add_apply,Finsupp.finsetSum_apply,Finset.sum_eq_zero,add_zero]; rfl
    intro i _
    have hne : R ≠ i.val := fun eq => hR (eq.symm ▸ i.property)
    simp [Prime.divisor,hne]
  have ht' := (push_trivial hx ht hX (realCartierOfFactorial hq _) (pull_trivial hw.normal ht
    htr (hf _)) hp).1
  have h0 : w (t • K) = 0 := (h.2.2.1 _).mpr (by
    rw [NumEq,sub_zero]
    exact ⟨ht'.1,fun C _ => ht'.2 C⟩)
  rw [map_smul,smul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_right (fun hz => by simp [hz] at hpos)

omit [IsAlgClosed k] in
private theorem row_eq {ι : Type*} [Fintype ι] {q x y z : ℝ} (hq : 0 < q)
    (a : ι → ℝ) (v : ι → ℤ)
    (h : x + q*y + ∑ i, a i * v i = q*z) :
    z-y = x/q + ∑ i, a i / q * v i := by
  simp only [div_mul_eq_mul_div,← Finset.sum_div,← add_div]
  apply (eq_div_iff hq.ne').mpr
  linarith only [h]

def Tests {R : Type*} (r : R → Divisor W →ₗ[ℝ] ℝ)
    (L : Divisor W) (E : Finset (Prime W)) : Prop :=
  (∀ j D, IntegralDiv D → ∃ z : ℤ, r j D = z) ∧
  (∀ j D, AbsTrivial D → r j D = 0) ∧
  ∀ (t : ℝ) (c : E → ℝ), (∀ j, r j (t • L + ∑ i, c i • i.val.divisor) = 0) →
    AbsTrivial (t • L + ∑ i, c i • i.val.divisor)

set_option maxHeartbeats 950000 in
theorem compare {R : Type*} {r : R → Divisor W →ₗ[ℝ] ℝ} {s C : ℕ}
    (hx : IsNormal X.S) (hw : Graphs.Regular W)
    (ht : IsNormal T.S) (hX : IsHProjective X.toSpec) (hW : IsHProjective W.toSpec)
    (hz : IsIso Z.toSpec) (hq : QFactorial X)
    (ha : PushesTo a S K) (hb : PushesTo b S L)
    (he : ExceptionalSet a b E) (h : PrimitiveDegree π w) (hpos : 0 < w (-K))
    (hf : ∀ M, PullsTo b M (f M))
    (hs : E.card ≤ s) (hr : Tests r L E)
    (hl : ∀ j, |r j L| ≤ C) (he' : ∀ j (i : E), |r j i.val.divisor| ≤ C)
    (hm : ∀ Q : Missing a b, |f L Q.val - S Q.val| ≤ C)
    (hn : ∀ (Q : Missing a b) (i : E), |f i.val.divisor Q.val| ≤ C) :
    w (-K) ≤ bound s C := by
  obtain ⟨A,c,hA,htr,hord⟩ := primitive_relation hx hw ht hW hq ha hb he hz h hf
  let q := w (-K)
  let J := R ⊕ Missing a b
  let x : J → ℝ := Sum.elim (fun j => r j L) (fun Q => f L Q.val - S Q.val)
  let F : J → Divisor W →ₗ[ℝ] ℝ :=
    Sum.elim r (fun Q => (Finsupp.lapply Q.val).comp f)
  have hF (j : J) (D : Divisor W) (hD : IntegralDiv D) : ∃ z : ℤ, F j D = z := by
    cases j with
    | inl j => exact hr.1 j D hD
    | inr Q => exact integral_pull hw (hf D) hD Q.val
  choose v hv using fun j (i : E) => hF j _ (integralPrime i.val)
  refine bounded_rows (ι := E) (by simpa using hs) x v ?_ ?_ ?_ (fun i => c i/q) ?_
  · intro j
    cases j with
    | inl j => exact hl j
    | inr Q => exact hm Q
  · intro j i
    rw [← hv]
    cases j with
    | inl j => exact he' j i
    | inr Q => exact hn Q i
  · intro t u hu
    have htest (j : J) : t*x j + F j (∑ i, u i • i.val.divisor) = 0 := by
      simpa only [map_sum,map_smul,smul_eq_mul,hv] using
        (show t*x j + F j (∑ i, u i • i.val.divisor) = 0 by
          rw [map_sum];simpa only [map_smul,smul_eq_mul,hv] using hu j)
    refine independent hx hw ht hX hq ha hb he h hpos hf t u
      (hr.2.2 t u (fun j => ?_)) (fun Q => ?_)
    · rw [map_add,map_smul,smul_eq_mul]
      exact htest (.inl j)
    · have hh : t*(f L Q.val-S Q.val) + f (∑ i, u i • i.val.divisor) Q.val = 0 :=
        htest (.inr Q)
      rw [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
      linarith only [hh]
  · intro j
    obtain ⟨y,hy⟩ := hF j A hA
    have he (z : ℝ) (h : x j + q * F j A + F j (∑ i, c i • i.val.divisor) = q * z) :
        z - y = x j/q + ∑ i, c i/q * v j i :=
      row_eq hpos c (v j) (by simpa only [hy,map_sum,map_smul,smul_eq_mul,hv] using h)
    cases j with
    | inl j =>
      refine ⟨0-y,?_⟩
      rw [Int.cast_sub,Int.cast_zero]
      apply he 0
      rw [mul_zero]
      have hh := hr.2.1 j _ htr
      rw [map_add,map_add,map_smul,smul_eq_mul] at hh
      exact hh
    | inr Q =>
      obtain ⟨z,hz⟩ := hord Q.val Q.property.1
      refine ⟨z-y,?_⟩
      rw [Int.cast_sub]
      apply he z
      rw [map_add,map_add,map_smul,Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,
        smul_eq_mul] at hz
      change f L Q.val - S Q.val + w (-K) * f A Q.val +
        f (∑ i, c i • i.val.divisor) Q.val = w (-K) * z
      linarith only [hz]
end BCHM.Bounded.Index
end
