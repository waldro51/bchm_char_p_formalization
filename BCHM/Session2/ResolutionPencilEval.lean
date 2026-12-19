module

public import BCHM.Session2.ResolutionPencilRoots
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Choose
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-! Specialization of a finite set of rational functions. The coefficient
field can be arbitrary. We specialize at a geometric point of the generic
line, taking care to avoid every prescribed denominator. -/

@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
universe u
namespace BCHM.Comparison.PencilRoots
variable {F K L : Type u} [Field F] [Field K] [Field L]
variable (v : F[X] →+* K) (e : F[X] →+* L)

def Value (x : K) (y : L) : Prop :=
  ∃ a b, e b ≠ 0 ∧ x * v b = v a ∧ y * e b = e a

variable {v e}

theorem Value.poly (p : F[X]) : Value v e (v p) (e p) :=
  ⟨p,1,by simp,by simp,by simp⟩

theorem Value.sub {x x' : K} {y y' : L}
    (h : Value v e x y) (h' : Value v e x' y') : Value v e (x-x') (y-y') := by
  obtain ⟨a,b,hb,hx,hy⟩ := h
  obtain ⟨c,d,hd,hx',hy'⟩ := h'
  refine ⟨a*d-c*b,b*d,by rw [map_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_mul,map_sub,map_mul,map_mul,← hx,← hx']
    ring
  · rw [map_mul,map_sub,map_mul,map_mul,← hy,← hy']
    ring

theorem Value.mul {x x' : K} {y y' : L}
    (h : Value v e x y) (h' : Value v e x' y') : Value v e (x*x') (y*y') := by
  obtain ⟨a,b,hb,hx,hy⟩ := h
  obtain ⟨c,d,hd,hx',hy'⟩ := h'
  exact ⟨a*c,b*d,by rw [map_mul];exact mul_ne_zero hb hd,
    by rw [map_mul,map_mul,mul_mul_mul_comm,hx,hx'],
    by rw [map_mul,map_mul,mul_mul_mul_comm,hy,hy']⟩

theorem Value.unique (hv : Function.Injective v) {x : K} {y y' : L}
    (h : Value v e x y) (h' : Value v e x y') : y = y' := by
  obtain ⟨a,b,hb,hx,hy⟩ := h
  obtain ⟨c,d,hd,hx',hy'⟩ := h'
  have he : a*d = c*b := hv (by rw [map_mul,map_mul,← hx,← hx'];ring)
  apply mul_right_cancel₀ (mul_ne_zero hb hd)
  rw [← mul_assoc,hy,← map_mul,he,map_mul,← hy']
  ring

variable (v e)
def domain : Subring K where
  carrier := {x | ∃ y, Value v e x y}
  zero_mem' := ⟨0,by simpa using (Value.poly (v := v) (e := e) 0)⟩
  one_mem' := ⟨1,by simpa using (Value.poly (v := v) (e := e) 1)⟩
  mul_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨_,ha.mul hb⟩
  neg_mem' := by
    rintro x ⟨a,ha⟩
    exact ⟨-a,by simpa using (Value.poly (v := v) (e := e) 0).sub ha⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by simpa using ha.sub ((Value.poly (v := v) (e := e) 0).sub hb)⟩

def pick (x : domain v e) := Classical.choose (show ∃ y, Value v e x y from x.property)

theorem value_pick (x : domain v e) : Value v e x (pick v e x) :=
  Classical.choose_spec (show ∃ z, Value v e x z from x.property)

def specialize (hv : Function.Injective v) : domain v e →+* L where
  toFun := pick v e
  map_one' := Value.unique hv (value_pick v e _) (by simpa using
    (Value.poly (v := v) (e := e) 1))
  map_zero' := Value.unique hv (value_pick v e _) (by simpa using
    (Value.poly (v := v) (e := e) 0))
  map_mul' x y := Value.unique hv (value_pick v e _) ((value_pick v e x).mul (value_pick v e y))
  map_add' x y := Value.unique hv (value_pick v e _) (by simpa using
    ((value_pick v e x).sub ((Value.poly (v := v) (e := e) 0).sub (value_pick v e y))))

theorem spec_eq (hv : Function.Injective v) (x : domain v e) (b : L)
    (h : Value v e x b) : specialize v e hv x = b :=
  Value.unique hv (value_pick v e x) h

theorem specializeAway (i : F →+* K) (ζ : K)
    (ht : ∀ f : F[X], f.eval₂ i ζ = 0 → f = 0)
    (hr : ∀ x : K, ∃ f g : F[X], g.eval₂ i ζ ≠ 0 ∧ x = f.eval₂ i ζ / g.eval₂ i ζ)
    (u : F[X]) (hu : 0 < u.natDegree) (a : K) (ha : a ≠ 0)
    (S : Set K) (hs : S.Finite) :
    ∃ (A : Subring K) (ρ : A →+* AlgebraicClosure F) (d l n : ℕ),
      (∀ x, i x ∈ A) ∧ S ⊆ A ∧
      ∃ t : A, (t : K) = a - test d l n (u.eval₂ i ζ) ∧ ρ t = 0 ∧ (t : K) ≠ 0 := by
  let L := AlgebraicClosure F
  let j := algebraMap F L
  let v := eval₂RingHom i ζ
  have hv : Function.Injective v := by
    intro f g h
    exact sub_eq_zero.mp (ht _ (show v (f-g) = 0 by rw [map_sub,h,sub_self]))
  choose p q hq he using hr
  let R := insert a S
  let E : Finset L := ((hs.insert a).toFinset.biUnion fun x => ((q x).map j).roots.toFinset)
  have hp : p a ≠ 0 := fun h => ha (by rw [he a,h];simp)
  have hq' (x) : q x ≠ 0 := fun h => hq x (by rw [h];simp)
  obtain ⟨d,l,n,x,hx,hd,hl,h⟩ := witness E (u.map j) ((p a).map j) ((q a).map j)
    (by simpa using hu) (by simpa using hp) (by simpa using hq' a)
  let e := eval₂RingHom j x
  have hden (b) (hb : b ∈ R) : e (q b) ≠ 0 := by
    intro hz
    have hz' : ((q b).map j).eval x = 0 := by rw [eval_map]; exact hz
    exact hx (Finset.mem_biUnion.mpr ⟨b,Set.Finite.mem_toFinset _ |>.mpr hb,
      Multiset.mem_toFinset.mpr ((mem_roots (by simpa using hq' b)).mpr hz')⟩)
  let A := domain v e
  let ρ := specialize v e hv
  refine ⟨A,ρ,d,l,n,fun c => ?_,fun b hb => ?_,?_⟩
  · exact ⟨_,show Value v e (i c) (e (C c)) from by
      simpa [v] using (Value.poly (v := v) (e := e) (C c))⟩
  · exact ⟨e (p b)/e (q b),p b,q b,hden b (.inr hb),
      (eq_div_iff (hq b)).mp (he b),div_mul_cancel₀ _ (hden b (.inr hb))⟩
  · simp only [eval_map] at h
    have ht : Value v e a (test d l n (e u)) := by
      exact ⟨p a,q a,hden a (.inl rfl),(eq_div_iff (hq a)).mp (he a),
        (mul_comm _ _).trans h.symm⟩
    let w : F[X] := (u*(u^d-1))^l * u^n
    have ht' : Value v e (test d l n (v u)) (test d l n (e u)) :=
      by simpa only [w,test,map_mul,map_pow,map_sub,map_one] using
        (Value.poly (v := v) (e := e) w)
    have h0 : Value v e (a-test d l n (v u)) 0 := by simpa using ht.sub ht'
    refine ⟨⟨_,⟨0,h0⟩⟩,rfl,spec_eq v e hv _ _ h0,?_⟩
    change a - test d l n (v u) ≠ 0
    apply sub_ne_zero.mpr
    intro ha'
    have hw : v w = test d l n (v u) := by simp only [w,test,map_mul,map_pow,map_sub,map_one]
    have hdeg : 0 < (u^d).natDegree := by rw [natDegree_pow]; exact Nat.mul_pos hd hu
    have h1 : u^d ≠ 1 := fun h => by simp [h] at hdeg
    have h2 : u ≠ 0 := fun h => by simp [h] at hu
    have h3 := mul_ne_zero h2 (sub_ne_zero.mpr h1)
    have hw0 : w ≠ 0 := mul_ne_zero (pow_ne_zero _ h3) (pow_ne_zero _ h2)
    have heq : p a = w * q a := hv (by
      rw [map_mul,hw,← ha']
      exact ((eq_div_iff (hq a)).mp (he a)).symm)
    have hl' : (p a).natDegree < l := by simpa using hl
    apply hl'.not_ge
    rw [heq,natDegree_mul hw0 (hq' a),show w = (u*(u^d-1))^l * u^n from rfl,
      natDegree_mul (pow_ne_zero _ h3) (pow_ne_zero _ h2),natDegree_pow,
      natDegree_mul h2 (sub_ne_zero.mpr h1)]
    exact le_trans (Nat.le_mul_of_pos_right l (Nat.add_pos_left hu _))
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

end BCHM.Comparison.PencilRoots
end
end
