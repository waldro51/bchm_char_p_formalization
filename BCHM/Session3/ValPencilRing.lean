module

public import BCHM.Session3.ValPencilParameters
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD

/-! # Rational presentation of the primitive chart

Completing a primitive ray to a unimodular basis identifies the two local
parameters with monomials in an exceptional equation and a torus unit.
The two equations present the localized subring, as can be seen by
clearing denominators in its regular quotient. -/

@[expose] public noncomputable section
open IsLocalRing Polynomial
open scoped Classical
universe u
namespace BCHM.Session3.PencilRing

theorem complement {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Nat.Coprime a b) :
    ∃ c d : ℕ, a*c = b*d+1 := by
  by_cases h1 : b = 1
  · exact ⟨1,a-1,by rw [h1,mul_one,one_mul]; omega⟩
  obtain ⟨c,_,hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime h (by omega)
  exact ⟨c,a*c/b, by rw [← hc, Nat.div_add_mod]⟩

section Rational

variable {R A : Type*} [CommRing R] [IsDomain R] [CommRing A] {i : R →+* A}

private def Fraction (i : R →+* A) (x : A) : Prop :=
  ∃ r s : R, s ≠ 0 ∧ x * i s = i r

private lemma Fraction.add {x y : A} (hx : Fraction i x) (hy : Fraction i y) :
    Fraction i (x+y) := by
  obtain ⟨a,b,hb,hx⟩ := hx
  obtain ⟨c,d,hd,hy⟩ := hy
  refine ⟨a*d+c*b,b*d,mul_ne_zero hb hd,?_⟩
  rw [map_mul, map_add,map_mul,map_mul,← hx,← hy]
  ring

private lemma Fraction.mul {x y : A} (hx : Fraction i x) (hy : Fraction i y) :
    Fraction i (x*y) := by
  obtain ⟨a,b,hb,hx⟩ := hx
  obtain ⟨c,d,hd,hy⟩ := hy
  exact ⟨a*c,b*d,mul_ne_zero hb hd,by rw [map_mul,map_mul,← hx,← hy]; ring⟩

private lemma Fraction.cancel [IsDomain A] (hi : Function.Injective i) {x y : A}
    (h : Fraction i (x*y)) (hy : Fraction i y) (hne : y ≠ 0) : Fraction i x := by
  obtain ⟨a,b,hb,hx⟩ := h
  obtain ⟨c,d,hd,hy⟩ := hy
  have hc : c ≠ 0 := by
    intro hc
    rw [hc,map_zero] at hy
    exact mul_ne_zero hne ((map_ne_zero_iff _ hi).mpr hd) hy
  refine ⟨a*d,c*b,mul_ne_zero hc hb,?_⟩
  rw [map_mul,map_mul,← hx,← hy]
  ring

private lemma Fraction.polynomial {T : Type*} [CommRing T] (j : T[X] →+* A)
    (hc : ∀ r, Fraction i (j (C r))) (hx : Fraction i (j Polynomial.X)) (f : T[X]) :
    Fraction i (j f) := by
  induction f using Polynomial.induction_on with
  | C a => exact hc a
  | add _ _ hf hg => rw [map_add]; exact hf.add hg
  | monomial n a hf => rw [pow_succ,← mul_assoc,map_mul]; exact hf.mul hx

private lemma Fraction.all [IsDomain A] (p : Ideal R[X][X]) [p.IsPrime]
    (j : Localization.AtPrime p →+* A) (hj : Function.Surjective j)
    (hi : Function.Injective i) (he : ∀ r, j (base p r) = i r)
    (hq : Fraction i (j (ratio p))) (hs : Fraction i (j (tau p))) :
    ∀ x, Fraction i x := by
  let l := algebraMap R[X][X] (Localization.AtPrime p)
  have hpoly : ∀ f, Fraction i (j (l f)) := by
    refine Fraction.polynomial (j.comp l) ?_ hs
    refine Fraction.polynomial ((j.comp l).comp C) ?_ hq
    intro r
    exact ⟨r,1,one_ne_zero,by rw [map_one,mul_one]; exact he r⟩
  intro x
  obtain ⟨y,rfl⟩ := hj x
  obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj p.primeCompl y
  have hy : y * l b.val = l a := hab
  exact Fraction.cancel hi (by rw [← map_mul,hy]; exact hpoly a)
    (hpoly b) (((IsLocalization.map_units (Localization.AtPrime p) b).map j).ne_zero)

omit [IsDomain R] in
private lemma Fraction.injective [IsDomain A] {S : Type*} [CommRing S] (j : A →+* S)
    (hi : Function.Injective (j.comp i)) (hr : ∀ x, Fraction i x) : Function.Injective j := by
  apply (injective_iff_map_eq_zero j).mpr
  intro x hx
  obtain ⟨a,b,hb,he⟩ := hr x
  have : a = 0 := hi (by rw [RingHom.comp_apply,← he,map_mul,hx,zero_mul,map_zero])
  rw [this,map_zero] at he
  exact (mul_eq_zero.mp he).resolve_right ((map_ne_zero_iff _ (show Function.Injective i from fun _ _ h => hi (congrArg j h))).mpr hb)

end Rational

section Coordinates

variable {A : Type*} [CommRing A]

lemma original {a b c d : ℕ} (he : a*c = b*d+1) (t u q s : A)
    (hq : q*t^b = u^a) (hs : s*u^d = t^c) [IsDomain A] (ht : t ≠ 0) (hu : u ≠ 0) :
    t = s^a*q^d ∧ u = s^b*q^c := by
  constructor
  · apply mul_right_cancel₀ (pow_ne_zero (b*d) ht)
    calc
      t * t^(b*d) = (t^c)^a := by rw [← pow_mul,mul_comm c,he,pow_succ,mul_comm]
      _ = (s*u^d)^a := by rw [hs]
      _ = s^a*(u^a)^d := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm d]
      _ = s^a*q^d * t^(b*d) := by rw [← hq,mul_pow,← pow_mul,mul_assoc]
  · apply mul_right_cancel₀ (pow_ne_zero (b*d) hu)
    calc
      u * u^(b*d) = (u^a)^c := by rw [← pow_mul,he,pow_succ,mul_comm]
      _ = (q*t^b)^c := by rw [hq]
      _ = q^c * (t^c)^b := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm b]
      _ = s^b*q^c * u^(b*d) := by
        rw [← hs,mul_pow,← pow_mul,mul_comm d]; ring

lemma inverse {a b c d : ℕ} (he : a*c = b*d+1) (t u q s : A)
    (ht : t = s^a*q^d) (hu : u = s^b*q^c) :
    q*t^b = u^a ∧ s*u^d = t^c := by
  rw [ht,hu,mul_pow,mul_pow,mul_pow,mul_pow]
  simp only [← pow_mul, mul_comm d b, mul_comm c a, mul_comm c d, mul_comm b a,he,pow_succ]
  constructor <;> ring

end Coordinates

section Lifts

variable {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing S]

private lemma liftLocal (g : R →+* S) (p : Ideal R) [p.IsPrime]
    (he : p = (maximalIdeal S).comap g) :
    ∃ j : Localization.AtPrime p →+* S, IsLocalHom j ∧
      ∀ r, j (algebraMap _ _ r) = g r := by
  have hu : ∀ b : p.primeCompl, IsUnit (g b) := by
    intro b
    by_contra h
    apply b.property
    exact ((SetLike.ext_iff.mp he) b.val).mpr h
  let j : Localization.AtPrime p →+* S := IsLocalization.lift hu
  have hj (r) : j (algebraMap _ _ r) = g r := IsLocalization.lift_eq hu r
  refine ⟨j,⟨fun z hz => ?_⟩,hj⟩
  obtain ⟨⟨r,b⟩,h⟩ := IsLocalization.surj p.primeCompl z
  change z * algebraMap R (Localization.AtPrime p) b.val = algebraMap _ _ r at h
  have hunit : IsUnit (g r) := by
    rw [← hj, ← h,map_mul,hj]
    exact hz.mul (hu b)
  have hr : r ∈ p.primeCompl := by
    change r ∉ p
    rw [he,Ideal.mem_comap,mem_maximalIdeal,mem_nonunits_iff]
    exact not_not.mpr hunit
  exact isUnit_of_mul_isUnit_left (y := algebraMap R (Localization.AtPrime p) b.val)
    (by rw [h]; exact IsLocalization.map_units _ ⟨r,hr⟩)

omit [IsLocalRing S] in
private lemma liftQuotient (g : R →+* S) [IsLocalHom g] (t u : R)
    (ht : g t = 0) (hu : g u = 0) :
    ∃ j : (R ⧸ Ideal.ofList [t,u]) →+* S, IsLocalHom j ∧
      ∀ r, j (Ideal.Quotient.mk _ r) = g r := by
  let I := Ideal.ofList [t,u]
  have h : I ≤ RingHom.ker g := by
    apply Ideal.span_le.mpr
    intro x hx
    rcases (show x = t ∨ x = u by simpa using hx) with rfl|rfl
    · exact ht
    · exact hu
  let j : (R ⧸ I) →+* S := Ideal.Quotient.lift I g (fun _ hx => h hx)
  have hj (r) : j (Ideal.Quotient.mk I r) = g r := rfl
  refine ⟨j,⟨fun z hz => ?_⟩,hj⟩
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [hj] at hz
  exact (IsLocalHom.map_nonunit (f := g) r hz).map _

/-- Every regular local subring of the target containing the base and the
torus coordinate, and dominated by the target, is the whole target. -/
def ChartMinimal (i : R →+* S) (q : S) : Prop :=
  ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A] (j : A →+* S), IsLocalHom j →
    Function.Injective j → (∀ r, i r ∈ j.range) → q ∈ j.range → Function.Surjective j

theorem Parameters.map [IsLocalRing R] {xs : List R} (h : Parameters xs)
    (i : R →+* S) (hi : Function.Bijective i) : Parameters (xs.map i) := by
  refine ⟨?_,?_⟩
  · rw [← Ideal.map_ofList,h.1, map_maximalIdeal_of_surjective _ hi.2]
  · rw [List.length_map,← h.2]
    exact (ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective _ hi)).symm

end Lifts

section Primitive

variable {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
  [IsDomain R] [IsNoetherianRing R]

omit [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] in
private lemma injectiveAux {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (p : Ideal R[X][X]) [p.IsPrime] (l : Localization.AtPrime p →+* A)
    (hl : Function.Surjective l) (j : A →+* S) (hi : Function.Injective (j.comp (l.comp (base p))))
    {t u : R} (ht : t ≠ 0) (hu : u ≠ 0)
    {a b c d : ℕ} (he : a*c = b*d+1)
    (h1 : l (base p t - tau p ^ a * ratio p ^ d) = 0)
    (h2 : l (base p u - tau p ^ b * ratio p ^ c) = 0) :
    Function.Injective j := by
  let i := l.comp (base p)
  have := IsRegularLocalRing.isDomain A
  have hfi : Function.Injective i := fun _ _ h => hi (congrArg j h)
  simp only [map_sub,map_mul,map_pow,sub_eq_zero] at h1 h2
  obtain ⟨hq,hs⟩ := inverse he (i t) (i u) _ _ h1 h2
  apply Fraction.injective j hi
  apply Fraction.all p l hl hfi (fun _ => rfl)
  · exact ⟨u^a,t^b,pow_ne_zero _ ht,by rw [map_pow,map_pow,hq]⟩
  · exact ⟨t^c,u^d,pow_ne_zero _ hu,by rw [map_pow,map_pow,hs]⟩

set_option maxHeartbeats 1200000 in
theorem primitive (i : R →+* S) [IsLocalHom i] (hi : Function.Injective i)
    {t u : R} {xs : List R} (h : Parameters (t :: u :: xs)) (ht : t ≠ 0) (hu : u ≠ 0)
    {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (he : a*c = b*d+1)
    (q s : S) (hs : s ∈ maximalIdeal S)
    (h1 : i t = s^a*q^d) (h2 : i u = s^b*q^c) (hmin : ChartMinimal i q) :
    IsRegularLocalRing S ∧ ∃ ys : List S, Parameters (xs.map i ++ s :: ys) := by
  let g := eval₂RingHom (eval₂RingHom i q) s
  let p := (maximalIdeal S).comap g
  have hp : (p.comap C).comap C = maximalIdeal R := by
    simp only [p,g,Ideal.comap_comap,eval₂RingHom_comp_C,maximalIdeal_comap]
  have htau : Polynomial.X ∈ p := by
    change g Polynomial.X ∈ maximalIdeal S
    simpa only [g,coe_eval₂RingHom,eval₂_X] using hs
  let I := equations p t u a b c d
  let l := Ideal.Quotient.mk I
  obtain ⟨hr,hl,ys,hy⟩ := regularQuotient h p hp htau ha hb c d
  obtain ⟨f,hf,hfe⟩ := liftLocal g p rfl
  have hf' (r) : f (base p r) = i r := by
    rw [base,RingHom.comp_apply,RingHom.comp_apply,hfe]
    simp only [g,coe_eval₂RingHom,eval₂_C]
  have hq : f (ratio p) = q := by
    rw [ratio,hfe]
    simp only [g,coe_eval₂RingHom,eval₂_C,eval₂_X]
  have hs' : f (tau p) = s := by
    rw [tau,hfe]
    simp only [g,coe_eval₂RingHom,eval₂_X]
  obtain ⟨j,hj,hje⟩ := liftQuotient f (base p t - tau p ^ a * ratio p ^ d)
    (base p u - tau p ^ b * ratio p ^ c)
    (by rw [map_sub,map_mul,map_pow,map_pow,hf',hq,hs',h1,sub_self])
    (by rw [map_sub,map_mul,map_pow,map_pow,hf',hq,hs',h2,sub_self])
  have hji (r) : j (l (base p r)) = i r := (hje _).trans (hf' _)
  have heq : j.comp (l.comp (base p)) = i := RingHom.ext hji
  have hq' : j (l (ratio p)) = q := (hje _).trans hq
  have hs'' : j (l (tau p)) = s := (hje _).trans hs'
  have hj' : Function.Injective j :=
    injectiveAux p l Ideal.Quotient.mk_surjective j (by rw [heq]; exact hi) ht hu he
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)))
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)))
  have hbij : Function.Bijective j :=
    ⟨hj', hmin _ j hj hj' (fun r => ⟨l (base p r),hji r⟩) ⟨l (ratio p),hq'⟩⟩
  refine ⟨IsRegularLocalRing.of_ringEquiv (RingEquiv.ofBijective _ hbij),ys.map j,?_⟩
  have hh := hy.map j hbij
  have he' : j ∘ (l.comp (base p)) = ⇑i := funext hji
  rw [List.map_append,List.map_map,List.map_cons,he',hs''] at hh
  exact hh

end Primitive
end BCHM.Session3.PencilRing
end
