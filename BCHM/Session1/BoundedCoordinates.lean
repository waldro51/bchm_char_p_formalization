module

public import BCHM.Session1.BoundedPowers
public import BCHM.Session1.BoundedSemilinear
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Ring

/-! Residue of a coordinate operator at the graph of an inclusion of fields. -/

@[expose] public section
noncomputable section
open scoped Classical TensorProduct
universe u
namespace BCHM.Bounded.Powers
variable {k F L A : Type u} [Field k] [Field F] [Field L] [CommRing A]
    [Algebra k F] [Algebra k L] {p b q r : ℕ}

private theorem top_value (l : F →+* A) (u : L →+* A)
    (t : Fin b → L) (a : Fin b → F)
    (T : F →+ F) (U : L →+ L) (S : A →+ A)
    (hS : ∀ x y, S (l x * u y) = l (T x)* u (U y))
    (hq : 0 < q)
    (ht : ∀ c : Fin b → ℕ, (∀ i, c i < q) →
      U (monomial t c) = if (∀ i, c i = q - 1) then 1 else 0) (x : F) :
    S (l x * topMonomial (fun i => u (t i) - l (a i)) q) = l (T x) := by
  let C (i : Fin b) (j : ℕ) : F :=
    (-a i)^(q-1-j) * ((q-1).choose j : F)
  let f (i : Fin b) (j : ℕ) := l (C i j) * u ((t i)^j)
  have he (i) : (u (t i) - l (a i)) ^ (q-1) = ∑ j ∈ Finset.range q, f i j := by
    rw [sub_eq_add_neg,add_pow,Nat.sub_add_cancel hq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [f,C,map_mul,map_pow,map_neg,map_natCast]
    ring
  unfold topMonomial
  simp_rw [he]
  rw [Finset.prod_univ_sum (fun _ => Finset.range q) f,Finset.mul_sum,map_sum]
  let c : Fin b → ℕ := fun _ => q-1
  have he' (e : Fin b → ℕ) :
      S (l x * ∏ i, f i (e i)) = l (T (x * ∏ i, C i (e i))) * u (U (monomial t e)) := by
    simp only [f,Finset.prod_mul_distrib,← map_prod,← mul_assoc,← map_mul,monomial]
    exact hS _ _
  rw [Finset.sum_eq_single c]
  · rw [he',ht _ (fun _ => Nat.sub_lt hq one_pos)]
    simp [c,C]
  · intro e he h
    have heb (i) : e i < q := Finset.mem_range.mp (Fintype.mem_piFinset.mp he i)
    rw [he',ht _ heb,ite_eq_right (fun h' => h (funext h')),map_zero,mul_zero]
  · exact fun h => False.elim (h (Fintype.mem_piFinset.mpr
      (fun _ => Finset.mem_range.mpr (Nat.sub_lt hq one_pos))))

private theorem annihilate (w : Fin b → A) (ρ : A →+* F)
    (S : A →+ A) (hw : ∀ i, ρ (w i) = 0) (hr : 0 < r)
    (hs : ∀ i z, S ((w i)^q * z) = (w i)^r * S z) :
    ∀ z ∈ frobeniusIdeal w q, ρ (S z) = 0 := by
  intro z hz
  suffices ∀ y, ρ (S (z*y)) = 0 by simpa using this 1
  unfold frobeniusIdeal Ideal.span at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    intro y
    rw [hs,map_mul,map_pow,hw,zero_pow hr.ne',zero_mul]
  | zero => simp
  | add x y _ _ hx hy => intro z; rw [add_mul,map_add,map_add,hx,hy,add_zero]
  | smul a x _ hx => intro z; rw [smul_eq_mul,mul_comm a,mul_assoc,hx]

private theorem top_ann (w : Fin b → A) (hq : 0 < q) (z : A)
    (hz : z ∈ Ideal.span (Set.range w)) : z * topMonomial w q ∈ frobeniusIdeal w q := by
  let I := frobeniusIdeal w q
  unfold Ideal.span at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [topMonomial,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),← mul_assoc,← pow_succ',
      Nat.sub_add_cancel hq]
    exact I.mul_mem_right _ (Ideal.subset_span (Set.mem_range_self i))
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact I.add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul,mul_assoc]; exact I.mul_mem_left _ hx

private theorem at_tensor [CharP L p] (hp : p.Prime)
    (l : F →+* A) (u : L →+* A) (ι : F ⊗[k] L →+* A) (ρ : A →+* F)
    (hι : ∀ x y, ι (x ⊗ₜ[k] y) = l x * u y) (hl : ∀ x, ρ (l x) = x)
    (t : Fin b → L) (ht : Basis t p) (e : ℕ)
    (T : F →+ F) (D : A →+ F)
    (hT : ∀ x y, T (x^(p^e)*y) = x^r * T y)
    (hD : ∀ x y, D (u x^(p^e)*y) = ρ (u x)^r * D y) (hDl : ∀ x, D (l x) = T x)
    (hI : ∀ z ∈ Ideal.span (Set.range fun i => u (t i) - l (ρ (u (t i)))), D z = 0) :
    ∀ z, D (ι z) = T (ρ (ι z)) := by
  let I := Ideal.span (Set.range fun i => u (t i) - l (ρ (u (t i))))
  let π := Ideal.Quotient.mk I
  have hm (a : Fin b → ℕ) : π (u (monomial t a)) = π (l (ρ (u (monomial t a)))) := by
    have he (i) : π (u (t i)) = π (l (ρ (u (t i)))) :=
      Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self i))
    simp only [monomial,map_prod,map_pow,he]
  have h (y : L) : ∀ x : F, D (l x * u y) = T (x * ρ (u y)) := by
    refine span hp t ht e (fun a => ∀ x : F, D (l x * u a) = T (x * ρ (u a)))
      (by simp) ?_ ?_ y
    · intro a b ha hb x
      rw [map_add,mul_add,map_add,ha,hb,map_add,mul_add,map_add]
    · intro z a ha x
      have he : D (l x * u (monomial t a)) = T (x * ρ (u (monomial t a))) := by
        rw [← hDl,map_mul l,← sub_eq_zero,← map_sub]
        apply hI
        apply Ideal.Quotient.eq.mp
        change π _ = π _
        rw [map_mul,map_mul,hm]
      rw [map_mul u,map_pow u,mul_left_comm,hD,he,map_mul ρ,map_pow ρ,mul_left_comm x,hT]
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul x y => rw [hι,h,map_mul ρ,hl]


/-- The q to r power-linear tensor operator, localised at the graph.
The two applications below use r=q for Hasse and r=1 for the trace. -/
theorem graph [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (l : F →+* A) (u : L →+* A) (ι : F ⊗[k] L →+* A) (ρ : A →+* F)
    (hι : ∀ x y, ι (x ⊗ₜ[k] y) = l x * u y) (hl : ∀ x, ρ (l x) = x)
    (hinj : Function.Injective ι) (hu : ∀ s, ρ (ι s) ≠ 0 → IsUnit (ι s))
    (h : ∀ a : A, ∃ z s, ρ (ι s) ≠ 0 ∧ a * ι s = ι z)
    (t : Fin b → L) (ht : Basis t p) (e d : ℕ) (T : F →+ F)
    (hT : ∀ x y, T (x^(p^e)*y) = x^(p^d) * T y) :
    let w := fun i => u (t i) - l (ρ (u (t i)))
    ∃ (U : L →+ L) (S : A →+ A),
      (∀ x y, S (l x * u y) = l (T x) * u (U y)) ∧
      (∀ z ∈ frobeniusIdeal w (p^e), ρ (S z) = 0) ∧
      ∀ z, ρ (S (z * topMonomial w (p^e))) = T (ρ z) := by
  let : Fact p.Prime := ⟨hp⟩
  have : Nontrivial A := ρ.domain_nontrivial
  have : Nontrivial (F ⊗[k] L) := ι.domain_nontrivial
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have : CharP A p := CharP.of_ringHom_of_ne_zero (u.comp (algebraMap k L)) p hp.ne_zero
  have : CharP (F ⊗[k] L) p := CharP.of_ringHom_of_ne_zero (algebraMap k (F ⊗[k] L)) p hp.ne_zero
  have hq := pow_pos hp.pos e
  have hr := pow_pos hp.pos d
  obtain ⟨V,hV,hV'⟩ := coordinate hp t ht e
  let U : L →+ L := {
    toFun := fun z => V z ^ (p^d)
    map_zero' := by rw [map_zero,zero_pow hr.ne']
    map_add' := by intro x y; rw [map_add,add_pow_char_pow] }
  have hU (x y) : U (x^(p^e)*y) = x^(p^d) * U y := by
    change V _ ^ (p^d) = _ * V y ^ (p^d)
    rw [hV,mul_pow]
  have hU' (a : Fin b → ℕ) (ha : ∀ i, a i < p^e) :
      U (monomial t a) = if ∀ i, a i = p^e - 1 then 1 else 0 := by
    change V _ ^ (p^d) = _
    rw [hV' a ha]
    split <;> simp [zero_pow hr.ne']
  obtain ⟨ψ,hψ,hψ'⟩ := tensor l u ι hι hq (fun x y => add_pow_char_pow ..)
    (fun x y => add_pow_char_pow ..) T U hT hU
  obtain ⟨S,hS,hS'⟩ := localize ι ρ hinj hu h hq ψ hψ'
  have hpure (x y) : S (l x * u y) = l (T x) * u (U y) := by rw [← hι,hS,hψ]
  let w := fun i => u (t i) - l (ρ (u (t i)))
  have hw (i) : ρ (w i) = 0 := by simp [w,hl]
  have hw' (i z) : S ((w i)^(p^e) * z) = (w i)^(p^d) * S z := by
    simpa only [map_sub,hι,map_one,one_mul,mul_one,w] using
      hS' ((1 : F) ⊗ₜ[k] (t i) - ρ (u (t i)) ⊗ₜ[k] (1 : L)) z
  have hann := annihilate w ρ S hw hr hw'
  refine ⟨U,S,hpure,hann,fun z => ?_⟩
  let M := topMonomial w (p^e)
  let D : A →+ F := {
    toFun := fun z => ρ (S (z * M))
    map_zero' := by simp
    map_add' := by intros; simp [add_mul] }
  have hD (s a) : D (ι s ^ (p^e) * a) = ρ (ι s) ^ (p^d) * D a := by
    change ρ (S (_ * M)) = _ * ρ (S (a*M))
    rw [mul_assoc,hS',map_mul,map_pow]
  have hDu (y a) : D (u y ^ (p^e) * a) = ρ (u y) ^ (p^d) * D a := by
    simpa only [hι,map_one,one_mul] using hD ((1 : F) ⊗ₜ[k] y) a
  have hDl (x) : D (l x) = T x := by
    change ρ (S (l x * M)) = _
    rw [show S (l x*M) = l (T x) from top_value l u t (fun i => ρ (u (t i))) T U S hpure hq hU' x,hl]
  have hI (a) (ha : a ∈ Ideal.span (Set.range w)) : D a = 0 := hann _ (top_ann w hq a ha)
  have he := at_tensor hp l u ι ρ hι hl t ht e T D hT hDu hDl hI
  obtain ⟨s,x,hs,hx⟩ := powerFraction ι ρ h hq z
  change D z = T (ρ z)
  apply mul_left_cancel₀ (pow_ne_zero (p^d) hs)
  rw [← hD,← hT,← map_pow ρ,← map_mul ρ,hx,he]

end BCHM.Bounded.Powers
