module

public import BCHM.Session2.TracePowers
import BCHM.Session2.Residues
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.Tuple.Basic

/-! A coefficient with minimal order in a uniformizer expansion cannot
cancel. Its residue is a linear combination of the residue basis over
q-th powers. Only one congruence class of exponents contributes. -/
@[expose] public noncomputable section
open AlgebraicGeometry
open scoped Classical
universe u
namespace BCHM.Comparison.Frobenius
variable {k : Type u} [Field k] {X Y : Variety k} {L : Prime X} {ν : Normalization L Y}
  {n p q : ℕ} {x : Fin n → X.F} {y : Fin n → Y.F}
attribute [local instance] Variety.scalars

private theorem restrictSum {I : Type*} {f : I → X.F} {g : I → Y.F}
    (s : Finset I) (h : ∀ i, RestrictsFunction ν.ι (f i) (g i)) :
    RestrictsFunction ν.ι (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact ⟨0, map_zero _, map_zero _⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact restrictAdd (h i) ih

private theorem restrictMonomial (h : ∀ i, RestrictsFunction ν.ι (x i) (y i))
    (j : Fin n → Fin q) (s : Finset (Fin n)) :
    RestrictsFunction ν.ι (∏ i ∈ s, x i ^ (j i).val) (∏ i ∈ s, y i ^ (j i).val) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact ⟨1, map_one _, map_one _⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact restrictMul (restrictPow (h i) _) ih

private def expansion (x : Fin n → X.F) (t : X.F) (c : Fin q → (Fin n → Fin q) → X.F) :=
  ∑ i, ∑ j, (c i j ^ q * t ^ (i.val+1)) * ∏ l, x l ^ (j l).val

private theorem expand (x : Fin n → X.F) (t : X.F) (b : (Fin (n+1) → Fin q) → X.F) :
    t * evaluate (Fin.cons t x) q b =
      expansion x t (fun i j => b (Fin.cons i j)) := by
  let e := Fin.consEquiv (n := n) (fun _ => Fin q)
  unfold evaluate expansion
  rw [← e.sum_comp (fun i => b i ^ q * ∏ l, ((Fin.cons t x : Fin (n+1) → X.F) l) ^ (i l).val),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, pow_succ]
  ring

private def orderTerm (L : Prime X) (i : Fin q) (a : X.F) : ℤ :=
  (q : ℤ)*ord L a + (i.val:ℤ) + 1

private theorem differentWeight (hq : 0 < q) (i l : Fin q) (hn : i ≠ l) (u v : ℤ)
    (h : (q : ℤ)*u + l.val + 1 ≤ (q : ℤ)*v + i.val + 1) :
    (q : ℤ)*u + l.val + 1 < (q : ℤ)*v + i.val + 1 := by
  rcases lt_trichotomy u v with huv | huv | huv
  · nlinarith [mul_le_mul_of_nonneg_left (show u+1 ≤ v by omega)
      (show (0:ℤ) ≤ q by simp), show (l.val:ℤ) < q by exact_mod_cast l.isLt]
  · subst v
    have : i.val ≠ l.val := fun he => hn (Fin.ext he)
    omega
  · nlinarith [mul_le_mul_of_nonneg_left (show v+1 ≤ u by omega)
      (show (0:ℤ) ≤ q by simp), show (i.val:ℤ) < q by exact_mod_cast i.isLt]

private theorem residueAtMinimum (hx : IsNormal X.S)
    (hxy : ∀ i, RestrictsFunction ν.ι (x i) (y i))
    (t : X.F) (ht : t ≠ 0) (ho : ord L t = 1)
    (c : Fin q → (Fin n → Fin q) → X.F) (hq : 0 < q)
    (l : Fin q) (u : ℤ)
    (hmin : ∀ i j, c i j ≠ 0 → (q:ℤ)*u + l.val + 1 ≤ orderTerm L i (c i j)) :
    ∃ r : (Fin n → Fin q) → Y.F, (∀ j, RestrictsFunction ν.ι (c l j * t^(-u)) (r j)) ∧
      RestrictsFunction ν.ι (t^(-((q:ℤ)*u + l.val + 1)) * expansion x t c)
        (evaluate y q r) := by
  have := primeDVR hx L
  have hreg (j) : Reg L.val (c l j * t^(-u)) := by
    by_cases h : c l j = 0
    · rw [h, zero_mul]; exact ⟨0,map_zero _⟩
    have h₁ := hmin l j h
    unfold orderTerm at h₁
    have h₂ : u ≤ ord L (c l j) := by
      apply le_of_mul_le_mul_left _ (by exact_mod_cast hq : (0:ℤ) < q)
      omega
    apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
    unfold ord at ho h₂
    rw [Scheme.ord_mul h (zpow_ne_zero _ ht),Scheme.ord_zpow,ho]
    omega
  choose r hr using fun j => restrictOfReg ν (hreg j)
  let m := (q:ℤ)*u + l.val + 1
  have term (i : Fin q) (j : Fin n → Fin q) :
      RestrictsFunction ν.ι (t^(-m) * (c i j ^ q * t ^ (i.val+1)))
        (if i = l then r j ^ q else 0) := by
    by_cases he : i = l
    · subst i
      rw [ite_eq_left rfl]
      have heq : t^(-m) * (c l j ^ q * t ^ (l.val+1)) = (c l j * t^(-u)) ^ q := by
        rw [mul_pow, mul_left_comm, ← zpow_natCast t (l.val+1), ← zpow_add₀ ht,
          ← zpow_natCast (t^(-u)), ← zpow_mul]
        congr 2
        unfold m
        push_cast
        ring
      rw [heq]
      exact restrictPow (hr j) _
    rw [ite_eq_right he]
    by_cases hh : c i j = 0
    · rw [hh, zero_pow hq.ne',zero_mul,mul_zero]
      exact ⟨0, map_zero _, map_zero _⟩
    apply (restrictZeroIff hx ν
      (mul_ne_zero (zpow_ne_zero _ ht) (mul_ne_zero (pow_ne_zero _ hh) (pow_ne_zero _ ht)))).mpr
    have hlt := differentWeight hq i l he u (ord L (c i j)) (hmin i j hh)
    unfold ord at ho hlt ⊢
    rw [Scheme.ord_mul (zpow_ne_zero _ ht) (mul_ne_zero (pow_ne_zero _ hh) (pow_ne_zero _ ht)),
      Scheme.ord_zpow, Scheme.ord_mul (pow_ne_zero _ hh) (pow_ne_zero _ ht),
      Scheme.ord_pow,Scheme.ord_pow,ho]
    unfold m
    omega
  refine ⟨r,hr,?_⟩
  have he := restrictSum (ν := ν) Finset.univ fun i => restrictSum (ν := ν) Finset.univ
    fun j => restrictMul (term i j) (restrictMonomial hxy j Finset.univ)
  simp only [← mul_assoc, ite_mul, zero_mul] at he
  unfold expansion
  simp only [Finset.mul_sum, ← mul_assoc]
  convert he using 1
  rw [Finset.sum_comm]
  simp [evaluate]

private theorem noPole (hx : IsNormal X.S)
    (hxy : ∀ i, RestrictsFunction ν.ι (x i) (y i))
    (t : X.F) (ht : t ≠ 0) (ho : ord L t = 1)
    (c : Fin q → (Fin n → Fin q) → X.F) (hq : 0 < q)
    (hinj : Function.Injective (evaluate y q)) {s : Y.F}
    (hs : RestrictsFunction ν.ι (expansion x t c) s) :
    ∀ i j, c i j ≠ 0 → 0 ≤ orderTerm L i (c i j) := by
  intro i j hc
  let S := Finset.univ.filter (fun z : Fin q × (Fin n → Fin q) => c z.1 z.2 ≠ 0)
  have hm (l b) : (l,b) ∈ S ↔ c l b ≠ 0 := by simp [S]
  obtain ⟨⟨l,b⟩,hl,hmin⟩ := Finset.exists_min_image S (fun z => orderTerm L z.1 (c z.1 z.2))
    ⟨(i,j),(hm _ _).mpr hc⟩
  have hb := (hm l b).mp hl
  apply le_trans _ (hmin (i,j) ((hm _ _).mpr hc))
  let u := ord L (c l b)
  let m := (q:ℤ)*u + l.val + 1
  change 0 ≤ m
  by_contra! hneg
  obtain ⟨r,hr,hval⟩ := residueAtMinimum hx hxy t ht ho c hq l u
    (fun i j h => hmin (i,j) ((hm i j).mpr h))
  have hz : RestrictsFunction ν.ι (t^(-m)) 0 := by
    apply (restrictZeroIff hx ν (zpow_ne_zero _ ht)).mpr
    unfold ord at ho ⊢
    rw [Scheme.ord_zpow,ho,mul_one]
    omega
  have he : evaluate y q r = evaluate y q 0 :=
    (restrictUnique hval (restrictMul hz hs)).trans (by simp [evaluate,zero_pow hq.ne'])
  have h0 : ord L (c l b * t^(-u)) = 0 := by
    unfold ord at ho ⊢
    rw [Scheme.ord_mul hb (zpow_ne_zero _ ht), Scheme.ord_zpow,ho,mul_one]
    exact add_neg_cancel _
  exact (restrictInvOfOrdZero hx (mul_ne_zero hb (zpow_ne_zero _ ht)) h0 (hr b)).1
    (congrFun (hinj he) b)

theorem residue [PerfectField k] [CharP k p] [Fact p.Prime] (hx : IsNormal X.S)
    (K : Frame X (n+1)) (R : Frame Y n) (h : Residue ν K R)
    (e : ℕ) (f g : X.F) (s : Y.F) (hf : RestrictsFunction ν.ι f s)
    (hg : Trace K (p^e) f g) :
    ∃ v, RestrictsFunction ν.ι g v ∧ Trace R (p^e) s v := by
  have hp := (Fact.out : p.Prime)
  have : CharP X.F p := CharP.of_ringHom_of_ne_zero (algebraMap k X.F) p hp.ne_zero
  have : CharP Y.F p := CharP.of_ringHom_of_ne_zero (algebraMap k Y.F) p hp.ne_zero
  obtain ⟨_,t,a,x,b,y,ht,ho,ha,hxy,hK,hR⟩ := h
  have ha0 : a ≠ 0 := fun hz => K.nz (by rw [hK,hz,zero_div,zero_smul])
  have hb0 : b ≠ 0 := fun hz => R.nz (by rw [hR,hz,zero_smul])
  have hao : ord L a = 0 := by
    have hl : 0 ≤ ord L a := by
      have := primeDVR hx L
      apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg a).mp
      rw [← ν.generic]
      obtain ⟨w,hw,_⟩ := ha
      exact ⟨w,hw⟩
    have hn : ¬1 ≤ ord L a := fun h' =>
      hb0 (restrictUnique ha ((restrictZeroIff hx ν ha0).mpr h'))
    omega
  obtain ⟨d,hd⟩ := (fullCoordinates (p := p) K _ _ hK e).2 (a/t*f)
  let q := p^e
  have hq : 0 < q := pow_pos hp.pos e
  let j : Fin q := ⟨q-1,by omega⟩
  have hj : j.val+1 = q := Nat.sub_add_cancel hq
  let c := fun i u => d (Fin.cons i u)
  have hres : RestrictsFunction ν.ι (expansion x t c) (b*s) := by
    unfold c
    rw [← expand,hd,← mul_assoc,mul_div_cancel₀ _ ht]
    exact restrictMul ha hf
  have hnonneg := noPole hx hxy t ht ho c hq (fullCoordinates (p := p) R y b hR e).1 hres
  have h0 : (q:ℤ)*(-1) + j.val + 1 = 0 := by omega
  obtain ⟨r,hr,he⟩ := residueAtMinimum hx hxy t ht ho c hq j (-1)
    (by rw [h0]; exact hnonneg)
  rw [h0,neg_zero,zpow_zero,one_mul] at he
  let J := fun _ : Fin n => j
  let J' := fun _ : Fin (n+1) => j
  have hJ : Fin.cons j J = J' := by funext l; cases l using Fin.cases <;> simp [J,J']
  have hga : a/t*g = d J' := by
    have h' : Trace K (p^e) f (d J' / (a/t)) := ⟨_,_,d,j,hj,hK,hd.symm,
      mul_div_cancel₀ _ (div_ne_zero ha0 ht)⟩
    rw [traceUniquePower K e hg h',mul_div_cancel₀ _ (div_ne_zero ha0 ht)]
  have hcoef := hr J
  unfold c at hcoef
  rw [hJ,neg_neg,zpow_one,← hga, mul_right_comm, div_mul_cancel₀ _ ht] at hcoef
  refine ⟨r J * b⁻¹, ?_, y,b,r,j,hj,hR,restrictUnique hres he,?_⟩
  · have hmul := restrictMul hcoef (restrictInvOfOrdZero hx ha0 hao ha).2
    rwa [mul_right_comm, mul_inv_cancel₀ ha0,one_mul] at hmul
  · rw [mul_left_comm,mul_inv_cancel₀ hb0,mul_one]

end BCHM.Comparison.Frobenius
end
