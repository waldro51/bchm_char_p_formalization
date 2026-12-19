module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Tactic.Ring

universe u v

/-!
# Monomial nonmembership after integral extension in characteristic p

The functional is the denominator-clearing argument used in Session 3
for graded retractions. For a single monomial relation, applying Frobenius
before the functional suffices. No homogeneous splitting is needed.
-/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical

namespace BCHM.Foundations.Projection
section
variable (A B : Type u) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]

/-- Project onto the ground field and clear one denominator for all the
generators of the finite module. -/
private theorem finiteFunctional [Module.Finite A B]
    (hinj : Function.Injective (algebraMap A B)) :
    ∃ ψ : B →ₗ[A] A, ψ 1 ≠ 0 := by
  let i := algebraMap A (FractionRing A)
  let j := algebraMap B (FractionRing B)
  have hi : Function.Injective i := IsFractionRing.injective _ _
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have hij : Function.Injective (j.comp (algebraMap A B)) := hj.comp hinj
  let ι : FractionRing A →+* FractionRing B := IsFractionRing.lift hij
  let : Algebra (FractionRing A) (FractionRing B) := ι.toAlgebra
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one (FractionRing A)
    (one_ne_zero : (1 : FractionRing B) ≠ 0)
  let f : B →ₗ[A] FractionRing A := {
    toFun b := φ (j b)
    map_add' b c := by rw [map_add, map_add]
    map_smul' a b := by
      have he : j (algebraMap A B a) = ι (i a) :=
        (IsFractionRing.lift_algebraMap hij a).symm
      have hm : j (a • b) = i a • j b := by
        rw [Algebra.smul_def, map_mul, he, Algebra.smul_def]
        rfl
      rw [hm, map_smul]
      exact (Algebra.smul_def _ _).symm }
  obtain ⟨S,hS⟩ := Module.Finite.fg_top (R := A) (M := B)
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) S f
  let F : B →ₗ[A] FractionRing A := d.val • f
  have hf (b : B) : ∃ a, i a = F b := by
    have hb : b ∈ Submodule.span A (S : Set B) := hS.symm ▸ Submodule.mem_top
    change IsLocalization.IsInteger A (F b)
    induction hb using Submodule.span_induction with
    | mem x hx => exact hd x hx
    | zero => rw [map_zero]; exact IsLocalization.isInteger_zero
    | add x y _ _ hx hy => rw [map_add]; exact IsLocalization.isInteger_add hx hy
    | smul a x _ hx => rw [map_smul]; exact IsLocalization.isInteger_smul hx
  choose g hg using hf
  let ψ : B →ₗ[A] A := {
    toFun := g
    map_add' x y := hi (by rw [hg, map_add, map_add, hg, hg])
    map_smul' a x := hi (by
      change i (g (a • x)) = i (a * g x)
      rw [hg, map_smul, map_mul, hg, Algebra.smul_def]) }
  refine ⟨ψ, fun he => ?_⟩
  have h : i 0 = i d.val := by
    change g 1 = 0 at he
    rw [← he, hg]
    change d.val • φ (j 1) = _
    rw [map_one, hφ, Algebra.smul_def, mul_one]
  exact nonZeroDivisors.ne_zero d.property (hi h).symm

end

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

/-- The product of the Nth powers does not belong to the ideal of the
(N+1)st powers, even allowing integral multipliers. -/
theorem monomial_nonmembership (p : ℕ) [Fact p.Prime] [CharP L p]
    {σ : Type} [Fintype σ] (x : σ → L) (hx : AlgebraicIndependent k x)
    (g : σ → L) (hg : ∀ i, IsIntegral (Algebra.adjoin k (Set.range x)) (g i)) (N : ℕ) :
    (∏ i, x i ^ N) ≠ ∑ i, x i ^ (N+1) * g i := by
  intro he
  let A := MvPolynomial σ k
  let ι : A →+* L := (aeval x).toRingHom
  let : Algebra A L := ι.toAlgebra
  have hi : Function.Injective (algebraMap A L) :=
    algebraicIndependent_iff_injective_aeval.mp hx
  have hm (i : σ) : algebraMap A L (X i) = x i := aeval_X x i
  let B := Algebra.adjoin A (Set.range g)
  have hfin : Module.Finite A B := by
    refine Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) ?_
    rintro _ ⟨i,rfl⟩
    exact (hx.aevalEquiv.toRingEquiv.isIntegral_iff rfl _).mpr (hg i)
  have hinj : Function.Injective (algebraMap A B) := fun _ _ h =>
    hi (congrArg (fun z : B => (z:L)) h)
  obtain ⟨ψ,hψ⟩ := finiteFunctional A B hinj
  obtain ⟨m,hcoeff⟩ := exists_coeff_ne_zero hψ
  obtain ⟨e,he'⟩ := pow_unbounded_of_one_lt (Finset.univ.sup m) (Fact.out : p.Prime).one_lt
  let q := p^e
  have hmq (i : σ) : m i < q := (Finset.le_sup (f := m) (Finset.mem_univ i)).trans_lt he'
  have hf := congrArg (iterateFrobenius L p e) he
  rw [map_sum,map_prod] at hf
  simp only [map_pow,map_mul] at hf
  simp only [iterateFrobenius_def,← pow_mul] at hf
  let b : σ → B := fun i => ⟨g i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have eq : (∏ i, (X i : A) ^ (q*N)) • (1:B) = ∑ i, (X i : A) ^ (q*(N+1)) • b i ^ q := by
    apply Subtype.ext
    change B.val ((∏ i, (X i : A)^(q*N)) • (1:B)) =
      B.val (∑ i, (X i : A)^(q*(N+1)) • b i ^ q)
    have hc (t : A) (y : B) : B.val (t • y) = algebraMap A L t * B.val y := by
      rw [map_smul,Algebra.smul_def]
    simp only [map_sum,hc,map_one,map_prod,map_pow,hm,mul_one]
    exact hf
  have h := congrArg ψ eq
  simp only [map_smul,smul_eq_mul] at h
  rw [map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  let d : σ →₀ ℕ := Finsupp.indicator Finset.univ (fun (_ : σ) _ => q*N)
  have t := congrArg (fun f : MvPolynomial σ k => f.coeff (d+m)) h
  rw [prod_X_pow (fun _ => q*N),coeff_monomial_mul,one_mul,coeff_sum] at t
  apply hcoeff
  rw [t]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [X_pow_eq_monomial,coeff_monomial_mul',ite_eq_right]
  intro hle
  have hi := hle i
  simp [d,Finsupp.indicator_apply,Nat.mul_add] at hi
  exact (hmq i).not_ge hi

end
end BCHM.Foundations.Projection
end

/-!
# Elimination in a matrix of indeterminate linear forms

On a chart where one generator is 1, setting the forms to zero eliminates
one variable in each row. If the number of rows exceeds the transcendence
degree there is a nonzero relation over the ground field. We keep track of
the ring of coefficients of the resulting Bézout identity.
-/
@[expose] public noncomputable section
open MvPolynomial Finset Algebra
open scoped Classical

namespace BCHM.Foundations.Projection
variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
  {σ : Type} [Fintype σ] {n : ℕ}

def row (a : σ → R) (i : Fin n) : MvPolynomial (Fin n × σ) R :=
  ∑ j : σ, X (i,j) * C (a j)

theorem elimination (a : σ → R) (j : σ) (hj : a j = 1)
    (hd : trdeg k R < (n : Cardinal.{u})) :
    ∃ p : MvPolynomial (Fin n × σ) k, p ≠ 0 ∧
      MvPolynomial.map (algebraMap k R) p ∈ Ideal.span (Set.range (row (n := n) a)) := by
  let τ := Fin n × {x : σ // x ≠ j}
  let E := MvPolynomial τ R
  let F := MvPolynomial (Fin n × σ) R
  let t (i : Fin n) (x : σ) : E :=
    if h : x = j then 0 else X (i,⟨x,h⟩)
  let y (b : Fin n × σ) : E :=
    t b.1 b.2 - if b.2 = j then ∑ l, t b.1 l * C (a l) else 0
  let φ := aeval (R := k) y
  have hφ : ¬ Function.Injective φ := by
    intro h
    have hle := trdeg_le_of_injective φ h
    rw [MvPolynomial.trdeg_of_isDomain,← trdeg_add_eq k R (A := E)] at hle
    have hcard : Fintype.card σ = Fintype.card {x : σ // x ≠ j} + 1 := by
      rw [show Fintype.card {x : σ // x ≠ j} = Fintype.card σ - 1 by
        simpa only [ne_eq,Fintype.card_subtype_eq] using Fintype.card_subtype_compl (· = j)]
      have : Nonempty σ := ⟨j⟩
      exact (Nat.sub_add_cancel Fintype.card_pos).symm
    have hrel : Fintype.card (Fin n × σ) = n + Fintype.card τ := by
      simp only [τ,Fintype.card_prod,Fintype.card_fin]
      rw [hcard, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have hlt : trdeg k R + (Fintype.card τ : Cardinal.{u}) <
        (n : Cardinal.{u}) + Fintype.card τ := by
      exact (Cardinal.add_lt_add_iff_of_right_lt_aleph0 Cardinal.natCast_lt_aleph0).mpr hd
    apply hlt.not_ge
    simpa only [E,MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fintype,
      Cardinal.lift_add,Cardinal.lift_natCast,hrel,Nat.cast_add] using hle
  rw [injective_iff_map_eq_zero] at hφ
  push Not at hφ
  obtain ⟨p,hp,hne⟩ := hφ
  let ρ : E →ₐ[R] F := rename fun b : τ => (b.1,b.2.val)
  let I := Ideal.span (Set.range (row (n := n) a))
  have hρ (i : Fin n) (l : σ) :
      ρ (t i l) = if l = j then 0 else X (i,l) := by
    by_cases h : l = j
    · simp [t,h]
    · simp only [t,dite_eq_right h,ite_eq_right h]
      exact rename_X (fun b : τ => (b.1,b.2.val)) (i,⟨l,h⟩)
  have hrow (i : Fin n) :
      X (i,j) + ρ (∑ l, t i l * C (a l)) = row a i := by
    rw [map_sum,row,← add_sum_erase _ _ (mem_univ j),
      ← add_sum_erase _ (fun l => X (i,l) * C (a l)) (mem_univ j)]
    simp only [map_mul,hρ,hj,ite_true,zero_add,map_one,mul_one]
    congr 1
    refine sum_congr rfl (fun x hx => ?_)
    rw [ite_eq_right (mem_erase.mp hx).1]
    congr 1
    exact rename_C _ _
  let g := (Ideal.Quotient.mkₐ k I).comp (ρ.restrictScalars k)
  let f := (Ideal.Quotient.mkₐ k I).comp
    (mapAlgHom (σ := Fin n × σ) (Algebra.ofId k R))
  have heq : f = g.comp φ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,l⟩
    change Ideal.Quotient.mk I (MvPolynomial.map (algebraMap k R) (X (i,l))) =
      Ideal.Quotient.mk I (ρ (φ (X (i,l))))
    rw [map_X,show φ (X (i,l)) = y (i,l) from aeval_X _ _]
    apply Ideal.Quotient.eq.mpr
    by_cases h : l = j
    · subst l
      simpa only [y,ite_true,map_sub,hρ,zero_sub,sub_neg_eq_add,hrow]
        using (show row a i ∈ I from Ideal.subset_span (Set.mem_range_self i))
    simp [y,h,hρ]
  refine ⟨p,hne,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change f p = 0
  rw [heq,AlgHom.comp_apply,hp,map_zero]

section Uniform
variable {F : Type u} [Field F] [Algebra k F]

def coefficients (k : Type u) [Field k] [Algebra k F] (a : σ → F) (j : σ) :
    Subalgebra k F := Algebra.adjoin k (Set.range fun l => a l / a j)

def ratio (k : Type u) [Field k] [Algebra k F] (a : σ → F) (j l : σ) :
    coefficients k a j :=
  ⟨a l / a j,Algebra.subset_adjoin (Set.mem_range_self l)⟩

theorem uniform_elimination (a : σ → F) (ha : ∀ j, a j ≠ 0)
    (hd : trdeg k F < (n : Cardinal.{u})) :
    ∃ p : MvPolynomial (Fin n × σ) k, p ≠ 0 ∧
      ∀ j, ∃ c : Fin n → MvPolynomial (Fin n × σ) (coefficients k a j),
        (∑ i, c i * row (ratio k a j) i) =
          MvPolynomial.map (algebraMap k (coefficients k a j)) p := by
  have h (j : σ) := elimination (k := k) (n := n) (ratio k a j) j
    (Subtype.ext (div_self (ha j)))
    ((trdeg_le_of_injective (coefficients k a j).val
      (fun _ _ h => Subtype.ext h)).trans_lt hd)
  choose p hp hm using h
  refine ⟨∏ j, p j, Finset.prod_ne_zero_iff.mpr (fun i _ => hp i),fun j => ?_⟩
  rw [← Finset.mul_prod_erase _ p (Finset.mem_univ j),map_mul]
  exact Ideal.mem_span_range_iff_exists_fun.mp (Ideal.mul_mem_right _ _ (hm j))

end Uniform

end BCHM.Foundations.Projection
end

/-!
# Determinants and top Čech cohomology

Changing generators in a Koszul fraction multiplies its numerator by a
determinant. After one transition the choice of change-of-generators matrix
is immaterial. The other identities express this computation on a Čech cover.
-/
@[expose] public noncomputable section
open Matrix Finset
open scoped Classical

namespace BCHM.Foundations.Projection
variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] [DecidableEq ι]

def powers (q : ι → R) (m : ℕ) := Ideal.span (Set.range fun i => q i ^ m)

theorem det_transition (q : ι → R) (m : ℕ) (M : Matrix ι ι R)
    (hm : M *ᵥ q = fun j => q j ^ (m+1))
    (hd : M.det ∈ powers q (m+1)) :
    (∏ i, q i ^ (m+1)) ∈ powers q (m+2) := by
  let A := diagonal fun i => q i ^ m
  let B := M - A
  let C : Finset ι → Matrix ι ι R := fun s => Matrix.of (s.piecewise (fun i => B i) (fun i => A i))
  let f := (detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R).toMultilinearMap
  have hexp : M.det = ∑ s : Finset ι, (C s).det := by
    have e : M = B+A := (sub_add_cancel _ _).symm
    rw [e]
    exact f.map_add_univ (fun i => B i) (fun i => A i)
  have hzero : (C ∅).det = ∏ j, q j ^ m := by
    have e : C ∅ = A := by ext; simp [C]
    rw [e]; exact det_diagonal
  have hh : (∏ i, q i) * M.det ∈ powers q (m+2) := by
    obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hd
    rw [← hc, mul_sum]
    apply Submodule.sum_mem
    intro j _
    rw [← mul_prod_erase _ _ (mem_univ j)]
    have eq : q j * (∏ l ∈ univ.erase j, q l) * (c j * q j ^ (m + 1)) =
        ((∏ l ∈ univ.erase j, q l) * c j) * q j ^ (m+2) := by ring
    rw [eq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j))
  rw [hexp, ← add_sum_erase _ _ (mem_univ ∅),mul_add,hzero,← prod_mul_distrib] at hh
  simp only [← pow_succ'] at hh
  refine (add_mem_cancel_right ?_).mp hh
  rw [mul_sum]
  apply Submodule.sum_mem
  intro s hs
  obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp (mem_erase.mp hs).1
  let t := fun j => if j ∈ s then (0 : R) else q j ^ (m+1)
  have hta (j) : (A *ᵥ q) j = q j ^ (m+1) := by rw [pow_succ]; exact mulVec_diagonal _ _ _
  have htb : B *ᵥ q = 0 := by
    rw [show B = M - A from rfl,sub_mulVec,hm,funext hta,sub_self]
  have htc : C s *ᵥ q = t := by
    ext j
    change (s.piecewise (fun i => B i) (fun i => A i) j) ⬝ᵥ q = _
    by_cases hj : j ∈ s
    · rw [piecewise_eq_of_mem _ _ _ hj,show t j = 0 by simp [t,hj]]
      exact congrFun htb j
    rw [piecewise_eq_of_notMem _ _ _ hj,show t j = q j ^ (m+1) by simp [t,hj]]
    exact hta j
  have hmi : (C s).det * q i = ∑ j, (C s).adjugate i j * t j := by
    rw [← htc]
    change _ = ((C s).adjugate *ᵥ C s *ᵥ q) i
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
    rfl
  rw [← mul_prod_erase _ _ (mem_univ i),mul_right_comm,mul_comm (q i),hmi,sum_mul]
  apply Submodule.sum_mem
  intro j hj
  by_cases heq : j ∈ s
  · simp [t,heq]
  have hj' := mem_erase.mpr ⟨show j ≠ i from fun h => heq (h.symm ▸ hi),hj⟩
  rw [show t j = q j ^ (m+1) by simp [t,heq],← mul_prod_erase _ _ hj',← mul_assoc,
    mul_assoc ((C s).adjugate i j),← pow_succ]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j)))

variable {σ : Type*} {n : ℕ}

theorem cocycle [IsDomain R] (A : σ → Fin n → R)
    (q : Fin n → R) (p : R) (hp : p ≠ 0)
    (ha : ∀ j, A j ⬝ᵥ q = p) (g : Fin (n+1) → σ) :
    ∑ i : Fin (n+1), (-1 : R) ^ i.val *
      (Matrix.of (A ∘ g ∘ i.succAbove)).det = 0 := by
  let B : Matrix (Fin (n+1)) (Fin (n+1)) R :=
    Matrix.of fun i => Fin.cons p (A (g i))
  let v : Fin (n+1) → R := Fin.cons (-1) q
  have h : B *ᵥ v = 0 := by
    ext i
    change (∑ j, B i j * v j) = 0
    rw [Fin.sum_univ_succ]
    simp only [B,v,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,mul_neg_one]
    exact neg_add_eq_zero.mpr (ha (g i)).symm
  have hb := det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors h
    (i := (0 : Fin (n+1))) (mem_nonZeroDivisors_of_ne_zero (by simp [v]))
  apply mul_left_cancel₀ hp
  rw [mul_zero,← hb,det_succ_column_zero,mul_sum]
  apply sum_congr rfl
  intro i _
  have e : B.submatrix i.succAbove Fin.succ = Matrix.of (A ∘ g ∘ i.succAbove) := by
    ext j k
    simp [B]
  rw [e,show B i 0 = p by simp [B]]
  ring

theorem contract [Fintype σ] (A : σ → Fin n → R)
    (w : Fin n → σ → R) :
    (Matrix.of fun i => ∑ j, w i j • A j).det =
      ∑ a : Fin n → σ, (∏ i, w i (a i)) * (Matrix.of (A ∘ a)).det := by
  let f := (detRowAlternating : (Fin n → R) [⋀^(Fin n)]→ₗ[R] R).toMultilinearMap
  refine (f.map_sum (α := fun _ => σ) (fun i j => w i j • A j)).trans ?_
  refine sum_congr rfl (fun a _ => ?_)
  simpa only [smul_eq_mul,RingHom.id_apply] using!
    f.map_smul_univ (fun i => w i (a i)) (A ∘ a)

theorem contract_face [Fintype σ] (b : (Fin n → σ) → R)
    (w : Fin (n+1) → σ → R) (i : Fin (n+1)) :
    ∑ a : Fin (n+1) → σ, (∏ j, w j (a j)) * b (a ∘ i.succAbove) =
      (∑ j, w i j) * ∑ a : Fin n → σ,
        (∏ l, w (i.succAbove l) (a l)) * b a := by
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => σ) i),Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl (fun a _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun t _ => ?_)
  let A := i.insertNth (α := fun _ => σ) a t
  have ha : A ∘ i.succAbove = t := funext fun j => Fin.insertNth_apply_succAbove (α := fun _ => σ) i a t j
  change (∏ j, w j (A j)) * b (A ∘ i.succAbove) = _
  rw [ha,Fin.prod_univ_succAbove _ i]
  simp [A,mul_assoc]

/-- If a determinant cocycle is exact, contracting the primitive with
weights clearing its poles gives a monomial membership relation. -/
theorem membership_of_boundary [Fintype σ] (S : Subring R)
    (A : σ → Fin (n+1) → R) (q : Fin (n+1) → R)
    (hq : ∀ i, q i ∈ S) (ha : ∀ j, A j ⬝ᵥ q = 1)
    (b : (Fin n → σ) → R)
    (hb : ∀ a : Fin (n+1) → σ, (Matrix.of (A ∘ a)).det =
      ∑ i : Fin (n+1), (-1 : R)^i.val * b (a ∘ i.succAbove))
    (m : ℕ) (w : Fin (n+1) → σ → R)
    (hw : ∀ i, ∑ j, w i j = q i ^ (m+1))
    (hA : ∀ i j k, w i j * A j k ∈ S)
    (hB : ∀ i : Fin (n+1), ∀ a : Fin n → σ,
      (∏ l, w (i.succAbove l) (a l)) * b a ∈ S) :
    ∃ c : Fin (n+1) → R, (∀ i, c i ∈ S) ∧
      (∏ i, q i ^ (m+1)) = ∑ i, q i ^ (m+2) * c i := by
  let Q : Fin (n+1) → S := fun i => ⟨q i,hq i⟩
  let D : Matrix (Fin (n+1)) (Fin (n+1)) R := Matrix.of fun i => ∑ j, w i j • A j
  have hd (i k) : D i k ∈ S := by
    simp only [D,Matrix.of_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact S.sum_mem fun j _ => hA i j k
  let M : Matrix (Fin (n+1)) (Fin (n+1)) S := Matrix.of fun i k => ⟨D i k,hd i k⟩
  have hm : M *ᵥ Q = fun j => Q j ^ (m+1) := by
    ext i
    change S.subtype (∑ j, M i j * Q j) = S.subtype (Q i ^ (m+1))
    rw [map_sum,map_pow]
    simp only [map_mul]
    change (∑ j, w i j • A j) ⬝ᵥ q = _
    rw [sum_dotProduct]
    simp only [smul_dotProduct,ha,smul_eq_mul,mul_one]
    exact hw i
  let c : Fin (n+1) → R := fun i => ∑ a : Fin n → σ,
    (∏ l, w (i.succAbove l) (a l)) * b a
  have hc (i) : c i ∈ S := S.sum_mem fun a _ => hB i a
  have hdet : D.det = ∑ i : Fin (n+1), ((-1 : R)^i.val * c i) * q i ^ (m+1) := by
    change (Matrix.of fun i => ∑ j, w i j • A j).det = _
    rw [contract]
    simp_rw [hb,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [mul_left_comm _ ((-1 : R)^i.val),← mul_sum]
    rw [contract_face b w i,hw]
    change _ * (_ * c i) = _
    ring
  have hs : M.det ∈ powers Q (m+1) := by
    refine Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun i =>
      ⟨(-1 : R)^i.val * c i, S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) (hc i)⟩,?_⟩
    apply Subtype.ext
    change S.subtype _ = S.subtype M.det
    rw [map_sum,S.subtype.map_det]
    simp only [map_mul,map_pow]
    exact hdet.symm
  obtain ⟨d,hh⟩ := Ideal.mem_span_range_iff_exists_fun.mp (det_transition Q m M hm hs)
  refine ⟨fun i => d i,fun i => (d i).property,?_⟩
  have he := congrArg S.subtype hh
  simp only [map_prod,map_sum,map_mul,map_pow] at he
  exact he.symm.trans (sum_congr rfl fun i _ => mul_comm _ _)

end BCHM.Foundations.Projection
end
