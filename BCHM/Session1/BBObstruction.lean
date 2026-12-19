module

public import BCHM.Session1.BBGeneration
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Nakayama
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

/-! Cotangent functionals on a finite order infinitesimal neighborhood. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
universe u
namespace BCHM.BB
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {σ : Type}

private theorem finiteOrder {S : Type u} [CommRing S] [Algebra k S] [IsNoetherianRing S]
    (I m : Ideal S) (hI : I ≤ m) (μ : S →ₗ[k] k) (hm : ∀ a ∈ m * I, μ a = 0) :
    ∃ (H J : Ideal S) (ν : S →ₗ[k] k) (d : ℕ),
      I ≤ H ∧ H ≤ m ∧ m ^ (d+1) ≤ J ∧ m * H ≤ J ∧ J ≤ H ∧
      (∀ a ∈ J, ν a = 0) ∧ ∀ a ∈ I, ν a = μ a := by
  obtain ⟨d,hd⟩ := m.exists_pow_inf_eq_pow_smul (I : Submodule S S)
  let K := m^(d+1)
  let H := I ⊔ K
  let J := m*I ⊔ K
  have hK : m^(d+1) ⊓ I ≤ m*I := by
    have h := hd (d+1) (by omega)
    change (m^(d+1) * ⊤ ⊓ I) = m^(d+1-d) * (m^d * ⊤ ⊓ I) at h
    simp only [Ideal.mul_top,Nat.add_sub_cancel_left,pow_one] at h
    rw [h]
    exact Ideal.mul_mono le_rfl inf_le_right
  have h₀ (a : S) (ha : a ∈ I) (hJ : a ∈ J) : μ a = 0 := by
    obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp hJ
    have hc' : c ∈ I := (I.add_mem_iff_right (Ideal.mul_le_right hb)).mp ha
    exact hm _ (add_mem hb (hK ⟨hc,hc'⟩))
  let V := J.restrictScalars k
  let W := I.restrictScalars k
  let L := W.map V.mkQ
  have rep (x : L) : ∃ a ∈ I, V.mkQ a = x.val := x.property
  choose a ha ha' using rep
  have hrep (x : L) (b : S) (hb : b ∈ I) (he : V.mkQ b = x.val) : μ (a x) = μ b := by
    rw [← sub_eq_zero,← map_sub]
    exact h₀ _ (I.sub_mem (ha x) hb) ((Submodule.Quotient.eq V).mp ((ha' x).trans he.symm))
  let f : L →ₗ[k] k := {
    toFun := fun x => μ (a x)
    map_add' := fun x y => (hrep _ _ (I.add_mem (ha x) (ha y))
      (by rw [map_add,ha',ha'];rfl)).trans (map_add μ _ _)
    map_smul' := fun t x => (hrep _ _ (W.smul_mem t (ha x))
      (by rw [map_smul,ha'];rfl)).trans (map_smul μ _ _) }
  obtain ⟨g,hg⟩ := f.exists_extend
  refine ⟨H,J,g.comp V.mkQ,d,le_sup_left,sup_le hI (Ideal.pow_le_self (by omega)),
    le_sup_right,?_,sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right,?_,?_⟩
  · unfold H
    rw [Ideal.mul_sup]
    exact sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right)
  · intro b hb
    rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero V).mpr hb,map_zero]
  intro b hb
  let x : L := ⟨V.mkQ b,⟨b,hb,rfl⟩⟩
  change (g.comp L.subtype) x = _
  rw [hg]
  exact hrep x b hb rfl

def coeffProject (ν : F →ₗ[k] k) (p : MvPolynomial σ F) : MvPolynomial σ k :=
  ∑ e ∈ p.support, monomial e (ν (p.coeff e))

@[simp]
theorem projectCoeff (ν : F →ₗ[k] k) (p : MvPolynomial σ F) (i) :
    (coeffProject ν p).coeff i = ν (p.coeff i) := by
  simp only [coeffProject,coeff_sum,coeff_monomial,Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  rw [notMem_support_iff.mp hi,map_zero]

@[simp]
private theorem projectAdd (ν : F →ₗ[k] k) (p q : MvPolynomial σ F) :
    coeffProject ν (p+q) = coeffProject ν p + coeffProject ν q := by
  ext; simp

@[simp]
private theorem projectSub (ν : F →ₗ[k] k) (p q : MvPolynomial σ F) :
    coeffProject ν (p-q) = coeffProject ν p - coeffProject ν q := by
  ext; simp

private theorem projectConstant (ν : F →ₗ[k] k) (b : F) (p : MvPolynomial σ F) :
    coeffProject ν (C b * p) = coeffProject (ν.comp (LinearMap.mulLeft k b)) p := by
  ext; simp [coeff_C_mul]

private theorem projectScalar (ν : F →ₗ[k] k) (b : k) (p : MvPolynomial σ F) :
    coeffProject ν (C (algebraMap k F b) * p) = C b * coeffProject ν p := by
  ext; simp [coeff_C_mul,← Algebra.smul_def]

private theorem projectX (ν : F →ₗ[k] k) (i : σ) (p : MvPolynomial σ F) :
    coeffProject ν (X i * p) = X i * coeffProject ν p := by
  ext; simp only [projectCoeff,coeff_X_mul']; split <;> simp

def scalarIdeal (I : Ideal (MvPolynomial σ k)) : Ideal (MvPolynomial σ F) where
  carrier := {p | ∀ ν : F →ₗ[k] k, coeffProject ν p ∈ I}
  zero_mem' := fun ν => by simp [coeffProject]
  add_mem' := fun hp hq ν => by rw [projectAdd]; exact I.add_mem (hp _) (hq _)
  smul_mem' := by
    intro p q hq ν
    rw [smul_eq_mul]
    induction p using MvPolynomial.induction_on generalizing ν with
    | C b => rw [projectConstant];exact hq _
    | add p q hp hq =>
      rw [add_mul,projectAdd];exact I.add_mem (hp _) (hq _)
    | mul_X p i hp =>
      rw [mul_comm p,mul_assoc,projectX];exact I.mul_mem_left _ (hp _)

def coeffFunctional (μ : MvPolynomial σ k →ₗ[k] k) (p : MvPolynomial σ F) : F :=
  ∑ e ∈ p.support, μ (monomial e 1) • p.coeff e

theorem applyCoeffFunctional (μ : MvPolynomial σ k →ₗ[k] k) (p : MvPolynomial σ F)
    (ν : F →ₗ[k] k) : ν (coeffFunctional μ p) = μ (coeffProject ν p) := by
  unfold coeffFunctional coeffProject
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro e _
  have hmono (c : k) : (monomial e c : MvPolynomial σ k) = c • monomial e 1 := by
    rw [smul_monomial,smul_eq_mul,mul_one]
  rw [hmono (ν (p.coeff e)),map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]


private theorem scalarMono {I J : Ideal (MvPolynomial σ k)} (h : I ≤ J) :
    scalarIdeal (F := F) I ≤ scalarIdeal J := fun _ hp ν => h (hp ν)

private theorem scalarMulAt (z : σ → k) (I : Ideal (MvPolynomial σ k)) :
    RingHom.ker (eval (algebraMap k F ∘ z)) * scalarIdeal I ≤
      scalarIdeal (RingHom.ker (eval z) * I) := by
  let f := eval (algebraMap k F ∘ z)
  let J := RingHom.ker (eval z) * I
  have hx (i : σ) {q : MvPolynomial σ F} (hq : q ∈ scalarIdeal I) :
      (X i - C (algebraMap k F (z i))) * q ∈ scalarIdeal J := by
    intro ν
    rw [sub_mul,projectSub,projectX,projectScalar,← sub_mul]
    exact Ideal.mul_mem_mul (by simp [RingHom.mem_ker]) (hq ν)
  have hh (p : MvPolynomial σ F) {q : MvPolynomial σ F} (hq : q ∈ scalarIdeal I) :
      (p-C (f p))*q ∈ scalarIdeal J := by
    induction p using MvPolynomial.induction_on with
    | C b => simp [f]
    | add p s hp hs =>
      rw [map_add,map_add,add_sub_add_comm,add_mul]
      exact add_mem hp hs
    | mul_X p i hp =>
      have h : (p*X i-C (f (p*X i)))*q =
          X i * ((p-C (f p))*q) + C (f p) * ((X i-C (algebraMap k F (z i)))*q) := by
        rw [map_mul,map_mul,show f (X i) = _ from eval_X _,Function.comp_apply]
        ring
      rw [h]
      exact add_mem (Ideal.mul_mem_left _ _ hp) (Ideal.mul_mem_left _ _ (hx _ hq))
  refine Ideal.mul_le.mpr fun p hp q hq => ?_
  have h := hh p hq
  rw [show f p = 0 from RingHom.mem_ker.mp hp,map_zero,sub_zero] at h
  exact h

private theorem scalarPowAt (z : σ → k) (n : ℕ) :
    RingHom.ker (eval (algebraMap k F ∘ z)) ^ n ≤
      scalarIdeal (RingHom.ker (eval z)^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,Ideal.one_eq_top,Ideal.one_eq_top]
    exact fun _ _ _ => trivial
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact (Ideal.mul_mono le_rfl ih).trans (scalarMulAt _ _)

private theorem scalarKer (z : σ → k) :
    scalarIdeal (RingHom.ker (eval z)) ≤ RingHom.ker (eval (algebraMap k F ∘ z)) := by
  intro p hp
  apply RingHom.mem_ker.mpr
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro ν
  refine Eq.trans ?_ (RingHom.mem_ker.mp (hp ν))
  rw [eval_eq,map_sum,coeffProject,map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [eval_monomial,mul_comm,mul_comm (ν _)]
  simp only [Finsupp.prod,Function.comp_apply,← map_pow,← map_prod,
    ← Algebra.smul_def,map_smul,smul_eq_mul]

private theorem coeffAdd (μ : MvPolynomial σ k →ₗ[k] k) (p q : MvPolynomial σ F) :
    coeffFunctional μ (p+q) = coeffFunctional μ p + coeffFunctional μ q := by
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro ν
  rw [map_sub,map_add,applyCoeffFunctional,applyCoeffFunctional,applyCoeffFunctional,
    projectAdd,map_add,sub_self]

private theorem coeffScalar (μ : MvPolynomial σ k →ₗ[k] k) (p : MvPolynomial σ F) (a : F) :
    coeffFunctional μ (C a * p) = a * coeffFunctional μ p := by
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro ν
  rw [map_sub,applyCoeffFunctional,projectConstant,← applyCoeffFunctional]
  exact sub_self _

private theorem coeffAgree (I : Ideal (MvPolynomial σ k)) {μ ν : MvPolynomial σ k →ₗ[k] k}
    (hμ : ∀ a ∈ I, μ a = ν a) {p : MvPolynomial σ F} (hp : p ∈ scalarIdeal I) :
    coeffFunctional μ p = coeffFunctional ν p := by
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro u
  rw [map_sub,applyCoeffFunctional,applyCoeffFunctional,hμ _ (hp u),sub_self]

private theorem coeffZero (I : Ideal (MvPolynomial σ k)) {μ : MvPolynomial σ k →ₗ[k] k}
    (hμ : ∀ a ∈ I, μ a = 0) {p : MvPolynomial σ F} (hp : p ∈ scalarIdeal I) :
    coeffFunctional μ p = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro u
  rw [applyCoeffFunctional,hμ _ (hp u)]


variable {A : Type u} [CommRing A]

private theorem coeffIntegral (ι : A →+* F) (α : k →+* A)
    (hι : ι.comp α = algebraMap k F) (μ : MvPolynomial σ k →ₗ[k] k)
    (p : MvPolynomial σ A) :
    coeffFunctional μ (MvPolynomial.map ι p) ∈ Set.range ι := by
  let q := MvPolynomial.map ι p
  refine ⟨∑ e ∈ q.support, α (μ (monomial e 1)) * p.coeff e,?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul,show ι (α (μ (monomial e 1))) = _ from DFunLike.congr_fun hι (μ (monomial e 1)),Algebra.smul_def,coeff_map]

private theorem specializeMap (ι : A →+* F) (α : k →+* A) (hι : ι.comp α = algebraMap k F)
    (z : σ → k) (p : MvPolynomial σ A) :
    ι (eval (α ∘ z) p) = eval (algebraMap k F ∘ z) (MvPolynomial.map ι p) := by
  rw [map_eval,← Function.comp_assoc,show ι ∘ α = _ from congrArg DFunLike.coe hι]

set_option maxHeartbeats 700000 in
theorem obstructionRing [Finite σ] (z : σ → k)
    (I : Ideal (MvPolynomial σ k)) (hi : I ≤ RingHom.ker (eval z))
    (μ : MvPolynomial σ k →ₗ[k] k) (hm : ∀ a ∈ RingHom.ker (eval z) * I, μ a = 0)
    (ι : A →+* F) (α : k →+* A) (hι : ι.comp α = algebraMap k F)
    (hinj : Function.Injective ι) :
    ∃ (B : Type u) (_ : CommRing B) (j : MvPolynomial σ A →+* B) (e : B →+* A)
      (L : Ideal B) (T : B →+ F),
      (∀ p, e (j p) = eval (α ∘ z) p) ∧
      (∀ b, IsUnit (e b) → IsUnit b) ∧ L^2 = ⊥ ∧
      (∀ l ∈ L, e l = 0) ∧
      (∀ l ∈ L, ∀ b, T (b * l) = ι (e b) * T l) ∧
      (∀ b, T b ∈ Set.range ι) ∧
      ∀ p, MvPolynomial.map ι p ∈ scalarIdeal I →
        j p ∈ L ∧ T (j p) = coeffFunctional μ (MvPolynomial.map ι p) := by
  obtain ⟨H,J,ν,d,hI,hH,hpow,hmul,hJ,hν,hμ⟩ := finiteOrder I _ hi μ hm
  let ψ : MvPolynomial σ A →+* MvPolynomial σ F := MvPolynomial.map ι
  let K := (scalarIdeal J).comap ψ
  let M := (scalarIdeal H).comap ψ
  let ρ := eval (α ∘ z)
  let ε := eval (algebraMap k F ∘ z)
  have compat (p) : ι (ρ p) = ε (ψ p) := specializeMap ι α hι z p
  have hk : K ≤ M := Ideal.comap_mono (scalarMono hJ)
  have hM {p} (hp : p ∈ M) : ρ p = 0 := by
    apply hinj
    rw [compat,map_zero]
    exact RingHom.mem_ker.mp ((scalarKer z) (scalarMono hH (show ψ p ∈ _ from hp)))
  have hmul' {p q} (hp : ρ p = 0) (hq : q ∈ M) : p * q ∈ K := by
    have hp' : ψ p ∈ RingHom.ker ε := RingHom.mem_ker.mpr (by rw [← compat,hp,map_zero])
    change ψ (p*q) ∈ scalarIdeal J
    rw [map_mul]
    exact scalarMono hmul (scalarMulAt _ _ (Ideal.mul_mem_mul hp' (show ψ q ∈ _ from hq)))
  let B := MvPolynomial σ A ⧸ K
  let j := Ideal.Quotient.mk K
  let L := M.map j
  let e := Ideal.Quotient.lift K ρ (fun _ hp => hM (hk hp))
  have hj : Function.Surjective j := Ideal.Quotient.mk_surjective
  have he (p) : e (j p) = ρ p := rfl
  have hzero (p) (hp : p ∈ K) : j p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
  have nil {b : B} (hb : e b = 0) : IsNilpotent b := by
    obtain ⟨p,rfl⟩ := hj b
    have hp : ψ p ∈ RingHom.ker ε :=
      RingHom.mem_ker.mpr ((compat p).symm.trans ((congrArg ι hb).trans (map_zero _)))
    refine ⟨d+1,?_⟩
    rw [← map_pow]
    apply hzero
    change ψ (p ^ (d+1)) ∈ scalarIdeal J
    rw [map_pow]
    exact scalarMono hpow (scalarPowAt z _ (Ideal.pow_mem_pow hp _))
  have hu (b) (hb : IsUnit (e b)) : IsUnit b := by
    let c := j (C (e b))
    have hc : IsUnit c := (hb.map C).map j
    have hn : IsNilpotent (b-c) := nil (by rw [map_sub,show e c = _ from eval_C _,sub_self])
    simpa using hn.isUnit_add_left_of_commute hc (Commute.all _ _)
  let t : MvPolynomial σ A →+ F :=
    { toFun := fun p => coeffFunctional ν (ψ p)
      map_add' := fun a b => by rw [map_add,coeffAdd]
      map_zero' := by simp [coeffFunctional] }
  let T : B →+ F := QuotientAddGroup.lift K.toAddSubgroup t (fun p hp =>
    coeffZero J hν (show ψ p ∈ _ from hp))
  have hT (p) : T (j p) = coeffFunctional ν (ψ p) := rfl
  refine ⟨B,inferInstance,j,e,L,T,he,hu,?_,?_,?_,?_,?_⟩
  · rw [sq,eq_bot_iff,Ideal.mul_le]
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := (Ideal.mem_map_iff_of_surjective j hj).mp ha
    obtain ⟨y,hy,rfl⟩ := (Ideal.mem_map_iff_of_surjective j hj).mp hb
    rw [← map_mul,hzero _ (hmul' (hM hx) hy)]
    exact zero_mem _
  · intro l hl
    obtain ⟨p,hp,rfl⟩ := (Ideal.mem_map_iff_of_surjective j hj).mp hl
    exact hM hp
  · intro l hl b
    obtain ⟨p,hp,rfl⟩ := (Ideal.mem_map_iff_of_surjective j hj).mp hl
    obtain ⟨q,rfl⟩ := hj b
    have h : (q - C (ρ q)) * p ∈ K := hmul' (by rw [map_sub,show ρ (C _) = _ from eval_C _,sub_self]) hp
    have ht := hzero _ h
    rw [sub_mul,map_sub,sub_eq_zero,map_mul,map_mul] at ht
    rw [ht,← map_mul,hT,map_mul,hT,he,MvPolynomial.map_C,coeffScalar]
  · intro b
    obtain ⟨p,rfl⟩ := hj b
    exact coeffIntegral ι α hι ν p
  intro p hp
  exact ⟨Ideal.mem_map_of_mem _ (show p ∈ M from scalarMono hI hp),coeffAgree I hμ hp⟩


variable {N : ℕ}

theorem scaleEquation [Algebra k A] {d : ℕ} {f : MvPolynomial (Fin N) k}
    (hf : ∀ e ∈ f.support, e.sum (fun _ a => a) = d)
    (u : A) (y : Fin N → A) :
    aeval (u • y) f = u^d * aeval y f := by
  simp only [aeval_def, eval₂_eq, Pi.smul_apply,smul_eq_mul, Finset.mul_sum, mul_pow,
    Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [show (∑ i ∈ e.support, e i) = d from hf e he, mul_left_comm]

theorem scaleDerivative [Algebra k A] {d : ℕ} {f : MvPolynomial (Fin N) k}
    (hf : ∀ e ∈ f.support, e.sum (fun _ a => a) = d)
    (u : A) (y : Fin N → A) (i : Fin N) :
    aeval (u • y) (pderiv i f) * u = u^d * aeval y (pderiv i f) := by
  simp only [aeval_def,eval₂_eq,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul,mul_pow,
    Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  apply Finset.sum_congr rfl
  intro e he
  have he' : e + Finsupp.single i 1 ∈ f.support := by
    rw [mem_support_iff]
    rw [mem_support_iff,coeff_pderiv] at he
    exact left_ne_zero_of_mul he
  have hh := hf _ he'
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),Finsupp.sum_single_index (by rfl)] at hh
  rw [← hh,pow_succ]
  unfold Finsupp.sum
  ring

theorem transportEval {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (x : Fin N → R) (p : MvPolynomial (Fin N) k) :
    f (aeval x p) = aeval (f ∘ x) p := by
  change f.comp (aeval x) p = _
  rw [show f.comp (aeval x) = aeval (f ∘ x) from by ext; simp]

/-- Apply the linearization at the first tuple, modulo the square-zero
ideal, to a difference of two representatives of the same point. -/
private theorem linearize {B : Type u} [CommRing B] [Algebra k B] (e : B →ₐ[k] F)
    (T : B →+ F) (L : Ideal B) (hz : ∀ a ∈ L, e a = 0)
    (ht : ∀ a ∈ L, ∀ b, T (b*a) = e b * T a)
    (x y : Fin N → B) (hxy : ∀ i, x i-y i ∈ L) (p : MvPolynomial (Fin N) k) :
    T (aeval x p - aeval y p) = ∑ i, aeval (e ∘ x) (pderiv i p) * T (x i - y i) := by
  have h (q : MvPolynomial (Fin N) k) : aeval x q - aeval y q ∈ L := by
    rw [← Ideal.Quotient.eq]
    change Ideal.Quotient.mkₐ k L _ = Ideal.Quotient.mkₐ k L _
    rw [transportEval,transportEval]
    have hh : Ideal.Quotient.mkₐ k L ∘ x = Ideal.Quotient.mkₐ k L ∘ y :=
      funext fun i => Ideal.Quotient.eq.mpr (hxy i)
    rw [hh]
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm,map_add,hp,hq,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_add,map_add,add_mul]
  | mul_X p j hp =>
    have he : e (aeval y p) = aeval (e ∘ x) p := by
      rw [← transportEval]
      exact (sub_eq_zero.mp ((map_sub _ _ _).symm.trans (hz _ (h p)))).symm
    rw [map_mul,map_mul,aeval_X,aeval_X,
      show aeval x p*x j - aeval y p*y j =
        x j*(aeval x p - aeval y p) + aeval y p*(x j-y j) by ring,
      map_add,ht _ (h p),ht _ (hxy j),hp,he]
    simp only [pderiv_mul,map_add,map_mul,aeval_X,Function.comp_apply,add_mul,
      Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      rw [pderiv_X_of_ne (Ne.symm hi),map_zero,mul_zero,zero_mul]
    · simp

theorem smoothCorrection {R B : Type u} [CommRing R] [Algebra k R] [CommRing B] [Algebra k B]
    [Algebra k A] (p : Ideal R) [p.IsPrime] [Algebra.IsSmoothAt k p]
    (w : Fin N → R) (hw : Function.Surjective (aeval (R := k) w))
    (i : Fin N) (hi : w i = 1)
    (g : R →ₐ[k] A) (hg : ∀ s : p.primeCompl, IsUnit (g s))
    (e : B →ₐ[k] A) (he : ∀ b, IsUnit (e b) → IsUnit b)
    (L : Ideal B) (hL : L^2 = ⊥)
    (x : Fin N → B) (hxi : IsUnit (e (x i))) (hx : ∀ j, e (x j) = g (w j) * e (x i))
    (hz : ∀ q : MvPolynomial (Fin N) k, (∃ d, ∀ a ∈ q.support, a.sum (fun _ t => t) = d) →
      aeval w q = 0 → aeval x q ∈ L) :
    ∃ y : Fin N → B, (∀ j, x j - y j ∈ L) ∧
      ∀ q : MvPolynomial (Fin N) k, (∃ d, ∀ a ∈ q.support, a.sum (fun _ t => t) = d) →
        aeval w q = 0 → aeval y q = 0 := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (he _ hxi)
  let y := u • x
  have hy : y i = 1 := (mul_comm u _).trans hu
  let π := Ideal.Quotient.mkₐ k L
  have hk : RingHom.ker (aeval (R := k) w).toRingHom ≤
      RingHom.ker (π.comp (aeval (R := k) y)).toRingHom := by
    intro a ha
    apply RingHom.mem_ker.mpr
    change π (aeval y a) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    obtain ⟨q,d,hq,hh⟩ := homogeneousAt i a
    have he' : aeval w q = 0 := (hh R w hi).trans (RingHom.mem_ker.mp ha)
    rw [← hh B y hy,show y = u • x from rfl,scaleEquation hq]
    exact L.mul_mem_left _ (hz q ⟨d,hq⟩ he')
  let f := AlgHom.liftOfSurjective (aeval w) hw (π.comp (aeval y)) hk
  have hf (a) : f (aeval w a) = π (aeval y a) := AlgHom.liftOfSurjective_apply _ _ _ _ _
  have hv : e ∘ y = g ∘ w := by
    funext j
    change e (u*x j) = _
    rw [map_mul,hx,mul_left_comm,← map_mul,mul_comm u,hu,map_one,mul_one]; rfl
  have hunit (a : p.primeCompl) : IsUnit (f a) := by
    obtain ⟨r,hr⟩ := hw a
    rw [← hr,hf]
    apply IsUnit.map
    apply he
    rw [transportEval,hv,← transportEval,hr]
    exact hg a
  let h : Localization.AtPrime p →ₐ[k] B ⧸ L := IsLocalization.liftAlgHom hunit
  let s := Algebra.FormallySmooth.lift L (show IsNilpotent L from ⟨2,by simpa using hL⟩) h
  let F := s.comp (IsScalarTower.toAlgHom k R (Localization.AtPrime p))
  have ha (a : R) : π (F a) = f a := by
    change Ideal.Quotient.mk L (s (algebraMap _ _ a)) = _
    unfold s
    rw [Algebra.FormallySmooth.mk_lift]
    exact IsLocalization.lift_eq hunit _
  refine ⟨x i • (F ∘ w),fun j => ?_,?_⟩
  · have he' : π (F (w j)) = π (y j) := by
      rw [ha]
      simpa using hf (MvPolynomial.X j)
    apply Ideal.Quotient.eq.mp
    change π (x j) = π (x i * F (w j))
    rw [map_mul,he',← map_mul]
    change _ = π (x i * (u*x j))
    rw [← mul_assoc,hu,one_mul]
  intro q hh hq
  obtain ⟨d,hd⟩ := hh
  rw [scaleEquation hd,← transportEval,hq,map_zero,mul_zero]


private theorem mapUniversal [Algebra k A] (ι : A →ₐ[k] F)
    (x : Fin N → MvPolynomial σ A) (q : MvPolynomial (Fin N) k) :
    MvPolynomial.map ι.toRingHom (aeval x q) =
      aeval (fun j => MvPolynomial.map ι.toRingHom (x j)) q := by
  rw [map_aeval]
  have hc : (MvPolynomial.map ι.toRingHom).comp (algebraMap k (MvPolynomial σ A)) =
      algebraMap k (MvPolynomial σ F) := by
    apply RingHom.ext
    intro c
    change MvPolynomial.map ι.toRingHom (C (algebraMap k A c)) = (C (algebraMap k F c) : MvPolynomial σ F)
    rw [MvPolynomial.map_C]
    exact congrArg C (ι.commutes c)
  rw [hc]
  rfl

set_option maxHeartbeats 900000 in
theorem obstructionCoefficients [Finite σ] (z : σ → k)
    (I : Ideal (MvPolynomial σ k)) (hi : I ≤ RingHom.ker (eval z))
    (μ : MvPolynomial σ k →ₗ[k] k) (hm : ∀ a ∈ RingHom.ker (eval z) * I, μ a = 0)
    [Algebra k A] (ι : A →ₐ[k] F) (hinj : Function.Injective ι)
    {R : Type u} [CommRing R] [Algebra k R] (p : Ideal R) [p.IsPrime] [Algebra.IsSmoothAt k p]
    (w : Fin N → R) (hw : Function.Surjective (aeval (R := k) w))
    (i l : Fin N) (hwi : w i = 1)
    (g : R →ₐ[k] A) (hg : ∀ s : p.primeCompl, IsUnit (g s))
    (x : Fin N → F) (hl : x l ≠ 0) (hx : ∀ j, x j = ι (g (w j)) * x i)
    (v : Fin N → MvPolynomial σ A)
    (U : Fin N → MvPolynomial σ F)
    (hv : ∀ j, MvPolynomial.map ι.toRingHom (v j) = C ((x l)⁻¹) * U j)
    (hU : ∀ j, eval (algebraMap k F ∘ z) (U j) = x j)
    (hI : ∀ q : MvPolynomial (Fin N) k, (∃ d, ∀ a ∈ q.support, a.sum (fun _ t => t) = d) →
      aeval w q = 0 → aeval U q ∈ scalarIdeal I) :
    ∃ t : Fin N → F, (∀ j, t j ∈ Set.range ι) ∧
      ∀ q : MvPolynomial (Fin N) k, (∃ d, ∀ a ∈ q.support, a.sum (fun _ r => r) = d) →
        aeval w q = 0 → coeffFunctional μ (aeval U q) =
          ∑ j, aeval x (pderiv j q) * (x l * t j) := by
  let α := algebraMap k A
  have hι : ι.toRingHom.comp α = algebraMap k F := RingHom.ext ι.commutes
  obtain ⟨B,cB,j,e,L,T,he,hu,hL,hez,hT,hint,heq⟩ :=
    obstructionRing z I hi μ hm ι.toRingHom α hι hinj
  let : Algebra k B := (j.comp (C.comp α)).toAlgebra
  let j' : MvPolynomial σ A →ₐ[k] B := { j with commutes' := fun c => rfl }
  let e' : B →ₐ[k] A :=
    { e with
      commutes' := fun c => by
        change e (j (C (α c))) = _
        rw [he,eval_C] }
  let V := j' ∘ v
  let ε := ι.comp e'
  have hV (a : Fin N) : ε (V a) = (x l)⁻¹ * x a := by
    change ι.toRingHom (e (j (v a))) = _
    rw [he,specializeMap ι.toRingHom α hι,hv,map_mul,eval_C,hU]
  have hV' (a : Fin N) : e' (V a) = g (w a) * e' (V i) := by
    apply hinj
    rw [map_mul]
    change ε (V a) = ι (g (w a)) * ε (V i)
    rw [hV,hV,hx a,mul_left_comm]
  have hv0 : IsUnit (e' (V i)) := by
    have h1 : e' (V l) = 1 := hinj (by rw [map_one]; exact (hV l).trans (inv_mul_cancel₀ hl))
    exact isUnit_iff_exists_inv.mpr ⟨g (w l),by rw [mul_comm,← hV',h1]⟩
  have hmap {q : MvPolynomial (Fin N) k} {d : ℕ}
      (hd : ∀ a ∈ q.support, a.sum (fun _ r => r) = d) :
      MvPolynomial.map ι.toRingHom (aeval v q) = C ((x l)⁻¹ ^ d) * aeval U q := by
    rw [mapUniversal,show (fun j => MvPolynomial.map ι.toRingHom (v j)) =
      (C ((x l)⁻¹) : MvPolynomial σ F) • U from funext hv,scaleEquation hd,map_pow]
  have hEq (q : MvPolynomial (Fin N) k) (d : ℕ)
      (hd : ∀ a ∈ q.support, a.sum (fun _ r => r) = d) (hz : aeval w q = 0) :
      aeval V q ∈ L ∧ T (aeval V q) = (x l)⁻¹ ^ d * coeffFunctional μ (aeval U q) := by
    have hm' : MvPolynomial.map ι.toRingHom (aeval v q) ∈ scalarIdeal I := by
      rw [hmap hd]
      exact Ideal.mul_mem_left _ _ (hI q ⟨d,hd⟩ hz)
    have h := heq _ hm'
    rw [hmap hd,coeffScalar] at h
    rw [show V = j' ∘ v from rfl,← transportEval]
    exact h
  obtain ⟨y,hy,hcorr⟩ := smoothCorrection p w hw i hwi g hg e' hu L hL V hv0 hV' (by
    rintro q ⟨d,hd⟩ hz
    exact (hEq q d hd hz).1)
  refine ⟨fun a => T (V a - y a),fun a => hint _,?_⟩
  rintro q ⟨d,hd⟩ hq
  have h := linearize ε T L (fun a ha => by
    change ι (e a) = _
    rw [hez _ ha,map_zero]) hT V y hy q
  rw [hcorr q ⟨d,hd⟩ hq,sub_zero,(hEq q d hd hq).2,show ε ∘ V = (x l)⁻¹ • x from funext hV] at h
  apply mul_left_cancel₀ (pow_ne_zero d (inv_ne_zero hl))
  rw [h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_assoc,← mul_assoc,← scaleDerivative hd,mul_assoc _ (x l)⁻¹,inv_mul_cancel₀ hl,mul_one]

end BCHM.BB

