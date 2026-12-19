module

public import BCHM.Session2.LatticeDivisor
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Regular functions and rational weights on the positive bundle chart.
Use a Cartier multiple to reduce to ordinary polynomials. Removing
successive lowest terms avoids any assumption on the characteristic. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open scoped Classical
universe u
namespace BCHM.Comparison.Bundle
open Lattice Frobenius
variable {k : Type u} [Field k] {S : Variety k} {N M : Divisor S} (R : Bundle N)
    {M' : Divisor R.T} {d : ℕ}

def ev : Polynomial S.F →+* R.T.F := eval₂RingHom R.ι R.ζ

theorem ev_injective : Function.Injective R.ev := by
  intro f g h
  apply sub_eq_zero.mp
  apply R.trans
  change R.ev (f-g) = 0
  rw [map_sub,h,sub_self]

theorem polynomialOfPower {x : R.T.F} (hd : 0 < d)
    (h : ∃ P, R.ev P = x^d) : ∃ P, R.ev P = x := by
  letI : Algebra (Polynomial S.F) R.T.F := R.ev.toAlgebra
  have : FaithfulSMul (Polynomial S.F) R.T.F :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr R.ev_injective
  have : IsFractionRing (Polynomial S.F) R.T.F :=
    IsFractionRing.of_field _ _ fun z => by
      obtain ⟨a,b,_,he⟩ := R.rational z
      exact ⟨a,b,he⟩
  exact IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := Polynomial S.F) (x := x) hd (IsIntegrallyClosed.isIntegral_iff.mpr h)

theorem polynomialOn (V : S.S.affineOpens) (hv : Nonempty V.val) (f : R.T.F)
    (hf : ∀ y ∈ R.U₀, R.π y ∈ V.val → Reg y f) :
    ∃ P, R.ev P = f ∧ ∀ i : ℕ, On (i • N) V.val (P.coeff i) := by
  obtain ⟨m,c,hc,he⟩ := ((R.plus V hv).2 f).mp hf
  simp only [one_mul,natCast_zsmul,zpow_natCast] at hc he
  refine ⟨∑ j, C (c j) * Polynomial.X ^ j.val,?_,fun i => ?_⟩
  · rw [map_sum]
    simpa only [map_mul,map_pow,ev,coe_eval₂RingHom,eval₂_C,eval₂_X] using he.symm
  · rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    by_cases hi : i < m
    · rw [Finset.sum_eq_single (⟨i,hi⟩ : Fin m)]
      · simpa [On] using hc ⟨i,hi⟩
      · intro j _ hj
        exact if_neg (fun e => hj (Fin.ext e.symm))
      · simp
    rw [Finset.sum_eq_zero (fun j _ => if_neg (show i ≠ j.val from
      fun h => hi (h.symm ▸ j.isLt)))]
    exact fun _ _ => .inl rfl

theorem monomialOn (V : S.S.affineOpens) (hv : Nonempty V.val) (j : ℕ) (a : S.F)
    (ha : On (j • N) V.val a) (y : R.T.S) (hy : y ∈ R.U₀) (h : R.π y ∈ V.val) :
    Reg y (R.ι a * R.ζ^j) := by
  let i : Fin (j+1) := ⟨j,by omega⟩
  apply ((R.plus V hv).2 _).mpr _ y hy h
  refine ⟨j+1,fun l => if l = i then a else 0,fun l x hx => ?_,?_⟩
  · by_cases hl : l = i
    · subst l
      simpa [i] using ha x hx
    · exact .inl (if_neg hl)
  rw [Finset.sum_eq_single i]
  · simp [i]
  · intro l _ hl
    simp [hl]
  · simp

/-- Pullback of a local function with nonnegative divisorial orders is
regular on the plus chart, directly by its coefficient description. -/
theorem regularConstant {y : R.T.S} (hy : y ∈ R.U₀) {a : S.F}
    (ha : Local 0 (R.π y) a) : Reg y (R.ι a) := by
  obtain ⟨V,hv,h⟩ := onNear ha
  obtain ⟨W,hw,hy',hle⟩ := exists_isAffineOpen_mem_and_subset hv
  have hn : Nonempty W := ⟨⟨_,hy'⟩⟩
  simpa using R.monomialOn ⟨W,hw⟩ hn 0 a (by rw [zero_smul]; exact fun x hx => h x (hle hx))
    y hy hy'

def PullFrame (M : Divisor S) (M' : Divisor R.T) (d : ℕ) : Prop :=
  ∀ P : Prime R.T, ∃ a : S.F, LocalEquation (d • M) (R.π P.val) a ∧
      (d • M') P = (ord P (R.ι a) : ℝ)

theorem frame (hr : Restriction R.π M M') :
    ∃ d : ℕ, 0 < d ∧ Cartier (d • M) ∧ R.PullFrame M M' d := by
  obtain ⟨d,hd,hc,_,h⟩ := hr
  refine ⟨d,hd,hc,fun P => ?_⟩
  obtain ⟨f,g,hf,hg,_,he⟩ := h P
  rw [restrictUnique hg (R.pull f)] at he
  exact ⟨f,hf,by rw [Finsupp.smul_apply,nsmul_eq_mul,he]⟩

theorem frameOrder (hr : R.PullFrame M M' d)
    (P : Prime R.T) (hp : P.val ∈ R.U₀) {t : S.F}
    (ht : LocalEquation (d • M) (R.π P.val) t) :
    (d • M') P = (ord P (R.ι t) : ℝ) := by
  obtain ⟨a,ha,he⟩ := hr P
  have hle {b c : S.F} (hb : LocalEquation (d • M) (R.π P.val) b)
      (hc : LocalEquation (d • M) (R.π P.val) c) :
      (ord P (R.ι c) : ℝ) ≤ ord P (R.ι b) := by
    have hu := (localShift (D := 0) hb).mp (by rw [zero_add]; exact invertLocal hc)
    have hv := localOfReg (R.regularConstant hp hu)
    rw [map_mul,map_inv₀] at hv
    have hb' := (_root_.map_ne_zero R.ι).mpr (eqn_ne hb)
    have hc' := (_root_.map_ne_zero R.ι).mpr (eqn_ne hc)
    have hz := hv.resolve_left (mul_ne_zero hb' (inv_ne_zero hc')) P (specializes_refl _)
    rw [Finsupp.zero_apply,add_zero,ord,Scheme.ord_mul hb' (inv_ne_zero hc'),
      Scheme.ord_inv,← sub_eq_add_neg,Int.cast_sub] at hz
    exact sub_nonneg.mp hz
  exact he.trans (le_antisymm (hle ht ha) (hle ha ht))

theorem regularPower (hr : R.PullFrame M M' d)
    {f : R.T.F} (hf : On M' R.U₀ f) (V : S.S.affineOpens) {t : S.F}
    (ht : EquationOn (d • M) V.val t)
    (y : R.T.S) (hy : y ∈ R.U₀) (hy' : R.π y ∈ V.val) :
    Reg y (R.ι t * f^d) := by
  have he : LocalEquation (d • M') y (R.ι t) := by
    refine ⟨R.U₀ ⊓ R.π ⁻¹ᵁ V.val,⟨hy,hy'⟩,(_root_.map_ne_zero _).mpr ht.1,fun P hp => ?_⟩
    exact R.frameOrder hr P hp.1 ⟨V.val,hp.2,ht⟩
  rw [mul_comm]
  exact regFromEquation R.normal (localPow (hf y hy) d) _ he

theorem polynomial (hd : 0 < d) (hc : Cartier (d • M)) (hr : R.PullFrame M M' d)
    {f : R.T.F} (hf : On M' R.U₀ f) : ∃ P, R.ev P = f := by
  obtain ⟨V,t,hv,ht,h⟩ := hc (genericPoint S.S)
  obtain ⟨W,hw,hx,hle⟩ := exists_isAffineOpen_mem_and_subset hv
  obtain ⟨P,hp,_⟩ := R.polynomialOn ⟨W,hw⟩ ⟨⟨_,hx⟩⟩ _
    (R.regularPower hr hf _ (t := t) ⟨ht,fun Q hQ => h Q (hle hQ)⟩)
  apply R.polynomialOfPower hd
  refine ⟨C t⁻¹ * P,?_⟩
  rw [map_mul,hp,show R.ev (C t⁻¹) = (R.ι t)⁻¹ by simp [ev],
    inv_mul_cancel_left₀ ((_root_.map_ne_zero _).mpr ht)]

theorem sectionMonomial (hd : 0 < d) (hr : R.PullFrame M M' d)
    (j : ℕ) (c : S.F) (hc : c ∈ Sections (M + j • N)) :
    On M' R.U₀ (R.ι c * R.ζ^j) := by
  let f := R.ι c * R.ζ^j
  by_cases h0 : f = 0
  · exact fun _ _ => .inl h0
  apply onOfOrd
  intro P hp
  obtain ⟨t,⟨V,hv,ht,he⟩,ht'⟩ := hr P
  obtain ⟨W,hw,hp',hl⟩ := exists_isAffineOpen_mem_and_subset hv
  have hshift : On ((j*d) • N) W (t*c^d) := by
    intro x hx
    have ht'' : LocalEquation (d • M) x t := ⟨V,hl hx,ht,he⟩
    rw [← localShift ht'',add_comm, Nat.mul_comm j d,mul_smul,← smul_add]
    exact localPow (hc x) _
  have hreg : Reg P.val (R.ι t * f^d) := by
    have h := R.monomialOn ⟨W,hw⟩ ⟨⟨_,hp'⟩⟩ _ _ hshift P.val hp hp'
    rw [map_mul,map_pow,pow_mul,mul_assoc,← mul_pow] at h
    exact h
  have ht0 := (_root_.map_ne_zero R.ι).mpr ht
  have h := (localOfReg hreg).resolve_left (mul_ne_zero ht0 (pow_ne_zero _ h0)) P
    (specializes_refl _)
  rw [Finsupp.zero_apply,add_zero,ord,Scheme.ord_mul ht0 (pow_ne_zero _ h0),Scheme.ord_pow,
    Int.cast_add,Int.cast_mul,Int.cast_natCast] at h
  rw [Finsupp.smul_apply,nsmul_eq_mul] at ht'
  change 0 ≤ (ord P f : ℝ) + M' P
  apply nonneg_of_mul_nonneg_right _ (by exact_mod_cast hd : (0 : ℝ) < d)
  rw [mul_add,ht',add_comm]
  exact h

private theorem powerCoeff (t : S.F) (P : Polynomial S.F) (j d : ℕ) :
    (C t * (P * Polynomial.X^j)^d).coeff (j*d) = t * P.coeff 0 ^ d := by
  rw [mul_pow,← pow_mul,← mul_assoc]
  have h := coeff_mul_X_pow (C t * P^d) (j*d) 0
  rw [zero_add] at h
  rw [h,mul_coeff_zero,coeff_C_zero]
  clear h
  congr 1
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ,mul_coeff_zero,ih,pow_succ]

theorem firstCoefficient (hd : 0 < d) (hc : Cartier (d • M)) (hr : R.PullFrame M M' d)
    (P : Polynomial S.F) (j : ℕ) (h : On M' R.U₀ (R.ev P * R.ζ^j)) :
    P.coeff 0 ∈ Sections (M + j • N) := by
  intro x
  obtain ⟨V,t,hv,ht,he⟩ := hc x
  obtain ⟨W,hw,hx,hle⟩ := exists_isAffineOpen_mem_and_subset hv
  obtain ⟨Q,hQ,hQ'⟩ := R.polynomialOn ⟨W,hw⟩ ⟨⟨_,hx⟩⟩ _
    (R.regularPower hr h _ (t := t) ⟨ht,fun A hA => he A (hle hA)⟩)
  have heq : Q = C t * (P * Polynomial.X^j)^d := by
    apply R.ev_injective
    rw [hQ,map_mul,map_pow,map_mul,map_pow,show R.ev (C t) = R.ι t by simp [ev],
      show R.ev Polynomial.X = R.ζ by simp [ev]]
  have hloc := hQ' (j*d) x hx
  have ht' : LocalEquation (d • M) x t := ⟨V,hv,ht,he⟩
  rw [heq,powerCoeff,← localShift ht',add_comm, Nat.mul_comm j d,mul_smul,← smul_add] at hloc
  by_cases hz : P.coeff 0 = 0
  · exact .inl hz
  refine .inr fun A hA => ?_
  have h' := hloc.resolve_left (pow_ne_zero _ hz) A hA
  rw [Finsupp.smul_apply,nsmul_eq_mul,ord,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast,
    ← mul_add] at h'
  exact nonneg_of_mul_nonneg_right h' (by exact_mod_cast hd : (0 : ℝ) < d)

/-- Strip off one section at a time. Only the constant coefficient
of a power needs to be read at each step. -/
theorem coefficients (hd : 0 < d) (hc : Cartier (d • M)) (hr : R.PullFrame M M' d)
    (P : Polynomial S.F) (j : ℕ) (h : On M' R.U₀ (R.ev P * R.ζ^j)) (i : ℕ) :
    P.coeff i ∈ Sections (M + (j+i) • N) := by
  induction i generalizing P j with
  | zero => simpa using R.firstCoefficient hd hc hr P j h
  | succ i ih =>
    have ht := R.sectionMonomial hd hr j _ (R.firstCoefficient hd hc hr P j h)
    have he : R.ev P.divX * R.ζ^(j+1) = R.ev P * R.ζ^j - R.ι (P.coeff 0) * R.ζ^j := by
      have he' := congrArg R.ev (divX_mul_X_add P)
      rw [map_add,map_mul,show R.ev (C (P.coeff 0)) = R.ι (P.coeff 0) by simp [ev],
        show R.ev Polynomial.X = R.ζ by simp [ev]] at he'
      rw [← he',add_mul,add_sub_cancel_right,pow_succ',mul_assoc]
    rw [show j+i.succ = j+1+i by omega,← coeff_divX]
    apply ih P.divX (j+1)
    rw [he]
    exact fun y hy => localSub R.normal (h y hy) (ht y hy)

theorem sections (hr : Restriction R.π M M') (f : R.T.F) :
    IsSection M' R.U₀ 1 f ↔ ∃ (d : ℕ) (c : Fin d → S.F),
      (∀ j, c j ∈ Sections (M + j.val • N)) ∧
      f = ∑ j, R.ι (c j) * R.ζ ^ j.val := by
  obtain ⟨d,hd,hc,h⟩ := R.frame hr
  rw [sectionOn,one_smul]
  constructor
  · intro hf
    obtain ⟨P,rfl⟩ := R.polynomial hd hc h hf
    refine ⟨P.natDegree+1,fun j => P.coeff j.val,fun j => ?_,?_⟩
    · simpa only [zero_add] using
        R.coefficients hd hc h P 0 (by simpa using (show On M' R.U₀ (R.ev P) from hf)) j.val
    · rw [ev,coe_eval₂RingHom,eval₂_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  · rintro ⟨l,c,hc,rfl⟩ y hy
    exact localSum R.normal _ _ fun j => R.sectionMonomial hd h j.val _ (hc j) y hy

end BCHM.Comparison.Bundle
end
