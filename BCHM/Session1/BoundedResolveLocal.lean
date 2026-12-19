module

public import BCHM.Session1.BoundedHasse
public import BCHM.Session1.BoundedUltra
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import BCHM.Session2.DilutionStrata
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Tactic.LinearCombination
import StacksFrontier.RingTheory.FormallySmooth.Field
import StacksFrontier.RingTheory.RegularLocalRing.Basic

/-! # Transfer of the ground field and affine coordinate charts

The p-rank condition is a bounded spanning statement. Affine charts
given by ratios in the common field have standard kernels whenever the
input equations have uniformly bounded degree.
-/
@[expose] public noncomputable section
open scoped Classical
open Filter
universe u
namespace BCHM.Bounded.Resolve
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000
open Ultra
variable (U : Ultrafilter ℕ) (k E : ℕ → Type u) [∀ i, Field (k i)] [∀ i, Field (E i)]
  {p b n D : ℕ}

theorem star_rank (h : ∀ i, pRankBound (k i) p b) : pRankBound (Star U k) p b := by
  choose z hz using h
  refine ⟨fun j => mk U k (fun i => z i j),fun t => ?_⟩
  obtain ⟨x,rfl⟩ := onto U k t
  choose a ha using fun i => hz i (x i)
  refine ⟨fun j => mk U k (fun i => a i j),?_⟩
  simp only [← map_pow,← map_mul,← map_sum,mk_eq_iff,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]
  exact Eventually.of_forall ha

theorem star_char [∀ i, CharP (k i) p] (hp : p.Prime) : CharP (Star U k) p := by
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  rw [← map_natCast (mk U k),mk_zero_iff]
  exact Eventually.of_forall fun i => CharP.cast_eq_zero (k i) p

theorem star_infinite [∀ i, Infinite (k i)] : Infinite (Star U k) := by
  let s := fun i => (Infinite.natEmbedding (k i))
  refine Infinite.of_injective (fun n => mk U k (fun i => s i n)) ?_
  intro x y h
  obtain ⟨i,hi⟩ := ((mk_eq_iff U).mp h).exists
  exact (s i).injective hi

variable [∀ i, Algebra (k i) (E i)]
def starScalars : Algebra (Star U k) (Star U E) :=
  (induce U (fun i => algebraMap (k i) (E i))).toAlgebra
local instance : Algebra (Star U k) (Star U E) := starScalars U k E

def coordinates (s : ∀ i, Fin n → E i) : Fin n → Star U E :=
  fun j => mk U E (fun i => s i j)

def relations {K F : Type u} [Field K] [Field F] [Algebra K F] (v : Fin n → F) :
    Ideal (Bounded.Poly n K) := RingHom.ker (MvPolynomial.aeval v : Bounded.Poly n K →ₐ[K] F).toRingHom

theorem eval_star (s : ∀ i, Fin n → E i) :
    let f (i : ℕ) := (MvPolynomial.aeval (s i) : Bounded.Poly n (k i) →ₐ[k i] E i).toRingHom
    (induce U f).comp (embed U k (Fin n)) =
      (MvPolynomial.aeval (coordinates U E s) : Bounded.Poly n (Star U k) →ₐ[Star U k] Star U E).toRingHom := by
  intro f
  ext a : 1
  · apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply]
    obtain ⟨x,rfl⟩ := onto U k a
    rw [embed,MvPolynomial.eval₂Hom_C,induce_mk,induce_mk]
    simp only [f,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_C]
    rfl
  · rw [RingHom.comp_apply,embed,MvPolynomial.eval₂Hom_X',induce_mk]
    simp only [f,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X]
    rfl

theorem specialize (s : ∀ i, Fin n → E i) :
    (internal U (fun i => relations (K := k i) (s i))).comap (embed U k (Fin n)) =
      relations (K := Star U k) (coordinates U E s) := by
  have he := eval_star U k E s
  ext a
  change embed U k _ a ∈ internal U (fun i => relations (K := k i) (s i)) ↔
    (MvPolynomial.aeval (coordinates U E s) : Bounded.Poly n (Star U k) →ₐ[Star U k] Star U E).toRingHom a = 0
  rw [← he,RingHom.comp_apply]
  obtain ⟨x,hx⟩ := onto U _ (embed U k _ a)
  rw [← hx,internal_mem,induce_mk,mk_zero_iff]
  rfl

theorem extend (s : ∀ i, Fin n → E i)
    (h : ∀ i, Equations (relations (K := k i) (s i)) D) :
    (relations (K := Star U k) (coordinates U E s)).map (embed U k (Fin n)) =
      internal U (fun i => relations (K := k i) (s i)) := by
  choose f hf he using h
  choose g hg using fun j => bounded_lift U k (Fin n) (fun i => f i j) D
    (Eventually.of_forall fun i => hf i j)
  have hI : (Ideal.span (Set.range g)).map (embed U k (Fin n)) =
      internal U (fun i => relations (K := k i) (s i)) := by
    simp_rw [he]
    exact span_map hg
  rw [← specialize,← hI,(transfer U k n).1]

end BCHM.Bounded.Resolve
end

/-! # Detecting classes in the cotangent space by absolute derivations

Even if the field of definition is imperfect, its prime field is perfect.
The residue map therefore splits modulo the square of the maximal ideal,
so each residue-linear functional on the cotangent space extends to an
absolute derivation. The resulting condition uses a finite number of
coefficients for rings spanned by finitely many elements over Frobenius.
-/
@[expose] public noncomputable section
open scoped Classical
open IsLocalRing
universe u
namespace BCHM.Bounded.Resolve
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000
variable {P R : Type u} [CommRing P] [CommRing R] [IsLocalRing R]
    {ι σ : Type} {p : ℕ}

theorem absolute (hp : p.Prime) [CharP R p] :
    ∃ D : R →+ CotangentSpace R,
      (∀ a b, D (a*b) = a • D b + b • D a) ∧
      ∀ a : maximalIdeal R, D a = toCotangentSpace R a := by
  let I := maximalIdeal R
  have : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) R := (ZMod.castHom (dvd_refl p) R).toAlgebra
  letI : Field (R ⧸ I) := Ideal.Quotient.field _
  have : Algebra.FormallySmooth (ZMod p) (R ⧸ I) :=
    Algebra.formallySmooth_of_perfectField _ _
  obtain ⟨g,hg,hg'⟩ := Hasse.split (k := ZMod p) I
  let q := Ideal.Quotient.mk (I^2)
  choose f hf he using hg'
  let x (a : R) : CotangentSpace R := I.toCotangent ⟨f a,hf a⟩
  have hx (a) : I.cotangentToQuotientSquare (x a) = q a - g a := he _
  have hI : Function.Injective I.cotangentToQuotientSquare :=
    fun _ _ h => I.cotangentEquivIdeal.injective (Subtype.ext h)
  let D : R →+ CotangentSpace R := {
    toFun := x
    map_zero' := hI (by rw [hx,map_zero,map_zero,map_zero,sub_zero])
    map_add' := fun a b => hI (by rw [map_add,hx,hx,hx,map_add,map_add];abel) }
  refine ⟨D,fun a b => ?_,fun a => ?_⟩
  · change x (a*b) = a • x b + b • x a
    apply hI
    rw [map_add,map_smul,map_smul,hx,hx,hx,map_mul,map_mul]
    change q a * q b - g a * g b = q a * (q b - g b) + q b * (q a - g a)
    have he' : (q a - g a) * (q b - g b) = 0 := by
      rw [← hx,← hx]
      change q (f a) * q (f b) = 0
      rw [← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [sq]; exact Ideal.mul_mem_mul (hf a) (hf b))
    linear_combination -he'
  apply hI
  change I.cotangentToQuotientSquare (x a) = q a
  rw [hx,hg _ a.property,sub_zero]

def TangentIndependent [Fintype σ] (q : Ideal P) (f : σ → P) : Prop :=
  ∀ c : σ → P, (∃ j, c j ∉ q) → ∀ b ∉ q, b * ∑ j, c j * f j ∉ q^2

variable (q : Ideal P) [q.IsPrime] [Fintype σ]

theorem tangent_iff (f : σ → P) (hf : ∀ j, f j ∈ q) :
    let A := Localization.AtPrime q
    TangentIndependent q f ↔
      LinearIndependent (ResidueField A) (fun i => toCotangentSpace A
        ⟨algebraMap P A (f i),(IsLocalization.AtPrime.to_map_mem_maximal_iff A q _).mpr (hf i)⟩) := by
  let A := Localization.AtPrime q
  let l := algebraMap P A
  let r := (residue A).comp l
  let m := maximalIdeal A
  let v (i) : m := ⟨l (f i),(IsLocalization.AtPrime.to_map_mem_maximal_iff A q _).mpr (hf i)⟩
  let w := fun i => toCotangentSpace A (v i)
  have hr (x) : r x = 0 ↔ x ∈ q :=
    (residue_eq_zero_iff _).trans (IsLocalization.AtPrime.to_map_mem_maximal_iff A q x)
  have he (c : σ → P) : (∑ i, r (c i) • w i) = 0 ↔ ∃ b ∉ q, b * ∑ i, c i * f i ∈ q^2 := by
    have hv : (∑ i, r (c i) • w i) = toCotangentSpace A (∑ i, l (c i) • v i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smulₛₗ (toCotangentSpace A) (l (c i)) (v i)).symm
    rw [hv,toCotangentSpace_apply,Ideal.toCotangent_eq_zero]
    change ((∑ i, l (c i) • v i : m) : A) ∈ maximalIdeal A ^ 2 ↔ _
    rw [← Localization.AtPrime.map_eq_maximalIdeal,← Ideal.map_pow]
    have ht : ((∑ i, l (c i) • v i : m) : A) = l (∑ i, c i * f i) := by
      simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,smul_eq_mul,map_sum,map_mul,v]
    rw [ht]
    exact IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl A _ _
  change TangentIndependent q f ↔ LinearIndependent (ResidueField A) w
  constructor
  · intro h
    apply Fintype.linearIndependent_iff.mpr
    intro t ht i
    choose a ha using fun j => residue_surjective (R := A) (t j)
    choose z hz using fun j => IsLocalization.surj q.primeCompl (a j)
    let b := ∏ j, (z j).2
    have hb : b.val ∉ q := b.property
    obtain ⟨c,hc⟩ : ∃ c : σ → P, ∀ j, r (c j) = r b.val * t j := by
      have hd (j) : (z j).2 ∣ b := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
      choose d hd using hd
      refine ⟨fun j => (z j).1 * (d j).val,fun j => ?_⟩
      change residue A (l ((z j).1 * _)) = residue A (l b.val) * t j
      rw [← ha j,← map_mul,hd j,Submonoid.coe_mul,map_mul,map_mul,← hz j]
      simp only [map_mul,l]
      ring
    have ht' : (∑ j, r (c j) • w j) = 0 := by
      simp only [hc,mul_smul,← Finset.smul_sum,ht,smul_zero]
    obtain ⟨u,hu,hu'⟩ := (he c).mp ht'
    by_contra hn
    exact h c ⟨i,mt (hr _).mpr (by rw [hc];exact mul_ne_zero (mt (hr _).mp hb) hn)⟩ u hu hu'
  rintro hi c ⟨i,hi'⟩ b hb hb'
  exact hi' ((hr _).mp (Fintype.linearIndependent_iff.mp hi _ ((he c).mpr ⟨b,hb,hb'⟩) i))

end BCHM.Bounded.Resolve
end

/-! # Lifting absolute derivations in an ultraproduct

Prescribed values on a bounded Frobenius spanning set determine the
derivation of the ground field. Choose arbitrary decompositions in each
field, then the additive and Leibniz rules follow on almost all indices
by testing against arbitrary sequences. Polynomial variables can be
handled independently with dual numbers.
-/
@[expose] public noncomputable section
open scoped Classical
open Filter MvPolynomial
universe u
namespace BCHM.Bounded.Resolve
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000
open Ultra
variable {P R E : Type u} [CommRing P] [CommRing R] [Field E]
  {σ : Type} [Fintype σ] {p b : ℕ}

def Abs (ρ : P →+* E) (D : P → E) : Prop :=
  (∀ x y, D (x+y) = D x + D y) ∧
  (∀ x y, D (x*y) = ρ x * D y + ρ y * D x)

lemma Abs.comp {ρ : P →+* E} {D : P → E} (h : Abs ρ D) (f : R →+* P) :
    Abs (ρ.comp f) (D ∘ f) :=
  ⟨fun x y => by simp only [Function.comp_apply,map_add,h.1],
   fun x y => by simp only [Function.comp_apply,RingHom.comp_apply,map_mul,h.2]⟩

def addD (ρ : P →+* E) (D : P → E) (h : Abs ρ D) : P →+ E where
  toFun := D
  map_add' := h.1
  map_zero' := by simpa using (h.1 0 0)

theorem Abs.power {ρ : P →+* E} {D : P → E} (h : Abs ρ D)
    (c : P) (n : ℕ) : D (c^(n+1)) = (n+1:ℕ) * ρ c ^ n * D c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ c (n+1),h.2,ih,map_pow,pow_succ]
    push_cast
    ring

theorem Abs.frob {ρ : P →+* E} {D : P → E} (h : Abs ρ D)
    [CharP E p] (hp : 0 < p) (c : P) : D (c^p) = 0 := by
  simpa only [Nat.sub_add_cancel hp,CharP.cast_eq_zero,zero_mul] using h.power c (p-1)

theorem Abs.poly (ρ : MvPolynomial σ P →+* E) {δ : P → E} (h : Abs (ρ.comp C) δ)
    (d : σ → E) : ∃ D, Abs ρ D ∧ (∀ c, D (C c) = δ c) ∧ ∀ j, D (X j) = d j := by
  let s := ρ.comp C
  let f : P →+* TrivSqZeroExt E E := {
    toFun := fun x => ⟨s x,δ x⟩
    map_zero' := TrivSqZeroExt.ext (map_zero s) (map_zero (addD s δ h))
    map_one' := TrivSqZeroExt.ext (map_one s) (by
      have h' := h.2 1 1
      rw [map_one,mul_one,one_mul] at h'
      simpa using h')
    map_add' := fun x y => TrivSqZeroExt.ext (map_add s x y) (h.1 x y)
    map_mul' := fun x y => TrivSqZeroExt.ext (map_mul s x y) (by
      change δ (x*y) = s x * δ y + δ x * s y
      rw [h.2,mul_comm (δ x)]
      ) }
  let g := eval₂Hom f (fun j => (⟨ρ (X j),d j⟩ : TrivSqZeroExt E E))
  have hg (x) : (g x).fst = ρ x := by
    induction x using MvPolynomial.induction_on with
    | C c => rw [show g (C c) = _ from eval₂Hom_C _ _ _]; rfl
    | add x y hx hy => rw [map_add,map_add,TrivSqZeroExt.fst_add,hx,hy]
    | mul_X x j hx =>
      rw [map_mul,map_mul,TrivSqZeroExt.fst_mul,hx,show g (X j) = _ from eval₂Hom_X' _ _ _]
      rfl
  refine ⟨fun x => (g x).snd,⟨fun x y => ?_,fun x y => ?_⟩,fun c => ?_,fun j => ?_⟩
  · dsimp only; rw [map_add,TrivSqZeroExt.snd_add]
  · dsimp only; rw [map_mul,TrivSqZeroExt.snd_mul,hg,hg]
    change _ + (g x).snd * ρ y = _
    rw [mul_comm (g x).snd]
    rfl
  · dsimp only; rw [show g (C c) = _ from eval₂Hom_C _ _ _]; rfl
  · dsimp only; rw [show g (X j) = _ from eval₂Hom_X' _ _ _]; rfl

variable (U : Ultrafilter ℕ) (k F : ℕ → Type u) [∀ i, Field (k i)] [∀ i, Field (F i)]

theorem lift_ground (hp : p.Prime) (hr : ∀ i, pRankBound (k i) p b)
    [CharP (Star U F) p] (ρ : ∀ i, k i →+* F i) (D : Star U k → Star U F)
    (h : Abs (induce U ρ) D) :
    ∃ d : ∀ i, k i → F i, (∀ i, Abs (ρ i) (d i)) ∧
      ∀ a, D (mk U k a) = mk U F (fun i => d i (a i)) := by
  choose z hz using hr
  choose c hc using hz
  choose v hv using fun j => onto U F (D (mk U k (fun i => z i j)))
  let d (i) (x : k i) := ∑ j, ρ i (c i x j)^p * v j i
  have he (a) : D (mk U k a) = mk U F (fun i => d i (a i)) := by
    let t := fun j => mk U k (fun i => c i (a i) j)
    let w := fun j => mk U k (fun i => z i j)
    have ha : mk U k a = ∑ j, t j ^ p * w j := by
      simp only [t,w,← map_pow,← map_mul,← map_sum,mk_eq_iff,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]
      exact Eventually.of_forall fun i => hc i (a i)
    rw [ha]
    change addD _ D h _ = _
    rw [map_sum]
    change ∑ j, D (t j ^ p * w j) = _
    simp only [h.2,h.frob hp.pos,mul_zero,add_zero,map_pow,w,t,← hv,induce_mk]
    simp only [← map_pow,← map_mul,← map_sum]
    congr 1
    funext i
    simp only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,d]
  have hh : ∀ᶠ i in U, Abs (ρ i) (d i) := by
    unfold Abs
    apply Eventually.and
    · refine (all_iff _).mpr fun a => (all_iff _).mpr fun b => ?_
      have h' := h.1 (mk U k a) (mk U k b)
      rw [← map_add,he,he,he,← map_add,mk_eq_iff] at h'
      exact h'
    · refine (all_iff _).mpr fun a => (all_iff _).mpr fun b => ?_
      have h' := h.2 (mk U k a) (mk U k b)
      simp only [← map_mul,he,induce_mk,← map_add,mk_eq_iff] at h'
      exact h'
  let d' := fun i => if Abs (ρ i) (d i) then d i else 0
  refine ⟨d',fun i => ?_,fun a => ?_⟩
  · unfold d'
    split
    · assumption
    · simp [Abs]
  rw [he,mk_eq_iff]
  exact hh.mono fun i hi => by rw [show d' i = d i from if_pos hi]

theorem lift_poly (hp : p.Prime) (hr : ∀ i, pRankBound (k i) p b)
    [CharP (Star U F) p] (ρ : ∀ i, Ultra.Poly k σ i →+* F i)
    (D : MvPolynomial σ (Star U k) → Star U F)
    (h : Abs ((induce U ρ).comp (embed U k σ)) D) :
    ∃ d : ∀ i, Ultra.Poly k σ i → F i, (∀ i, Abs (ρ i) (d i)) ∧
      ∀ f a, embed U k σ f = mk U _ a → D f = mk U F (fun i => d i (a i)) := by
  let r := fun i => (ρ i).comp C
  have hc : ((induce U ρ).comp (embed U k σ)).comp C = induce U r := by
    apply RingHom.ext
    intro x
    obtain ⟨a,rfl⟩ := onto U k x
    rw [RingHom.comp_apply,RingHom.comp_apply,embed,eval₂Hom_C,induce_mk,induce_mk,induce_mk]
    rfl
  obtain ⟨e,he,he'⟩ := lift_ground U k F hp hr r (D ∘ C) (hc ▸ h.comp C)
  choose v hv using fun j => onto U F (D (X j))
  choose d hd hc' hx using fun i => Abs.poly (ρ i) (he i) (fun j => v j i)
  refine ⟨d,hd,fun f => ?_⟩
  have aux (x : ∀ i, Ultra.Poly k σ i) (p : MvPolynomial σ (Star U k)) (h : embed U k σ p = mk U _ x)
      (a) (h' : embed U k σ p = mk U _ a) :
      mk U F (fun i => d i (x i)) = mk U F (fun i => d i (a i)) :=
    (mk_eq_iff U).mpr (((mk_eq_iff U).mp (h.symm.trans h')).mono fun i hi => congrArg (d i) hi)
  induction f using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨u,rfl⟩ := onto U k c
    intro a ha
    have h' : embed U k σ (C (mk U k u)) = mk U _ (fun i => C (u i)) := by
      rw [embed,eval₂Hom_C,induce_mk]
    refine Eq.trans ?_ (aux _ _ h' a ha)
    simp only [hc']
    exact he' u
  | add x y hx hy =>
    obtain ⟨b,hb⟩ := onto U _ (embed U k σ x)
    obtain ⟨c,hc⟩ := onto U _ (embed U k σ y)
    intro a ha
    refine Eq.trans ?_ (aux (b+c) (x+y) (by rw [map_add,map_add,hb,hc]) a ha)
    rw [h.1,hx _ hb.symm,hy _ hc.symm,← map_add]
    simp only [Pi.add_apply,fun i => (hd i).1]
    rfl
  | mul_X x j ih =>
    obtain ⟨b,hb⟩ := onto U _ (embed U k σ x)
    let e := fun i => X (R := k i) j
    have hj : embed U k σ (X j) = mk U _ e := by rw [embed,eval₂Hom_X']
    intro a ha
    refine Eq.trans ?_ (aux (b*e) _ (by rw [map_mul,map_mul,hb,hj]) a ha)
    rw [h.2,ih _ hb.symm,← hv,RingHom.comp_apply,RingHom.comp_apply,← hb,hj,
      induce_mk,induce_mk,← map_mul,← map_mul,← map_add]
    simp only [Pi.add_apply,Pi.mul_apply,fun i => (hd i).2,e,hx]
    rfl

end BCHM.Bounded.Resolve
end

/-! # Transfer of cotangent independence at arbitrary primes

There is no boundedness assumption on the tested points. Dependence
transfers simply by witnessing membership in the square of the prime.
Independence is detected by absolute derivations, which can be lifted
even over an imperfect coefficient field of bounded p-rank.
-/
@[expose] public noncomputable section
open scoped Classical
open IsLocalRing Filter
universe u
namespace BCHM.Bounded.Resolve
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000
open Ultra
variable {P E : Type u} [CommRing P] [Field E] {q : Ideal P}
    {ι σ : Type} [Fintype σ] [Fintype ι] {p b : ℕ}

lemma tangent_of_dual {ρ : P →+* E} (hρ : ∀ x, ρ x = 0 ↔ x ∈ q)
    (f : ι → P) (hf : ∀ i, f i ∈ q)
    (h : ∀ j, ∃ D, Abs ρ D ∧ D (f j) ≠ 0 ∧ ∀ i, i ≠ j → D (f i) = 0) :
    TangentIndependent q f := by
  rintro c ⟨j,hj⟩ s hs he
  obtain ⟨D,hD,hn,hi⟩ := h j
  have hsq : D (s * ∑ i, c i * f i) = 0 := by
    rw [pow_two] at he
    refine Submodule.mul_induction_on he ?_ ?_
    · intro a ha b hb
      rw [hD.2,(hρ a).mpr ha,(hρ b).mpr hb,zero_mul,zero_mul,add_zero]
    intro a b ha hb
    rw [hD.1,ha,hb,add_zero]
  have hx (i) : ρ (f i) = 0 := (hρ _).mpr (hf i)
  have he' : D (∑ i, c i * f i) = ρ (c j) * D (f j) := by
    change addD _ _ hD (∑ i, c i * f i) = _
    rw [map_sum,Finset.sum_eq_single j]
    · change D _ = _
      rw [hD.2,hx,zero_mul,add_zero]
    · intro i _ h'
      change D _ = _
      rw [hD.2,hx,hi i h',mul_zero,zero_mul,add_zero]
    · simp
  simp only [hD.2,he',map_sum,map_mul,hx,mul_zero,Finset.sum_const_zero,zero_mul,add_zero] at hsq
  exact mul_ne_zero (mt (hρ _).mp hs) (mul_ne_zero (mt (hρ _).mp hj) hn) hsq

lemma has_dual (hp : p.Prime) [CharP P p] [IsDomain P] [q.IsPrime] (ρ : P →+* E)
    (hρ : ∀ x, ρ x = 0 ↔ x ∈ q) (f : ι → P) (hf : ∀ i, f i ∈ q)
    (h : TangentIndependent q f) (j : ι) :
    ∃ D, Abs ρ D ∧ D (f j) ≠ 0 ∧ ∀ i, i ≠ j → D (f i) = 0 := by
  let A := Localization.AtPrime q
  let a := algebraMap P A
  let r := residue A
  let g (x : q.primeCompl) : IsUnit (ρ x) :=
    isUnit_iff_ne_zero.mpr (mt (hρ _).mp x.property)
  let φ : A →+* E := IsLocalization.lift g
  have hφ (x : P) : φ (a x) = ρ x := IsLocalization.lift_eq g x
  have hker (x : A) (hx : x ∈ maximalIdeal A) : φ x = 0 := by
    obtain ⟨⟨t,s⟩,ht⟩ := IsLocalization.surj q.primeCompl x
    have ht' : a t ∈ maximalIdeal A := ht ▸ Ideal.mul_mem_right _ _ hx
    apply (g s).mul_right_cancel
    rw [zero_mul,← hφ,← map_mul,ht,hφ]
    exact (hρ _).mpr ((IsLocalization.AtPrime.to_map_mem_maximal_iff A q _).mp ht')
  let w : ResidueField A →+* E := Ideal.Quotient.lift _ φ hker
  have hw (x) : w (r (a x)) = ρ x := hφ x
  let v (i) : maximalIdeal A := ⟨a (f i),(IsLocalization.AtPrime.to_map_mem_maximal_iff A q _).mpr (hf i)⟩
  let t (i) := toCotangentSpace A (v i)
  let S := Submodule.span (ResidueField A) (t '' {j}ᶜ)
  have hne : S.mkQ (t j) ≠ 0 := mt (Submodule.Quotient.mk_eq_zero S).mp
    (((tangent_iff q f hf).mp h).notMem_span j)
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_ne_zero (ResidueField A) hne
  have : CharP A p := CharP.of_ringHom_of_ne_zero a p hp.ne_zero
  obtain ⟨D,hD,hD'⟩ := absolute (R := A) hp
  let δ (z : P) := w (L (S.mkQ (D (a z))))
  have he (i) : δ (f i) = w (L (S.mkQ (t i))) := by
    unfold δ t
    rw [← hD']
  refine ⟨δ,⟨fun x y => ?_,fun x y => ?_⟩,?_,fun i hi => ?_⟩
  · simp only [δ,map_add]
  · simp only [δ,map_mul,hD]
    have hsm (x : A) (u : CotangentSpace A) : x • u = r x • u :=
      (algebraMap_smul (ResidueField A) x u).symm
    simp only [hsm,map_add,map_smul,smul_eq_mul,map_mul,hw]
  · rw [he]
    exact (map_ne_zero_iff w w.injective).mpr hL
  · have : S.mkQ (t i) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr
      (Submodule.subset_span ⟨i,hi,rfl⟩)
    rw [he,this,map_zero,map_zero]

variable (U : Ultrafilter ℕ) (k : ℕ → Type u) [∀ i, Field (k i)]

theorem tangent_transfer (hp : p.Prime) [∀ i, CharP (k i) p]
    (hr : ∀ i, pRankBound (k i) p b)
    (Q : ∀ i, Ideal (Ultra.Poly k σ i)) [∀ i, (Q i).IsPrime]
    (f : ι → MvPolynomial σ (Star U k)) (g : ι → ∀ i, Ultra.Poly k σ i)
    (hg : ∀ j, embed U k σ (f j) = mk U _ (g j))
    (hf : ∀ j, f j ∈ (internal U Q).comap (embed U k σ)) :
    TangentIndependent ((internal U Q).comap (embed U k σ)) f ↔
      ∀ᶠ i in U, TangentIndependent (Q i) (fun j => g j i) := by
  let q := (internal U Q).comap (embed U k σ)
  have hq : (internal U Q).IsPrime := (internal_prime _).mpr
      (Eventually.of_forall fun i => inferInstance)
  have : q.IsPrime := hq.comap _
  constructor
  · intro h
    let F := fun i => ResidueField (Localization.AtPrime (Q i))
    let ρ := fun i => (residue (Localization.AtPrime (Q i))).comp
      (algebraMap (Ultra.Poly k σ i) (Localization.AtPrime (Q i)))
    let r := (induce U ρ).comp (embed U k σ)
    have hρ (i x) : ρ i x = 0 ↔ x ∈ Q i :=
      (residue_eq_zero_iff _).trans (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _)
    have hr' (x) : r x = 0 ↔ x ∈ q := by
      obtain ⟨b,hb⟩ := onto U _ (embed U k σ x)
      rw [show r x = _ from RingHom.comp_apply _ _ _,← hb,induce_mk,mk_zero_iff]
      change _ ↔ embed U k σ x ∈ internal U Q
      rw [← hb,internal_mem]
      exact eventually_congr (Eventually.of_forall fun i => hρ i _)
    have hchar : CharP (Star U k) p := star_char U k hp
    have : CharP (Star U F) p := CharP.of_ringHom_of_ne_zero r p hp.ne_zero
    choose D hD hn hd using has_dual (q := q) hp r hr' f hf h
    choose d hd' hc using fun j => lift_poly U k F hp hr ρ (D j) (hD j)
    have hm : ∀ᶠ i in U, ∀ j, g j i ∈ Q i := eventually_all.mpr fun j =>
      (internal_mem Q _).mp (hg j ▸ (show embed U k σ (f j) ∈ internal U Q from hf j))
    have hn' : ∀ᶠ i in U, ∀ j, d j i (g j i) ≠ 0 := eventually_all.mpr fun j =>
      (mk_ne_zero_iff U).mp ((hc j _ _ (hg j)) ▸ hn j)
    have h₀ : ∀ᶠ i in U, ∀ j l, l ≠ j → d j i (g l i) = 0 := by
      refine eventually_all.mpr fun j => eventually_all.mpr fun l => ?_
      by_cases he : l = j
      · simp [he]
      exact ((mk_zero_iff U).mp ((hc j _ _ (hg l)).symm.trans (hd j l he))).mono fun _ h _ => h
    filter_upwards [hm,hn',h₀] with i h₁ h₂ h₃
    exact tangent_of_dual (hρ i) _ h₁ fun j => ⟨_,hd' j i,h₂ j,h₃ j⟩
  · intro h
    rintro c ⟨j,hj⟩ b hb he
    have hle : (internal U Q)^2 ≤ internal U (fun i => Q i ^2) := by
      rw [pow_two]
      apply Ideal.mul_le.mpr
      intro x hx y hy
      obtain ⟨x,rfl⟩ := onto U _ x
      obtain ⟨y,rfl⟩ := onto U _ y
      rw [← map_mul,internal_mem]
      filter_upwards [(internal_mem Q _).mp hx,(internal_mem Q _).mp hy] with i hx hy
      rw [pow_two]
      exact Ideal.mul_mem_mul hx hy
    have he' : embed U k σ (b * ∑ i, c i * f i) ∈ internal U (fun i => Q i ^2) := by
      apply hle
      have hmem := Ideal.mem_map_of_mem (embed U k σ) he
      rw [Ideal.map_pow] at hmem
      exact Ideal.pow_right_mono Ideal.map_comap_le 2 hmem
    choose a ha using fun j => onto U _ (embed U k σ (c j))
    obtain ⟨s,hs⟩ := onto U _ (embed U k σ b)
    have hh : ∀ᶠ i in U, s i ∉ Q i := by
      rw [Ultrafilter.eventually_not,← internal_mem,hs]
      exact hb
    have hh' : ∀ᶠ i in U, a j i ∉ Q i := by
      rw [Ultrafilter.eventually_not,← internal_mem,ha]
      exact hj
    rw [map_mul,map_sum] at he'
    simp only [map_mul,← ha,hg,← hs] at he'
    simp only [← map_mul,← map_sum,internal_mem,Pi.mul_apply,
      Finset.sum_apply] at he'
    obtain ⟨i,hi,hi',hi'',hi'''⟩ := (h.and (hh.and (hh'.and he'))).exists
    exact hi (fun j => a j i) ⟨j,hi''⟩ _ hi' hi'''

end BCHM.Bounded.Resolve
end

/-! # A finite local test for regular quotients

In a regular ambient ring a quotient is regular exactly when a subset
of the displayed equations generates the ideal and is independent in
the cotangent space. For necessity, the regular quotient theorem gives
a system of parameters with an initial segment generating the ideal.
Thus intersection with the square of the maximal ideal equals the
product with the maximal ideal. Nakayama now lets us select the desired
subset among the original equations.
-/
@[expose] public noncomputable section
open scoped Classical
open IsLocalRing Module
universe u
namespace BCHM.Bounded.Resolve
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000
variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {ι : Type} [Fintype ι]
local notation "m" => (maximalIdeal R)
local notation "K" => ResidueField R
local notation "t" => toCotangentSpace R

theorem extendParams (v : ι → m) (hi : LinearIndependent K (t ∘ v)) :
    ∃ (n : ℕ) (s : Fin n → R) (j : ι ↪ Fin n),
      ringKrullDim R = n ∧ Ideal.span (Set.range s) = m ∧
      ∀ i, s (j i) = (v i).val := by
  let V := t ∘ v
  let A := hi.linearIndepOn_id.extend (Set.subset_univ (Set.range V))
  let b : Module.Basis A K (CotangentSpace R) := Module.Basis.extend hi.linearIndepOn_id
  have : Finite A := Module.Finite.finite_basis b
  letI := Fintype.ofFinite A
  let e := Fintype.equivFin A
  let j : ι ↪ A := ⟨fun i => ⟨V i,hi.linearIndepOn_id.subset_extend _ (Set.mem_range_self i)⟩,
    fun _ _ h => hi.injective (congrArg Subtype.val h)⟩
  have h (z : A) : ∃ a : m, t a = b z ∧ ∀ i, z = j i → a = v i := by
    by_cases hz : z ∈ Set.range j
    · obtain ⟨i,rfl⟩ := hz
      exact ⟨v i,(Module.Basis.extend_apply_self hi.linearIndepOn_id (j i)).symm,
        fun l hl => congrArg v (j.injective hl)⟩
    obtain ⟨a,ha⟩ := (maximalIdeal R).toCotangent_surjective (b z)
    exact ⟨a,ha,fun i hi => (hz ⟨i,hi.symm⟩).elim⟩
  choose a ha hj using h
  have hsp : Submodule.span R (Set.range a) = ⊤ := by
    rw [← CotangentSpace.span_image_eq_top_iff,← Set.range_comp]
    exact (congrArg (fun f => Submodule.span K (Set.range f))
      (show t ∘ a = b from funext ha)).trans b.span_eq
  refine ⟨Fintype.card A,(maximalIdeal R).subtype ∘ a ∘ e.symm,j.trans e.toEmbedding,?_,?_,?_⟩
  · rw [← Module.finrank_eq_card_basis b]
    exact ((IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance).symm
  · change Submodule.span R (Set.range ((maximalIdeal R).subtype ∘ a ∘ e.symm)) = m
    rw [Set.range_comp (maximalIdeal R).subtype,e.symm.surjective.range_comp,← Submodule.map_span,hsp,
      Submodule.map_top,Submodule.range_subtype]
  · intro i
    simp only [Function.comp_apply,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply,hj _ i rfl,Submodule.subtype_apply]

theorem no_quadratic (I : Ideal R) (h : IsRegularLocalRing (R ⧸ I)) :
    I ⊓ m^2 ≤ m*I := by
  obtain ⟨xs,hx,hl,c,hc,he,_⟩ := IsRegularLocalRing.exists_ofList_eq_maximalIdeal_length_eq_spanFinrank_and_ofList_take_eq I h
  let u : Fin xs.length → m := fun i => ⟨xs[i.val],by
    rw [← hx]
    exact Ideal.subset_span (List.getElem_mem _)⟩
  have hi : LinearIndependent K (t ∘ u) :=
    Stacks.RegularLocalRing.KernelRegularity.linearIndependent_mkQ_of_length_eq_spanFinrank xs hx hl u (fun _ => rfl)
  let v := u ∘ Fin.castLE hc
  have hv := hi.comp (Fin.castLE hc) (Fin.castLE_injective hc)
  have he' : I = Ideal.span (Set.range fun i => (v i).val) := by
    have e : xs.take c = List.ofFn (fun i => (v i).val) := by
      apply List.ext_getElem
      · simp [hc]
      intro i hi hi'
      simp [v,u]
    rw [← he,e,Ideal.ofList]
    congr 1
    ext x
    simp
  intro a ha
  obtain ⟨b,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp (he' ▸ ha.1)
  have hz : ∑ i, residue R (b i) • t (v i) = 0 := by
    have hq : t (∑ i, b i • v i) = 0 := by
      apply ((maximalIdeal R).toCotangent_eq_zero _).mpr
      change ((maximalIdeal R).subtype (∑ i, b i • v i)) ∈ m^2
      simp only [map_sum,map_smul,Submodule.subtype_apply,smul_eq_mul]
      exact ha.2
    rw [map_sum] at hq
    exact (Finset.sum_congr rfl fun i _ => (map_smulₛₗ (toCotangentSpace R) _ _).symm).trans hq
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul
    ((residue_eq_zero_iff _).mp (Fintype.linearIndependent_iff.mp hv _ hz i))
    (he'.symm ▸ Ideal.subset_span (Set.mem_range_self i))

theorem regular_iff (f : ι → m) :
    let I := Ideal.span (Set.range fun i => (f i).val)
    IsRegularLocalRing (R ⧸ I) ↔ ∃ S : Finset ι,
      I = Ideal.span (Set.range fun i : S => (f i.val).val) ∧
      LinearIndependent K (fun i : S => t (f i.val)) := by
  let I := Ideal.span (Set.range fun i => (f i).val)
  constructor
  · intro h
    have hsq := no_quadratic I h
    let v := t ∘ f
    obtain ⟨κ,a,hin,hsp,hi⟩ := exists_linearIndependent' K v
    letI := Fintype.ofInjective a hin
    let S := Finset.univ.image a
    have e : Set.range a = (S : Set ι) := by simp [S]
    let u : κ ≃ S := Equiv.ofInjective a hin |>.trans (Equiv.subtypeEquivRight (fun x => Set.ext_iff.mp e x))
    refine ⟨S,?_,(linearIndependent_equiv u).mp hi⟩
    let J := Ideal.span (Set.range fun i : S => (f i.val).val)
    have hle : J ≤ I := Ideal.span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      exact Ideal.subset_span (Set.mem_range_self i.val))
    apply le_antisymm _ hle
    apply Submodule.le_of_le_smul_of_le_jacobson (I := m) (IsNoetherian.noetherian _)
      (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal])
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
      (show v i ∈ Submodule.span K (Set.range (v ∘ a)) by rw [hsp]; exact Submodule.subset_span (Set.mem_range_self i))
    choose b hb using fun j => residue_surjective (c j)
    let y : m := ∑ j, b j • f (a j)
    have hy : y.val ∈ J := by
      change (maximalIdeal R).subtype _ ∈ J
      rw [map_sum]
      refine Ideal.sum_mem _ fun j _ => ?_
      rw [map_smul,smul_eq_mul]
      exact J.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self (u j)))
    have hq : y.val - (f i).val ∈ m^2 := by
      rw [← Ideal.toCotangent_eq]
      unfold y
      rw [map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hc
      rw [← hb j]
      exact map_smulₛₗ (toCotangentSpace R) _ _
    have hz := hsq (show y.val - (f i).val ∈ I ⊓ m^2 from
      ⟨I.sub_mem (hle hy) (Ideal.subset_span (Set.mem_range_self i)),hq⟩)
    exact Submodule.mem_sup.mpr ⟨y.val,hy,_,(m*I).neg_mem hz,by abel⟩
  rintro ⟨S,he,hi⟩
  obtain ⟨n,x,j,hd,hs,hj⟩ := extendParams (fun i : S => f i.val) hi
  let T := Finset.univ.image j
  have ht : x '' (T : Set (Fin n)) = Set.range fun i : S => (f i.val).val := by
    rw [Finset.coe_image,Finset.coe_univ,Set.image_univ,← Set.range_comp]
    exact congrArg Set.range (funext hj)
  rw [he,← ht]
  exact Dilution.paramQuotient hd x hs T

end BCHM.Bounded.Resolve
end

/-! # Uniform regularity recognition on affine charts

A local equation belongs to a finitely generated ideal precisely when
some multiple with denominator outside the prime belongs to the ideal.
Flatness permits descent of that condition along the standard polynomial
ring map. Combined with the cotangent test this transfers regularity in
both directions.
-/
@[expose] public noncomputable section
open scoped Classical
open IsLocalRing Filter
universe u
namespace BCHM.Bounded.Resolve
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000
open Ultra
variable {P R : Type u} [CommRing P] [CommRing R] {ι : Type} [Fintype ι]
    {p b n : ℕ}

def LocalMem (q : Ideal P) (f : ι → P) (a : P) : Prop :=
  ∃ s ∉ q, s * a ∈ Ideal.span (Set.range f)

set_option maxHeartbeats 1000000 in
theorem local_of_flat (e : P →+* R) (he : e.Flat) (q : Ideal R)
    (f : ι → P) (a : P) :
    LocalMem (q.comap e) f a ↔ LocalMem q (e ∘ f) (e a) := by
  let _ := e.toAlgebra
  have : Module.Flat P R := he
  constructor
  · rintro ⟨s,hs,ha⟩
    refine ⟨e s,hs,?_⟩
    rw [← map_mul,Set.range_comp,← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ ha
  rintro ⟨s,hs,ha⟩
  obtain ⟨t,ht⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha
  let v : Option ι → P := fun i => i.elim (-a) f
  let w : Option ι → R := fun i => i.elim s t
  have h : ∑ i, v i • w i = 0 := by
    rw [Fintype.sum_option]
    change (-a) • s + ∑ i, f i • t i = 0
    simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra,map_neg,neg_mul,
      mul_comm _ (t _),mul_comm _ s]
    rw [mul_neg]; exact neg_add_eq_zero.mpr ht.symm
  obtain ⟨l,c,y,hc,hy⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := v) (x := w) h
  obtain ⟨j,hj⟩ : ∃ j, e (c none j) ∉ q := by
    by_contra! hn
    apply hs
    rw [show s = _ from hc none]
    exact Ideal.sum_mem _ fun j _ => q.mul_mem_right _ (hn j)
  refine ⟨c none j,hj,Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun i => c (some i) j,?_⟩⟩
  have he' := hy j
  rw [Fintype.sum_option] at he'
  change -a * c none j + ∑ i, f i * c (some i) j = 0 at he'
  rw [neg_mul,neg_add_eq_zero,mul_comm a] at he'
  exact (Finset.sum_congr rfl (fun i _ => mul_comm _ _)).trans he'.symm

theorem local_transfer (U : Ultrafilter ℕ) (k : ℕ → Type u) [∀ i, Field (k i)]
    (Q : ∀ i, Ideal (Bounded.Poly n (k i)))
    (f : ι → Bounded.Poly n (Star U k)) (g : ι → ∀ i, Bounded.Poly n (k i))
    (hg : ∀ j, embed U k (Fin n) (f j) = mk U _ (g j))
    (a : Bounded.Poly n (Star U k)) (b : ∀ i, Bounded.Poly n (k i))
    (hb : embed U k (Fin n) a = mk U _ b) :
    LocalMem ((internal U Q).comap (embed U k (Fin n))) f a ↔
      ∀ᶠ i in U, LocalMem (Q i) (fun j => g j i) (b i) := by
  rw [local_of_flat _ (Ultra.flat U k n),hb,show embed U k (Fin n) ∘ f = _ from funext hg]
  constructor
  · rintro ⟨s,hs,he⟩
    obtain ⟨v,rfl⟩ := onto U _ s
    rw [internal_mem,← Ultrafilter.eventually_not] at hs
    rw [← map_mul,span_iff U g] at he
    exact (hs.and he).mono fun i h => ⟨v i,h⟩
  intro h
  have h' : ∀ᶠ i in U, ∃ s, s ∉ Q i ∧ s * b i ∈ Ideal.span (Set.range fun j => g j i) := h
  by_contra hn
  simp only [LocalMem,not_exists,not_and] at hn
  have hh : ∀ᶠ i in U, ∀ s, s ∉ Q i → s*b i ∉ Ideal.span (Set.range fun j => g j i) := by
    refine (all_iff _).mpr fun s => ?_
    rw [Ultrafilter.eventually_imp,Ultrafilter.eventually_not,← internal_mem,Ultrafilter.eventually_not]
    intro hs hs'
    exact hn (mk U _ s) hs (by rw [← map_mul,span_iff U g]; exact hs')
  obtain ⟨i,hi,s,hs,he⟩ := (hh.and h').exists
  exact hi s hs he

theorem test [IsRegularRing P] (q : Ideal P) [q.IsPrime] (f : ι → P) (hf : ∀ i, f i ∈ q) :
    IsRegularLocalRing (Localization.AtPrime q ⧸
      Ideal.span (Set.range fun i => algebraMap P (Localization.AtPrime q) (f i))) ↔
    ∃ S : Finset ι, (∀ i, LocalMem q (fun j : S => f j.val) (f i)) ∧
      TangentIndependent q (fun j : S => f j.val) := by
  let A := Localization.AtPrime q
  let a := algebraMap P A
  let v (i) : maximalIdeal A := ⟨a (f i),(IsLocalization.AtPrime.to_map_mem_maximal_iff A q _).mpr (hf i)⟩
  have : IsRegularLocalRing A := (isRegularRing_iff.mp inferInstance) q
  refine (regular_iff v).trans (exists_congr fun S => and_congr ?_
    (tangent_iff q (fun i : S => f i.val) (fun j => hf j.val)).symm)
  let J := Ideal.span (Set.range fun j : S => f j.val)
  have he : J.map a = Ideal.span (Set.range fun j : S => a (f j.val)) := by
    rw [show J = _ from rfl,Ideal.map_span,← Set.range_comp]
    rfl
  have hle : J.map a ≤ Ideal.span (Set.range fun i => a (f i)) := by
    rw [he]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.subset_span (Set.mem_range_self i.val)
  change Ideal.span (Set.range fun i => a (f i)) = Ideal.span (Set.range fun j : S => a (f j.val)) ↔ _
  rw [← he,le_antisymm_iff, and_iff_left hle,Ideal.span_le,Set.range_subset_iff]
  exact forall_congr' fun i => IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl A J _

end BCHM.Bounded.Resolve
end

/-! # Lifting part of a regular system of parameters across a quotient

The classes of the lifted parameter functions together with the classes
of minimal defining equations are independent in the ambient cotangent
space. This criterion eliminates all choices of parameters outside the
given family and involves just one finitely indexed independence test.
-/
@[expose] public noncomputable section
open scoped Classical
open IsLocalRing
universe u
namespace BCHM.Bounded.Resolve
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000
variable {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    {ι σ : Type} [Fintype ι] [Fintype σ]

def Independent (v : ι → R) : Prop :=
  ∀ a : ι → R, ∑ i, a i * v i ∈ maximalIdeal R ^ 2 → ∀ i, a i ∈ maximalIdeal R

theorem independent_iff (v : ι → maximalIdeal R) :
    Independent (fun i => (v i).val) ↔
    LinearIndependent (ResidueField R) (toCotangentSpace R ∘ v) := by
  have he (a : ι → R) : (∑ i, residue R (a i) • toCotangentSpace R (v i)) = 0 ↔
      ∑ i, a i * (v i).val ∈ maximalIdeal R ^ 2 := by
    have h : (∑ i, residue R (a i) • toCotangentSpace R (v i)) =
        toCotangentSpace R (∑ i, a i • v i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun _ _ => (map_smulₛₗ _ _ _).symm
    rw [h,toCotangentSpace_apply,Ideal.toCotangent_eq_zero]
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,smul_eq_mul]
  constructor
  · intro h
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    choose a ha using fun j => residue_surjective (R := R) (c j)
    rw [← ha]
    apply (residue_eq_zero_iff _).mpr
    exact h a ((he a).mp (by simp_rw [ha]; exact hc)) i
  intro h a ha i
  exact (residue_eq_zero_iff _).mp (Fintype.linearIndependent_iff.mp h _ ((he a).mpr ha) i)

theorem quotient_independent (π : R →+* S) (hπ : Function.Surjective π)
    (f : ι → R) (hf : RingHom.ker π = Ideal.span (Set.range f))
    (v : σ → R) (hv : ∀ j, v j ∈ maximalIdeal R) :
    Independent (Sum.elim f v) ↔ Independent f ∧ Independent (π ∘ v) := by
  have hl : IsLocalHom π := IsLocalHom.of_surjective π hπ
  have hm (x : R) : π x ∈ maximalIdeal S ↔ x ∈ maximalIdeal R := by
    rw [← Ideal.mem_comap,maximalIdeal_comap]
  have ht (x : R) : π x ∈ maximalIdeal S ^ 2 ↔
      ∃ y ∈ maximalIdeal R ^ 2, π y = π x := by
    rw [← map_maximalIdeal_of_surjective π hπ,← Ideal.map_pow]
    exact Ideal.mem_map_iff_of_surjective π hπ
  constructor
  · intro h
    constructor
    · intro a ha i
      refine h (Sum.elim a (fun _ => 0)) ?_ (Sum.inl i)
      simpa [Fintype.sum_sum_type] using ha
    intro a ha i
    choose b hb using fun i => hπ (a i)
    let x := ∑ j, b j * v j
    have hx : π x ∈ maximalIdeal S ^ 2 := by
      simpa only [x,map_sum,map_mul,hb,Function.comp_apply] using ha
    obtain ⟨y,hy,he⟩ := (ht x).mp hx
    have hyx : y-x ∈ Ideal.span (Set.range f) := by
      rw [← hf,RingHom.mem_ker,map_sub,he,sub_self]
    obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hyx
    have hsum : ∑ i, Sum.elim c b i * Sum.elim f v i ∈ maximalIdeal R ^ 2 := by
      simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hc,sub_add_cancel]
      rwa [show (∑ j, b j * v j) = x from rfl,sub_add_cancel]
    exact hb i ▸ (hm _).mpr (h (Sum.elim c b) hsum (Sum.inr i))
  rintro ⟨h₁,h₂⟩ a ha
  let x := ∑ i, a (Sum.inl i) * f i
  let y := ∑ j, a (Sum.inr j) * v j
  have hz : x + y ∈ maximalIdeal R ^ 2 := by
    simpa only [x,y,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using ha
  have hx : π x = 0 := by
    rw [← RingHom.mem_ker,hf]
    exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun i => a (Sum.inl i),rfl⟩
  have hy : π y ∈ maximalIdeal S ^ 2 := by
    have h := (ht (x+y)).mpr ⟨_,hz,rfl⟩
    rwa [map_add,hx,zero_add] at h
  have hb (j) : a (Sum.inr j) ∈ maximalIdeal R := by
    apply (hm _).mp
    exact h₂ (fun i => π (a (Sum.inr i))) (by simpa only [Function.comp_apply,y,map_sum,map_mul] using hy) j
  rintro (i|j)
  · have hy' : y ∈ maximalIdeal R ^ 2 := by
      rw [sq]
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (hb i) (hv i)
    exact h₁ (fun i => a (Sum.inl i)) (by simpa only [add_sub_cancel_right] using
      (maximalIdeal R ^ 2 : Ideal R).sub_mem hz hy') i
  exact hb j

end BCHM.Bounded.Resolve
end

/-! # Uniform recognition of a part of a parameter system -/
@[expose] public noncomputable section
open scoped Classical
open IsLocalRing Filter
universe u
namespace BCHM.Bounded.Resolve
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000
open Ultra
variable {P S : Type u} [CommRing P] [CommRing S] [IsLocalRing S]
    {ι σ : Type} [Fintype ι] [Fintype σ]

def Test (q : Ideal P) (f : ι → P) (v : σ → P) : Prop :=
  ∃ s : Finset ι, (∀ i, LocalMem q (fun j : s => f j.val) (f i)) ∧
    TangentIndependent q (Sum.elim (fun j : s => f j.val) v)

theorem test_iff [IsRegularRing P] (q : Ideal P) [q.IsPrime] (f : ι → P) (v : σ → P)
    (hf : ∀ i, f i ∈ q) (hv : ∀ j, v j ∈ q)
    (π : Localization.AtPrime q →+* S) (hπ : Function.Surjective π)
    (he : RingHom.ker π = Ideal.span (Set.range fun i =>
      algebraMap P (Localization.AtPrime q) (f i))) :
    Test q f v ↔ IsRegularLocalRing S ∧
      Independent (fun i => π (algebraMap P (Localization.AtPrime q) (v i))) := by
  let R := Localization.AtPrime q
  let l := algebraMap P R
  let I := Ideal.span (Set.range fun i => l (f i))
  let e : (R ⧸ I) ≃+* S :=
    (Ideal.quotEquivOfEq he.symm).trans (RingHom.quotientKerEquivOfSurjective hπ)
  have hR : IsRegularLocalRing S ↔ IsRegularLocalRing (R ⧸ I) :=
    ⟨fun _ => IsRegularLocalRing.of_ringEquiv e.symm, fun _ => IsRegularLocalRing.of_ringEquiv e⟩
  rw [hR,test q f hf,← exists_and_right]
  refine exists_congr fun s => ?_
  rw [and_assoc]
  apply and_congr_right
  intro h
  let u : s → P := fun i => f i.val
  have hk : RingHom.ker π = Ideal.span (Set.range (l ∘ u)) := by
    rw [he]
    apply le_antisymm
    · rw [Set.range_comp,← Ideal.map_span,Ideal.span_le,Set.range_subset_iff]
      exact fun i => (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl R _ _).mpr (h i)
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.subset_span (Set.mem_range_self i.val)
  have hm (j) : l (v j) ∈ maximalIdeal R := (IsLocalization.AtPrime.to_map_mem_maximal_iff R q _).mpr (hv j)
  have ht {τ : Type} [Fintype τ] (x : τ → P) (hx : ∀ i, x i ∈ q) :
      TangentIndependent q x ↔ Independent (l ∘ x) :=
    (tangent_iff q x hx).trans (independent_iff (fun i =>
      ⟨l (x i),(IsLocalization.AtPrime.to_map_mem_maximal_iff R q _).mpr (hx i)⟩)).symm
  have he' : l ∘ Sum.elim u v = Sum.elim (l ∘ u) (l ∘ v) := funext (fun i => by cases i <;> rfl)
  erw [ht (Sum.elim u v) (by rintro (i|j); exact hf _;exact hv _),he',
    quotient_independent π hπ (l ∘ u) hk (l ∘ v) hm,ht u (fun i => hf _)]
  rfl

variable {n p b : ℕ}
theorem test_transfer (U : Ultrafilter ℕ) (k : ℕ → Type u) [∀ i, Field (k i)]
    (hp : p.Prime) [∀ i, CharP (k i) p] (hr : ∀ i, pRankBound (k i) p b)
    (Q : ∀ i, Ideal (Bounded.Poly n (k i))) [∀ i, (Q i).IsPrime]
    (f : ι → Bounded.Poly n (Star U k)) (g : ι → ∀ i, Bounded.Poly n (k i))
    (hg : ∀ j, embed U k (Fin n) (f j) = mk U _ (g j))
    (v : σ → Bounded.Poly n (Star U k)) (w : σ → ∀ i, Bounded.Poly n (k i))
    (hw : ∀ j, embed U k (Fin n) (v j) = mk U _ (w j))
    (hf : ∀ j, f j ∈ (internal U Q).comap (embed U k (Fin n)))
    (hv : ∀ j, v j ∈ (internal U Q).comap (embed U k (Fin n))) :
    Test ((internal U Q).comap (embed U k (Fin n))) f v ↔
      ∀ᶠ i in U, Test (Q i) (fun j => g j i) (fun j => w j i) := by
  unfold Test
  rw [Ultrafilter.eventually_exists_iff]
  refine exists_congr fun s => ?_
  rw [eventually_and,eventually_all]
  refine and_congr (forall_congr' fun i =>
    local_transfer U k Q _ _ (fun j : s => hg j.val) _ _ (hg i)) ?_
  have h := tangent_transfer U k hp hr Q (Sum.elim (fun j : s => f j.val) v)
    (Sum.elim (fun j : s => g j.val) w)
    (by rintro (j|j);exact hg _;exact hw _) (by rintro (j|j);exact hf _;exact hv _)
  refine h.trans (eventually_congr (Eventually.of_forall fun i => ?_))
  have he : (fun j : s ⊕ σ => Sum.elim (fun j : s => g j.val) w j i) =
      Sum.elim (fun j : s => g j.val i) (fun j => w j i) :=
    funext fun j => by cases j <;> rfl
  rw [he]

end BCHM.Bounded.Resolve
end

/-! # Transferring tests to the points of a presented algebra -/
@[expose] public noncomputable section
open scoped Classical
open Filter IsLocalRing
universe u
namespace BCHM.Bounded.Resolve
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000
open Ultra
variable {P A : Type u} [CommRing P] [CommRing A] [IsDomain A]
    {ι σ : Type} [Fintype ι] [Fintype σ]

theorem localPresentation (e : P →+* A) (he : Function.Surjective e)
    (x : PrimeSpectrum A) (q : Ideal P) [q.IsPrime] (hq : q = x.asIdeal.comap e) :
    ∃ t : Localization.AtPrime q →+* Localization.AtPrime x.asIdeal,
      Function.Surjective t ∧
      (∀ a, t (algebraMap _ (Localization.AtPrime q) a) =
        algebraMap A (Localization.AtPrime x.asIdeal) (e a)) ∧
      RingHom.ker t = (RingHom.ker e).map (algebraMap P (Localization.AtPrime q)) := by
  let R := Localization.AtPrime q
  let S := Localization.AtPrime x.asIdeal
  have hm : q.primeCompl.map e = x.asIdeal.primeCompl := by
    ext a
    constructor
    · rintro ⟨z,hz,rfl⟩
      change z ∉ q at hz
      rw [hq] at hz
      exact hz
    intro ha
    obtain ⟨b,rfl⟩ := he a
    exact ⟨b,by change b ∉ q; rw [hq];exact ha,rfl⟩
  have : IsLocalization (q.primeCompl.map e) S := hm.symm ▸
    (inferInstanceAs (IsLocalization x.asIdeal.primeCompl S))
  let t : R →+* S := IsLocalization.map S e q.primeCompl.le_comap_map
  have ht (a) : t (algebraMap P R a) = algebraMap A S (e a) := IsLocalization.map_eq _ _
  refine ⟨t,IsLocalization.map_surjective_of_surjective q.primeCompl R S he,ht,?_⟩
  have hker : (RingHom.ker t).under P = RingHom.ker e := by
    ext a
    change t (algebraMap P R a) = 0 ↔ e a = 0
    rw [ht]
    exact map_eq_zero_iff _ (IsLocalization.injective S x.asIdeal.primeCompl_le_nonZeroDivisors)
  rw [← hker,IsLocalization.map_under q.primeCompl]

def Parameters (x : PrimeSpectrum A) (v : σ → A) : Prop :=
  let l := algebraMap A (Localization.AtPrime x.asIdeal)
  IsRegularLocalRing (Localization.AtPrime x.asIdeal) ∧ Independent (l ∘ v)

theorem presented_test [IsRegularRing P] (e : P →+* A) (he : Function.Surjective e)
    (x : PrimeSpectrum A) (q : Ideal P) [q.IsPrime] (hq : q = x.asIdeal.comap e)
    (f : ι → P) (hf : RingHom.ker e = Ideal.span (Set.range f))
    (v : σ → P) (hv : ∀ i, v i ∈ q) : Test q f v ↔ Parameters x (e ∘ v) := by
  obtain ⟨t,hs,ht,hk⟩ := localPresentation e he x q hq
  rw [hf,Ideal.map_span,← Set.range_comp] at hk
  have hm (i) : f i ∈ q := by
    have h : f i ∈ RingHom.ker e := hf.symm ▸ Ideal.subset_span (Set.mem_range_self i)
    rw [hq,Ideal.mem_comap,RingHom.mem_ker.mp h]
    exact zero_mem _
  rw [test_iff q f v hm hv t hs hk]
  simp_rw [ht]
  rfl

variable {n p b : ℕ} {U : Ultrafilter ℕ} {k : ℕ → Type u} [∀ i, Field (k i)]
    {B : ℕ → Type u} [∀ i, CommRing (B i)] [∀ i, IsDomain (B i)]

structure Presentation (U : Ultrafilter ℕ) (k : ℕ → Type u) [∀ i, Field (k i)]
    (n : ℕ) (A : Type u) [CommRing A] (B : ℕ → Type u) [∀ i, CommRing (B i)] where
  standard : Bounded.Poly n (Star U k) →+* A
  st_surj : Function.Surjective standard
  factor : ∀ i, Bounded.Poly n (k i) →+* B i
  fa_surj : ∀ i, Function.Surjective (factor i)
  compatible : (RingHom.ker standard).map (embed U k (Fin n)) =
    internal U (fun i => RingHom.ker (factor i))

theorem internal_eq {R : ℕ → Type u} [∀ i, CommRing (R i)] (I J : ∀ i, Ideal (R i)) :
    internal U I = internal U J ↔ ∀ᶠ i in U, I i = J i := by
  simp only [le_antisymm_iff,internal_le,eventually_and]

namespace Presentation
variable (D : Presentation U k n A B) (x : ∀ i, PrimeSpectrum (B i))
def converges (z : PrimeSpectrum A) : Prop :=
  z.asIdeal.comap D.standard =
    (internal U (fun i => (x i).asIdeal.comap (D.factor i))).comap (embed U k (Fin n))

theorem limit : ∃ z, D.converges x z := by
  let Q := fun i => (x i).asIdeal.comap (D.factor i)
  have hp : (internal U Q).IsPrime := (internal_prime _).mpr (Eventually.of_forall fun _ => inferInstance)
  let q := (internal U Q).comap (embed U k (Fin n))
  have h : RingHom.ker D.standard ≤ q := by
    rw [show q = _ from rfl,← Ideal.map_le_iff_le_comap,D.compatible]
    refine (internal_le _ _).mpr (Eventually.of_forall fun i a ha => ?_)
    change D.factor i a ∈ (x i).asIdeal
    rw [RingHom.mem_ker.mp ha]
    exact zero_mem _
  have he : (q.map D.standard).comap D.standard = q := by
    rw [Ideal.comap_map_of_surjective _ D.st_surj]
    exact sup_eq_left.mpr h
  have : (q.map D.standard).IsPrime := Ideal.map_isPrime_of_surjective D.st_surj h
  exact ⟨⟨_,this⟩,he⟩

theorem vanishing {z : PrimeSpectrum A} (hz : D.converges x z)
    (v : Bounded.Poly n (Star U k)) (w : ∀ i, Bounded.Poly n (k i))
    (hw : embed U k (Fin n) v = Ultra.mk U _ w) :
    D.standard v ∈ z.asIdeal ↔ ∀ᶠ i in U, D.factor i (w i) ∈ (x i).asIdeal := by
  change v ∈ z.asIdeal.comap D.standard ↔ _
  rw [hz,Ideal.mem_comap,hw,internal_mem]
  rfl

theorem equations :
    ∃ (d : ℕ) (f : Fin d → Bounded.Poly n (Star U k)) (g : Fin d → ∀ i, Bounded.Poly n (k i)),
      RingHom.ker D.standard = Ideal.span (Set.range f) ∧
      (∀ j, embed U k (Fin n) (f j) = Ultra.mk U _ (g j)) ∧
      ∀ᶠ i in U, RingHom.ker (D.factor i) = Ideal.span (Set.range fun j => g j i) := by
  obtain ⟨d,f,hf⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Ideal.fg_of_isNoetherianRing (RingHom.ker D.standard))
  choose g hg using fun j => onto U _ (embed U k (Fin n) (f j))
  refine ⟨d,f,g,hf.symm,fun j => (hg j).symm,(internal_eq _ _).mp ?_⟩
  rw [← D.compatible,← hf]
  exact span_map (fun j => (hg j).symm)

theorem parameters {z : PrimeSpectrum A} (hz : D.converges x z)
    (hp : p.Prime) [∀ i, CharP (k i) p] (hr : ∀ i, pRankBound (k i) p b)
    (v : σ → Bounded.Poly n (Star U k)) (w : σ → ∀ i, Bounded.Poly n (k i))
    (hw : ∀ j, embed U k (Fin n) (v j) = Ultra.mk U _ (w j))
    (hv : ∀ j, D.standard (v j) ∈ z.asIdeal) :
    Parameters z (D.standard ∘ v) ↔
      ∀ᶠ i in U, Parameters (x i) (fun j => D.factor i (w j i)) := by
  obtain ⟨d,f,g,hf,hg,he⟩ := D.equations
  let Q := fun i => (x i).asIdeal.comap (D.factor i)
  let q := (internal U Q).comap (embed U k (Fin n))
  have hp' : (internal U Q).IsPrime := (internal_prime _).mpr (Eventually.of_forall fun _ => inferInstance)
  have hm (j) : f j ∈ q := by
    have h : f j ∈ RingHom.ker D.standard := hf.symm ▸ Ideal.subset_span (Set.mem_range_self j)
    change f j ∈ (internal U Q).comap (embed U k (Fin n))
    rw [← hz,Ideal.mem_comap,RingHom.mem_ker.mp h]
    exact zero_mem _
  have ht (j) : v j ∈ q := by
    change v j ∈ (internal U Q).comap (embed U k (Fin n))
    rw [← hz]
    exact hv j
  have hu : ∀ᶠ i in U, ∀ j, w j i ∈ Q i :=
    eventually_all.mpr fun j => (D.vanishing x hz _ _ (hw j)).mp (hv j)
  refine (presented_test D.standard D.st_surj z q hz.symm f hf v ht).symm.trans ?_
  refine (test_transfer U k hp hr Q f g hg v w hw hm ht).trans (eventually_congr ?_)
  filter_upwards [he,hu] with i hi hi'
  exact presented_test (D.factor i) (D.fa_surj i) (x i) (Q i) rfl _ hi _ hi'

end Presentation
end BCHM.Bounded.Resolve
end
