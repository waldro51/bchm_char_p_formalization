module

public import BCHM.Session2.FoundationsDuality
public import BCHM.Session3.Frames
public import BCHM.Session3.ParameterForms
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Polynomial.Tower
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.PowerBasis
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.RingTheory.Unramified.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

universe u

/-!
# Monogenic changes of finite projection

A projection may be changed one coordinate at a time by passing through
an intermediate ring monogenic over each of the two polynomial rings.
The last basis coefficient is a generator of the dual even for inseparable
fields. For separable extensions the trace identifies its lattice by the
derivative of the minimal polynomial.
-/

@[expose] public noncomputable section
open Algebra Polynomial
open scoped Classical Pointwise
namespace BCHM.Foundations.Projection

variable {B E L F : Type u} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
  [Field E] [Field L] [Field F] [Algebra B E] [IsFractionRing B E]
  [Algebra B L] [Algebra E L] [IsScalarTower B E L]

def lastCoefficient (p : PowerBasis E L) : L →ₗ[E] E :=
  p.basis.coord ⟨p.dim-1,by have := p.dim_pos;omega⟩

theorem lastCoefficient_pow (p : PowerBasis E L) {m : ℕ} (hm : m < p.dim) :
    lastCoefficient p (p.gen ^ m) = if m = p.dim-1 then 1 else 0 := by
  rw [← show p.basis ⟨m,hm⟩ = p.gen ^ m from p.basis_eq_pow _]
  rw [lastCoefficient,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
  simp only [Fin.ext_iff]

theorem lastCoefficient_ne (p : PowerBasis E L) : lastCoefficient p ≠ 0 := by
  intro h
  have hm : p.dim-1 < p.dim := by have := p.dim_pos;omega
  have he := lastCoefficient_pow p hm
  rw [h,LinearMap.zero_apply,ite_eq_left rfl] at he
  exact zero_ne_one he

theorem lastCoefficient_mem (p : PowerBasis E L) (h : IsIntegral B p.gen)
    {z : L} (hz : z ∈ Algebra.adjoin B {p.gen}) :
    lastCoefficient p z ∈ (algebraMap B E).range := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨f,hf⟩ := hz
  have hz' := h.mem_span_pow (y := z) ⟨f,hf.symm⟩
  have hd : (minpoly B p.gen).natDegree = p.dim := by
    rw [← p.natDegree_minpoly,minpoly.isIntegrallyClosed_eq_field_fractions' E h,
      (minpoly.monic h).natDegree_map]
  clear hf
  rw [hd] at hz'
  induction hz' using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    rw [lastCoefficient_pow p i.isLt]
    split
    · exact one_mem _
    · exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add];exact add_mem hx hy
  | smul c x _ hx =>
    rw [← IsScalarTower.algebraMap_smul E c x,map_smul,smul_eq_mul]
    exact mul_mem (show algebraMap B E c ∈ (algebraMap B E).range from ⟨c,rfl⟩) hx

theorem lastCoefficient_test (p : PowerBasis E L) (h : IsIntegral B p.gen)
    (z : L) : z ∈ Algebra.adjoin B {p.gen} ↔
    ∀ y ∈ Algebra.adjoin B {p.gen}, lastCoefficient p (z*y) ∈ (algebraMap B E).range := by
  let C := Algebra.adjoin B {p.gen}
  let J := (algebraMap B E).range
  have hgen : p.gen ∈ C := Algebra.subset_adjoin (Set.mem_singleton _)
  refine ⟨fun hz _ hy => lastCoefficient_mem p h (mul_mem hz hy),fun hz => ?_⟩
  have hc (i : Fin p.dim) : p.basis.repr z i ∈ J := by
    induction i using WellFounded.induction (measure (fun j : Fin p.dim => p.dim-j.val)).wf with
    | h i ih =>
      let m := p.dim-1-i.val
      have hm : i.val + m = p.dim-1 := by unfold m;omega
      let g (j : Fin p.dim) := p.basis.repr z j * lastCoefficient p (p.gen ^ (j.val+m))
      have hg (j) (hj : j ∈ Finset.univ.erase i) : g j ∈ J := by
        have hne := Finset.ne_of_mem_erase hj
        rcases lt_or_gt_of_ne hne with hji|hji
        · have h : j.val < i.val := hji
          unfold g
          rw [lastCoefficient_pow p (by omega),ite_eq_right (by omega),mul_zero]
          exact zero_mem _
        · have h' : i.val < j.val := hji
          exact mul_mem (ih j (show p.dim-j.val < p.dim-i.val by omega))
            (lastCoefficient_mem p h (pow_mem hgen _))
      have hs : ∑ j, g j ∈ J := by
        have h := hz (p.gen^m) (pow_mem hgen _)
        rw [← p.basis.sum_repr z,Finset.sum_mul,map_sum] at h
        simpa only [g,smul_mul_assoc,map_smul,smul_eq_mul,p.basis_eq_pow,← pow_add] using h
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hs
      have hh := J.sub_mem hs (sum_mem hg)
      rw [add_sub_cancel_left] at hh
      unfold g at hh
      rw [lastCoefficient_pow p (by omega),ite_eq_left hm,mul_one] at hh
      exact hh
  rw [← p.basis.sum_repr z]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  obtain ⟨b,hb⟩ := hc i
  rw [← hb,IsScalarTower.algebraMap_smul,p.basis_eq_pow]
  exact C.smul_mem (pow_mem hgen _) _

theorem monogenic_generator {x : L} (hi : IsIntegral B x)
    (ht : Algebra.adjoin E {x} = ⊤) :
    ∃ f : L →ₗ[E] E, f ≠ 0 ∧ ∀ z : L, z ∈ Algebra.adjoin B {x} ↔
      ∀ y ∈ Algebra.adjoin B {x}, f (z*y) ∈ (algebraMap B E).range := by
  have hi' : IsIntegral E x := hi.tower_top
  let p := (Algebra.adjoin.powerBasis' hi').map
    ((Subalgebra.equivOfEq _ _ ht).trans Subalgebra.topEquiv)
  have he : p.gen = x := by simp [p]
  refine ⟨lastCoefficient p,lastCoefficient_ne p,?_⟩
  simpa only [he] using lastCoefficient_test p (show IsIntegral B p.gen by rw [he];exact hi)

theorem trace_generator [Algebra.IsSeparable E L] [Module.Finite E L]
    {x : L} (hi : IsIntegral B x) (ht : Algebra.adjoin E {x} = ⊤) (z : L) :
    aeval x (derivative (minpoly E x)) * z ∈ Algebra.adjoin B {x} ↔
      ∀ y ∈ Algebra.adjoin B {x}, trace E L (z*y) ∈ (algebraMap B E).range := by
  let d : L := aeval x (derivative (minpoly E x))
  have hd : d ≠ 0 :=
    (Algebra.IsSeparable.isSeparable E x).aeval_derivative_ne_zero (minpoly.aeval _ _)
  let C := (Algebra.adjoin B {x}).toSubmodule
  have hh : z ∈ (traceForm E L).dualSubmodule C ↔
      ∀ y ∈ Algebra.adjoin B {x}, trace E L (z*y) ∈ (algebraMap B E).range := by
    simp only [LinearMap.BilinForm.mem_dualSubmodule,traceForm_apply,Submodule.mem_one,
      C,Subalgebra.mem_toSubmodule,RingHom.mem_range]
  rw [← hh,show (traceForm E L).dualSubmodule C = d⁻¹ • C from
    traceForm_dualSubmodule_adjoin B E ht hi,Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · exact fun h => ⟨d*z,h,by rw [smul_eq_mul,inv_mul_cancel_left₀ hd]⟩
  · rintro ⟨y,hy,rfl⟩
    change d*(d⁻¹ • y) ∈ C
    rwa [smul_eq_mul,mul_inv_cancel_left₀ hd]

section Tower
variable [Algebra L F] {A : Set F} {C : Set L}
  (hone : (1 : L) ∈ C) (hstable : ∀ c ∈ C, ∀ a ∈ A, c • a ∈ A)

include hone hstable in
omit [IsDomain B] [IsIntegrallyClosed B] [IsFractionRing B E] [Algebra B L] [IsScalarTower B E L] in
theorem tower_test {φ : L →ₗ[E] E} (ht : ∀ z, z ∈ C ↔
    ∀ y ∈ C, φ (z*y) ∈ (algebraMap B E).range) (ψ : F →ₗ[L] L) (z : F) :
    (∀ a ∈ A, φ (ψ (z*a)) ∈ (algebraMap B E).range) ↔
      ∀ a ∈ A, ψ (z*a) ∈ C := by
  constructor
  · intro h a ha
    refine (ht _).mpr fun c hc => ?_
    have hp := h (c • a) (hstable c hc a ha)
    rwa [mul_smul_comm,map_smul,smul_eq_mul,mul_comm c] at hp
  · intro h a ha
    simpa only [mul_one] using (ht _).mp (h a ha) 1 hone

variable [Algebra E F] [IsScalarTower E L F] [Module.Finite E L] [Module.Finite L F]

theorem tower_trace [Algebra.IsSeparable E L] {x : L} (hi : IsIntegral B x)
    (hgen : Algebra.adjoin E {x} = ⊤) {A : Set F}
    (hst : ∀ c ∈ Algebra.adjoin B {x}, ∀ a ∈ A, c • a ∈ A) (z : F) :
    (∀ a ∈ A, trace E F (z*a) ∈ (algebraMap B E).range) ↔
      ∀ a ∈ A, aeval x (derivative (minpoly E x)) * trace L F (z*a) ∈ Algebra.adjoin B {x} := by
  constructor
  · intro h a ha
    refine (trace_generator hi hgen _).mpr fun c hc => ?_
    have hp := h (c • a) (hst c hc a ha)
    rwa [← Algebra.trace_trace (S := L),mul_smul_comm,map_smul,smul_eq_mul,mul_comm c] at hp
  · intro h a ha
    simpa only [mul_one,Algebra.trace_trace] using (trace_generator hi hgen _).mp (h a ha) 1 (one_mem _)

end Tower
end BCHM.Foundations.Projection
end

/-!
# The trace lattice at an unramified prime

The diagonal tensor of the unramified local ring projects onto the
identity field embedding. Clearing the denominators on the second
tensor factor makes the resulting coordinates integral by the trace
test, without an assumption of global flatness.
-/

@[expose] public noncomputable section
open Algebra
open scoped Classical TensorProduct
namespace BCHM.Foundations.Projection
variable {B S E F : Type u} [CommRing B] [CommRing S] [Algebra B S]

private theorem tensor_sum (t : S ⊗[B] S) :
    ∃ (n : ℕ) (a b : Fin n → S), t = ∑ i, a i ⊗ₜ[B] b i := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => exact ⟨1,fun _ => a,fun _ => b,by simp⟩
  | add _ _ hx hy =>
    obtain ⟨n,a,b,rfl⟩ := hx
    obtain ⟨m,c,d,rfl⟩ := hy
    exact ⟨n+m,Fin.append a c,Fin.append b d,by simp [Fin.sum_univ_add]⟩

variable [Field E] [Field F] [Algebra E F] [Algebra B E] [Algebra B F]
  [IsScalarTower B E F] [Algebra S F] [IsScalarTower B S F] [IsFractionRing S F]
  [Module.Finite E F] [Algebra.IsSeparable E F]

theorem unramified_trace [Algebra.EssFiniteType B S] [Algebra.FormallyUnramified B S]
    (z : F) (h : ∀ (n : ℕ) (y : Fin n → S), ∃ d : S, IsUnit d ∧ ∀ j,
       IsLocalization.IsInteger S (algebraMap E F
         (Algebra.trace E F (algebraMap S F (d*y j) * z)))) :
    IsLocalization.IsInteger S z := by
  let Ω := AlgebraicClosure E
  let σ : F →ₐ[E] Ω := IsAlgClosed.lift
  let f (τ : F →ₐ[E] Ω) := (τ.restrictScalars B).comp (IsScalarTower.toAlgHom B S F)
  let ev (τ : F →ₐ[E] Ω) : S ⊗[B] S →ₐ[B] Ω :=
    Algebra.TensorProduct.lift (f σ) (f τ) (fun _ _ => mul_comm _ _)
  obtain ⟨t,ht,ht'⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct
    (R := B) (S := S)).mp inferInstance
  have hev (τ : F →ₐ[E] Ω) (hτ : τ ≠ σ) : ev τ t = 0 := by
    by_contra hn
    apply hτ
    have he (x : S) : τ (algebraMap S F x) = σ (algebraMap S F x) := by
      have hh := congrArg (ev τ) (ht x)
      rw [map_mul,map_zero] at hh
      have hh' := (mul_eq_zero.mp hh).resolve_right hn
      rw [map_sub,sub_eq_zero] at hh'
      change f σ 1 * f τ x = f σ x * f τ 1 at hh'
      rw [map_one,one_mul,map_one,mul_one] at hh'
      exact hh'
    apply AlgHom.ext
    intro x
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective S x
    rw [map_div₀,map_div₀,he,he]
  obtain ⟨n,a,b,htsum⟩ := tensor_sum t
  have heval (τ : F →ₐ[E] Ω) : ev τ t =
      ∑ j, σ (algebraMap S F (a j)) * τ (algebraMap S F (b j)) := by
    rw [htsum,map_sum];rfl
  have hσ : ev σ t = 1 := by
    rw [heval]
    rw [htsum,map_sum] at ht'
    have h' : ∑ j, a j*b j = 1 := ht'
    rw [← show σ (algebraMap S F 1) = 1 by simp,← h',map_sum,map_sum]
    simp only [map_mul]
  obtain ⟨d,hd,hd'⟩ := h n b
  choose c hc using hd'
  let w := ∑ j, a j * c j
  have hw : algebraMap S F w = algebraMap S F d * z := by
    apply σ.injective
    change σ (algebraMap S F (∑ j, a j*c j)) = _
    rw [map_sum,map_sum]
    calc
      _ = ∑ j, ∑ τ : F →ₐ[E] Ω,
          σ (algebraMap S F (a j)) * τ (algebraMap S F (b j)) * τ (algebraMap S F d*z) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul,map_mul,hc,AlgHom.commutes,trace_eq_sum_embeddings Ω,Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [map_mul (algebraMap S F),map_mul τ,map_mul τ,map_mul τ]
        ring
      _ = ∑ τ : F →ₐ[E] Ω, ev τ t * τ (algebraMap S F d*z) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun τ _ => by rw [heval,Finset.sum_mul]
      _ = _ := by
        rw [Finset.sum_eq_single σ,hσ,one_mul]
        · rfl
        · exact fun τ _ h => by rw [hev τ h,zero_mul]
        · simp
  obtain ⟨d',hd'⟩ := isUnit_iff_exists_inv'.mp hd
  exact ⟨d'*w,by rw [map_mul,hw,← mul_assoc,← map_mul,hd',map_one,one_mul]⟩

theorem trace_regular [Algebra.EssFiniteType B S] [Algebra.FormallyUnramified B S]
    {A : Type u} [CommRing A] [Algebra A S] [Algebra A F] [IsScalarTower A S F]
    (M : Submonoid A) [IsLocalization M S] (z : F)
    (hz : ∀ t : A, Algebra.trace E F (z * algebraMap A F t) ∈ (algebraMap B E).range) :
    IsLocalization.IsInteger S z := by
  refine unramified_trace (B := B) (E := E) z fun n y => ?_
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite M y
  refine ⟨algebraMap A S d.val,IsLocalization.map_units S d,fun i => ?_⟩
  obtain ⟨t,ht⟩ := hd i
  rw [Algebra.smul_def] at ht
  obtain ⟨b,hb⟩ := hz t
  rw [← ht,← IsScalarTower.algebraMap_apply,mul_comm,← hb,← IsScalarTower.algebraMap_apply]
  exact ⟨algebraMap B S b, (IsScalarTower.algebraMap_apply B S F b).symm⟩

end BCHM.Foundations.Projection
end

/-!
# Local affine models at a divisor

The coordinate algebra may come from an affine chart or from spreading
an affine chart of the generic fibre. In both cases its localization at
the chosen prime is the local ring of the total variety there.
-/

@[expose] public noncomputable section
open AlgebraicGeometry
open scoped Classical nonZeroDivisors
namespace BCHM.Foundations.Projection
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k}

structure LocalModel (P : Prime X) (A : Subalgebra k X.F) : Prop where
  regular : ∀ a ∈ A, a ∈ (algebraMap (X.S.presheaf.stalk P.val) X.F).range
  fraction : ∀ s : X.S.presheaf.stalk P.val, ∃ u : X.S.presheaf.stalk P.val,
    IsUnit u ∧ algebraMap _ X.F u ∈ A ∧ algebraMap _ X.F (s*u) ∈ A

variable {P : Prime X} {A : Subalgebra k X.F}

theorem LocalModel.algebra (h : LocalModel P A) :
    let S := X.S.presheaf.stalk P.val
    ∃ f : A →+* S, (∀ a, algebraMap S X.F (f a) = a.val) ∧
      letI := f.toAlgebra
      IsLocalization ((IsUnit.submonoid S).comap f) S := by
  let S := X.S.presheaf.stalk P.val
  let g := algebraMap S X.F
  have hg := IsFractionRing.injective S X.F
  let e := RingEquiv.ofLeftInverse (f := g) (Function.leftInverse_invFun hg)
  let j := A.val.toRingHom.codRestrict g.range (fun a => h.regular _ a.property)
  let f := e.symm.toRingHom.comp j
  have hf (a : A) : algebraMap S X.F (f a) = a.val :=
    congrArg Subtype.val (e.apply_symm_apply (j a))
  let := f.toAlgebra
  let M := (IsUnit.submonoid S).comap f
  refine ⟨f,hf,(isLocalization_iff M S).mpr ⟨fun u => u.property,fun s => ?_,fun {x y} h => ?_⟩⟩
  · obtain ⟨u,hu,hu',hs⟩ := h.fraction s
    let d : A := ⟨_,hu'⟩
    let b : A := ⟨_,hs⟩
    have he : f d = u := hg (hf d)
    refine ⟨(b,⟨d,show IsUnit (f d) by rwa [he]⟩),?_⟩
    change s * f d = f b
    rw [he]
    exact hg (hf b).symm
  · have he : x = y := Subtype.ext ((hf x).symm.trans ((congrArg g h).trans (hf y)))
    exact ⟨1,by rw [he]⟩

theorem LocalModel.field (h : LocalModel P A) (z : X.F) :
    ∃ a ∈ A, ∃ b ∈ A, z = a / b := by
  let S := X.S.presheaf.stalk P.val
  let g := algebraMap S X.F
  obtain ⟨s,t,_,rfl⟩ := IsFractionRing.div_surjective S z
  obtain ⟨u,hu,hu',hs⟩ := h.fraction s
  obtain ⟨v,hv,hv',ht⟩ := h.fraction t
  have hne : g u * g v ≠ 0 := mul_ne_zero (hu.map g).ne_zero (hv.map g).ne_zero
  refine ⟨_,mul_mem hs hv',_,mul_mem ht hu',?_⟩
  rw [map_mul,map_mul,mul_assoc,mul_assoc,mul_comm (g v) (g u),
    mul_div_mul_right _ _ hne]

theorem LocalModel.shrink {R B : Subalgebra k X.F} (h : LocalModel P A)
    (hb : B ≤ A) (hr : R ≤ B)
    (hinv : ∀ d ∈ R, d ≠ 0 → d⁻¹ ∈ A)
    (hclear : ∀ a ∈ A, ∃ d ∈ R, d ≠ 0 ∧ d*a ∈ B) : LocalModel P B := by
  let S := X.S.presheaf.stalk P.val
  let g := algebraMap S X.F
  have hu (d : X.F) (hd : d ∈ R) (hn : d ≠ 0) : ∃ s : S, IsUnit s ∧ g s = d := by
    obtain ⟨s,hs⟩ := h.regular d (hb (hr hd))
    obtain ⟨t,ht⟩ := h.regular _ (hinv d hd hn)
    refine ⟨s,isUnit_iff_exists_inv.mpr ⟨t,?_⟩,hs⟩
    apply IsFractionRing.injective S X.F
    rw [map_mul,hs,ht,mul_inv_cancel₀ hn,map_one]
  refine ⟨fun a ha => h.regular a (hb ha),fun s => ?_⟩
  obtain ⟨u,hu',hu₁,hu₂⟩ := h.fraction s
  obtain ⟨a,ha,ha',h₁⟩ := hclear _ hu₁
  obtain ⟨b,hb,hb',h₂⟩ := hclear _ hu₂
  obtain ⟨v,hv,hv'⟩ := hu a ha ha'
  obtain ⟨w,hw,hw'⟩ := hu b hb hb'
  refine ⟨v*w*u,(hv.mul hw).mul hu',?_,?_⟩
  · change g (v*w*u) ∈ B
    rw [map_mul,map_mul,hv',hw',mul_comm a b,mul_assoc]
    exact mul_mem (hr hb) h₁
  · change g (s*(v*w*u)) ∈ B
    rw [show s*(v*w*u) = v*(w*(s*u)) by ring,map_mul,map_mul,hv',hw']
    exact mul_mem (hr ha) h₂

end BCHM.Foundations.Projection
end

/-!
# Coordinate tests for the unramified locus

A parameter with least possible order of its coordinate wedge generates
the whole differential lattice. The assertion is local and follows by
replacing one coordinate at a time.
-/

@[expose] public noncomputable section
open AlgebraicGeometry KaehlerDifferential TopologicalSpace
open scoped Classical
namespace BCHM.Foundations.Projection
attribute [local instance] Variety.scalars
variable {k B S F : Type u} [Field k] [CommRing B] [CommRing S] [Field F] {n : ℕ}

theorem unramified_of_differentials [Algebra k S] [Algebra k B] [Algebra B S]
    [IsScalarTower k B S] (hg : ∀ x : S, D k S x ∈
      Submodule.span S (Set.range fun b : B => D k S (algebraMap B S b))) :
    Algebra.FormallyUnramified B S := by
  let f := KaehlerDifferential.map k B S S
  have h : Submodule.span S (Set.range fun b : B => D k S (algebraMap B S b)) ≤
      LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    change f (D k S (algebraMap B S b)) = 0
    unfold f
    rw [KaehlerDifferential.map_D]
    simp
  have he : f = 0 := by
    rw [← LinearMap.ker_eq_top]
    apply top_unique
    rw [← span_range_derivation k S,Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    exact h (hg _)
  have hz (x : KaehlerDifferential B S) : x = 0 := by
    obtain ⟨y,rfl⟩ := (show Function.Surjective f from KaehlerDifferential.map_surjective k B S) x
    rw [he,LinearMap.zero_apply]
  exact ⟨⟨fun x y => (hz x).trans (hz y).symm⟩⟩

theorem differential_injective [Algebra k S] [Algebra k F] [Algebra S F]
    [IsFractionRing S F] [IsScalarTower k S F]
    (hs : ∃ t : Fin n → S, Submodule.span S (Set.range fun i => D k S (t i)) = ⊤)
    (hd : Module.finrank F (⋀[F]^n (KaehlerDifferential k F)) = 1) :
    Function.Injective (KaehlerDifferential.map k k S F) := by
  obtain ⟨t,ht⟩ := hs
  have hi : LinearIndependent F (fun i => D k F (algebraMap S F (t i))) :=
    of_not_not fun h => generator_nonzero t ht hd
      (AlternatingMap.map_linearDependent _ _ h)
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  have hm : x ∈ Submodule.span S (Set.range fun i => D k S (t i)) := by rw [ht];trivial
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hm
  simp only [map_sum,map_smul,KaehlerDifferential.map_D,← IsScalarTower.algebraMap_smul F (R := S)] at hx
  have he := Fintype.linearIndependent_iff.mp hi (fun i => algebraMap S F (c i)) hx
  exact Finset.sum_eq_zero fun i _ => by
    rw [show c i = 0 from (IsFractionRing.injective S F) ((he i).trans (map_zero _).symm),zero_smul]

variable [Algebra k F]

def volume (k : Type u) [Field k] [Algebra k F] (x : Fin n → F) :
    ⋀[F]^n (KaehlerDifferential k F) :=
  exteriorPower.ιMulti F n (fun i => D k F (x i))

theorem volume_update (x : Fin n → F) (i : Fin n) (y : F)
    (b : Module.Basis (Fin n) F (KaehlerDifferential k F)) (hb : ∀ j, b j = D k F (x j)) :
    volume k (Function.update x i y) = b.repr (D k F y) i • volume k x := by
  let f := exteriorPower.ιMulti F n (M := KaehlerDifferential k F)
  have he : (fun j => D k F (Function.update x i y j)) = Function.update (⇑b) i (D k F y) := by
    funext j
    by_cases h : j = i <;> simp [h,hb]
  have h' : volume k x = f b := by unfold volume f;rw [show (⇑b) = _ from funext hb]
  rw [h',volume,he]
  change f (Function.update (⇑b) i (D k F y)) = _
  conv_lhs => rw [← b.sum_repr (D k F y),f.map_update_sum]
  rw [Finset.sum_eq_single i]
  · rw [f.map_update_smul,Function.update_eq_self]
  · exact fun j _ hj => by rw [f.map_update_smul,f.map_update_self _ hj.symm,smul_zero]
  · simp

theorem volume_basis (x : Fin n → F) (hx : volume k x ≠ 0)
    (h : Module.finrank F (KaehlerDifferential k F) = n)
    [Module.Finite F (KaehlerDifferential k F)] :
    ∃ b : Module.Basis (Fin n) F (KaehlerDifferential k F), ∀ i, b i = D k F (x i) := by
  have hi : LinearIndependent F (fun i => D k F (x i)) :=
    of_not_not fun hn => hx (AlternatingMap.map_linearDependent _ _ hn)
  have he : Fintype.card (Fin n) = Module.finrank F (KaehlerDifferential k F) :=
    (Fintype.card_fin _).trans h.symm
  exact ⟨Module.Basis.mk hi (hi.span_eq_top_of_card_eq_finrank' he).ge,
    fun _ => Module.Basis.mk_apply _ _ _⟩

theorem unramified_of_updates [Algebra k S] [Algebra k B] [Algebra B S]
    [Algebra S F] [IsFractionRing S F] [IsScalarTower k S F] [IsScalarTower k B S]
    [Module.Finite F (KaehlerDifferential k F)]
    (hs : ∃ t : Fin n → S, Submodule.span S (Set.range fun i => D k S (t i)) = ⊤)
    (hd : Module.finrank F (⋀[F]^n (KaehlerDifferential k F)) = 1)
    (hne : Module.finrank F (KaehlerDifferential k F) = n)
    {A : Type u} [CommRing A] [Algebra A S] [Algebra A F] [IsScalarTower A S F]
    (M : Submonoid A) [IsLocalization M S]
    (x : Fin n → F) (hx : volume k x ≠ 0)
    (hx' : ∀ j, ∃ t : B, algebraMap S F (algebraMap B S t) = x j)
    (hr : ∀ y : A, ∀ i, ∀ c : F, volume k (Function.update x i (algebraMap A F y)) =
      c • volume k x → c ∈ (algebraMap S F).range) :
    Algebra.FormallyUnramified B S := by
  let V := Submodule.span S (Set.range fun b : B => D k S (algebraMap B S b))
  let m := KaehlerDifferential.map k k S F
  apply unramified_of_differentials (k := k)
  intro a
  have hmem : D k F (algebraMap S F a) ∈ V.map m := by
    apply localization_derivative M
    intro y
    obtain ⟨b,hb⟩ := volume_basis x hx hne
    rw [← b.sum_repr (D k F _)]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨t,ht⟩ := hx' i
    obtain ⟨c,hc⟩ := hr y i _ (volume_update x i _ b hb)
    refine ⟨c • D k S (algebraMap B S t),V.smul_mem _ (Submodule.subset_span ⟨t,rfl⟩),?_⟩
    unfold m
    rw [map_smul,KaehlerDifferential.map_D,ht,← IsScalarTower.algebraMap_smul F,hc,hb]
  obtain ⟨w,hw,hw'⟩ := hmem
  have he := differential_injective hs hd (hw'.trans (KaehlerDifferential.map_D k k S F a).symm)
  exact he ▸ hw

theorem volume_separable {E : Type u} [Field E] [Algebra k E] [Algebra E F]
    [IsScalarTower k E F] [Module.Finite E F]
    [Module.Finite F (KaehlerDifferential k F)] (x : Fin n → F) (h : volume k x ≠ 0)
    (hd : Module.finrank F (KaehlerDifferential k F) = n)
    (hx : ∀ j, ∃ b : E, algebraMap E F b = x j) : Algebra.IsSeparable E F := by
  have : Algebra.FormallyUnramified E F := by
    apply unramified_of_differentials (k := k)
    intro t
    obtain ⟨b,hb⟩ := volume_basis x h hd
    rw [← b.sum_repr (D k F t)]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    obtain ⟨a,ha⟩ := hx i
    rw [hb,← ha]
    exact Submodule.subset_span ⟨a,rfl⟩
  exact Algebra.FormallyUnramified.isSeparable E F

variable {X : Variety k} [PerfectField k]

theorem prime_parameters (hx : IsNormal X.S) (hd : topologicalKrullDim X.S = n) (P : Prime X) :
    letI := X.stalkScalars P.val
    let S := X.S.presheaf.stalk P.val
    ∃ t : Fin n → S, Submodule.span S (Set.range fun i => D k S (t i)) = ⊤ := by
  have := primeStalkDVR hx P
  let S := X.S.presheaf.stalk P.val
  obtain ⟨b,hb⟩ := IsDiscreteValuationRing.exists_irreducible S
  have he : ringKrullDim S = (1 : ℕ) := by
    rw [ringKrullDim_stalk_eq_coheight,P.property]
    norm_num
  let t : Fin 1 → S := fun _ => b
  have ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal S := by
    rw [show Set.range t = {b} by ext; simp [t]]
    exact (IsDiscreteValuationRing.irreducible_iff_uniformizer b).mp hb |>.symm
  obtain ⟨s,_,_,hs⟩ := X.parameters P.val hd t he ht
  exact ⟨s,hs⟩

theorem unramified_chart (hx : IsNormal X.S) (hd : topologicalKrullDim X.S = n)
    (P : Prime X) {A : Subalgebra k X.F} (hP : LocalModel P A)
    [Algebra k B] [Algebra B (X.S.presheaf.stalk P.val)]
    (hcomp : letI := X.stalkScalars P.val; IsScalarTower k B (X.S.presheaf.stalk P.val))
    (x : Fin n → X.F) (hx' : volume k x ≠ 0)
    (hmem : ∀ j, ∃ b : B, algebraMap (X.S.presheaf.stalk P.val) X.F
      (algebraMap B _ b) = x j)
    (hr : ∀ y : A, ∀ i, ∀ c : X.F,
      volume k (Function.update x i (algebraMap A X.F y)) = c • volume k x →
      0 ≤ ord P c) : Algebra.FormallyUnramified B (X.S.presheaf.stalk P.val) := by
  obtain ⟨h₀,h₁⟩ := X.differentialDimension
  have := primeStalkDVR hx P
  let S := X.S.presheaf.stalk P.val
  let := X.stalkScalars P.val
  obtain ⟨f,hf',hloc⟩ := hP.algebra
  let := f.toAlgebra
  have : IsScalarTower A S X.F := IsScalarTower.of_algebraMap_eq fun a => (hf' a).symm
  have : IsScalarTower k S X.F := IsScalarTower.of_algebraMap_eq fun a =>
    (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top P.val) _).symm
  have : IsScalarTower k B S := hcomp
  let M := (IsUnit.submonoid S).comap f
  have : IsLocalization M S := hloc
  refine unramified_of_updates (B := B) (prime_parameters hx hd P) (X.topLine n hd)
    (by exact_mod_cast h₁.symm.trans hd) M x hx' hmem (fun y i c he => ?_)
  exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr (hr _ _ _ he)

end BCHM.Foundations.Projection
end

/-!
# Finite changes of affine coordinates

Replacing one finite projection coordinate x by xⁿ − y preserves integrality
for all sufficiently large n. The finite degree bound is chosen before the
new coefficient ring, by bounding each old polynomial representation.
-/

@[expose] public noncomputable section
open Algebra Polynomial
open scoped Classical
namespace BCHM.Foundations.Projection
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {d : ℕ}

private theorem degree_bound (x : Fin d → F) (i : Fin d)
    {a : F} (ha : a ∈ Algebra.adjoin k (Set.range x)) :
    ∃ m : ℕ, ∀ B : Subalgebra k F, (∀ j, j ≠ i → x j ∈ B) →
      ∃ p : Polynomial B, p.natDegree ≤ m ∧ aeval (x i) p = a := by
  induction ha using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    by_cases h : j = i
    · subst j
      exact ⟨1,fun B _ => ⟨X,natDegree_X_le,aeval_X _⟩⟩
    · exact ⟨0,fun B hb => ⟨C ⟨x j,hb j h⟩,by simp,by rw [aeval_C];rfl⟩⟩
  | algebraMap c =>
    exact ⟨0,fun B _ => ⟨C ⟨_,B.algebraMap_mem c⟩,by simp,by rw [aeval_C];rfl⟩⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨m,hm⟩ := ha
    obtain ⟨n,hn⟩ := hb
    refine ⟨max m n,fun B h => ?_⟩
    obtain ⟨p,hp,ep⟩ := hm B h
    obtain ⟨q,hq,eq⟩ := hn B h
    exact ⟨p+q,(natDegree_add_le _ _).trans (max_le_max hp hq),by rw [map_add,ep,eq]⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨m,hm⟩ := ha
    obtain ⟨n,hn⟩ := hb
    refine ⟨m+n,fun B h => ?_⟩
    obtain ⟨p,hp,ep⟩ := hm B h
    obtain ⟨q,hq,eq⟩ := hn B h
    exact ⟨p*q,natDegree_mul_le_of_le hp hq,by rw [map_mul,ep,eq]⟩

theorem switch_integral (x : Fin d → F) (i : Fin d) {y : F}
    (hy : IsIntegral (Algebra.adjoin k (Set.range x)) y) :
    ∃ m : ℕ, ∀ N > m, IsIntegral (Algebra.adjoin k
      (Set.range (Function.update x i (x i ^ N - y)))) (x i) := by
  let A := Algebra.adjoin k (Set.range x)
  let p := minpoly A y
  have hp : p.Monic := minpoly.monic hy
  have hd : 0 < p.natDegree := minpoly.natDegree_pos hy
  choose m hm using fun j => degree_bound x i (p.coeff j).property
  refine ⟨(Finset.range p.natDegree).sup m,fun N hN => ?_⟩
  have hpos : 0 < N := Nat.zero_lt_of_lt hN
  let w := Function.update x i (x i ^ N - y)
  let B := Algebra.adjoin k (Set.range w)
  have hmem (j) : w j ∈ B := Algebra.subset_adjoin ⟨j,rfl⟩
  have hold (j) (hj : j ≠ i) : x j ∈ B := by simpa [w,hj] using hmem j
  choose q hq eq using fun j => hm j B hold
  let f := Polynomial.X ^ N - C (⟨w i,hmem i⟩ : B)
  have hf : f.Monic := monic_X_pow_sub_C _ hpos.ne'
  have deg : f.natDegree = N := natDegree_X_pow_sub_C _
  have ev : aeval (x i) f = y := by
    unfold f
    rw [map_sub,map_pow,aeval_X,aeval_C]
    change x i ^ N - w i = y
    simp [w]
  let g := ∑ j ∈ Finset.range p.natDegree, q j * f^j
  have hdeg : g.natDegree ≤ p.natDegree * N - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have hj' : (q j).natDegree < N := lt_of_le_of_lt ((hq j).trans (Finset.le_sup hj)) hN
    have hh := Nat.mul_le_mul_right N (Finset.mem_range.mp hj)
    rw [Nat.succ_mul] at hh
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow,deg]
    omega
  have hd' : g.degree < (f ^ p.natDegree).degree := by
    apply degree_lt_degree
    rw [natDegree_pow,deg]
    exact hdeg.trans_lt (Nat.sub_lt (Nat.mul_pos hd hpos) Nat.one_pos)
  refine ⟨_,(hf.pow p.natDegree).add_of_left hd',?_⟩
  change aeval (x i) (f ^ p.natDegree + g) = 0
  have he : aeval y p = 0 := minpoly.aeval _ _
  rw [aeval_eq_sum_range,Finset.sum_range_succ,← Polynomial.leadingCoeff,hp.leadingCoeff,
    one_smul,add_comm] at he
  rw [map_add,map_pow,ev]
  unfold g
  rw [map_sum]
  simp only [map_mul,map_pow,ev,eq]
  simp only [Algebra.smul_def] at he
  exact he

end BCHM.Foundations.Projection
end

/-!
# Derivative comparison for two primitive coordinates

Lifting the first coordinate derivative on the old polynomial algebra
gives a first-order polynomial representative over the new algebra.
The relation obtained from lifting the minimal polynomial is divisible
by the minimal polynomial in the other direction.
-/

@[expose] public noncomputable section
open Algebra Polynomial KaehlerDifferential
open scoped Classical
namespace BCHM.Foundations.Projection
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {n : ℕ}

private def Jet (B : Subalgebra k F) (s a t : F) : Prop :=
  ∃ p : Polynomial B, aeval s p = a ∧ aeval s (derivative p) = t

section
variable {B : Subalgebra k F} {s a b t u : F}

private theorem Jet.const (ha : a ∈ B) : Jet B s a 0 :=
  ⟨C ⟨a,ha⟩,by rw [aeval_C];rfl,by rw [derivative_C,map_zero]⟩

private theorem Jet.self (B : Subalgebra k F) (s : F) : Jet B s s 1 :=
  ⟨X,aeval_X _,by rw [derivative_X,map_one]⟩

private theorem Jet.add (h : Jet B s a t) (h' : Jet B s b u) : Jet B s (a+b) (t+u) := by
  obtain ⟨p,hp,hp'⟩ := h
  obtain ⟨q,hq,hq'⟩ := h'
  exact ⟨p+q,by rw [map_add,hp,hq],by rw [map_add,map_add,hp',hq']⟩

private theorem Jet.mul (h : Jet B s a t) (h' : Jet B s b u) :
    Jet B s (a*b) (t*b+a*u) := by
  obtain ⟨p,hp,hp'⟩ := h
  obtain ⟨q,hq,hq'⟩ := h'
  exact ⟨p*q,by rw [map_mul,hp,hq],by rw [derivative_mul,map_add,map_mul,map_mul,hp',hq',hp,hq]⟩

end

variable (B : Subalgebra k F) (x : Fin n → F) (i : Fin n)
  (g : KaehlerDifferential k F →ₗ[F] F)
  (hg : ∀ j, g (D k F (x j)) = if j = i then 1 else 0)
  (hx : ∀ j, j ≠ i → x j ∈ B)

include hg hx in
private theorem jet_of_coordinate {a : F} (ha : a ∈ Algebra.adjoin k (Set.range x)) :
    Jet B (x i) a (g (D k F a)) := by
  induction ha using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    rw [hg]
    split
    · subst j;exact Jet.self _ _
    · exact Jet.const (hx _ ‹_›)
  | algebraMap c => simpa using (Jet.const (s := x i) (B.algebraMap_mem c))
  | add _ _ _ _ h h' => rw [map_add,map_add];exact h.add h'
  | mul a b _ _ h h' =>
    rw [Derivation.leibniz,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    convert h.mul h' using 1
    ring

include hg hx in
private theorem jet_poly {y : F} (hy : y ∈ B)
    (p : Polynomial (Algebra.adjoin k (Set.range x))) :
    Jet B (x i) (aeval y p)
      (g (D k F (aeval y p)) - aeval y (derivative p) * g (D k F y)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,derivative_C,map_zero,zero_mul,sub_zero]
    exact jet_of_coordinate B x i g hg hx a.property
  | add p q hp hq =>
    rw [map_add,map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm]
    exact hp.add hq
  | monomial m c h =>
    rw [pow_succ,← mul_assoc]
    rw [map_mul,aeval_X,Derivation.leibniz,map_add,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,derivative_mul,derivative_X,mul_one,map_add,
      map_mul (aeval y) (derivative _) _,aeval_X]
    convert h.mul (Jet.const hy) using 1
    ring

include hg hx in
theorem derivative_divides [IsIntegrallyClosed B] {y : F} (hy : y ∈ B)
    (hi : IsIntegral B (x i)) :
    ∃ c ∈ Algebra.adjoin B {x i},
    aeval y (derivative (minpoly (Algebra.adjoin k (Set.range x)) y)) * g (D k F y) =
      aeval (x i) (derivative (minpoly B (x i))) * c := by
  obtain ⟨q,hq,hd⟩ := jet_poly B x i g hg hx hy (minpoly _ y)
  rw [minpoly.aeval] at hq hd
  obtain ⟨r,hr⟩ := minpoly.isIntegrallyClosed_dvd hi hq
  rw [hr,derivative_mul,map_add,map_mul,map_mul,minpoly.aeval,zero_mul,add_zero,
    map_zero,map_zero,zero_sub] at hd
  exact ⟨-aeval (x i) r,neg_mem (aeval_mem_adjoin_singleton B _),by rw [mul_neg,hd,neg_neg]⟩

end BCHM.Foundations.Projection
end

/-!
# Trace tests in a common field

For a finite change of one coordinate, the ring generated simultaneously
by both coordinate systems is monogenic over either polynomial algebra.
The trace criterion can therefore be checked in the fraction field of
that common ring, using a single derivative.
-/

@[expose] public noncomputable section
open Algebra Polynomial
open scoped Classical
namespace BCHM.Foundations.Projection

section
variable {B E L F : Type u} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
  [Field E] [Field L] [Field F] [Algebra B E] [IsFractionRing B E]
  [Algebra B L] [Algebra B F] [Algebra E L] [Algebra E F] [Algebra L F]
  [IsScalarTower B E L] [IsScalarTower B L F] [IsScalarTower E L F]
  [Module.Finite E F] [Algebra.IsSeparable E F]

theorem in_adjoin {R : Type u} [CommRing R]
    [Algebra R L] [Algebra R F] [IsScalarTower R L F] (x z : L) :
    z ∈ Algebra.adjoin R {x} ↔ algebraMap L F z ∈ Algebra.adjoin R {algebraMap L F x} := by
  let f := IsScalarTower.toAlgHom R L F
  change _ ↔ f z ∈ Algebra.adjoin R {f x}
  rw [← f.map_adjoin_singleton]
  refine ⟨fun h => ⟨z,h,rfl⟩,?_⟩
  rintro ⟨t,ht,he⟩
  exact f.injective he ▸ ht

theorem trace_test_subfield (L : Type u) [Field L] [Algebra B L] [Algebra E L] [Algebra L F]
    [IsScalarTower B E L] [IsScalarTower B L F] [IsScalarTower E L F]
    {A : Set F} (y : F) (hy : IsIntegral B y) (hl : ∃ x : L, algebraMap L F x = y)
    (hgen : ∀ t : L, algebraMap L F t ∈ Algebra.adjoin E {y})
    (hst : ∀ c ∈ Algebra.adjoin B {y}, ∀ a ∈ A, c*a ∈ A) (z : F) :
    (∀ a ∈ A, trace E F (z*a) ∈ (algebraMap B E).range) ↔
      ∀ a ∈ A, aeval y (derivative (minpoly B y)) *
        algebraMap L F (trace L F (z*a)) ∈ Algebra.adjoin B {y} := by
  obtain ⟨x,rfl⟩ := hl
  have : Module.Finite E L :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom E L F).toLinearMap
      (IsScalarTower.toAlgHom E L F).injective
  have : Module.Finite L F := Module.Finite.of_restrictScalars_finite E L F
  have : Algebra.IsSeparable E L := ⟨fun t => IsSeparable.tower_bot
    (Algebra.IsSeparable.isSeparable E (algebraMap L F t))⟩
  have hi : IsIntegral B x := (isIntegral_algHom_iff (IsScalarTower.toAlgHom B L F)
    (IsScalarTower.toAlgHom B L F).injective).mp hy
  have hg : Algebra.adjoin E {x} = ⊤ := top_unique fun t _ =>
    (in_adjoin (F := F) (R := E) x t).mpr (hgen t)
  have hs : ∀ c ∈ Algebra.adjoin B {x}, ∀ a ∈ A, c • a ∈ A :=
    fun c hc a ha => by
      rw [Algebra.smul_def]
      exact hst _ ((in_adjoin (F := F) (R := B) x c).mp hc) a ha
  rw [tower_trace hi hg hs z,minpoly.algebraMap_eq (algebraMap L F).injective,
    minpoly.isIntegrallyClosed_eq_field_fractions' E hi,derivative_map,aeval_map_algebraMap,
    aeval_algebraMap_apply]
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  rw [in_adjoin (F := F),map_mul]

end

variable {k F : Type u} [Field k] [Field F] [Algebra k F] {n : ℕ}

def Test (k : Type u) [Field k] [Algebra k F] (x : Fin n → F) (A : Subalgebra k F)
    (z : F) : Prop :=
  ∀ a ∈ A, (trace (IntermediateField.adjoin k (Set.range x)) F (z*a)).val ∈
    Algebra.adjoin k (Set.range x)

theorem adjoin_fraction (k : Type u) [Field k] [Algebra k F] (x : Fin n → F) :
    let B := Algebra.adjoin k (Set.range x)
    let E := IntermediateField.adjoin k (Set.range x)
    letI : Algebra B E :=
      (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin k (Set.range x))).toAlgebra
    IsFractionRing B E := by
  let B := Algebra.adjoin k (Set.range x)
  let E := IntermediateField.adjoin k (Set.range x)
  let : Algebra B E :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin k (Set.range x))).toAlgebra
  have : FaithfulSMul B E :=
    Subalgebra.inclusion.faithfulSMul (IntermediateField.algebra_adjoin_le_adjoin k (Set.range x))
  apply IsFractionRing.of_field
  rintro ⟨z,hz⟩
  obtain ⟨u,hu,v,hv,h⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  exact ⟨⟨u,hu⟩,⟨v,hv⟩,Subtype.ext h⟩

theorem adjoin_closed (x : Fin n → F) (h : AlgebraicIndependent k x) :
    IsIntegrallyClosed (Algebra.adjoin k (Set.range x)) := by
  have : UniqueFactorizationMonoid (Algebra.adjoin k (Set.range x)) :=
    h.aevalEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  infer_instance

theorem joint_mem (x : Fin n → F) (y z : F) :
    z ∈ Algebra.adjoin (Algebra.adjoin k (Set.range x)) {y} ↔
    z ∈ Algebra.adjoin k (insert y (Set.range x)) := by
  let B := Algebra.adjoin k (Set.range x)
  let C := Algebra.adjoin k (insert y (Set.range x))
  have hBC : B ≤ C := Algebra.adjoin_mono (Set.subset_insert _ _)
  constructor
  · intro hz
    induction hz using Algebra.adjoin_induction with
    | mem t ht => exact Algebra.subset_adjoin (Set.singleton_subset_iff.mpr (Set.mem_insert _ _) ht)
    | algebraMap c => exact hBC c.property
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | mul _ _ _ _ ha hb => exact mul_mem ha hb
  · intro hz
    induction hz using Algebra.adjoin_induction with
    | mem t ht =>
      rcases Set.mem_insert_iff.mp ht with rfl|ht
      · exact Algebra.self_mem_adjoin_singleton _ _
      · exact (Algebra.adjoin B {y}).algebraMap_mem (⟨_,Algebra.subset_adjoin ht⟩ : B)
    | algebraMap c => exact (Algebra.adjoin B {y}).algebraMap_mem (algebraMap k B c)
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | mul _ _ _ _ ha hb => exact mul_mem ha hb

theorem joint_test (x : Fin n → F) (y : F) (A : Subalgebra k F)
    (hx : AlgebraicIndependent k x) (ha : ∀ i, x i ∈ A) (hy : y ∈ A)
    (hi : IsIntegral (Algebra.adjoin k (Set.range x)) y)
    [Module.Finite (IntermediateField.adjoin k (Set.range x)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range x)) F] (z : F) :
    Test k x A z ↔ ∀ a ∈ A,
      aeval y (derivative (minpoly (Algebra.adjoin k (Set.range x)) y)) *
        (trace (IntermediateField.adjoin k (insert y (Set.range x))) F (z*a)).val ∈
          Algebra.adjoin k (insert y (Set.range x)) := by
  let B := Algebra.adjoin k (Set.range x)
  let E := IntermediateField.adjoin k (Set.range x)
  let L := IntermediateField.adjoin k (insert y (Set.range x))
  let : Algebra B E :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin k (Set.range x))).toAlgebra
  have : IsFractionRing B E := adjoin_fraction k x
  have : IsIntegrallyClosed B := adjoin_closed x hx
  have hEL : E ≤ L := IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _)
  let : Algebra E L := (IntermediateField.inclusion hEL).toAlgebra
  let : Algebra B L := ((algebraMap E L).comp (algebraMap B E)).toAlgebra
  have : IsScalarTower B E L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower B L F := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower E L F := IsScalarTower.of_algebraMap_eq' rfl
  have hl : ∃ t : L, algebraMap L F t = y :=
    ⟨⟨_,IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩,rfl⟩
  have hg (t : L) : algebraMap L F t ∈ Algebra.adjoin E {y} := by
    obtain ⟨t,ht⟩ := t
    change t ∈ IntermediateField.adjoin k (insert y (Set.range x)) at ht
    change t ∈ Algebra.adjoin E {y}
    rw [← IntermediateField.adjoin_toSubalgebra]
    change t ∈ IntermediateField.adjoin E {y}
    induction ht using IntermediateField.adjoin_induction with
    | mem t ht =>
      rcases Set.mem_insert_iff.mp ht with rfl|ht
      · exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
      · exact (IntermediateField.adjoin E {y}).algebraMap_mem
          (⟨_,IntermediateField.subset_adjoin _ _ ht⟩ : E)
    | algebraMap c => exact (IntermediateField.adjoin E {y}).algebraMap_mem (algebraMap k E c)
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | mul _ _ _ _ ha hb => exact mul_mem ha hb
    | inv _ _ h => exact inv_mem h
  have hA : Algebra.adjoin k (insert y (Set.range x)) ≤ A := by
    rw [Algebra.adjoin_le_iff]
    exact Set.insert_subset hy (Set.range_subset_iff.mpr ha)
  have hs : ∀ c ∈ Algebra.adjoin B {y}, ∀ a ∈ A, c*a ∈ A :=
    fun c hc _ ha => mul_mem (hA ((joint_mem (k := k) x y c).mp hc)) ha
  have hb (v : E) : v ∈ (algebraMap B E).range ↔ v.val ∈ B :=
    ⟨fun ⟨b,h⟩ => by rw [← h];exact b.property,fun h => ⟨⟨_,h⟩,Subtype.ext rfl⟩⟩
  have he := trace_test_subfield (B := B) (E := E) (A := A) L y hi hl hg hs z
  simp only [hb] at he
  refine he.trans (forall_congr' fun a => forall_congr' fun _ => ?_)
  exact joint_mem (k := k) x y _

end BCHM.Foundations.Projection
end

/-!
# Change of coordinates of the trace lattice

A regular replacement of one coordinate multiplies the differential wedge
by the Jacobian. On the simultaneous projection algebra this multiplies
the two trace conditions by the same factor.
-/

@[expose] public noncomputable section
open Algebra Polynomial KaehlerDifferential
open scoped Classical
namespace BCHM.Foundations.Projection
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {n : ℕ}

private theorem trace_mul_in {T : Set F} {c : F} (hc : c ∈ Algebra.adjoin k T) (a : F) :
    c * (trace (IntermediateField.adjoin k T) F a).val =
    (trace (IntermediateField.adjoin k T) F (c*a)).val := by
  let L := IntermediateField.adjoin k T
  let d : L := ⟨c,IntermediateField.algebra_adjoin_le_adjoin k T hc⟩
  exact congrArg Subtype.val (map_smul (trace L F) d a).symm

theorem joint_range (x : Fin n → F) (i : Fin n) (y : F) :
    insert (x i) (Set.range (Function.update x i y)) = insert y (Set.range x) := by
  ext t
  constructor
  · rintro (rfl|⟨j,rfl⟩)
    · exact Set.mem_insert_of_mem _ (Set.mem_range_self _)
    by_cases h : j = i
    · simp [h]
    · exact Set.mem_insert_of_mem _ ⟨j,(Function.update_of_ne h _ _).symm⟩
  · rintro (rfl|⟨j,rfl⟩)
    · exact Set.mem_insert_of_mem _ ⟨i,Function.update_self ..⟩
    by_cases h : j = i
    · simp [h]
    · exact Set.mem_insert_of_mem _ ⟨j,Function.update_of_ne h _ _⟩

theorem move_test [Module.Finite F (KaehlerDifferential k F)] 
    (hd : Module.finrank F (KaehlerDifferential k F) = n)
    (A : Subalgebra k F) (x : Fin n → F) (i : Fin n) (y : F)
    (hx : AlgebraicIndependent k x) (hx' : AlgebraicIndependent k (Function.update x i y))
    (ha : ∀ i, x i ∈ A) (hy : y ∈ A)
    (hi : IsIntegral (Algebra.adjoin k (Set.range x)) y)
    (hi' : IsIntegral (Algebra.adjoin k (Set.range (Function.update x i y))) (x i))
    [Module.Finite (IntermediateField.adjoin k (Set.range x)) F]
    [Module.Finite (IntermediateField.adjoin k (Set.range (Function.update x i y))) F]
    (hv : volume k x ≠ 0) (hv' : volume k (Function.update x i y) ≠ 0)
    {r : F} (hr : volume k (Function.update x i y) = r • volume k x) {z : F}
    (hz : Test k (Function.update x i y) A z) : Test k x A (r*z) := by
  let x' := Function.update x i y
  let B := Algebra.adjoin k (Set.range x)
  let B' := Algebra.adjoin k (Set.range x')
  let T := insert y (Set.range x)
  let C := Algebra.adjoin k T
  let L := IntermediateField.adjoin k T
  have hsep (v : Fin n → F) [Module.Finite (IntermediateField.adjoin k (Set.range v)) F]
      (h : volume k v ≠ 0) : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range v)) F :=
    volume_separable v h hd fun j =>
      ⟨⟨_,IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)⟩,rfl⟩
  have := hsep x hv
  have := hsep x' hv'
  have ha' (j) : x' j ∈ A := by
    by_cases h : j = i
    · simpa [h,x'] using hy
    · simpa [h,x'] using ha j
  have he := (joint_test x' (x i) A hx' ha' (ha i) hi' z).mp hz
  rw [show insert (x i) (Set.range x') = T from joint_range _ _ _] at he
  apply (joint_test x y A hx ha hy hi _).mpr
  intro a ha
  let d := aeval y (derivative (minpoly B y))
  let d' := aeval (x i) (derivative (minpoly B' (x i)))
  have hdC : d ∈ C := (joint_mem x y _).mp (aeval_mem_adjoin_singleton _ _)
  have hC (v : F) : v ∈ Algebra.adjoin B' {x i} ↔ v ∈ C := by
    rw [joint_mem,show insert (x i) (Set.range x') = T from joint_range _ _ _]
  have hd'C : d' ∈ C := (hC _).mp (aeval_mem_adjoin_singleton _ _)
  obtain ⟨b,hb⟩ := volume_basis x hv hd
  have hb' (j) : b.coord i (D k F (x j)) = if j = i then 1 else 0 := by
    rw [← hb,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
  have hB' (j) : x' j ∈ B' := Algebra.subset_adjoin ⟨j,rfl⟩
  have : IsIntegrallyClosed B' := adjoin_closed _ hx'
  obtain ⟨c,hc,hd'⟩ := derivative_divides B' x i (b.coord i) hb'
    (fun j h => by simpa [x',h] using hB' j) (y := y) (by simpa [x'] using hB' i) hi'
  have hr' : b.coord i (D k F y) = r :=
    smul_left_injective F hv ((volume_update x i y b hb).symm.trans hr)
  rw [hr'] at hd'
  change d * r = d' * c at hd'
  have hcC := (hC c).mp hc
  change d * (trace L F (r*z*a)).val ∈ C
  rw [trace_mul_in hdC,show d*(r*z*a) = c*(d'*(z*a)) by
    rw [← mul_assoc,← mul_assoc,hd'];ring,← trace_mul_in hcC,← trace_mul_in hd'C]
  exact mul_mem hcC (he a ha)

theorem test_iff [Module.Finite F (KaehlerDifferential k F)]
    (hd : Module.finrank F (KaehlerDifferential k F) = n)
    (A : Subalgebra k F) (x : Fin n → F) (i : Fin n) (y : F)
    (hx : AlgebraicIndependent k x) (hx' : AlgebraicIndependent k (Function.update x i y))
    (ha : ∀ i, x i ∈ A) (hy : y ∈ A)
    (hi : IsIntegral (Algebra.adjoin k (Set.range x)) y)
    (hi' : IsIntegral (Algebra.adjoin k (Set.range (Function.update x i y))) (x i))
    [Module.Finite (IntermediateField.adjoin k (Set.range x)) F]
    [Module.Finite (IntermediateField.adjoin k (Set.range (Function.update x i y))) F]
    (hv : volume k x ≠ 0) {r : F} (hr' : r ≠ 0)
    (hr : volume k (Function.update x i y) = r • volume k x) (z : F) :
    Test k (Function.update x i y) A z ↔ Test k x A (r*z) := by
  let x' := Function.update x i y
  have h : Function.update x' i (x i) = x := by simp [x']
  have hv' : volume k x' ≠ 0 := hr.symm ▸ smul_ne_zero hr' hv
  refine ⟨move_test hd A x i y hx hx' ha hy hi hi' hv hv' hr,fun hz => ?_⟩
  have ha' (j) : x' j ∈ A := by
    by_cases h : j = i
    · simpa [h,x'] using hy
    · simpa [h,x'] using ha j
  have hr'' : volume k (Function.update x' i (x i)) = r⁻¹ • volume k x' := by
    rw [h,show volume k x' = _ from hr,inv_smul_smul₀ hr']
  have : Module.Finite (IntermediateField.adjoin k (Set.range (Function.update x' i (x i)))) F :=
    by rw [h];infer_instance
  have he : x' i = y := Function.update_self ..
  have := move_test hd A x' i (x i) hx' (by rwa [h]) ha' (ha i) hi'
    (by rwa [h,he]) hv' (by rwa [h]) hr'' (z := r*z) (by rwa [h])
  rwa [inv_mul_cancel_left₀ hr'] at this

end BCHM.Foundations.Projection
end

/-!
# Absolute projections of an affine open

The coordinate ring of a nonempty affine open sits inside the function
field. In that ring a system of integral coordinates remains so after a
sufficiently high change of one variable.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory KaehlerDifferential TopologicalSpace
open scoped Classical
namespace BCHM.Foundations.Projection
attribute [local instance] Variety.scalars
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {n : ℕ}

structure FiniteSystem (A : Subalgebra k F) (x : Fin n → F) : Prop where
  mem : ∀ i, x i ∈ A
  integral : ∀ z ∈ A, _root_.IsIntegral (Algebra.adjoin k (Set.range x)) z

theorem FiniteSystem.update {A : Subalgebra k F} {x : Fin n → F} (hx : FiniteSystem A x)
    (i : Fin n) {y : F} (hy : y ∈ A)
    (hi : _root_.IsIntegral (Algebra.adjoin k (Set.range (Function.update x i y))) (x i)) :
    FiniteSystem A (Function.update x i y) := by
  let B := Algebra.adjoin k (Set.range x)
  let B' := Algebra.adjoin k (Set.range (Function.update x i y))
  let C := Algebra.adjoin B' {x i}
  have hBC : B ≤ C.restrictScalars k := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨j,rfl⟩
    by_cases h : j = i
    · subst j;exact Algebra.self_mem_adjoin_singleton _ _
    · exact C.algebraMap_mem (⟨x j,Algebra.subset_adjoin ⟨j,Function.update_of_ne h _ _⟩⟩ : B')
  let g : B →+* C := (algebraMap B F).codRestrict C fun b => hBC b.property
  have : Algebra.IsIntegral B' C := Algebra.IsIntegral.adjoin (by simpa using hi)
  constructor
  · intro j
    by_cases h : j = i
    · simpa [h] using hy
    · simpa [h] using hx.mem j
  · intro z hz
    have hz' : _root_.IsIntegral B z := hx.integral z hz
    have hz'' : _root_.IsIntegral C z := hz'.map_of_comp_eq g (RingHom.id F) rfl
    exact isIntegral_trans z hz''

theorem FiniteSystem.one {A : Subalgebra k F} {x : Fin n → F} (hx : FiniteSystem A x)
    (hi : AlgebraicIndependent k x)
    [Module.Finite (IntermediateField.adjoin k (Set.range x)) F] : Test k x A 1 := by
  let B := Algebra.adjoin k (Set.range x)
  let E := IntermediateField.adjoin k (Set.range x)
  let : Algebra B E :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin k (Set.range x))).toAlgebra
  have : IsFractionRing B E := adjoin_fraction k x
  have : IsScalarTower B E F := IsScalarTower.of_algebraMap_eq' rfl
  intro a ha
  rw [one_mul]
  obtain ⟨b,hb⟩ := (isIntegrallyClosed_iff E).mp (adjoin_closed x hi)
    (Algebra.isIntegral_trace (L := E) (hx.integral a ha))
  rw [← hb]
  exact b.property

variable {X : Variety k} {U : X.S.Opens} [Nonempty U]
def regularRing (X : Variety k) (U : X.S.Opens) [Nonempty U] : Subalgebra k X.F where
  __ := (algebraMap Γ(X.S,U) X.F).rangeS
  algebraMap_mem' c := by
    let a := ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop).hom c
    let j := CategoryTheory.homOfLE (show U ≤ ⊤ from le_top)
    exact ⟨X.S.presheaf.map j.op a,X.S.presheaf.germ_res_apply j (genericPoint X.S)
      (Rational.generic (X := X) inferInstance) a⟩

theorem mem_regularRing {z : X.F} :
    z ∈ regularRing X U ↔ ∃ a : Γ(X.S,U), algebraMap Γ(X.S,U) X.F a = z := Iff.rfl

theorem regular_stalk (P : Prime X) (hP : P.val ∈ U) {z : X.F} (hz : z ∈ regularRing X U) :
    z ∈ (algebraMap (X.S.presheaf.stalk P.val) X.F).range := by
  obtain ⟨a,rfl⟩ := mem_regularRing.mp hz
  exact ⟨_,X.S.algebraMap_germ_eq_germToFunctionField hP a⟩

theorem regular_model (hu : IsAffineOpen U) (P : Prime X) (hP : P.val ∈ U) :
    LocalModel P (regularRing X U) := by
  let S := X.S.presheaf.stalk P.val
  let : Algebra Γ(X.S,U) S := X.S.presheaf.algebra_section_stalk ⟨P.val,hP⟩
  let M := (hu.primeIdealOf ⟨P.val,hP⟩).asIdeal.primeCompl
  have : IsLocalization M S := hu.isLocalization_stalk ⟨P.val,hP⟩
  refine ⟨fun _ hz => regular_stalk P hP hz,fun s => ?_⟩
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj M s
  refine ⟨algebraMap Γ(X.S,U) S b,(IsLocalization.map_units S b),?_,?_⟩
  · exact ⟨b,(X.S.algebraMap_germ_eq_germToFunctionField hP b).symm⟩
  · change s * algebraMap Γ(X.S,U) S b = algebraMap Γ(X.S,U) S a at he
    rw [he]
    exact ⟨a,(X.S.algebraMap_germ_eq_germToFunctionField hP a).symm⟩

theorem finite_projection_data {A : Subalgebra k X.F} {P : Prime X} (hP : LocalModel P A)
    (hd : topologicalKrullDim X.S = n)
    {x : Fin n → X.F} (h : FiniteSystem A x) :
    AlgebraicIndependent k x ∧ Module.Finite (IntermediateField.adjoin k (Set.range x)) X.F := by
  let B := Algebra.adjoin k (Set.range x)
  let E := IntermediateField.adjoin k (Set.range x)
  have : Algebra.IsAlgebraic B X.F := by
    constructor
    intro z
    obtain ⟨a,ha,b,hb,he⟩ := hP.field z
    rw [he,div_eq_mul_inv]
    exact (h.integral _ ha).isAlgebraic.mul (h.integral _ hb).isAlgebraic.inv
  obtain ⟨hft,htr⟩ := X.genericDimension
  constructor
  · refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k x ?_).1
    rw [Cardinal.mk_fintype,Fintype.card_fin,Cardinal.lift_natCast,Cardinal.lift_id'.{0,u}]
    have he : Cardinal.toNat (Algebra.trdeg k X.F) = n := by exact_mod_cast htr.symm.trans hd
    rw [← he,Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k X.F)]
  · let : Algebra B E :=
      (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin k (Set.range x))).toAlgebra
    have : IsFractionRing B E := adjoin_fraction k x
    have : IsScalarTower B E X.F := .of_algebraMap_eq' rfl
    have : Algebra.IsAlgebraic E X.F := Algebra.IsAlgebraic.extendScalars
      (IsFractionRing.injective B E)
    have : Algebra.EssFiniteType E X.F := Algebra.EssFiniteType.of_comp k E X.F
    exact Algebra.finite_of_essFiniteType_of_isAlgebraic

variable [PerfectField k] {A : Subalgebra k X.F}

theorem unramified_minimum (hx : IsNormal X.S)
    (hd : topologicalKrullDim X.S = n)
    (P : Prime X) (hP : LocalModel P A) {x : Fin n → X.F} (h : FiniteSystem A x)
    (hv : volume k x ≠ 0)
    (hr : ∀ y ∈ A, ∀ i, ∀ c : X.F,
      volume k (Function.update x i y) = c • volume k x → 0 ≤ ord P c) :
    Minimum (Test k x A) P 0 := by
  let B := Algebra.adjoin k (Set.range x)
  let E := IntermediateField.adjoin k (Set.range x)
  let S := X.S.presheaf.stalk P.val
  let : Algebra B E :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin k (Set.range x))).toAlgebra
  have : IsScalarTower B E X.F := .of_algebraMap_eq' rfl
  obtain ⟨hi,hf⟩ := finite_projection_data hP hd h
  obtain ⟨hΩ,hD⟩ := X.differentialDimension
  have : Algebra.IsSeparable E X.F := volume_separable x hv
    (by exact_mod_cast hD.symm.trans hd) (fun j =>
      ⟨⟨_,IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)⟩,rfl⟩)
  refine ⟨⟨1,h.one hi,one_ne_zero,by simp [ord]⟩,fun z hz _ => ?_⟩
  have := primeStalkDVR hx P
  let := X.stalkScalars P.val
  have hA : B ≤ A := Algebra.adjoin_le (Set.range_subset_iff.mpr h.mem)
  let g := algebraMap S X.F
  have hg := IsFractionRing.injective S X.F
  let e := RingEquiv.ofLeftInverse (f := g) (Function.leftInverse_invFun hg)
  let j := B.val.toRingHom.codRestrict g.range (fun b => hP.regular _ (hA b.property))
  let : Algebra B S := (e.symm.toRingHom.comp j).toAlgebra
  have he (b : B) : algebraMap S X.F (algebraMap B S b) = b.val :=
    congrArg Subtype.val (e.apply_symm_apply (j b))
  have : IsScalarTower B S X.F := .of_algebraMap_eq fun b => (he b).symm
  have ht : IsScalarTower k B S := IsScalarTower.of_algebraMap_eq fun c => by
    apply hg
    rw [he]
    exact X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top P.val) _
  have : Algebra.FormallyUnramified B S :=
    unramified_chart hx hd P hP ht x hv
      (fun i => ⟨⟨x i,Algebra.subset_adjoin (Set.mem_range_self i)⟩,he _⟩)
      (fun y i c h' => hr _ y.property i c h')
  have : Algebra.EssFiniteType k S := X.stalk_essFinite P.val
  have : Algebra.EssFiniteType B S := Algebra.EssFiniteType.of_comp k B S
  obtain ⟨f,hf',hloc⟩ := hP.algebra
  let := f.toAlgebra
  have : IsScalarTower A S X.F := IsScalarTower.of_algebraMap_eq fun a => (hf' a).symm
  let M := (IsUnit.submonoid S).comap f
  have : IsLocalization M S := hloc
  apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg z).mp
  refine trace_regular (B := B) (E := E) (S := S) M z (fun t => ?_)
  exact ⟨⟨_,hz _ t.property⟩,Subtype.ext rfl⟩

end BCHM.Foundations.Projection
end

/-!
# The trace minimum equals the differential minimum

Choose a finite projection with minimal Jacobian order among those that
preserve the trace test after the corresponding scaling. Every coordinate
replacement then has regular Jacobian. The new projection is unramified,
and both orders can be computed on that projection.
-/

@[expose] public noncomputable section
open AlgebraicGeometry KaehlerDifferential TopologicalSpace
open scoped Classical
namespace BCHM.Foundations.Projection
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [PerfectField k]
  {X : Variety k} {A : Subalgebra k X.F} {n : ℕ}

theorem frame_floor (hx : IsNormal X.S) (hd : topologicalKrullDim X.S = n)
    (P : Prime X) {ω : ⋀[X.F]^n (KaehlerDifferential k X.F)} (hω : ω ≠ 0) :
    ∃ m, IsLeast (frameOrders P ω) m := by
  let S := X.S.presheaf.stalk P.val
  let := X.stalkScalars P.val
  have : IsScalarTower k S X.F := .of_algebraMap_eq fun _ =>
    (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top P.val) _).symm
  obtain ⟨s,hs⟩ := prime_parameters hx hd P
  have hv := generator_nonzero s hs (X.topLine n hd)
  obtain ⟨f,hf⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hd) hω
    (volume k fun i => algebraMap S X.F (s i))
  have hf' : f ≠ 0 := fun h => hv (hf.symm.trans (by rw [h,zero_smul]))
  exact ⟨_,parameter_frame_order hx P.val s hs ω hω hf' hf.symm P (specializes_refl _)⟩

theorem frame_minimum (hx : IsNormal X.S)
    (hd : topologicalKrullDim X.S = n)
    (P : Prime X) (hP : LocalModel P A) {x : Fin n → X.F} (h : FiniteSystem A x)
    (hv : volume k x ≠ 0)
    (hr : ∀ y ∈ A, ∀ i, ∀ c : X.F,
      volume k (Function.update x i y) = c • volume k x → 0 ≤ ord P c) :
    IsLeast (frameOrders P (volume k x)) 0 := by
  have := primeStalkDVR hx P
  obtain ⟨hΩ,hD⟩ := X.differentialDimension
  let S := X.S.presheaf.stalk P.val
  let := X.stalkScalars P.val
  obtain ⟨f,hf',hloc⟩ := hP.algebra
  let := f.toAlgebra
  have : IsScalarTower A S X.F := IsScalarTower.of_algebraMap_eq fun a => (hf' a).symm
  let M := (IsUnit.submonoid S).comap f
  have : IsLocalization M S := hloc
  have : IsScalarTower k S X.F := .of_algebraMap_eq fun _ =>
    (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top P.val) _).symm
  choose t ht using fun i => hP.regular _ (h.mem i)
  have hinj := differential_injective (prime_parameters hx hd P) (X.topLine n hd)
  let V := Submodule.span S (Set.range fun i => D k S (t i))
  let m := KaehlerDifferential.map k k S X.F
  have hg : V = ⊤ := by
    refine top_unique ?_
    rw [← span_range_derivation k S,Submodule.span_le]
    rintro _ ⟨s,rfl⟩
    have hmem : D k X.F (algebraMap S X.F s) ∈ V.map m := by
      apply localization_derivative M
      intro y
      obtain ⟨b,hb⟩ := volume_basis x hv (by exact_mod_cast hD.symm.trans hd)
      rw [← b.sum_repr (D k X.F _)]
      refine Submodule.sum_mem _ fun i _ => ?_
      obtain ⟨c,hc⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := P.val) _).mpr
        (hr _ y.property i _ (volume_update x i _ b hb))
      refine ⟨c • D k S (t i),V.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩),?_⟩
      unfold m
      rw [map_smul,KaehlerDifferential.map_D,ht,← IsScalarTower.algebraMap_smul X.F,hc,hb]
      rfl
    obtain ⟨w,hw,hw'⟩ := hmem
    exact hinj (hw'.trans (KaehlerDifferential.map_D k k S X.F s).symm) ▸ hw
  have he : volume k (fun i => algebraMap S X.F (t i)) = (1 : X.F) • volume k x := by
    rw [funext ht,one_smul]
  simpa [ord] using parameter_frame_order hx P.val t hg _ hv one_ne_zero he P (specializes_refl _)

private theorem high_jacobian {x : Fin n → X.F}
    (hd : topologicalKrullDim X.S = n)
    (P : Prime X) (hP : LocalModel P A) (hx : IsNormal X.S)
    (h : FiniteSystem A x) (hv : volume k x ≠ 0)
    (i : Fin n) {y c : X.F} (he : volume k (Function.update x i y) = c • volume k x)
    (hc : ord P c < 0) (N : ℕ) :
    ∃ r : X.F, r ≠ 0 ∧ ord P r < 0 ∧
      volume k (Function.update x i (x i ^ N - y)) = r • volume k x := by
  obtain ⟨hΩ,hD⟩ := X.differentialDimension
  obtain ⟨b,hb⟩ := volume_basis x hv (by exact_mod_cast hD.symm.trans hd)
  let d := (N : X.F) * x i ^ (N-1)
  have hd : d ∈ A := mul_mem (natCast_mem _ N) (pow_mem (h.mem i) _)
  have := primeStalkDVR hx P
  have hneg : ord P (d-c) < 0 := by
    by_contra! hle
    have hr : d-c ∈ (algebraMap (X.S.presheaf.stalk P.val) X.F).range :=
      (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr hle
    have h' := sub_mem (hP.regular _ hd) hr
    rw [sub_sub_cancel] at h'
    exact hc.not_ge ((Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp h')
  have hr : d-c ≠ 0 := fun hz => by simp [hz,ord] at hneg
  refine ⟨d-c,hr,hneg,?_⟩
  have hrepr := smul_left_injective X.F hv ((volume_update x i y b hb).symm.trans he)
  rw [volume_update x i _ b hb,map_sub,Derivation.leibniz_pow,← hb,← Nat.cast_smul_eq_nsmul X.F,
    map_sub,map_smul,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,hrepr,
    Module.Basis.repr_self,Finsupp.single_eq_same,smul_eq_mul,smul_eq_mul,mul_one]

theorem test_frame_minimum (hx : IsNormal X.S)
    (hd : topologicalKrullDim X.S = n)
    (P : Prime X) (hP : LocalModel P A) {x : Fin n → X.F} (h : FiniteSystem A x)
    (hv : volume k x ≠ 0) :
    ∃ m : ℤ, Minimum (Test k x A) P m ∧ IsLeast (frameOrders P (volume k x)) m := by
  let T := Test k x A
  let S (m : ℤ) := ∃ (w : Fin n → X.F) (f : X.F), FiniteSystem A w ∧ f ≠ 0 ∧
    volume k w = f • volume k x ∧ (∀ z : X.F, Test k w A z ↔ T (f*z)) ∧ ord P f = m
  obtain ⟨m₀,h₀⟩ := frame_floor hx hd P hv
  have hl : ∃ m₀, ∀ m, S m → m₀ ≤ m := by
    refine ⟨m₀,?_⟩
    rintro _ ⟨w,f,hw,hf,he,_,rfl⟩
    exact h₀.2 ⟨w,f,fun j => hP.regular _ (hw.mem j),hf,he,rfl⟩
  have hs : S 0 := ⟨x,1,h,one_ne_zero,by rw [one_smul],fun _ => by simp [T],by simp [ord]⟩
  obtain ⟨m,⟨w,f,hw,hf,he,ht,hm⟩,hle⟩ := Int.exists_least_of_bdd (P := S) hl ⟨0,hs⟩
  have hw' : volume k w ≠ 0 := by rw [he];exact smul_ne_zero hf hv
  have hr : ∀ y ∈ A, ∀ i, ∀ c : X.F,
      volume k (Function.update w i y) = c • volume k w → 0 ≤ ord P c := by
    intro y hy i c hc
    by_contra! hc'
    obtain ⟨a,ha⟩ := switch_integral w i (hw.integral y hy)
    let b := w i ^ (a+1) - y
    have hb : b ∈ A := sub_mem (pow_mem (hw.mem i) _) hy
    have hi := ha (a+1) (Nat.lt_succ_self _)
    obtain ⟨r,hr,ho,he'⟩ := high_jacobian hd P hP hx hw hw' i hc hc' (a+1)
    have h' := hw.update i hb hi
    obtain ⟨hwi,hfin⟩ := finite_projection_data hP hd hw
    obtain ⟨hwi',hfin'⟩ := finite_projection_data hP hd h'
    obtain ⟨hΩ,hD⟩ := X.differentialDimension
    have ht' := test_iff (by exact_mod_cast hD.symm.trans hd) A w i b hwi hwi'
      hw.mem hb (hw.integral b hb) hi hw' hr he'
    have hs' : S (ord P (f*r)) := ⟨Function.update w i b,f*r,h',mul_ne_zero hf hr,
      by rw [show volume k (Function.update w i b) = _ from he',he,smul_smul,mul_comm r],
      fun z => by rw [ht',ht,mul_assoc],rfl⟩
    have hle' := hle _ hs'
    rw [← hm,ord,ord,Scheme.ord_mul hf hr] at hle'
    unfold ord at ho
    omega
  have hmin := unramified_minimum hx hd P hP hw hw' hr
  have hframe := frame_minimum hx hd P hP hw hw' hr
  refine ⟨m,?_,?_⟩
  · refine ⟨⟨f,?_,hf,hm⟩,fun z hz hz' => ?_⟩
    · obtain ⟨hwi,hfin⟩ := finite_projection_data hP hd hw
      simpa using (ht 1).mp (hw.one hwi)
    have hq := (ht (z/f)).mpr (by rw [mul_div_cancel₀ _ hf];exact hz)
    have hq' := hmin.2 _ hq (div_ne_zero hz' hf)
    rw [ord,Scheme.ord_div _ hz' hf] at hq'
    rw [← hm]
    exact sub_nonneg.mp hq'
  · rw [he] at hframe
    refine ⟨by rw [← hm];simpa using (frameOrders_smul P _ f hf _).mp hframe.1,?_⟩
    intro z hz
    have h' := hframe.2 ((frameOrders_smul P _ f hf (z-ord P f)).mpr (by simpa using hz))
    rw [← hm]
    exact sub_nonneg.mp h'

end BCHM.Foundations.Projection
end

/-!
# A finite generically separable projection

On a fixed affine chart choose regular functions giving a nonzero
differential wedge. After clearing powers of the first coordinate add
each perturbation, when needed, to a power of the corresponding section.
Off that chart all the added terms vanish, so generation is preserved.
-/

@[expose] public noncomputable section
open AlgebraicGeometry KaehlerDifferential TopologicalSpace Stacks.HProjective
open scoped Classical
namespace BCHM.Foundations.Projection
attribute [local instance] Variety.scalars
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {n : ℕ}

theorem volume_add (x : Fin n → F) (i : Fin n) (a b : F) :
    volume k (Function.update x i (a+b)) = volume k (Function.update x i a) +
      volume k (Function.update x i b) := by
  have h (c : F) : (fun j => D k F (Function.update x i c j)) =
      Function.update (fun j => D k F (x j)) i (D k F c) := by
    funext j
    by_cases h : j = i <;> simp [h]
  unfold volume
  rw [h,h,h,map_add,AlternatingMap.map_update_add]

theorem volume_perturbation (x y : Fin n → F) (hy : volume k y ≠ 0) :
    ∃ z : Fin n → F, (∀ i, z i = 0 ∨ z i = y i) ∧ volume k (fun i => x i + z i) ≠ 0 := by
  have step (s : Finset (Fin n)) : ∃ v : Fin n → F, volume k v ≠ 0 ∧
      (∀ j ∈ s, v j = x j ∨ v j = x j + y j) ∧ ∀ j ∉ s, v j = y j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨y,hy,by simp,by simp⟩
    | insert i s hi ih =>
      obtain ⟨v,hv,hv₁,hv₂⟩ := ih
      have h : ∃ t, (t = x i ∨ t = x i + y i) ∧ volume k (Function.update v i t) ≠ 0 := by
        by_cases h : volume k (Function.update v i (x i)) = 0
        · refine ⟨_,Or.inr rfl,?_⟩
          rw [volume_add,h,zero_add,← hv₂ i hi,Function.update_eq_self]
          exact hv
        · exact ⟨_,Or.inl rfl,h⟩
      obtain ⟨t,ht,ht'⟩ := h
      refine ⟨_,ht',fun j hj => ?_,fun j hj => ?_⟩
      · rcases Finset.mem_insert.mp hj with rfl|hj
        · rwa [Function.update_self]
        rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
        exact hv₁ j hj
      · rw [Finset.mem_insert,not_or] at hj
        rw [Function.update_of_ne hj.1]
        exact hv₂ j hj.2
  obtain ⟨v,hv,hv',_⟩ := step Finset.univ
  refine ⟨fun i => v i - x i,fun i => ?_,?_⟩
  · rcases hv' i (Finset.mem_univ _) with h|h <;> simp [h]
  · simpa using hv

variable {X : Variety k} {M : Divisor X}

private theorem deformed_section (hx : IsNormal X.S) (hc : Cartier M)
    {a b y : X.F} (ha : IsSection M ⊤ 1 a) (hb : IsSection M ⊤ 1 b)
    {m N : ℕ} (hN : m < N) (hy : IsSection (m • M) ⊤ 1 (y * a^m)) :
    IsSection (N • M) ⊤ 1 (b^N + y*a^N) ∧
      ∀ x, ¬ GeneratesAt M 1 a x → GeneratesAt M 1 b x →
        GeneratesAt (N • M) 1 (b^N + y*a^N) x := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hN)
  let q := m.succ+l
  let u := y*a^(m+l)
  have he : q = m+l+1 := by unfold q;omega
  have hs : IsSection ((m+l) • M) ⊤ 1 u := by
    unfold u
    rw [pow_add,← mul_assoc,add_smul]
    exact Rational.section_mul _ _ hy (section_power ha _)
  have hs' : IsSection (q • M) ⊤ 1 (b^q + y*a^q) := by
    refine (BB.sectionSpace hx (q • M)).add_mem (section_power hb _) ?_
    rw [he,pow_succ,← mul_assoc,succ_nsmul]
    exact Rational.section_mul _ _ hs ha
  refine ⟨hs',fun x hna hgb => ?_⟩
  obtain ⟨V,t,hxV,ht,ht'⟩ := hc x
  have hframe : LocalEquation M x t := ⟨V,hxV,ht,ht'⟩
  obtain ⟨c,hc,hc'⟩ := frame hx (Opens.mem_top _) ha hframe
  obtain ⟨d,hd,hd'⟩ := frame hx (Opens.mem_top _) hb hframe
  obtain ⟨e,he',_⟩ := frame hx (Opens.mem_top _) hs (frame_power hframe _)
  obtain ⟨v,hv,hv'⟩ := frame hx (Opens.mem_top _) hs' (frame_power hframe _)
  have hseq : v = d^q + e*c := by
    apply FaithfulSMul.algebraMap_injective _ X.S.functionField
    rw [map_add,map_pow,map_mul,hv,hd,he',hc,mul_pow,add_mul,he,pow_succ a,pow_succ t]
    unfold u
    ring
  rw [← hv',hseq,← IsLocalRing.residue_ne_zero_iff_isUnit]
  have hc₀ : IsLocalRing.residue _ c = 0 :=
    not_ne_iff.mp (fun h => hna (hc'.mp ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp h)))
  rw [map_add,map_mul,hc₀,mul_zero,add_zero,IsLocalRing.residue_ne_zero_iff_isUnit]
  exact (hd'.mpr hgb).pow _

private theorem generates_generic {t : X.F} (ht : t ≠ 0) :
    GeneratesAt M 1 t (genericPoint X.S) := by
  obtain ⟨D,hD,-⟩ := principalExists t ht
  have hc : IsClosed (support (D+M)) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨ht,⟨_,hc.isOpen_compl⟩,?_,fun P hp => ?_⟩
  · intro h
    obtain ⟨Q,-,hQ⟩ := Set.mem_iUnion₂.mp h
    have he : Q.val = genericPoint X.S :=
      ((specializes_iff_mem_closure.mpr hQ).antisymm (genericPoint_specializes _)).eq
    have hq := Q.property
    rw [he,show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at hq
    exact zero_ne_one hq
  rw [Nat.cast_one,one_mul,← hD.2,← Finsupp.add_apply]
  exact Finsupp.notMem_support_iff.mp fun h =>
    (show P.val ∉ support (D+M) from hp)
      (Set.mem_iUnion₂.mpr ⟨P,h,subset_closure (Set.mem_singleton _)⟩)

theorem separable_parameters [PerfectField k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (n : ℕ) (hd : topologicalKrullDim X.S = n) :
    ∃ (H : Divisor X) (V : Rational.Atlas X (n+1)) (a : Fin (n+1) → X.F),
      (∀ i, BB.Chart H (a i) (V.U i)) ∧ volume k (coordinate a 0) ≠ 0 := by
  obtain ⟨H,hH,V,a,ha⟩ := projective_parameters hx hp n hd
  have hsys : BB.AffineSystem H := by
    refine ⟨hH,fun x => ?_⟩
    obtain ⟨i,hi⟩ := V.cover x
    exact ⟨a i,V.U i,hi,ha i⟩
  have := V.live 0
  have := functionField_isFractionRing_of_isAffineOpen X.S (V.U 0) (V.aff 0)
  obtain ⟨s,hs⟩ := exists_nonzero_wedge (algebraMap Γ(X.S,V.U 0) X.F)
    span_fraction_derivatives (X.topLine n hd)
  let y (j) := algebraMap Γ(X.S,V.U 0) X.F (s j)
  have hy (j) : IsSection 0 (V.U 0) 1 (y j) :=
    (regular_iff_integer hx _).mpr ⟨s j,rfl⟩
  choose m hm using fun j => clear_chart V ha 0 _ (hy j)
  simp only [zero_add] at hm
  let N := Finset.univ.sup m + 1
  have hN : 0 < N := Nat.succ_pos _
  let x (j : Fin n) := (a j.succ / a 0) ^ N
  obtain ⟨z,hz,hv⟩ := volume_perturbation (k := k) x y hs
  let b (j : Fin n) := a j.succ ^ N + z j * a 0 ^ N
  let t : Fin (n+1) → X.F := Fin.cons (α := fun _ => X.F) (a 0 ^ N) b
  have he (j : Fin n) : b j / a 0 ^ N = x j + z j := by
    unfold b x
    rw [add_div,mul_div_cancel_right₀ _ (pow_ne_zero _ (ha 0).1),div_pow]
  have hv' : volume k (coordinate t 0) ≠ 0 := by
    have he' : coordinate t 0 = fun j => x j + z j := by
      funext j
      simpa [coordinate,t] using he j
    rwa [he']
  have hn (j : Fin n) : b j ≠ 0 := by
    intro h
    have he' : x j + z j = 0 := by rw [← he,h,zero_div]
    obtain ⟨hΩ,hD⟩ := X.differentialDimension
    obtain ⟨w,hw⟩ := volume_basis (fun i => x i + z i) hv (by exact_mod_cast hD.symm.trans hd)
    exact w.ne_zero j (by rw [hw,he',map_zero])
  have hsec (j : Fin n) : IsSection (N • H) ⊤ 1 (b j) ∧
      ∀ p, ¬ GeneratesAt H 1 (a 0) p → GeneratesAt H 1 (a j.succ) p →
        GeneratesAt (N • H) 1 (b j) p := by
    have hz' : IsSection (m j • H) ⊤ 1 (z j * a 0 ^ m j) := by
      rcases hz j with h|h
      · exact Or.inl (by simp [h])
      rw [h];exact hm j
    exact deformed_section hx hH (ha 0).2.1 (ha j.succ).2.1
      (show m j < N from Nat.lt_succ_of_le (Finset.le_sup (f := m) (Finset.mem_univ _))) hz'
  let U := Fin.cons (α := fun _ => X.S.Opens) (V.U 0) (fun j => genOpen (N • H) (b j))
  have hu (j : Fin n) : Nonempty (genOpen (N • H) (b j)) :=
    ⟨⟨_,generates_generic (hn j)⟩⟩
  have chart (i) : BB.Chart (N • H) (t i) (U i) ∧ Nonempty (U i) := by
    cases i using Fin.cases with
    | zero => exact ⟨(ha 0).power hN,V.live 0⟩
    | succ j =>
      have : Nonempty (U j.succ) := hu j
      exact ⟨⟨hn j,(hsec j).1,affine_of_system hx hp (hsys.power hN) (hn j)
        (hsec j).1 (fun _ => Iff.rfl),fun _ => Iff.rfl⟩,hu j⟩
  refine ⟨_,⟨U,fun i => (chart i).1.2.2.1,fun i => (chart i).2,?_⟩,t,fun i => (chart i).1,hv'⟩
  intro p
  by_cases h : p ∈ V.U 0
  · exact ⟨0,h⟩
  obtain ⟨i,hi⟩ := V.cover p
  cases i using Fin.cases with
  | zero => contradiction
  | succ j =>
    exact ⟨j.succ,(hsec j).2 p (mt ((ha 0).2.2.2 p).mpr h) (((ha j.succ).2.2.2 p).mp hi)⟩

end BCHM.Foundations.Projection
end

/-!
# The top cohomology pairing with a rational differential

Logarithmic coordinate differentials on two charts of the same projection
are related by integral changes of basis. The affine trace computation
therefore identifies one canonical divisor on every chart.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory KaehlerDifferential TopologicalSpace Stacks.HProjective
open scoped Classical
namespace BCHM.Foundations.Projection
attribute [local instance] Variety.scalars
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {n : ℕ}

private def logD (k : Type u) [Field k] [Algebra k F] (z : F) :=
  z⁻¹ • D k F z

private theorem logD_div {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    logD k (a/b) = logD k a - logD k b := by
  unfold logD
  rw [Derivation.leibniz_div,smul_sub,smul_sub,smul_smul,smul_smul,smul_smul,smul_smul,
    show (a/b)⁻¹ * b⁻¹^2 * b = a⁻¹ by field_simp,
    show (a/b)⁻¹ * b⁻¹^2 * a = b⁻¹ by field_simp]

private theorem log_volume {a : Fin (n+1) → F} (ha : ∀ i, a i ≠ 0) (i : Fin (n+1)) :
    exteriorPower.ιMulti F n (fun j => logD k (coordinate a i j)) =
      (Laurent a (twist i))⁻¹ • volume k (coordinate a i) := by
  rw [Laurent_chart ha i]
  simp only [twist,weight_ne _ _ (Fin.succAbove_ne _ _),zpow_one]
  unfold logD volume
  rw [AlternatingMap.map_smul_univ,Finset.prod_inv_distrib]

theorem log_transition {a : Fin (n+1) → F} (ha : ∀ i, a i ≠ 0) (i j : Fin (n+1)) :
    ∃ c : k, (Laurent a (twist j))⁻¹ • volume k (coordinate a j) =
      algebraMap k F c • (Laurent a (twist i))⁻¹ • volume k (coordinate a i) := by
  rw [← log_volume ha i,← log_volume ha j]
  let v (s) := logD k (coordinate a i s)
  let W := exteriorPower.ιMulti F n v
  have h (q : Fin n → Fin n) : ∃ c : k, (1 : F) • exteriorPower.ιMulti F n (v ∘ q) =
      algebraMap k F c • W := by
    unfold W
    by_cases hi : Function.Injective q
    · let e := Equiv.ofBijective q (Finite.injective_iff_bijective.mp hi)
      refine ⟨((Equiv.Perm.sign e).val : k),?_⟩
      change (1 : F) • exteriorPower.ιMulti F n (v ∘ e) = _
      rw [one_smul,AlternatingMap.map_perm,Units.smul_def,map_intCast,Int.cast_smul_eq_zsmul]
    · have h' : ¬ Function.Injective (v ∘ q) := fun h => hi (fun _ _ e => h (congrArg v e))
      exact ⟨0,by rw [AlternatingMap.map_eq_zero_of_not_injective _ _ h'];simp⟩
  have hm (l) : logD k (a l) - logD k (a i) ∈ Submodule.span k (Set.range v) := by
    by_cases hl : l = i
    · simp [hl]
    obtain ⟨s,rfl⟩ := Fin.exists_succAbove_eq hl
    rw [← logD_div (ha _) (ha i)]
    exact Submodule.subset_span ⟨s,rfl⟩
  have h' (s) : logD k (coordinate a j s) ∈ Submodule.span k (Set.range v) := by
    rw [coordinate,logD_div (ha _) (ha _)]
    simpa only [sub_sub_sub_cancel_right] using Submodule.sub_mem _ (hm (j.succAbove s)) (hm j)
  obtain ⟨c,hc⟩ := integral_determinants v 1 W h _ h'
  exact ⟨c,(one_smul _ _).symm.trans hc⟩

variable {X : Variety k} {s : ℕ} {M : Divisor X} {V : Rational.Atlas X (s+2)}
  {a : Fin (s+2) → X.F} (ht : ∀ i, BB.Chart M (a i) (V.U i))
  (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)

include ht hx hp in
theorem coordinate_system (i : Fin (s+2)) :
    letI := V.live i
    FiniteSystem (regularRing X (V.U i)) (coordinate a i) := by
  have := V.live i
  refine ⟨fun j => ?_,fun z hz => ?_⟩
  · obtain ⟨u,hu,_⟩ := regularInCodimensionOne hx (V.U i) (coordinate a i j) (by
      intro P hP
      obtain ⟨hn,_,hP',he⟩ := ((ht i).2.2.2 _).mp hP
      exact BB.ratioOrder hn (ht _).1 (ht _).2.1 P (he P hP'))
    exact ⟨u,hu⟩
  · obtain ⟨u,rfl⟩ := mem_regularRing.mp hz
    exact regular_integral V ht hx hp i u

include ht hx in
theorem admissible_trace (i : Fin (s+2)) (b z : X.F) :
    letI := V.live i
    Admissible V a (pairing (Algebra.trace (LaurentField k a) X.F) b) i z ↔
      Test k (coordinate a i) (regularRing X (V.U i)) (b / Laurent a (twist i) * z) := by
  have := V.live i
  have ha : ∀ i, a i ≠ 0 := fun i => (ht i).1
  let E := LaurentField k a
  let d : E := ⟨_,Laurent_in_field k a (twist i)⟩
  have he (w : X.F) :
      (Algebra.trace E X.F (b*(z*w))).val / Laurent a (twist i) =
      (Algebra.trace E X.F (b / Laurent a (twist i) * z * w)).val := by
    rw [div_eq_inv_mul,div_eq_inv_mul,mul_assoc,mul_assoc]
    exact congrArg Subtype.val (map_smul (Algebra.trace E X.F) d⁻¹ (b*(z*w))).symm
  unfold Test
  rw [← field_eq k ha i]
  constructor
  · intro hz w hw
    rw [← he]
    exact hz w ((regular_iff_integer hx w).mpr hw)
  · intro hz w hw
    change (Algebra.trace E X.F (b*(z*w))).val / _ ∈ _
    rw [he]
    exact hz w ((regular_iff_integer hx w).mp hw)

theorem Minimum.scale {C T : X.F → Prop} {P : Prime X} {m : ℤ} (h : Minimum T P m)
    (b : X.F) (hb : b ≠ 0) (he : ∀ z, C z ↔ T (b*z)) : Minimum C P (m-ord P b) := by
  obtain ⟨⟨t,ht,ht',rfl⟩,h⟩ := h
  refine ⟨⟨t/b,(he _).mpr (by rw [mul_div_cancel₀ _ hb];exact ht),
    div_ne_zero ht' hb,Scheme.ord_div _ ht' hb⟩,fun z hz hz' => ?_⟩
  have hz'' := h _ ((he z).mp hz) (mul_ne_zero hb hz')
  unfold ord at hz''
  rw [Scheme.ord_mul hb hz'] at hz''
  exact sub_le_iff_le_add'.mpr hz''

theorem Minimum.unique {T : X.F → Prop} {P : Prime X} {m n : ℤ} (h : Minimum T P m)
    (h' : Minimum T P n) : m = n := by
  obtain ⟨⟨x,hx,hx',rfl⟩,h⟩ := h
  obtain ⟨⟨y,hy,hy',rfl⟩,h'⟩ := h'
  exact le_antisymm (h _ hy hy') (h' _ hx hx')

include ht hx hp in
theorem canonical_minimum [PerfectField k] (hd : topologicalKrullDim X.S = (s+1 : ℕ))
    (hv : volume k (coordinate a 0) ≠ 0) {b : X.F} (hb : b ≠ 0)
    (i : Fin (s+2)) (P : Prime X) (hP : P.val ∈ V.U i) :
    ∃ m, Minimum (Admissible V a (pairing (Algebra.trace (LaurentField k a) X.F) b) i) P m ∧
      IsLeast (frameOrders P (b • (Laurent a (twist 0))⁻¹ • volume k (coordinate a 0))) m := by
  have ha : ∀ i, a i ≠ 0 := fun i => (ht i).1
  have := V.live i
  obtain ⟨c,hc⟩ := log_transition (k := k) ha i 0
  have hc' : algebraMap k X.F c ≠ 0 := fun h =>
    smul_ne_zero (inv_ne_zero (Laurent_ne ha _)) hv (hc.trans (by rw [h,zero_smul]))
  have hv' : volume k (coordinate a i) ≠ 0 := fun h =>
    smul_ne_zero (inv_ne_zero (Laurent_ne ha _)) hv (hc.trans (by rw [h,smul_zero,smul_zero]))
  obtain ⟨m,hm,hm'⟩ := test_frame_minimum hx hd P (regular_model (V.aff i) P hP)
    (coordinate_system ht hx hp i) hv'
  let q := b / Laurent a (twist i)
  have hq : q ≠ 0 := div_ne_zero hb (Laurent_ne ha _)
  refine ⟨_,hm.scale q hq (admissible_trace ht hx i b),?_⟩
  have ho : ord P (algebraMap k X.F c) = 0 := by
    have hne : c ≠ 0 := fun h => hc' (by rw [h,map_zero])
    let f := (Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop
    exact Scheme.ord_of_isUnit ((isUnit_iff_ne_zero.mpr hne).map f.hom) (Opens.mem_top _)
  rw [hc,smul_smul,smul_smul,
    show b * algebraMap k X.F c * (Laurent a (twist i))⁻¹ = q * algebraMap k X.F c by
      unfold q;rw [div_eq_mul_inv];ring]
  have h := frameLeast_smul P _ (q * algebraMap k X.F c) (mul_ne_zero hq hc') hm'
  rwa [show ord P (q * algebraMap k X.F c) = ord P q by
    rw [ord,Scheme.ord_mul hq hc',show Scheme.ord _ _ = 0 from ho,add_zero]
    rfl] at h

theorem hZero_of_linear {D G : Divisor X} (hx : IsNormal X.S) (h : LinEq D G) :
    hZero D = hZero G := by
  obtain ⟨f,hf,h⟩ := h
  have he (x : X.F) : IsSection D ⊤ 1 x ↔ IsSection G ⊤ 1 (f*x) := by
    by_cases hx' : x = 0
    · simp [hx',IsSection]
    rw [unroundedSectionTest D _ _ _ hx',unroundedSectionTest G _ _ _ (mul_ne_zero hf hx')]
    refine forall_congr' fun P => forall_congr' fun _ => ?_
    have h' := h P
    rw [Finsupp.sub_apply] at h'
    rw [ord,ord,Scheme.ord_mul hf hx',Int.cast_add]
    unfold ord at h'
    norm_num
    constructor <;> intro hh <;> linarith
  let A := BB.sectionSpace hx D
  let B := BB.sectionSpace hx G
  let e : A ≃ₗ[k] B :=
    { toFun x := ⟨f*x.val,(he _).mp x.property⟩
      invFun y := ⟨y.val/f,(he _).mpr (by rw [mul_div_cancel₀ _ hf];exact y.property)⟩
      left_inv x := Subtype.ext (mul_div_cancel_left₀ _ hf)
      right_inv y := Subtype.ext (mul_div_cancel₀ _ hf)
      map_add' x y := Subtype.ext (mul_add _ _ _)
      map_smul' c x := Subtype.ext (mul_smul_comm _ _ _) }
  have hA : Submodule.span k {x : X.F | IsSection D ⊤ 1 x} = A := Submodule.span_eq A
  have hB : Submodule.span k {x : X.F | IsSection G ⊤ 1 x} = B := Submodule.span_eq B
  rw [hZero,hZero,hA,hB,e.finrank_eq]

theorem canonical_duality [PerfectField k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = (s+1 : ℕ)) {K D : Divisor X} (hk : IsCanonical K)
    (hc : Cartier D) : hZero (K-D) = Rational.dimension hx D (s+1) := by
  obtain ⟨H,V,a,ht,hv⟩ := separable_parameters hx hp (s+1) hd
  let E := LaurentField k a
  have : Module.Finite E X.F := projection_finite ht hx hp
  have ha : ∀ i, a i ≠ 0 := fun i => (ht i).1
  obtain ⟨hΩ,hD⟩ := X.differentialDimension
  have : Algebra.IsSeparable E X.F := by
    refine volume_separable _ hv (by exact_mod_cast hD.symm.trans hd) fun j => ?_
    exact ⟨⟨_,polynomial_le_field ha 0 (Algebra.subset_adjoin (Set.mem_range_self j))⟩,rfl⟩
  obtain ⟨b,hb⟩ := Algebra.trace_surjective E X.F 1
  have hb' : b ≠ 0 := by intro h;rw [h,map_zero] at hb;exact zero_ne_one hb
  let φ := pairing (Algebra.trace E X.F) b
  have hφ : φ 1 ≠ 0 := by
    change Algebra.trace E X.F (b*1) ≠ 0
    rw [mul_one,hb];exact one_ne_zero
  obtain ⟨L,_,hL⟩ := simultaneous_minima ht hx hp hd hφ
  have hl : IsCanonical L := by
    refine ⟨s+1,hd,b • (Laurent a (twist 0))⁻¹ • volume k (coordinate a 0),
      smul_ne_zero hb' (smul_ne_zero (inv_ne_zero (Laurent_ne ha _)) hv),fun P => ?_⟩
    obtain ⟨i,hi⟩ := V.cover P.val
    obtain ⟨m,hm,hmin⟩ := hL i P hi
    obtain ⟨l,hl,hl'⟩ := canonical_minimum ht hx hp hd hv hb' i P hi
    obtain rfl := hmin.unique hl
    exact ⟨-m,by simpa using hm,by rw [neg_neg];exact hl'⟩
  rw [← canonical_dimension ht hx hp hd hφ hL hc]
  apply hZero_of_linear hx
  unfold LinEq
  rw [sub_sub_sub_cancel_right]
  exact canonicalRatio K L hk hl

end BCHM.Foundations.Projection
end
