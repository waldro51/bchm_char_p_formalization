module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import Mathlib.Algebra.Algebra.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Comparison of products of linear systems in a finite field extension.
Clearing the entries of finitely many multiplication matrices controls the
upper estimate uniformly in the exponent of the lower system. -/
@[expose] public noncomputable section
open Filter Module
open scoped Classical Pointwise
namespace BCHM.Session1.Degree
variable {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K]
  [Algebra k L] [Algebra K L] [IsScalarTower k K L] {d : ℕ}

def liftSpace (c : L) (A : Submodule k K) : Submodule k L :=
  A.map ((LinearMap.mulLeft k c).comp (IsScalarTower.toAlgHom k K L).toLinearMap)

lemma mem_liftSpace {c z : L} {A : Submodule k K} :
    z ∈ liftSpace c A ↔ ∃ x ∈ A, c * algebraMap K L x = z := Iff.rfl

lemma liftSpace_fg (c : L) {A : Submodule k K} (ha : A.FG) :
    (liftSpace c A).FG := ha.map _

lemma liftSpace_mul (c e : L) (A B : Submodule k K) :
    liftSpace c A * liftSpace e B = liftSpace (c*e) (A*B) := by
  apply le_antisymm
  · rw [Submodule.mul_le]
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact mem_liftSpace.mpr ⟨a*b,Submodule.mul_mem_mul ha hb,by
      change _ = c * algebraMap K L a * (e * algebraMap K L b)
      rw [map_mul]; ring⟩
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mem_liftSpace.mp ht
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [map_mul,mul_mul_mul_comm]
    exact Submodule.mul_mem_mul (mem_liftSpace.mpr ⟨a,ha,rfl⟩) (mem_liftSpace.mpr ⟨b,hb,rfl⟩)
  · intro a b ha hb
    rw [map_add,mul_add]
    exact add_mem ha hb

lemma liftSpace_pow (c : L) (A : Submodule k K) (p : ℕ) :
    liftSpace c A ^ p = liftSpace (c^p) (A^p) := by
  induction p with
  | zero =>
    rw [pow_zero,pow_zero,pow_zero]
    have h : liftSpace (1 : L) (1 : Submodule k K) =
        Submodule.map (IsScalarTower.toAlgHom k K L).toLinearMap 1 := by
      ext t
      rw [mem_liftSpace,Submodule.mem_map]
      simp [IsScalarTower.toAlgHom]
    rw [h, Submodule.map_one]
  | succ p ih => rw [pow_succ,ih,liftSpace_mul,← pow_succ,← pow_succ]

def coeffSpace (v : Basis (Fin d) K L) (A : Submodule k K) : Submodule k L :=
  ⨅ i, A.comap ((v.coord i).restrictScalars k)

lemma mem_coeffSpace {v : Basis (Fin d) K L} {A : Submodule k K} {z : L} :
    z ∈ coeffSpace v A ↔ ∀ i, v.coord i z ∈ A := Submodule.mem_iInf _

def coeffEquiv (v : Basis (Fin d) K L) (A : Submodule k K) :
    coeffSpace v A ≃ₗ[k] (Fin d → A) where
  toFun z i := ⟨_,mem_coeffSpace.mp z.property i⟩
  invFun x := ⟨v.equivFun.symm (fun i => (x i).val),mem_coeffSpace.mpr fun i => by
    rw [Basis.coord_apply,← Basis.equivFun_apply,LinearEquiv.apply_symm_apply]
    exact (x i).property⟩
  left_inv z := Subtype.ext (v.equivFun.symm_apply_apply z.val)
  right_inv x := by
    funext i
    apply Subtype.ext
    exact congrFun (v.equivFun.apply_symm_apply (fun j => (x j).val)) i
  map_add' x y := by
    funext i
    exact Subtype.ext (map_add (v.coord i) x.val y.val)
  map_smul' a z := by
    funext i
    exact Subtype.ext (map_smul ((v.coord i).restrictScalars k) a z.val)

lemma rank_coeffSpace (v : Basis (Fin d) K L) (A : Submodule k K) (ha : A.FG) :
    finrank k (coeffSpace v A) = d * finrank k A := by
  let := Module.Finite.of_fg ha
  rw [(coeffEquiv v A).finrank_eq,finrank_pi_fintype]
  simp

lemma rank_mul_injection {U W : Submodule k L} [Module.Finite k W] {c : L} (hc : c ≠ 0)
    (h : ∀ z ∈ U, c*z ∈ W) : finrank k U ≤ finrank k W := by
  let f := LinearMap.codRestrict W ((LinearMap.mulLeft k c).comp U.subtype)
    (fun t => h _ t.property)
  exact LinearMap.finrank_le_finrank_of_injective (f := f) (fun _ _ he =>
    Subtype.ext (mul_left_cancel₀ hc (congrArg Subtype.val he)))

def Clears (A : Submodule k K) : Prop :=
  ∀ {n : ℕ} (y : Fin n → K), ∃ (b : ℕ) (w : K), w ≠ 0 ∧ ∀ i, w * y i ∈ A^b

lemma Clears.family {A : Submodule k K} (ha : Clears A) {ι : Type*} [Fintype ι] (y : ι → K) :
    ∃ (b : ℕ) (w : K), w ≠ 0 ∧ ∀ i, w * y i ∈ A^b := by
  obtain ⟨b,w,hw,h⟩ := ha (y ∘ (Fintype.equivFin ι).symm)
  exact ⟨b,w,hw,fun i => by simpa using h (Fintype.equivFin ι i)⟩

private lemma scalar_coeff {v : Basis (Fin d) K L} {U V : Submodule k K}
    {x : K} {z : L} (hx : x ∈ U) (hz : z ∈ coeffSpace v V) :
    algebraMap K L x * z ∈ coeffSpace v (U * V) := by
  rw [← Algebra.smul_def]
  apply mem_coeffSpace.mpr
  intro i
  rw [map_smul,smul_eq_mul]
  exact Submodule.mul_mem_mul hx (mem_coeffSpace.mp hz i)

private lemma matrix_clear (v : Basis (Fin d) K L) {A : Submodule k K} {B : Submodule k L}
    (ha : Clears A) (hb : B.FG) : ∃ (b : ℕ) (w : L), w ≠ 0 ∧
    ∀ (U : Submodule k K) (z : L), z ∈ coeffSpace v U →
      ∀ y ∈ B, w * (y*z) ∈ coeffSpace v (A^b * U) := by
  obtain ⟨s,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hb
  obtain ⟨b,w,hw,h⟩ := ha.family (fun t : Fin s × Fin d × Fin d =>
    v.coord t.2.2 (g t.1 * v t.2.1))
  refine ⟨b,algebraMap K L w,(map_ne_zero_iff _ (algebraMap K L).injective).mpr hw,?_⟩
  intro U z hz y hy
  rw [← hg] at hy
  induction hy using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul,mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc,mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    rw [← v.sum_repr z]
    rw [mul_comm (A^b),Finset.mul_sum,Finset.mul_sum]
    apply Submodule.sum_mem
    intro i _
    have hmem : algebraMap K L w * (g j * v i) ∈ coeffSpace v (A^b) := by
      rw [← Algebra.smul_def]
      apply mem_coeffSpace.mpr
      intro r
      rw [map_smul]
      exact h (j,i,r)
    rw [mul_smul_comm,mul_smul_comm,Algebra.smul_def]
    exact scalar_coeff (mem_coeffSpace.mp hz i) hmem

private lemma upper_shift (v : Basis (Fin d) K L) (i : Fin d)
    {A : Submodule k K} {B : Submodule k L} (ha : Clears A) (hb : B.FG) :
    ∃ b : ℕ, ∀ m : ℕ, ∃ u : L, u ≠ 0 ∧
      ∀ y ∈ B^m, u*y ∈ coeffSpace v (A^(m*b)) := by
  obtain ⟨b,w,hw,hmat⟩ := matrix_clear v ha hb
  refine ⟨b,fun m => ⟨w^m * v i,mul_ne_zero (pow_ne_zero _ hw) (v.ne_zero i),?_⟩⟩
  induction m with
  | zero =>
    rw [pow_zero w,one_mul,pow_zero B,zero_mul,pow_zero]
    intro y hy
    obtain ⟨a,rfl⟩ := Submodule.mem_one.mp hy
    have h : v i ∈ coeffSpace v (1 : Submodule k K) := by
      apply mem_coeffSpace.mpr
      intro j
      rw [Basis.coord_apply,← Basis.equivFun_apply,Basis.equivFun_self]
      split
      · exact Submodule.one_le.mp le_rfl
      · exact zero_mem _
    rw [mul_comm,← Algebra.smul_def]
    exact Submodule.smul_mem _ _ h
  | succ m ih =>
    rw [pow_succ' w,pow_succ' B,Nat.succ_mul,add_comm,pow_add]
    intro y hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro x hx z hz
      rw [show w * w^m * v i * (x*z) = w*(x*(w^m*v i*z)) by ring]
      exact hmat _ _ (ih z hz) _ hx
    · intro x y hx hy
      rw [mul_add]
      exact add_mem hx hy

private lemma lower_shift (v : Basis (Fin d) K L) {B : Submodule k L} (hb : Clears B)
    {u : L} (hu : u ∈ B) (hu' : u ≠ 0) :
    ∀ᶠ m : ℕ in atTop, ∃ t : L, t ≠ 0 ∧ ∀ i, t * v i ∈ B^m := by
  obtain ⟨a,w,hw,h⟩ := hb (fun i => v i)
  filter_upwards [eventually_ge_atTop a] with m hm
  refine ⟨u^(m-a)*w,mul_ne_zero (pow_ne_zero _ hu') hw,fun i => ?_⟩
  rw [mul_assoc]
  have ht := Submodule.mul_mem_mul (Submodule.pow_mem_pow B hu (m-a)) (h i)
  rwa [← pow_add,Nat.sub_add_cancel hm] at ht

theorem sandwich [Module.Finite K L] {A : Submodule k K} {B : Submodule k L} {c : L}
    (hc : c ≠ 0) (ha : A.FG) (hb : B.FG) (hA : Clears A) (hB : Clears B)
    {u : L} (hu : u ∈ B) (hu' : u ≠ 0) :
    ∃ b : ℕ, ∀ p : ℕ, ∀ᶠ m : ℕ in atTop,
      finrank K L * finrank k (A^(m*p) : Submodule k K) ≤
          finrank k ((liftSpace c A ^ p * B)^m : Submodule k L) ∧
      finrank k ((liftSpace c A ^ p * B)^m : Submodule k L) ≤
          finrank K L * finrank k (A^(m*(p+b)) : Submodule k K) := by
  let v := finBasis K L
  obtain ⟨b,h⟩ := upper_shift v ⟨0,finrank_pos⟩ hA hb
  refine ⟨b,fun p => ?_⟩
  filter_upwards [lower_shift v hB hu hu'] with m hm
  obtain ⟨t,ht,htv⟩ := hm
  rw [mul_pow,← pow_mul,Nat.mul_comm p m,liftSpace_pow,
    ← rank_coeffSpace v _ (ha.pow (m*p)),← rank_coeffSpace v _ (ha.pow (m*(p+b)))]
  constructor
  · have := Module.Finite.of_fg ((liftSpace_fg (c^(m*p)) (ha.pow (m*p))).mul (hb.pow m))
    apply rank_mul_injection (mul_ne_zero (pow_ne_zero (m*p) hc) ht)
    intro z hz
    rw [← v.sum_repr z, Finset.mul_sum]
    apply Submodule.sum_mem
    intro i _
    rw [Algebra.smul_def,mul_mul_mul_comm]
    exact Submodule.mul_mem_mul (mem_liftSpace.mpr ⟨_,mem_coeffSpace.mp hz i,rfl⟩) (htv i)
  · obtain ⟨w,hw,hwy⟩ := h m
    have := Module.Finite.of_fg (ha.pow (m*(p+b)))
    have := Module.Finite.equiv (coeffEquiv v (A^(m*(p+b)))).symm
    apply rank_mul_injection (div_ne_zero hw (pow_ne_zero (m*p) hc))
    intro z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro x hx y hy
      obtain ⟨r,hr,rfl⟩ := mem_liftSpace.mp hx
      rw [show w / c^(m*p) * (c^(m*p) * algebraMap K L r * y) =
          algebraMap K L r * (w * y) by field_simp,
          Nat.mul_add,pow_add]
      exact scalar_coeff hr (hwy _ hy)
    · intro x y hx hy
      rw [mul_add (w / c^(m*p))]
      exact add_mem hx hy

end BCHM.Session1.Degree
