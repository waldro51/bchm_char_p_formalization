module

public import BCHM.Types.Bounded
public import Mathlib.Data.Sym.Card
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import BCHM.Session3.Frames
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import BCHM.Session1.BoundedChart
import BCHM.Session1.BoundedProducts
import BCHM.Session1.FrameRelations
import BCHM.Session1.ChartClearing
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import BCHM.Session2.DilutionRegular
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import BCHM.Session1.BoundedAmple
import BCHM.Session1.JetLength
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Abel

/-!
# Hilbert growth and equations enclosing effective divisors

The mixed degree convention comes from `IntersectionForm.normalized`.
We compare projective section dimensions, first by adjoining one ratio
of coordinates in a second embedding and then by evaluating a projected
coordinate algebra along a prime. Varying the large multiple of the
polarization extracts the required mixed term, without assumptions on
the field being algebraically closed.
-/

/-! A lower bound on the growth of sections when adding a very ample divisor. -/

@[expose] public section
noncomputable section
open Module Submodule
open scoped Classical
universe u
namespace BCHM.Bounded.GrowthBound
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {f : ℕ}

def shift (k : Type u) [Field k] [Algebra k F] (r : F) (hr : r ≠ 0) : F ≃ₗ[k] F :=
  Units.mulLeftLinearEquiv k F (Units.mk0 r hr)

/-- If a finite-dimensional space S contains B elements independent over
k(r), then adjoining r S increases its dimension by at least B. Compare
the growth of S + r S + ... + r^m S with the independent monomials. -/
theorem step {ι : Type*} [Fintype ι] (r : F) (hr : r ≠ 0) (v : ι → F)
    (hv : ∀ j : ℕ, LinearIndependent k (fun z : Fin j × ι => r^z.1.val * v z.2))
    (S W : Submodule k F) [Module.Finite k S] [Module.Finite k W]
    (hs : ∀ i, v i ∈ S) (hle : S ≤ W) (hm : ∀ x ∈ S, r*x ∈ W) :
    finrank k S + Fintype.card ι ≤ finrank k W := by
  let T := shift k r hr
  let A (j : ℕ) := span k (Set.range fun z : Fin j × ι => r^z.1.val * v z.2)
  let U (j : ℕ) := S ⊔ A j
  have hf (j : ℕ) : Module.Finite k (A j) := Module.Finite.span_of_finite _ (Set.finite_range _)
  have hU (j : ℕ) : Module.Finite k (U j) := by
    unfold U
    infer_instance
  have h₁ (j : ℕ) : U (j+1) ≤ W ⊔ (U j).map T.toLinearMap := by
    refine sup_le (hle.trans le_sup_left) (span_le.mpr ?_)
    rintro _ ⟨⟨i,b⟩,rfl⟩
    cases i using Fin.cases with
    | zero => exact Submodule.mem_sup_left (by simpa using hle (hs b))
    | succ i =>
      apply Submodule.mem_sup_right
      refine ⟨r^i.val * v b,Submodule.mem_sup_right (subset_span ⟨(i,b),rfl⟩),?_⟩
      change r * (r^i.val * v b) = r^i.succ.val * v b
      rw [Fin.val_succ,pow_succ',mul_assoc]
  have h₂ (j : ℕ) : S.map T.toLinearMap ≤ W ⊓ (U j).map T.toLinearMap := by
    refine le_inf ?_ (Submodule.map_mono le_sup_left)
    rintro _ ⟨x,hx,rfl⟩
    exact hm _ hx
  have hdim (j : ℕ) : finrank k (U j) ≤ finrank k S + j*(finrank k W - finrank k S) := by
    induction j with
    | zero =>
      have ha : A 0 ≤ S := by
        refine span_le.mpr ?_
        rintro _ ⟨⟨i,_⟩,rfl⟩
        exact i.elim0
      have he : U 0 = S := sup_eq_left.mpr ha
      rw [he]; simp
    | succ j ih =>
      have h := Submodule.finrank_sup_add_finrank_inf_eq W ((U j).map T.toLinearMap)
      have h' := Submodule.finrank_mono (h₁ j)
      have h'' := Submodule.finrank_mono (h₂ j)
      rw [T.finrank_map_eq] at h h''
      rw [Nat.succ_mul]
      omega
  let m := finrank k S + 1
  have hm' : finrank k (A m) ≤ finrank k (U m) := Submodule.finrank_mono le_sup_right
  have hb : finrank k (A m) = m*Fintype.card ι := by
    unfold A
    rw [finrank_span_eq_card (hv m),Fintype.card_prod,Fintype.card_fin]
  have h₀ := Submodule.finrank_mono hle
  by_contra! h
  have hl : (finrank k W - finrank k S) + 1 ≤ Fintype.card ι := by omega
  have h₃ := (Nat.mul_le_mul_left m hl).trans (hb ▸ hm'.trans (hdim m))
  rw [Nat.mul_succ] at h₃
  omega

def count (m : ℕ) (a : Sym (Fin (f+1)) m) (i : Fin (f+1)) : ℕ := a.val.count i

theorem sum_count {m : ℕ} (a : Sym (Fin (f+1)) m) : ∑ i, count m a i = m := by
  exact (Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)).trans a.property

private def exponent (m j : ℕ) (a : Fin j × Sym (Fin (f+1)) m) : Fin (f+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons a.1.val (fun i => count m a.2 i.succ))

private theorem exponent_injective (m j : ℕ) : Function.Injective (exponent (f := f) m j) := by
  rintro ⟨a,s⟩ ⟨b,t⟩ h
  have h' := congrArg Finsupp.equivFunOnFinite h
  simp only [exponent,Equiv.apply_symm_apply] at h'
  have hab : a = b := Fin.ext (by simpa using congrFun h' 0)
  have hc (i : Fin f) : count m s i.succ = count m t i.succ :=
    by simpa using congrFun h' i.succ
  have he : count m s 0 = count m t 0 := by
    have hs := sum_count s
    have ht := sum_count t
    rw [Fin.sum_univ_succ] at hs ht
    simp only [hc] at hs
    omega
  have hst : s = t := by
    apply Subtype.ext
    apply Multiset.ext.mpr
    exact Fin.cases he hc
  rw [hab,hst]

def words (t : Fin f → F) (m : ℕ) (a : Sym (Fin (f+1)) m) : F :=
  ∏ i, t i ^ count m a i.succ

theorem independent (r : F) (t : Fin f → F) (h : AlgebraicIndependent k (Fin.cons r t))
    (m j : ℕ) : LinearIndependent k
      (fun z : Fin j × Sym (Fin (f+1)) m => r^z.1.val * words t m z.2) := by
  let e := exponent (f := f) m j
  let v := MvPolynomial.basisMonomials (Fin (f+1)) k
  have hlin := v.linearIndependent.comp e (exponent_injective m j)
  have h' := hlin.map' (MvPolynomial.aeval (R := k) (Fin.cons r t)).toLinearMap
    (LinearMap.ker_eq_bot.mpr h)
  convert h' using 1
  funext z
  change _ = MvPolynomial.aeval (Fin.cons r t)
    (MvPolynomial.monomial (e z) (1 : k))
  rw [MvPolynomial.aeval_monomial,map_one,one_mul,Finsupp.prod_fintype (e z) _
    (fun _ => pow_zero _),Fin.prod_univ_succ]
  simp [e,exponent,words]

theorem size (f m : ℕ) :
    (m : ℝ)^f ≤ (f.factorial : ℝ) * Fintype.card (Sym (Fin (f+1)) m) := by
  rw [Sym.card_sym_eq_choose,Fintype.card_fin,show f+1+m-1 = m+f by omega,
    Nat.choose_symm_add]
  have h := Nat.pow_le_choose (α := ℝ) f (m+f)
  rw [show m+f+1-f = m+1 by omega] at h
  exact (pow_le_pow_left₀ (Nat.cast_nonneg m) (Nat.cast_le.mpr (Nat.le_succ m)) f).trans
    ((div_le_iff₀' (by positivity : 0 < (f.factorial : ℝ))).mp (by exact_mod_cast h))

end BCHM.Bounded.GrowthBound
end
end

/-! Mixed transcendence bases from ratios in two projective embeddings. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {f n m : ℕ}
attribute [local instance] Variety.scalars

open Polynomial in
theorem fractionAlgebraic {F : Type u} [Field F] [Algebra k F]
    (A : Subalgebra k F) (x y : F) (hx : x ∈ A) (hy : y ∈ A) : IsAlgebraic A (x/y) := by
  by_cases h : y = 0
  · simp [h,isAlgebraic_zero]
  let a : A := ⟨x,hx⟩
  let b : A := ⟨y,hy⟩
  refine ⟨C b * Polynomial.X - C a, ?_, ?_⟩
  · intro he
    have he' : b = 0 := by simpa using congr(($he).coeff 1)
    exact h (congrArg Subtype.val he')
  · rw [map_sub,map_mul,aeval_X,aeval_C,aeval_C]
    exact sub_eq_zero.mpr (mul_div_cancel₀ x h)

theorem algebraic {H : Divisor X} {s : Fin n → X.F} (he : Embedding H s)
    (i : Fin n) (B : Set X.F) (hB : Set.range (fun j => s j / s i) ⊆ B) :
    Algebra.IsAlgebraic (Algebra.adjoin k B) X.F := by
  obtain ⟨U,hU,hf,_,hr⟩ := he.2.2.2 i
  have := functionField_isFractionRing_of_isAffineOpen X.S U hf
  have h (x : Γ(X.S,U)) : X.S.germToFunctionField U x ∈ Algebra.adjoin k B :=
    Algebra.adjoin_mono hB ((Set.ext_iff.mp hr _).mp ⟨x,rfl⟩)
  constructor
  intro z
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective Γ(X.S,U) z
  exact fractionAlgebraic _ _ _ (h x) (h y)

theorem basisCard (hd : topologicalKrullDim X.S = (f+1 : ℕ))
    (B : Set X.F) [Fintype B] (hB : IsTranscendenceBasis k ((↑) : B → X.F)) :
    Fintype.card B = f+1 := by
  have h := X.genericDimension.2.symm.trans hd
  rw [← hB.cardinalMk_eq_trdeg,Cardinal.mk_fintype,Cardinal.toNat_natCast] at h
  exact_mod_cast h

theorem ratios (hd : topologicalKrullDim X.S = (f+1 : ℕ))
    {H J : Divisor X} {s : Fin n → X.F} {g : Fin m → X.F}
    (he : Embedding H s) (hj : Embedding J g) (i : Fin n) (a : Fin m) :
    ∃ (b : Fin m) (v : Fin f → Fin n),
      AlgebraicIndependent k (Fin.cons (g b / g a) (fun j => s (v j) / s i)) := by
  let U := Set.range fun j => g j / g a
  have : Algebra.IsAlgebraic (Algebra.adjoin k U) X.F := algebraic hj a U Set.Subset.rfl
  obtain ⟨B,hB,h⟩ := exists_isTranscendenceBasis_subset (R := k) U
  let := ((Set.finite_range (fun j => g j / g a)).subset hB).fintype
  have hcard := basisCard hd B h
  obtain ⟨r,hr⟩ := Set.nonempty_coe_sort.mp (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card B))
  obtain ⟨b,rfl⟩ := hB hr
  let r := g b / g a
  let V := insert r (Set.range fun j => s j / s i)
  have : Algebra.IsAlgebraic (Algebra.adjoin k V) X.F := algebraic he i V (Set.subset_insert _ _)
  have hi : AlgebraicIndepOn k id ({r} : Set X.F) :=
    h.1.comp (Set.inclusion (show ({r} : Set X.F) ⊆ B from Set.singleton_subset_iff.mpr hr))
      (Set.inclusion_injective _)
  obtain ⟨D,hD,hDV,h'⟩ := exists_isTranscendenceBasis_between {r} V
    (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hi
  let := (((Set.finite_range (fun j => s j / s i)).insert r).subset hDV).fintype
  let e := Fintype.equivFinOfCardEq (basisCard hd D h')
  let y : D := ⟨r,hD (Set.mem_singleton _)⟩
  let u := (Equiv.swap (0 : Fin (f+1)) (e y)).trans e.symm
  have hu : u 0 = y := by simp [u]
  have hm (j : Fin f) : ∃ l : Fin n, s l / s i = (u j.succ).val := by
    rcases Set.mem_insert_iff.mp (hDV (u j.succ).property) with h0|h0
    · exact (Fin.succ_ne_zero j (u.injective ((Subtype.ext h0 : u j.succ = y).trans hu.symm))).elim
    exact h0
  choose v hv using hm
  refine ⟨b,v,?_⟩
  convert h'.1.comp u u.injective using 1
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp [hu,y,r]
  · simpa using hv l

end BCHM.Bounded.GrowthBound
end
end

/-! The systems of two very ample divisors and their positive sums. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}
    {H J : Divisor X} {s : Fin n → X.F}
attribute [local instance] Variety.scalars

private def point (k : Type u) [Field k] : Variety k where
  S := Spec (.of k)
  toSpec := 𝟙 _
  quasiProjective := IsHProjective.isHQuasiProjective
    ⟨0, (projectiveSpaceOver.zeroIsoBase _).inv, inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩

private theorem ampleCartier (he : Embedding H s) :
    AmpleCartier (U := point k) (X := X) X.toSpec H := by
  have : Subsingleton (point k).S := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let π : X.S ⟶ (point k).S := X.toSpec
  refine ⟨he.1,?_⟩
  intro V x hx
  obtain ⟨i,hi⟩ := he.2.2.1 x
  obtain ⟨A,_,ha,hgen,_⟩ := he.2.2.2 i
  have hv (y : X.S) : π y ∈ V.val := by rwa [Subsingleton.elim (π y) (π x)]
  refine ⟨1,s i,A,one_pos,?_,(hgen x).mpr hi,ha,fun y => ?_⟩
  · exact ((he.2.1 i).2 : IsSection H ⊤ 1 _).imp_right fun h P _ => h P trivial
  · exact (hgen y).trans ⟨fun h => ⟨hv y,h⟩,fun h => h.2⟩

theorem ample (hp : IsHProjective X.toSpec) (he : Embedding H s) : AbsAmple H :=
  ⟨point k,X.toSpec,inferInstanceAs (IsIso (𝟙 (Spec (.of k)))),⟨hp,Category.comp_id _⟩,
    0,fun _ => 1,fun _ => H,fun _ => ⟨one_pos,ampleCartier he⟩,by simp⟩

private theorem extendGenerating (he : Embedding H s) {x : X.S} {a b : ℕ} {t : X.F}
    (hab : a ≤ b) (ht : t ∈ complete (J + a • H) 1) (hg : GeneratesAt (J + a • H) 1 t x) :
    ∃ w ∈ complete (J + b • H) 1, GeneratesAt (J + b • H) 1 w x := by
  induction b,hab using Nat.le_induction with
  | base => exact ⟨t,ht,hg⟩
  | succ m _ ih =>
    obtain ⟨w,hw,hw'⟩ := ih
    obtain ⟨i,hi⟩ := he.2.2.1 x
    rw [succ_nsmul,← add_assoc]
    exact ⟨w*s i,ProductChart.section_mul hw'.1 hi.1 hw (he.2.1 i).2,
      (ProductChart.gen_mul hw'.1 hi.1 hw (he.2.1 i).2 x).mpr ⟨hw',hi⟩⟩

theorem eventuallyEmbedded (hx : IsNormal X.S) (he : Embedding H s) (hc : Cartier J) :
    ∀ᶠ m : ℕ in atTop, CanEmbed (complete (m • H + J) 1) (m • H + J) := by
  let V : (point k).S.affineOpens := ⟨⊤,isAffineOpen_top (Spec (.of k))⟩
  choose a w B hb _ hs hg using fun x =>
    Session1.local_section hx hc (ampleCartier he) V x trivial
  have := X.compact
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (B x : Set X.S)) (fun x => (B x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hb x⟩)
  filter_upwards [eventually_ge_atTop (S.sup a + 1)] with m hm
  obtain _|m := m
  · omega
  have hcg : Cartier (J + m • H) := by
    clear hm
    induction m with
    | zero => simpa using hc
    | succ m ih => rw [succ_nsmul,← add_assoc]; exact Session1.cartier_add ih he.1
  have gen (x : X.S) : ∃ v ∈ complete (J + m • H) 1, GeneratesAt (J + m • H) 1 v x := by
    obtain ⟨y,hy,he'⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
    have hy' : a y ≤ m := (Finset.le_sup (f := a) hy).trans (Nat.le_of_succ_le_succ hm)
    exact extendGenerating he hy' (hs y) (hg y x he')
  rw [succ_nsmul,add_comm (_ + H) J,← add_assoc,add_comm _ H]
  refine ProductChart.product hx he (Session1.cartier_add he.1 hcg) _
    Set.Subset.rfl gen (fun i t ht => ?_)
  by_cases h0 : t = 0
  · exact Or.inl (by simp [h0])
  exact ProductChart.section_mul (he.2.1 i).1 h0 (he.2.1 i).2 ht

theorem sumEmbedding (hx : IsNormal X.S) (he : Embedding H s)
    (hj : CanEmbed (complete J 1) J) (m : ℕ) :
    CanEmbed (complete (m • H + J) 1) (m • H + J) := by
  induction m with
  | zero => simpa using hj
  | succ m ih =>
    rw [succ_nsmul,add_right_comm,add_comm _ H]
    obtain ⟨l,t,ht,_⟩ := ih
    refine ProductChart.product hx he (Session1.cartier_add he.1 ht.1) _
      (T := Set.range t) ?_ ?_ ?_
    · rintro _ ⟨i,rfl⟩
      exact (ht.2.1 i).2
    · intro x
      obtain ⟨i,hi⟩ := ht.2.2.1 x
      exact ⟨_,Set.mem_range_self i,hi⟩
    · rintro i _ ⟨j,rfl⟩
      exact ProductChart.section_mul (he.2.1 i).1 (ht.2.1 j).1 (he.2.1 i).2 (ht.2.1 j).2

theorem nsmul_complete (H : Divisor X) (m : ℕ) :
    complete (m • H) 1 = complete H m := by
  ext z
  simp [complete,IsSection,nsmul_eq_mul]

open Submodule in
theorem finite (hx : IsNormal X.S) (he : Embedding H s) :
    ∀ᶠ m : ℕ in atTop, Module.Finite k (span k (complete (m • H) 1)) := by
  let A := span k (Set.range s)
  let V (m : ℕ) : Set X.F := ↑(A^m : Submodule k X.F)
  have hg : Multiplicative V := by
    constructor
    · unfold V
      rw [pow_zero]
      exact Submodule.mem_one.mpr ⟨1,map_one _⟩
    · intro i j x hx y hy
      unfold V
      rw [pow_add]
      exact Submodule.mul_mem_mul hx hy
  have hh : CanEmbed (V 1) H := by
    refine ⟨_,s,he,?_⟩
    unfold V
    rw [pow_one]
    exact Submodule.subset_span
  have hv := embeddingProductsNormal V 1 hx hg
    (fun m x hx y hy => ⟨(A^m).add_mem hx hy,(fun a => (A^m).smul_mem a hx)⟩) H hh
  filter_upwards [hv] with m hm
  rw [nsmul_complete]
  rw [Nat.mul_one] at hm
  have hA : A.FG := Submodule.fg_span (Set.finite_range s)
  have : Module.Finite k (A^m : Submodule k X.F) := Module.Finite.iff_fg.mpr (hA.pow m)
  exact Module.Finite.of_injective (Submodule.inclusion (show span k (complete H m) ≤ A^m from
    span_le.mpr hm)) (Submodule.inclusion_injective _)

end BCHM.Bounded.GrowthBound
end
end

/-! Dimension comparison after adding an embedding to an ample system. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Module Submodule
open scoped Classical
universe u
namespace BCHM.Bounded.GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {n f : ℕ}
    {H J : Divisor X} {s : Fin n → X.F}
attribute [local instance] Variety.scalars

private theorem extendSection {u : X.F} (hu : u ≠ 0) (hs : u ∈ complete J 1)
    {x : X.F} (hx : x ∈ span k (complete H 1)) :
    u*x ∈ span k (complete (H+J) 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    by_cases h : x = 0
    · simp [h]
    rw [mul_comm]
    exact subset_span (ProductChart.section_mul h hu hx hs)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

private theorem wordSection (he : Embedding H s) (i : Fin n) (v : Fin f → Fin n)
    (m : ℕ) (a : Sym (Fin (f+1)) m) :
    (s i)^m * words (fun j => s (v j) / s i) m a ∈ complete (m • H) 1 := by
  let g : Fin (f+1) → X.F := Fin.cons (s i) (s ∘ v)
  have hg (j : Fin (f+1)) : g j ∈ complete H 1 :=
    Fin.cases (by simpa [g] using (he.2.1 i).2)
      (fun l => by simpa [g] using (he.2.1 (v l)).2) j
  have ht (j : Fin (f+1)) (e : ℕ) : g j ^ e ∈ complete H e := by
    induction e with
    | zero => rw [pow_zero]; exact Or.inr fun P _ => by simp [ord]
    | succ e ih =>
      rw [pow_succ]
      exact sectionMul H ⊤ _ _ _ _ ih (hg j)
  have hp (T : Finset (Fin (f+1))) :
      (∏ j ∈ T, g j ^ count m a j) ∈ complete H (∑ j ∈ T, count m a j) := by
    induction T using Finset.induction_on with
    | empty => simp only [Finset.prod_empty,Finset.sum_empty]; exact Or.inr fun P _ => by simp [ord]
    | @insert j T hj ih =>
      rw [Finset.prod_insert hj,Finset.sum_insert hj]
      exact sectionMul H ⊤ _ _ _ _ (ht _ _) ih
  have eq : (∏ j, g j ^ count m a j) = (s i)^m * words (fun j => s (v j) / s i) m a := by
    have hc := sum_count a
    rw [Fin.sum_univ_succ] at hc
    rw [Fin.prod_univ_succ,words]
    simp only [div_pow,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,
      g,Fin.cons_zero,Fin.cons_succ,Function.comp_apply]
    conv_rhs => lhs; rw [← hc]
    rw [pow_add,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ (he.2.1 i).1)]
  rw [nsmul_complete,← eq]
  simpa only [sum_count] using hp Finset.univ

private def spaces (D : Divisor X) := span k (complete D 1)

private theorem count_sections {r u w : X.F} {t : Fin f → X.F}
    (hu : u ≠ 0) (hw : w ≠ 0) (hr : r ≠ 0) (hu' : u ∈ complete J 1)
    (hr' : u*r ∈ complete J 1) (h : AlgebraicIndependent k (Fin.cons r t)) (m : ℕ)
    (ht : ∀ a, w * words t m a ∈ complete H 1)
    (l : ℕ) [Module.Finite k (spaces H)] [Module.Finite k (spaces (H + l • J))] :
    hZero H + l * Fintype.card (Sym (Fin (f+1)) m) ≤ hZero (H + l • J) := by
  let A := spaces H
  have aux (j : ℕ) : ∃ W : Submodule k X.F, Module.Finite k W ∧
      (∀ a, words t m a ∈ W) ∧ (∀ x ∈ W, u^j*(w*x) ∈ spaces (H + j • J)) ∧
      finrank k A + j * Fintype.card (Sym (Fin (f+1)) m) ≤ finrank k W := by
    induction j with
    | zero =>
      let T := shift k w⁻¹ (inv_ne_zero hw)
      refine ⟨A.map T.toLinearMap,by unfold A; infer_instance,fun a => ?_,?_,?_⟩
      · exact ⟨w * words t m a,subset_span (ht a),inv_mul_cancel_left₀ hw _⟩
      · rintro _ ⟨x,hx,rfl⟩
        change u^0 * (w * (w⁻¹*x)) ∈ _
        simpa [mul_inv_cancel_left₀ hw] using hx
      · simp [T.finrank_map_eq]
    | succ j ih =>
      obtain ⟨W,hW,hv,hm,hd⟩ := ih
      let T := shift k r hr
      let W' := W ⊔ W.map T.toLinearMap
      have : Module.Finite k W' := by unfold W'; infer_instance
      have hle : W ≤ W' := le_sup_left
      have hm' (x : X.F) (hx : x ∈ W) : r * x ∈ W' := mem_sup_right ⟨x,hx,rfl⟩
      refine ⟨W',this,fun a => hle (hv a),?_,?_⟩
      · intro x hx
        obtain ⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
        change u^(j+1) * (w*(y+r*z)) ∈ _
        rw [succ_nsmul,← add_assoc,show u^(j+1) * (w*(y+r*z)) =
          u*(u^j*(w*y)) + (u*r)*(u^j*(w*z)) by ring]
        exact Submodule.add_mem _ (extendSection hu hu' (hm _ hy))
          (extendSection (mul_ne_zero hu hr) hr' (hm _ hz))
      · rw [Nat.succ_mul,← Nat.add_assoc]
        exact (Nat.add_le_add_right hd _).trans
          (step r hr _ (independent r t h m) W W' hv hle hm')
  obtain ⟨W,hW,_,hm,hd⟩ := aux l
  let T := shift k (u^l*w) (mul_ne_zero (pow_ne_zero _ hu) hw)
  have hle : W.map T.toLinearMap ≤ spaces (H+l • J) := by
    rintro _ ⟨x,hx,rfl⟩
    change u^l*w*x ∈ _
    rw [mul_assoc]
    exact hm _ hx
  have hd' := Submodule.finrank_mono hle
  rw [T.finrank_map_eq] at hd'
  exact hd.trans hd'

theorem sectionBound (hx : IsNormal X.S) (hd : topologicalKrullDim X.S = (f+1 : ℕ))
    (he : Embedding H s) (hj : CanEmbed (complete J 1) J) (M : ℕ) (hM : 0 < M) :
    ∀ᶠ l : ℕ in atTop, hZero ((l*M) • H) + l * Fintype.card (Sym (Fin (f+1)) (l*M)) ≤
      hZero (l • (M • H + J)) := by
  obtain ⟨_,_,hc,_⟩ := sumEmbedding hx he hj M
  obtain ⟨_,g,hg,_⟩ := hj
  obtain ⟨i,_⟩ := he.2.2.1 (genericPoint X.S)
  obtain ⟨a,_⟩ := hg.2.2.1 (genericPoint X.S)
  obtain ⟨b,v,h⟩ := ratios hd he hg i a
  have hlim : Tendsto (fun l : ℕ => l*M) atTop atTop :=
    tendsto_atTop_mono (fun l => Nat.le_mul_of_pos_right l hM) tendsto_id
  filter_upwards [finite hx hc,hlim.eventually (finite hx he)] with l hl hl'
  rw [smul_add,← mul_smul] at hl ⊢
  have : Module.Finite k (spaces ((l*M) • H)) := hl'
  have : Module.Finite k (spaces ((l*M) • H + l • J)) := hl
  refine count_sections (hg.2.1 a).1 (pow_ne_zero (l*M) (he.2.1 i).1)
    (div_ne_zero (hg.2.1 b).1 (hg.2.1 a).1) (hg.2.1 a).2 ?_ h _ (wordSection he i v _) l
  simpa [mul_div_cancel₀ _ (hg.2.1 a).1] using (hg.2.1 b).2

end BCHM.Bounded.GrowthBound
end
end

/-! Extracting a mixed intersection number by varying the polarization. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Bounded.GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {f : ℕ}
    (I : IntersectionForm X (f + 1)) (hR : ∀ D : Divisor X, RCartier D)
include hR

private theorem expand (J : Divisor X) (S : Finset (Fin (f+1))) (A : Fin (f+1) → Divisor X) :
    ∃ g : ℝ → ℝ, Continuous g ∧ g 0 = ∑ i ∈ S, I.value (Function.update A i J) ∧
      ∀ t : ℝ, I.value (fun i => if i ∈ S then A i + t • J else A i) =
        I.value A + t * g t := by
  induction S using Finset.induction_on generalizing A with
  | empty => exact ⟨fun _ => 0,continuous_const,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨g,hg,h₀,h⟩ := ih A
    obtain ⟨u,hu,h₁,h'⟩ := ih (Function.update A i J)
    refine ⟨fun t => I.value (Function.update A i J) + t*u t + g t,
      (continuous_const.add (continuous_id.mul hu)).add hg,by simp [h₀,hi],fun t => ?_⟩
    let B := fun j => if j ∈ S then A j + t • J else A j
    have hin : Function.update B i (A i + t • J) =
        fun j => if j ∈ insert i S then A j + t • J else A j := by
      funext j
      by_cases hj : j = i
      · simp [hj]
      · simp [B,hj]
    have hbase : Function.update B i (A i) = B := by
      funext j
      by_cases hj : j = i
      · simp [hj,hi,B]
      · rw [Function.update_of_ne hj]
    have hright : Function.update B i J =
        fun j => if j ∈ S then Function.update A i J j + t • J else Function.update A i J j := by
      funext j
      by_cases hj : j = i
      · simp [hj,hi]
      · simp [Function.update_of_ne hj,B]
    rw [← hin,I.linear B i _ _ t (fun j => hR _) (hR _) (hR _),hbase,hright,h',show
      I.value B = _ from h t]
    ring

private theorem scaling (D : Divisor X) (t : ℝ) :
    I.value (fun _ => t • D) = t^(f+1) * I.value (fun _ => D) := by
  have aux (S : Finset (Fin (f+1))) : I.value (fun i => if i ∈ S then t • D else D) =
      t^S.card * I.value (fun _ => D) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      let A := fun j => if j ∈ S then t • D else D
      have hz : I.value (Function.update A i 0) = 0 := by
        simpa using (I.linear A i 0 0 1 (fun j => hR _) (hR _) (hR _)).symm
      have hbase : Function.update A i D = A := by
        funext j
        by_cases hj : j = i
        · simp [hj,hi,A]
        · rw [Function.update_of_ne hj]
      have hin : Function.update A i (0 + t • D) =
          fun j => if j ∈ insert i S then t • D else D := by
        funext j
        by_cases hj : j = i
        · simp [hj]
        · simp [A,hj]
      rw [← hin,I.linear A i 0 _ t (fun j => hR _) (hR _) (hR _),hz,hbase,
        show I.value A = _ from ih,Finset.card_insert_of_notMem hi,pow_succ']
      ring
  simpa using aux Finset.univ

theorem mixed_lower_shifted (H J : Divisor X) (c : ℝ) (A : ℕ)
    (h : ∀ᶠ M : ℕ in atTop, (M : ℝ)^(f+1) * I.value (fun _ => H) +
        ((f+1 : ℕ) : ℝ)*c*((M : ℝ)-A)^f ≤ I.value (fun _ => M • H + J)) :
    c ≤ I.value (Fin.cons J (fun _ => H)) := by
  obtain ⟨g,hg,h₀,hg'⟩ := expand I hR J Finset.univ (fun _ => H)
  have hall (i : Fin (f+1)) : I.value (Function.update (fun _ => H) i J) =
      I.value (Fin.cons J (fun _ => H)) := by
    refine Eq.trans ?_ (I.symmetric _ (Equiv.swap i 0))
    apply congrArg
    funext j
    have hcons (a : Fin (f+1)) : (Fin.cons J (fun _ => H) : Fin (f+1) → Divisor X) a = if a = 0 then J else H :=
      Fin.cases (by simp) (fun _ => by simp) a
    by_cases hj : j = i
    · simp [hj,hcons]
    have he : Equiv.swap i 0 j ≠ 0 := by
      simpa using (Equiv.swap i 0).injective.ne hj
    simp [hcons,Function.update_of_ne hj,he]
  simp only [hall,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₀
  have hlim : Tendsto (fun M : ℕ => g ((M : ℝ)⁻¹)) atTop (𝓝 (g 0)) :=
    (hg.tendsto _).comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hle : ((f+1 : ℕ) : ℝ)*c ≤ g 0 := by
    have hlim' : Tendsto (fun M : ℕ => ((f+1 : ℕ) : ℝ)*c * (1 - (A : ℝ)*(M : ℝ)⁻¹)^f)
        atTop (𝓝 (((f+1 : ℕ) : ℝ)*c)) := by
      have hinv : Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := ((f+1 : ℕ) : ℝ)*c)).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (A : ℝ))).mul hinv)).pow f)
    apply le_of_tendsto_of_tendsto hlim' hlim
    filter_upwards [eventually_gt_atTop 0,h] with M hM h'
    have hm : (0 : ℝ) < M := by exact_mod_cast hM
    have he : M • H + J = (M : ℝ) • (H + (M : ℝ)⁻¹ • J) := by
      rw [smul_add,smul_inv_smul₀ hm.ne',Nat.cast_smul_eq_nsmul]
    have hy : I.value (fun _ => H + (M : ℝ)⁻¹ • J) =
        I.value (fun _ => H) + (M : ℝ)⁻¹ * g ((M : ℝ)⁻¹) := by simpa using hg' (M : ℝ)⁻¹
    rw [he,scaling I hR,hy,mul_add,add_le_add_iff_left,pow_succ,mul_assoc ((M : ℝ)^f) (M : ℝ),
      mul_inv_cancel_left₀ hm.ne'] at h'
    apply (mul_le_mul_iff_right₀ (pow_pos hm f)).mp
    have e : (1 - (A : ℝ)*(M : ℝ)⁻¹) * M = (M : ℝ)-A := by
      rw [sub_mul,one_mul,mul_assoc,inv_mul_cancel₀ hm.ne',mul_one]
    rw [mul_comm ((M : ℝ)^f) (_ * _),mul_assoc (_ * c),← mul_pow,e]
    exact h'
  rw [h₀] at hle
  exact (mul_le_mul_iff_right₀ (show (0 : ℝ) < (f+1 : ℕ) by positivity)).mp (by simpa using hle)

theorem mixed_lower (H J : Divisor X) (c : ℝ)
    (h : ∀ᶠ M : ℕ in atTop, (M : ℝ)^(f+1) * I.value (fun _ => H) +
        ((f+1 : ℕ) : ℝ)*c*M^f ≤ I.value (fun _ => M • H + J)) :
    c ≤ I.value (Fin.cons J (fun _ => H)) :=
  mixed_lower_shifted I hR H J c 0 (by simpa using h)

end BCHM.Bounded.GrowthBound
end
end

/-! Mixed degree of very ample systems on a regular variety. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.Bounded.GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {f : ℕ}
    {H J : Divisor X}
attribute [local instance] Variety.scalars

private theorem normalize_bound (M l a b : ℕ) (hM : 0 < M) (hl : 0 < l)
    (h : a + l * Fintype.card (Sym (Fin (f+1)) (l*M)) ≤ b) :
    (M : ℝ)^(f+1) * (((f+1).factorial : ℝ)*a / ((l*M : ℕ) : ℝ)^(f+1)) +
      ((f+1 : ℕ) : ℝ)*M^f ≤ ((f+1).factorial : ℝ)*b / (l : ℝ)^(f+1) := by
  have ha : (a : ℝ) + l * Fintype.card (Sym (Fin (f+1)) (l*M)) ≤ b := by exact_mod_cast h
  have hs := size f (l*M)
  rw [Nat.cast_mul,mul_pow] at hs
  have hd := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg ((f+1).factorial))
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have h₁ : (0 : ℝ) < l := by exact_mod_cast hl
  have e : (M : ℝ)^(f+1) * (((f+1).factorial : ℝ)*a / ((l*M : ℕ) : ℝ)^(f+1)) =
      ((f+1).factorial : ℝ)*a / (l : ℝ)^(f+1) := by
    rw [Nat.cast_mul,mul_pow]
    field_simp
  rw [e,div_add' _ _ _ (pow_pos h₁ (f+1)).ne',div_le_div_iff_of_pos_right (pow_pos h₁ _)]
  rw [Nat.factorial_succ,Nat.cast_mul] at hd ⊢
  rw [pow_succ]
  linarith only [hd,mul_le_mul_of_nonneg_left hs
    (show (0 : ℝ) ≤ ((f+1 : ℕ) : ℝ)*l by positivity)]

/-- Recover the sharp lower bound directly from Hilbert growth. Adding a
very ample divisor yields at least one new section per independent word
on a transcendence basis transverse to one of its coordinate ratios. -/
theorem mixedDegree (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hr : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x))
    (I : IntersectionForm X (f+1)) (he : CanEmbed (complete H 1) H)
    (hj : CanEmbed (complete J 1) J) : 1 ≤ I.value (Fin.cons J (fun _ => H)) := by
  apply mixed_lower I (Dilution.realCartierOnRegular hx hr) H J 1
  filter_upwards [eventually_gt_atTop 0] with M hM
  rw [mul_one]
  obtain ⟨_,_,hs,_⟩ := he
  obtain ⟨_,_,ht,_⟩ := sumEmbedding hx hs hj M
  have hlim : Tendsto (fun l : ℕ => l*M) atTop atTop :=
    tendsto_atTop_mono (fun l => Nat.le_mul_of_pos_right l hM) tendsto_id
  have h₀ := (I.normalized H hs.1 (ample hp hs)).comp hlim
  have h₁ := I.normalized _ ht.1 (ample hp ht)
  apply le_of_tendsto_of_tendsto (((tendsto_const_nhds (x := (M : ℝ)^(f+1))).mul h₀).add
    (tendsto_const_nhds (x := ((f+1 : ℕ) : ℝ)*M^f))) h₁
  filter_upwards [sectionBound hx I.dimension hs hj M hM,eventually_gt_atTop 0] with l hl hl'
  exact normalize_bound _ _ _ _ hM hl' hl

theorem nonnegative (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hr : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x))
    (I : IntersectionForm X (f+1)) (he : CanEmbed (complete H 1) H)
    (hc : Cartier J) (hj : 0 ≤ J) : 0 ≤ I.value (Fin.cons J (fun _ => H)) := by
  obtain ⟨_,_,hs,_⟩ := he
  apply mixed_lower I (Dilution.realCartierOnRegular hx hr) H J 0
  filter_upwards [eventually_gt_atTop 0,eventuallyEmbedded hx hs hc] with M hM he'
  obtain ⟨_,_,ht,_⟩ := he'
  rw [mul_zero,zero_mul,add_zero]
  have hlim : Tendsto (fun l : ℕ => l*M) atTop atTop :=
    tendsto_atTop_mono (fun l => Nat.le_mul_of_pos_right l hM) tendsto_id
  have h₀ := (I.normalized H hs.1 (ample hp hs)).comp hlim
  have h₁ := I.normalized _ ht.1 (ample hp ht)
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := (M : ℝ)^(f+1))).mul h₀) h₁
  filter_upwards [finite hx ht,eventually_gt_atTop 0] with l hf hl
  have hle : complete ((l*M) • H) 1 ⊆ complete (l • (M • H + J)) 1 := by
    intro z hz
    by_cases h : z = 0
    · exact Or.inl h
    apply (unroundedSectionTest _ _ _ _ h).mpr
    intro P hp'
    have h' := (unroundedSectionTest _ _ _ _ h).mp hz P hp'
    rw [smul_add,← mul_smul,Finsupp.add_apply,Finsupp.smul_apply l J,nsmul_eq_mul]
    simp only [Nat.cast_one,one_mul,← add_assoc] at h' ⊢
    exact add_nonneg h' (mul_nonneg (Nat.cast_nonneg _) (hj P))
  have hdim : hZero ((l*M) • H) ≤ hZero (l • (M • H + J)) :=
    by
      change Module.finrank k (Submodule.span k (complete ((l*M) • H) 1)) ≤
        Module.finrank k (Submodule.span k (complete (l • (M • H + J)) 1))
      exact Submodule.finrank_mono (Submodule.span_mono (R := k) hle)
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hL : (0 : ℝ) < l := by exact_mod_cast hl
  change (M : ℝ)^(f+1) * (((f+1).factorial : ℝ) * hZero ((l*M) • H) /
    ((l*M : ℕ) : ℝ)^(f+1)) ≤ _
  rw [Nat.cast_mul,mul_pow, mul_div_assoc',mul_comm ((M : ℝ)^(f+1)),
    mul_div_mul_right _ _ (pow_pos hm _).ne']
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdim) (Nat.cast_nonneg _)) (pow_pos hL _).le

end BCHM.Bounded.GrowthBound
end
end

/-! Counting the residue classes of bounded-degree polynomials modulo one relation. -/

@[expose] public section
noncomputable section
open MvPolynomial Module
open scoped Classical nonZeroDivisors
universe u
namespace BCHM.Bounded.GrowthBound
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {f : ℕ}

private def high (m e : ℕ) (z : Fin e × Sym (Fin (f+1)) m) : Fin (f+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => count m z.2 i + if i = 0 then z.1.val + 1 else 0)

private theorem weight_high {m e : ℕ} (z : Fin e × Sym (Fin (f+1)) m) :
    (high m e z).sum (fun _ i => i) = m + (z.1.val + 1) := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp [high,Finset.sum_add_distrib,sum_count]

private theorem injective_high (m e : ℕ) : Function.Injective (high (f := f) m e) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have h' := congrArg (fun d : Fin (f+1) →₀ ℕ => d.sum (fun _ i => i)) h
  simp only [weight_high] at h'
  have he : i = j := Fin.ext (by omega)
  subst j
  have ha : a = b := by
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro l
    have hh := DFunLike.congr_fun h l
    simpa [high,count] using hh
  subst b
  rfl

private def exponents (f m : ℕ) : Set (Fin (f+1) →₀ ℕ) := {d | d.sum (fun _ i => i) ≤ m}

private theorem bands (k : Type u) [Field k] (f m e : ℕ) :
    finrank k (restrictTotalDegree (Fin (f+1)) k m) + e * Fintype.card (Sym (Fin (f+1)) m) ≤
    finrank k (restrictTotalDegree (Fin (f+1)) k (m+e)) := by
  let B (j : ℕ) : Basis (exponents f j) k (restrictTotalDegree (Fin (f+1)) k j) :=
    basisRestrictSupport k _
  let : Fintype (exponents f m) := FiniteDimensional.fintypeBasisIndex (B m)
  let : Fintype (exponents f (m+e)) := FiniteDimensional.fintypeBasisIndex (B (m+e))
  let u : exponents f m → exponents f (m+e) := fun z => ⟨z.val,z.2.trans (Nat.le_add_right _ _)⟩
  let v : Fin e × Sym (Fin (f+1)) m → exponents f (m+e) :=
    fun z => ⟨high m e z, by
      change (high m e z).sum (fun _ i => i) ≤ _
      rw [weight_high]
      exact Nat.add_le_add_left z.1.isLt _⟩
  have hne (x : exponents f m) (z : Fin e × Sym (Fin (f+1)) m) : u x ≠ v z := by
    intro h
    have he : x.val = high m e z := congrArg Subtype.val h
    have hx : x.val.sum (fun _ i => i) ≤ m := x.property
    rw [he,weight_high] at hx
    omega
  have hi : Function.Injective (Sum.elim u v) := by
    rintro (x|x) (y|y) h
    · have hxy : x.val = y.val := congrArg (fun z : exponents f (m+e) => z.val)
        (show u x = u y from h)
      exact congrArg Sum.inl (Subtype.ext hxy)
    · exact (hne _ _ h).elim
    · exact (hne _ _ h.symm).elim
    · exact congrArg Sum.inr (injective_high m e (congrArg Subtype.val h))
  rw [finrank_eq_card_basis (B m),finrank_eq_card_basis (B (m+e))]
  simpa [Fintype.card_sum,Fintype.card_prod] using Fintype.card_le_of_injective _ hi

theorem polynomial_bound (g : Poly (f+1) k) (hg : g ≠ 0)
    (T : Poly (f+1) k →ₐ[k] F)
    (hT : RingHom.ker T.toRingHom = Ideal.span {g}) (m : ℕ) :
    g.totalDegree * Fintype.card (Sym (Fin (f+1)) m) ≤
      finrank k ((restrictTotalDegree (Fin (f+1)) k (m + g.totalDegree)).map T.toLinearMap) := by
  let U := restrictTotalDegree (Fin (f+1)) k m
  let V := restrictTotalDegree (Fin (f+1)) k (m + g.totalDegree)
  let L := T.toLinearMap.comp V.subtype
  let G : U →ₗ[k] V := LinearMap.codRestrict V ((LinearMap.mul k _ g).comp U.subtype) (by
    intro x
    refine (mem_restrictTotalDegree _ _ _).mpr ?_
    change (g*x.val).totalDegree ≤ _
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add_left
      ((mem_restrictTotalDegree _ _ _).mp x.property) _).trans_eq (Nat.add_comm _ _)))
  have hle : LinearMap.ker L ≤ LinearMap.range G := by
    intro x hx
    have h : x.val ∈ RingHom.ker T.toRingHom := hx
    rw [hT,Ideal.mem_span_singleton] at h
    obtain ⟨q,hq⟩ := h
    have hq' : q ∈ U := by
      by_cases h0 : q = 0
      · simp [h0]
      have hx' := (mem_restrictTotalDegree _ _ _).mp x.property
      rw [hq,totalDegree_mul_of_isDomain hg h0] at hx'
      exact (mem_restrictTotalDegree _ _ _).mpr (by omega)
    exact ⟨⟨q,hq'⟩,Subtype.ext hq.symm⟩
  have hker := (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le G)
  have hdim := L.finrank_range_add_finrank_ker
  have hbands : finrank k U + _ ≤ finrank k V := bands k f m g.totalDegree
  have he : LinearMap.range L = V.map T.toLinearMap := by
    unfold L
    rw [LinearMap.range_comp,Submodule.range_subtype]
  change _ ≤ finrank k (V.map T.toLinearMap)
  rw [← he]
  omega

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
private theorem polynomial_height {R : Type u} [CommRing R] [IsDomain R]
    (p : Ideal (Polynomial R)) [p.IsPrime]
    (hp : ∀ x : R, Polynomial.C x ∈ p → x = 0) : p.height ≤ 1 := by
  let M := (nonZeroDivisors R).map Polynomial.C
  let S := Polynomial (FractionRing R)
  have h : Disjoint (M : Set (Polynomial R)) (p : Set (Polynomial R)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ h'
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hx) (hp _ h')
  have := IsLocalization.isPrime_of_isPrime_disjoint M S p inferInstance h
  rw [← IsLocalization.height_map_of_disjoint (S := S) M p h]
  exact WithBot.coe_le_coe.mp (Ideal.height_le_ringKrullDim_of_isPrime.trans
    (Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 S)))

theorem one_relation (x : Fin (f+1) → F)
    (ht : AlgebraicIndependent k (fun i : Fin f => x i.succ))
    (hd : ¬AlgebraicIndependent k x) :
    ∃ g : Poly (f+1) k, g ≠ 0 ∧
      RingHom.ker (aeval (R := k) x).toRingHom = Ideal.span {g} := by
  let p := RingHom.ker (aeval (R := k) x).toRingHom
  have : p.IsPrime := RingHom.ker_isPrime _
  have hp : p ≠ ⊥ := fun h => hd (algebraicIndependent_iff_ker_eq_bot.mpr h)
  let e := (finSuccEquiv k f).toRingEquiv
  have hc (y : Poly f k) : e.symm (Polynomial.C y) = rename Fin.succ y := by
    apply e.injective
    rw [RingEquiv.apply_symm_apply]
    induction y using MvPolynomial.induction_on with
    | C a =>
      rw [rename_C]
      change Polynomial.C (C a) = finSuccEquiv k f (C a)
      rw [finSuccEquiv_apply,eval₂Hom_C]
      rfl
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
    | mul_X a i hi =>
      rw [map_mul,map_mul,map_mul,hi,rename_X]
      exact congrArg (_ * ·) finSuccEquiv_X_succ.symm
  have hle : p.height ≤ 1 := by
    rw [← e.symm.height_comap p]
    apply polynomial_height
    intro y hy
    change aeval (R := k) x (e.symm (Polynomial.C y)) = 0 at hy
    rw [hc,aeval_rename] at hy
    exact algebraicIndependent_iff.mp ht _ hy
  have he : p.height = 1 := le_antisymm hle (by
    simpa using Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hp))
  obtain ⟨g,hg⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one he
  refine ⟨g,fun h0 => hp ?_,hg⟩
  rw [hg,h0]; exact Ideal.span_singleton_zero

end BCHM.Bounded.GrowthBound
end
end

/-! Choose a projection with one equation along a given prime divisor. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {f n : ℕ}
    {H : Divisor X} {s : Fin n → X.F}
attribute [local instance] Variety.scalars

private theorem extendRatios (hd : topologicalKrullDim X.S = (f+1 : ℕ))
    (he : Embedding H s) (i : Fin n) (t : Fin f → Fin n)
    (ht : AlgebraicIndependent k (fun j => s (t j) / s i)) :
    ∃ b : Fin n, AlgebraicIndependent k (fun j : Fin (f+1) => s (Fin.cons (α := fun _ => Fin n) b t j) / s i) := by
  let u := fun j => s (t j) / s i
  let V := Set.range fun j => s j / s i
  have hsub : Set.range u ⊆ V := by rintro _ ⟨j,rfl⟩; exact ⟨t j,rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k V) X.F := algebraic he i V Set.Subset.rfl
  obtain ⟨B,hB,hBV,h⟩ := exists_isTranscendenceBasis_between _ _ hsub ht.to_subtype_range
  letI := ((Set.finite_range (fun j => s j / s i)).subset hBV).fintype
  have hcard := basisCard hd B h
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ B, x ∉ Set.range u := by
    by_contra! hle
    have he : B = Set.range u := Set.Subset.antisymm hle hB
    have hc : Nat.card B ≤ f := by
      rw [he,Nat.card_congr (Equiv.ofInjective u ht.injective).symm,Nat.card_fin]
    rw [Nat.card_eq_fintype_card,hcard] at hc
    omega
  obtain ⟨b,rfl⟩ := hBV hx
  have hin := Fin.cons_injective_of_injective hx' ht.injective
  let w : Fin (f+1) → B := fun j => ⟨Fin.cons (α := fun _ => X.F) (s b / s i) u j,
    Fin.cases (by simpa using hx) (fun l => by simpa using hB (Set.mem_range_self l)) j⟩
  refine ⟨b,?_⟩
  convert h.1.comp w (fun _ _ h => hin (congrArg Subtype.val h)) using 1
  funext j
  refine Fin.cases ?_ (fun l => ?_) j <;> simp [w,u]

abbrev stalkScalar (X : Variety k) (x : X.S) : Algebra k (X.S.presheaf.stalk x) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.presheaf.germ ⊤ x trivial).hom.toAlgebra

abbrev residueScalar (X : Variety k) (x : X.S) : Algebra k (X.S.residueField x) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra

def stalkInclusion (X : Variety k) (x : X.S) :
    letI := stalkScalar X x
    X.S.presheaf.stalk x →ₐ[k] X.F :=
  letI := stalkScalar X x
  { algebraMap (X.S.presheaf.stalk x) X.F with
    commutes' c := X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x)
      (X.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c)) }

def stalkResidue (X : Variety k) (x : X.S) :
    letI := stalkScalar X x
    letI := residueScalar X x
    X.S.presheaf.stalk x →ₐ[k] X.S.residueField x :=
  letI := stalkScalar X x
  letI := residueScalar X x
  { (X.S.residue x).hom with commutes' _ := rfl }

theorem chartGenerators (he : Embedding H s) (x : X.S) (i : Fin n)
    (hi : GeneratesAt H 1 (s i) x) :
    letI := stalkScalar X x
    letI := residueScalar X x
    ∃ z : Fin n → X.S.presheaf.stalk x, (∀ j, stalkInclusion X x (z j) = s j / s i) ∧
      Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (stalkResidue X x ∘ z)))
        (X.S.residueField x) := by
  letI := stalkScalar X x
  letI := residueScalar X x
  obtain ⟨U,hU,ha,hgen,hg⟩ := he.2.2.2 i
  have hx := (hgen x).mpr hi
  let R := X.S.presheaf.stalk x
  let α := stalkInclusion X x
  let ρ := stalkResidue X x
  have hi' : Function.Injective α := FaithfulSMul.algebraMap_injective R X.F
  let γ := X.S.presheaf.germ U x hx
  have hy (j : Fin n) : ∃ y : Γ(X.S,U), X.S.germToFunctionField U y = s j / s i :=
    (Set.ext_iff.mp hg _).mpr (Algebra.subset_adjoin (Set.mem_range_self j))
  choose y hy using hy
  let z : Fin n → R := γ ∘ y
  have hz (j) : α (z j) = s j / s i := (X.S.algebraMap_germ_eq_germToFunctionField hx _).trans (hy j)
  let B := Algebra.adjoin k (Set.range (ρ ∘ z))
  have hB (a : Γ(X.S,U)) : ρ (γ a) ∈ B := by
    have h : α (γ a) ∈ Algebra.adjoin k (Set.range fun j => s j / s i) := by
      exact (Set.ext_iff.mp hg _).mp ⟨a,(X.S.algebraMap_germ_eq_germToFunctionField hx a).symm⟩
    have h' : ∀ w ∈ Algebra.adjoin k (Set.range fun j => s j / s i),
        ∃ r : R, α r = w ∧ ρ r ∈ B := by
      intro w hw
      induction hw using Algebra.adjoin_induction with
      | mem w hw =>
        obtain ⟨l,rfl⟩ := hw
        exact ⟨_,hz l,Algebra.subset_adjoin (Set.mem_range_self l)⟩
      | algebraMap c => exact ⟨_,α.commutes c,by rw [ρ.commutes]; exact B.algebraMap_mem c⟩
      | add a b _ _ ha hb =>
        obtain ⟨r,rfl,hr⟩ := ha
        obtain ⟨s,rfl,hs⟩ := hb
        exact ⟨_,map_add α r s,by rw [map_add]; exact B.add_mem hr hs⟩
      | mul a b _ _ ha hb =>
        obtain ⟨r,rfl,hr⟩ := ha
        obtain ⟨s,rfl,hs⟩ := hb
        exact ⟨_,map_mul α r s,by rw [map_mul]; exact B.mul_mem hr hs⟩
    obtain ⟨_,he,hm⟩ := h' _ h
    rwa [hi' he] at hm
  refine ⟨z,hz,?_⟩
  constructor
  intro a
  obtain ⟨r,rfl⟩ := X.S.residue_surjective x a
  let v : U := ⟨x,hx⟩
  let := X.S.presheaf.algebra_section_stalk v
  have := ha.isLocalization_stalk v
  let S := (ha.primeIdealOf v).asIdeal.primeCompl
  obtain ⟨⟨b,c⟩,hbc⟩ := IsLocalization.surj S r
  have hc : ρ (γ c.val) ≠ 0 := ((IsLocalization.map_units R c).map ρ).ne_zero
  have hb : ρ (γ b) / ρ (γ c.val) = ρ r := by
    rw [div_eq_iff hc,← map_mul]
    exact congrArg ρ hbc.symm
  rw [← show _ = X.S.residue x r from hb]
  exact fractionAlgebraic B _ _ (hB _) (hB _)

theorem projection (hd : topologicalKrullDim X.S = (f+1 : ℕ))
    (he : Embedding H s) (P : Prime X) (i : Fin n) (hi : GeneratesAt H 1 (s i) P.val) :
    letI := stalkScalar X P.val
    letI := residueScalar X P.val
    ∃ (z : Fin (f+1) → X.S.presheaf.stalk P.val) (g : Poly (f+1) k),
      (∀ j, ∃ l, stalkInclusion X P.val (z j) = s l / s i) ∧
      AlgebraicIndependent k (stalkInclusion X P.val ∘ z) ∧ g ≠ 0 ∧
      RingHom.ker (MvPolynomial.aeval (R := k) (stalkResidue X P.val ∘ z)).toRingHom =
        Ideal.span {g} := by
  have := X.locallyFiniteType
  letI := stalkScalar X P.val
  letI := residueScalar X P.val
  let α := stalkInclusion X P.val
  let ρ := stalkResidue X P.val
  obtain ⟨y,hy,h⟩ := chartGenerators he P.val i hi
  obtain ⟨B,hB,h'⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range (ρ ∘ y))
  letI := ((Set.finite_range (ρ ∘ y)).subset hB).fintype
  have hc : Fintype.card B = f := by
    have hd' := hd
    rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X.S X.toSpec P.val,
      topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X.S X.toSpec P.val,
      ringKrullDim_stalk_eq_coheight,P.property] at hd'
    change (Cardinal.toENat (Algebra.trdeg k (X.S.residueField P.val)) : WithBot ℕ∞) +
      ↑(1 : ℕ∞) = ↑(f+1 : ℕ) at hd'
    rw [← h'.cardinalMk_eq_trdeg,
      Cardinal.mk_fintype,Cardinal.toENat_nat] at hd'
    exact Nat.succ.inj (by exact_mod_cast hd')
  let e := (Fintype.equivFinOfCardEq hc).symm
  choose t ht using fun j => hB (e j).property
  have ht' : AlgebraicIndependent k (ρ ∘ y ∘ t) := by
    convert h'.1.comp e e.injective using 1
    exact funext ht
  have hin : Function.Injective α := FaithfulSMul.algebraMap_injective _ _
  have hu := (ht'.of_comp ρ).map' hin
  have hu' : AlgebraicIndependent k (fun j => s (t j) / s i) := by
    convert hu using 1
    exact funext fun j => (hy _).symm
  obtain ⟨b,hb⟩ := extendRatios hd he i t hu'
  let z := y ∘ Fin.cons (α := fun _ => Fin n) b t
  have h1 : AlgebraicIndependent k (fun j : Fin f => (ρ ∘ z) j.succ) := by
    convert ht' using 1
    funext j
    simp [z]
  have h2 : ¬AlgebraicIndependent k (ρ ∘ z) := by
    intro h2
    have hc' := h2.lift_cardinalMk_le_trdeg
    rw [← h'.cardinalMk_eq_trdeg,Cardinal.mk_fintype,Cardinal.mk_fintype,
      hc,Fintype.card_fin] at hc'
    simpa using hc'
  obtain ⟨g,hg,hg'⟩ := one_relation _ h1 h2
  refine ⟨z,g,fun j => ⟨_,hy _⟩,?_,hg,hg'⟩
  convert hb using 1
  exact funext fun j => hy _

end BCHM.Bounded.GrowthBound
end
end

/-! Evaluate bounded polynomials in affine coordinates and compare sections across a prime. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Module Submodule
open scoped Classical
universe u
namespace BCHM.Bounded.GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {n d : ℕ}
    {H D E : Divisor X} {s : Fin n → X.F}
attribute [local instance] Variety.scalars

theorem multiply {x y : X.F} (hx : x ∈ complete D 1) (hy : y ∈ complete E 1) :
    x*y ∈ complete (D+E) 1 := by
  by_cases h : x = 0
  · exact Or.inl (by simp [h])
  by_cases h' : y = 0
  · exact Or.inl (by simp [h'])
  exact ProductChart.section_mul h h' hx hy

theorem power {x : X.F} (hx : x ∈ complete D 1) (j : ℕ) :
    x^j ∈ complete (j • D) 1 := by
  induction j with
  | zero => rw [pow_zero,zero_smul]; exact Or.inr fun P _ => by simp [ord]
  | succ j ih => rw [pow_succ,succ_nsmul]; exact multiply ih hx

theorem bounded_eval (hx : IsNormal X.S) (he : Embedding H s) (i : Fin n) (x : Fin d → X.F)
    (hx' : ∀ j, ∃ l, x j = s l / s i)
    (m : ℕ) (q : Poly d k) (hq : q.totalDegree ≤ m) :
    (s i)^m * MvPolynomial.aeval x q ∈ complete (m • H) 1 := by
  choose l hl using hx'
  let w := s i
  have h0 : w ≠ 0 := (he.2.1 i).1
  have hprod (e : Fin d →₀ ℕ) (T : Finset (Fin d)) :
      (∏ j ∈ T, (s (l j))^(e j)) ∈ complete ((∑ j ∈ T, e j) • H) 1 := by
    induction T using Finset.induction_on with
    | empty => simp only [Finset.prod_empty,Finset.sum_empty,zero_smul]; exact Or.inr fun P _ => by simp [ord]
    | @insert j T hj ih =>
      rw [Finset.prod_insert hj,Finset.sum_insert hj,add_smul]
      exact multiply (power (he.2.1 _).2 _) ih
  have h : q ∈ MvPolynomial.restrictTotalDegree (Fin d) k m :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hq
  rw [MvPolynomial.restrictTotalDegree,MvPolynomial.restrictSupport_eq_span] at h
  clear hq
  apply Session1.section_span_mem hx
  induction h using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨e,he',rfl⟩ := hq
    have he'' : (∑ j, e j) ≤ m := by
      change e.sum (fun _ i => i) ≤ m at he'
      rwa [Finsupp.sum_fintype _ _ (by simp)] at he'
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le he''
    rw [MvPolynomial.aeval_monomial,map_one,one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [hl,div_pow,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum]
    rw [ha,pow_add,mul_comm ((s i)^_),mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ h0),
      add_smul,add_comm (_ • H)]
    exact subset_span (multiply (power (he.2.1 i).2 a) (hprod e _))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul,mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem finite_all (hx : IsNormal X.S) (hp : Stacks.HProjective.IsHProjective X.toSpec)
    (he : Embedding H s) (D : Divisor X) : Module.Finite k (span k (complete D 1)) := by
  obtain ⟨m,⟨w,hw,hd⟩,hf⟩ := ((ampleDominates hx (ample hp he) D).and (finite hx he)).exists
  let T := shift k w hw
  have hm : w ∈ complete (m • H - D) 1 := by
    refine (unroundedSectionTest _ _ _ _ hw).mpr (fun P _ => ?_)
    rw [Nat.cast_one,one_mul,Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul]
    linarith only [hd P]
  let A := span k (complete D 1)
  let B := span k (complete (m • H) 1)
  have hle : A ≤ B.comap T.toLinearMap := by
    refine span_le.mpr (fun x hx => ?_)
    change w*x ∈ B
    apply subset_span
    simpa only [sub_add_cancel] using multiply hm hx
  exact Module.Finite.of_injective
    ((T.toLinearMap.comp A.subtype).codRestrict B (fun x => hle x.property))
    (fun a b h => Subtype.ext (T.injective (congrArg Subtype.val h)))

private theorem rank_step {V : Type u} [AddCommGroup V] [Module k V]
    (S W : Submodule k X.F) [Module.Finite k W] (h : S ≤ W)
    (L : X.F →ₗ[k] V) (hL : ∀ x ∈ S, L x = 0) (B : Submodule k V)
    (hB : B ≤ W.map L) :
    finrank k S + finrank k B ≤ finrank k W := by
  let T := L.comp W.subtype
  let i := Submodule.inclusion h
  let j := LinearMap.codRestrict (LinearMap.ker T) i (fun x => hL _ x.property)
  have hj : Function.Injective j := fun a b he =>
    Submodule.inclusion_injective h (congrArg Subtype.val he)
  have hr : B ≤ LinearMap.range T := by
    unfold T
    rwa [LinearMap.range_comp,Submodule.range_subtype]
  have h' := LinearMap.finrank_le_finrank_of_injective hj
  have h'' := Submodule.finrank_mono hr
  have ht := T.finrank_range_add_finrank_ker
  omega

theorem residual_step (hx : IsNormal X.S) (P : Prime X) {w : X.F} (hw : w ≠ 0)
    (hg : (ord P w : ℝ) + D P = 0) [Module.Finite k (span k (complete D 1))]
    (z : Fin d → X.S.presheaf.stalk P.val) (m : ℕ)
    (hsec : ∀ q : Poly d k, q.totalDegree ≤ m →
      w * MvPolynomial.aeval (stalkInclusion X P.val ∘ z) q ∈ complete D 1) :
    letI := residueScalar X P.val
    hZero (D-P.divisor) + finrank k ((MvPolynomial.restrictTotalDegree (Fin d) k m).map
      (MvPolynomial.aeval (R := k) (stalkResidue X P.val ∘ z)).toLinearMap) ≤ hZero D := by
  letI := stalkScalar X P.val
  letI := residueScalar X P.val
  let α := stalkInclusion X P.val
  let ρ := stalkResidue X P.val
  have hα : Function.Injective α := FaithfulSMul.algebraMap_injective _ _
  obtain ⟨g,hg'⟩ := α.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hα)
  let L := ρ.toLinearMap.comp (g.comp (shift k w⁻¹ (inv_ne_zero hw)).toLinearMap)
  have hL (a : X.S.presheaf.stalk P.val) : L (w * α a) = ρ a := by
    change ρ (g (w⁻¹ * (w * α a))) = _
    rw [inv_mul_cancel_left₀ hw]
    exact congrArg ρ (DFunLike.congr_fun hg' a)
  refine rank_step (span k (complete (D-P.divisor) 1)) (span k (complete D 1)) ?_ L ?_ _ ?_
  · apply span_mono
    intro x hx
    by_cases h : x = 0
    · exact Or.inl h
    apply (unroundedSectionTest _ _ _ _ h).mpr
    intro Q _
    have h₁ := (unroundedSectionTest _ _ _ _ h).mp hx Q trivial
    have hpos : 0 ≤ P.divisor Q := by simp [Prime.divisor,Finsupp.single_apply]; split <;> norm_num
    rw [Finsupp.sub_apply] at h₁
    simp only [Nat.cast_one,one_mul] at h₁ ⊢
    linarith only [h₁,hpos]
  · intro x hx'
    have := primeStalkDVR hx P
    by_cases h : x = 0
    · rw [h,map_zero]
    have hs := Session1.section_span_mem hx _ _ hx'
    have h₁ := (unroundedSectionTest _ _ _ _ h).mp hs P trivial
    simp only [Nat.cast_one,one_mul,Finsupp.sub_apply,Prime.divisor,
      Finsupp.single_eq_same] at h₁
    have h₂ : 1 ≤ Scheme.ord (x/w) P.val := by
      rw [Scheme.ord_div _ h hw]
      exact_mod_cast (show (1 : ℝ) ≤ (ord P x : ℝ) - ord P w by linarith)
    obtain ⟨a,ha⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr (le_trans zero_le_one h₂)
    have ha' : a ≠ 0 := fun h0 => div_ne_zero h hw (by rw [← ha,h0,map_zero])
    have hn := (Scheme.mem_maximalIdeal_iff_one_le_ord ha').mpr (by rwa [ha])
    have he : w * α a = x := by rw [show α a = x/w from ha,mul_div_cancel₀ _ hw]
    rw [← he,hL]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr hn
  · rintro _ ⟨q,hq,rfl⟩
    let a := MvPolynomial.aeval z q
    have hi : α a = MvPolynomial.aeval (α ∘ z) q := by
      exact MvPolynomial.comp_aeval_apply z α q
    have hmem : w * α a ∈ complete D 1 := by
      rw [hi]
      exact hsec q ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hq)
    refine ⟨w * α a,subset_span hmem,?_⟩
    rw [hL]
    exact MvPolynomial.comp_aeval_apply z ρ q

end BCHM.Bounded.GrowthBound
end
end

/-! An equation enclosing a prime costs at most its mixed degree. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Module Submodule Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.Bounded.GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {n f : ℕ}
    {H : Divisor X} {s : Fin n → X.F}
attribute [local instance] Variety.scalars

private theorem comparison (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (he : Embedding H s) (P : Prime X) (i : Fin n) (hi : GeneratesAt H 1 (s i) P.val)
    (z : Fin (f+1) → X.S.presheaf.stalk P.val) (g : Poly (f+1) k)
    (hz : ∀ j, ∃ l, stalkInclusion X P.val (z j) = s l / s i)
    (hg : g ≠ 0)
    (hker : letI := residueScalar X P.val
      RingHom.ker (MvPolynomial.aeval (R := k) (stalkResidue X P.val ∘ z)).toRingHom =
        Ideal.span {g})
    (A : ℕ) (t : X.F) (ht : t ∈ complete (A • H + P.divisor) 1)
    (ht' : GeneratesAt (A • H + P.divisor) 1 t P.val)
    (M l : ℕ) (hM : A+1 ≤ M) (hl : g.totalDegree ≤ l) :
    hZero ((l*M) • H) + l * (g.totalDegree *
      Fintype.card (Sym (Fin (f+1)) (l*(M-(A+1))))) ≤ hZero (l • (M • H + P.divisor)) := by
  letI := stalkScalar X P.val
  letI := residueScalar X P.val
  let α := stalkInclusion X P.val
  let ρ := stalkResidue X P.val
  let d := l * (M - (A+1))
  let m := d + g.totalDegree
  let b := g.totalDegree * Fintype.card (Sym (Fin (f+1)) d)
  let D (j : ℕ) := (l*M) • H + j • P.divisor
  have aux (j : ℕ) (hj : j ≤ l) : hZero ((l*M) • H) + j*b ≤ hZero (D j) := by
    induction j with
    | zero => simp [D]
    | succ j ih =>
      have hm : m + (j+1)*A ≤ l*M := by
        have hd : d + l*A + l = l*M := by
          unfold d
          rw [add_assoc,← Nat.mul_succ,← Nat.mul_add,
            Nat.sub_add_cancel hM]
        unfold m
        have := Nat.mul_le_mul_right A hj
        omega
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hm
      have hD : D (j+1) = (j+1) • (A • H + P.divisor) + a • H + m • H := by
        unfold D
        rw [ha,smul_add,← mul_smul,add_smul,add_smul]
        abel
      let w := t^(j+1) * (s i)^a * (s i)^m
      have hw : w ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht'.1)
        (pow_ne_zero _ hi.1)) (pow_ne_zero _ hi.1)
      have hw' : (ord P w : ℝ) + D (j+1) P = 0 := by
        obtain ⟨h₀,U,hU,hu⟩ := hi
        obtain ⟨h₁,V,hV,hv⟩ := ht'
        have he₀ := hu P hU
        have he₁ := hv P hV
        rw [hD]
        unfold w ord
        rw [Scheme.ord_mul (mul_ne_zero (pow_ne_zero _ h₁) (pow_ne_zero _ h₀))
            (pow_ne_zero _ h₀), Scheme.ord_mul (pow_ne_zero _ h₁) (pow_ne_zero _ h₀),
          Scheme.ord_pow,Scheme.ord_pow,Scheme.ord_pow]
        simp only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,
          Int.cast_add,Int.cast_mul,Int.cast_natCast, Nat.cast_one,one_mul,ord] at he₀ he₁ ⊢
        linarith [congrArg (fun x : ℝ => (j+1 : ℕ) * x) he₁,
          congrArg (fun x : ℝ => (a : ℝ) * x) he₀,congrArg (fun x : ℝ => (m : ℝ) * x) he₀]
      have hsec (q : Poly (f+1) k) (hq : q.totalDegree ≤ m) :
          w * MvPolynomial.aeval (α ∘ z) q ∈ complete (D (j+1)) 1 := by
        unfold w
        rw [hD,mul_assoc]
        exact multiply (multiply (power ht _) (power (he.2.1 i).2 _))
          (bounded_eval hx he i _ hz m q hq)
      have : Module.Finite k (span k (complete (D (j+1)) 1)) :=
        finite_all hx hp he _
      have hr := residual_step hx P hw hw' z m hsec
      rw [show D (j+1) - P.divisor = D j by
        unfold D; rw [succ_nsmul,← add_assoc,add_sub_cancel_right]] at hr
      have hb := polynomial_bound g hg (MvPolynomial.aeval (ρ ∘ z)) hker d
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact (Nat.add_le_add (ih (by omega)) hb).trans hr
  rw [smul_add,← mul_smul]
  exact aux l le_rfl

private theorem normalize_prime (M A l e a b : ℕ) (hM : A ≤ M) (hM' : 0 < M) (hl : 0 < l)
    (h : a + l * (e * Fintype.card (Sym (Fin (f+1)) (l*(M-A)))) ≤ b) :
    (M : ℝ)^(f+1) * (((f+1).factorial : ℝ)*a / ((l*M : ℕ) : ℝ)^(f+1)) +
      ((f+1 : ℕ) : ℝ)*e*((M : ℝ)-A)^f ≤ ((f+1).factorial : ℝ)*b / (l : ℝ)^(f+1) := by
  have ha : (a : ℝ) + l * (e * Fintype.card (Sym (Fin (f+1)) (l*(M-A)))) ≤ b := by
    exact_mod_cast h
  have hs := size f (l*(M-A))
  rw [Nat.cast_mul,Nat.cast_sub hM,mul_pow] at hs
  have hd := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg ((f+1).factorial))
  have hm : (0 : ℝ) < M := by exact_mod_cast hM'
  have h₁ : (0 : ℝ) < l := by exact_mod_cast hl
  have hscale : (M : ℝ)^(f+1) * (((f+1).factorial : ℝ)*a / ((l*M : ℕ) : ℝ)^(f+1)) =
      ((f+1).factorial : ℝ)*a / (l : ℝ)^(f+1) := by
    rw [Nat.cast_mul,mul_pow]
    field_simp
  rw [hscale,div_add' _ _ _ (pow_pos h₁ (f+1)).ne',div_le_div_iff_of_pos_right (pow_pos h₁ _)]
  rw [Nat.factorial_succ,Nat.cast_mul] at hd ⊢
  rw [pow_succ]
  linarith only [hd,mul_le_mul_of_nonneg_left hs
    (show (0 : ℝ) ≤ ((f+1 : ℕ) : ℝ)*e*l by positivity)]

theorem primeCost (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hr : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x))
    (I : IntersectionForm X (f+1)) (he : Embedding H s) (P : Prime X) :
    ∃ (e : ℕ) (x : X.F), x ≠ 0 ∧ x ∈ complete (e • H - P.divisor) 1 ∧
      (e : ℝ) ≤ I.value (Fin.cons P.divisor (fun _ => H)) := by
  have := primeStalkDVR hx P
  letI := stalkScalar X P.val
  letI := residueScalar X P.val
  let α := stalkInclusion X P.val
  let ρ := stalkResidue X P.val
  obtain ⟨i,hi⟩ := he.2.2.1 P.val
  obtain ⟨z,g,hz,hind,hg,hker⟩ := projection I.dimension he P i hi
  let u := MvPolynomial.aeval z g
  have hu : α u ≠ 0 := by
    have hα : α u = MvPolynomial.aeval (α ∘ z) g := MvPolynomial.comp_aeval_apply z α g
    rw [hα]
    exact (map_ne_zero_iff _ hind).mpr hg
  have hz' : ρ u = 0 := by
    change ρ (MvPolynomial.aeval z g) = _
    rw [MvPolynomial.comp_aeval_apply]
    change g ∈ RingHom.ker (MvPolynomial.aeval (R := k) (ρ ∘ z)).toRingHom
    rw [hker]
    exact Ideal.subset_span (Set.mem_singleton _)
  let e := g.totalDegree
  let w := (s i)^e * α u
  have hw : w ≠ 0 := mul_ne_zero (pow_ne_zero _ hi.1) hu
  have hgen : w ∈ complete (e • H) 1 := by
    unfold w
    rw [show α u = MvPolynomial.aeval (α ∘ z) g from MvPolynomial.comp_aeval_apply z α g]
    exact bounded_eval hx he i _ hz e g le_rfl
  refine ⟨e,w,hw,?_,?_⟩
  · apply (unroundedSectionTest _ _ _ _ hw).mpr
    intro Q _
    rw [Nat.cast_one,one_mul,Finsupp.sub_apply]
    by_cases h : P = Q
    · subst Q
      have hn : u ≠ 0 := fun h => hu (by rw [h,map_zero])
      have hu' : 1 ≤ Scheme.ord (α u) P.val :=
        (Scheme.mem_maximalIdeal_iff_one_le_ord hn).mp ((IsLocalRing.residue_eq_zero_iff _).mp hz')
      obtain ⟨ht,U,hU,h⟩ := hi
      have hh := h P hU
      rw [Nat.cast_one,one_mul] at hh
      rw [Prime.divisor,Finsupp.single_eq_same,Finsupp.smul_apply,nsmul_eq_mul,
        ord,show w = (s i)^e * α u from rfl,Scheme.ord_mul (pow_ne_zero _ ht) hu,
        Scheme.ord_pow,Int.cast_add,Int.cast_mul,Int.cast_natCast]
      unfold ord at hh
      linarith only [show (1 : ℝ) ≤ (Scheme.ord (α u) P.val : ℝ) by exact_mod_cast hu',
        congrArg (fun x : ℝ => (e : ℝ) * x) hh]
    · have hQ := (unroundedSectionTest _ _ _ _ hw).mp hgen Q trivial
      simpa [Prime.divisor,h] using hQ
  · have hc := Dilution.primeCartierOnRegular hx hr P
    obtain ⟨A,_,v,hv,_⟩ := (eventuallyEmbedded hx he hc).exists
    obtain ⟨j,hj⟩ := hv.2.2.1 P.val
    apply mixed_lower_shifted I (Dilution.realCartierOnRegular hx hr) H P.divisor e (A+1)
    filter_upwards [eventually_ge_atTop (A+1),eventuallyEmbedded hx he hc] with M hM hM'
    obtain ⟨_,_,ht,_⟩ := hM'
    have hpos : 0 < M := by omega
    have hlim : Tendsto (fun l : ℕ => l*M) atTop atTop :=
      tendsto_atTop_mono (fun l => Nat.le_mul_of_pos_right l hpos) tendsto_id
    have h₀ := (I.normalized H he.1 (ample hp he)).comp hlim
    have h₁ := I.normalized _ ht.1 (ample hp ht)
    apply le_of_tendsto_of_tendsto (((tendsto_const_nhds (x := (M : ℝ)^(f+1))).mul h₀).add
      (tendsto_const_nhds (x := ((f+1 : ℕ) : ℝ)*e*((M : ℝ)-(A+1 : ℕ))^f))) h₁
    filter_upwards [eventually_ge_atTop e,eventually_gt_atTop 0] with l hl hl'
    exact normalize_prime M (A+1) l e _ _ hM hpos hl'
      (comparison hx hp he P i hi z g hz hg hker A (v j) (hv.2.1 j).2 hj M l hM hl)

end BCHM.Bounded.GrowthBound
end
end

/-! Multiplying prime equations, with multiplicities, gives a prescribed-degree cut. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {n f : ℕ}
    {H E : Divisor X} {s : Fin n → X.F}

private theorem combine (D : Divisor X →ₗ[ℝ] ℝ)
    (h : ∀ P : Prime X, ∃ (d : ℕ) (x : X.F), x ≠ 0 ∧
      x ∈ complete (d • H - P.divisor) 1 ∧ (d : ℝ) ≤ D P.divisor)
    (he : IntegralDiv E) (hp : 0 ≤ E) :
    ∃ (d : ℕ) (x : X.F), x ≠ 0 ∧ x ∈ complete (d • H - E) 1 ∧ (d : ℝ) ≤ D E := by
  have hE (P : Prime X) : ∃ b : ℕ, E P = (b : ℝ) := by
    obtain ⟨a,ha⟩ := he P
    have ht : 0 ≤ a := by
      have : 0 ≤ E P := hp P
      rw [ha] at this
      exact_mod_cast this
    exact ⟨a.toNat,by rw [ha,← Int.cast_natCast,Int.toNat_of_nonneg ht]⟩
  choose b hb using hE
  have hrepr : ∑ P ∈ E.support, b P • P.divisor = E := by
    ext Q
    rw [Finset.sum_apply',Finset.sum_eq_single Q]
    · simp [Prime.divisor,nsmul_eq_mul,hb Q]
    · intro P _ hne
      simp [Prime.divisor,hne]
    · intro hQ
      simp [Prime.divisor,nsmul_eq_mul,← hb Q,Finsupp.notMem_support_iff.mp hQ]
  suffices ∀ T : Finset (Prime X), ∃ (d : ℕ) (x : X.F), x ≠ 0 ∧
      x ∈ complete (d • H - ∑ P ∈ T, b P • P.divisor) 1 ∧
      (d : ℝ) ≤ D (∑ P ∈ T, b P • P.divisor) by
    simpa only [hrepr] using this E.support
  intro T
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨0,1,one_ne_zero,Or.inr ?_,by simp⟩
    intro P _
    simp [ord]
  | @insert P T hP ih =>
    obtain ⟨d,x,hx,hx',hd⟩ := ih
    obtain ⟨e,y,hy,hy',he⟩ := h P
    rw [Finset.sum_insert hP]
    refine ⟨b P*e+d,y^(b P)*x,mul_ne_zero (pow_ne_zero _ hy) hx,?_,?_⟩
    · have heq : b P • e • H - b P • P.divisor = b P • (e • H - P.divisor) := by
        ext Q
        simp only [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,mul_sub]
      rw [add_smul,mul_smul,add_sub_add_comm,heq]
      exact multiply (power hy' _) hx'
    · rw [Nat.cast_add,Nat.cast_mul,map_add,map_nsmul,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)) hd

theorem enlargement (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hr : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x))
    (I : IntersectionForm X (f+1)) (he : CanEmbed (complete H 1) H)
    (D : Divisor X →ₗ[ℝ] ℝ) (hD : ∀ A, D A = I.value (Fin.cons A (fun _ => H)))
    (m : ℕ) (hE : IntegralDiv E) (hn : 0 ≤ E) (hd : D E ≤ m) :
    ∃ Z : Divisor X, E ≤ Z ∧ Cartier Z ∧ LinEq Z (m • H) := by
  obtain ⟨n,s,hs,_⟩ := he
  obtain ⟨i,hi⟩ := hs.2.2.1 (genericPoint X.S)
  obtain ⟨d,x,hx,hx',hc⟩ := combine D
    (fun P => by rw [hD]; exact primeCost hx hp hr I hs P) hE hn
  have hl : d ≤ m := by exact_mod_cast hc.trans hd
  let t := x * (s i)^(m-d)
  have ht : t ≠ 0 := mul_ne_zero hx (pow_ne_zero _ hi.1)
  have ht' : t ∈ complete (m • H-E) 1 := by
    have h := multiply hx' (power (hs.2.1 i).2 (m-d))
    rwa [sub_add_eq_add_sub,← add_smul,Nat.add_sub_of_le hl] at h
  obtain ⟨G,hG,_⟩ := principalExists t ht
  refine ⟨G + m • H,?_,?_,t,by rwa [add_sub_cancel_right]⟩
  · intro P
    have h := (unroundedSectionTest _ _ _ _ ht).mp ht' P trivial
    rw [Nat.cast_one,one_mul,Finsupp.sub_apply] at h
    rw [Finsupp.add_apply,hG.2]
    linarith
  · intro y
    obtain ⟨V,u,hV,hu,hU⟩ := hs.1 y
    refine ⟨V,t*u^m,hV,mul_ne_zero ht (pow_ne_zero _ hu),fun P hP => ?_⟩
    rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,hG.2,hU _ hP]
    unfold ord
    rw [Scheme.ord_mul ht (pow_ne_zero _ hu),Scheme.ord_pow]
    push_cast
    rfl

end BCHM.Bounded.GrowthBound
end
end

