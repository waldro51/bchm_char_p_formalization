module

public import BCHM.Session2.FoundationsClosedPoint
public import BCHM.Session2.FoundationsDegree
public import BCHM.Session2.FoundationsDifferent
public import BCHM.Session2.FoundationsLocalization
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.SeparablyGenerated
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
public import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic

universe u

/-!
# Changing an inseparable projection

The coefficient dual generator of a monogenic extension replaces the
trace at inseparable steps. Without a choice of differential this change
of coordinates determines the new projection lattice up to one scalar.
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
  [Module.Finite E F]

private theorem coefficient_transition {A : Set F} {C : Set L}
    (φ : F →ₗ[E] E) (hφ : φ 1 ≠ 0) (ψ : F →ₗ[L] L) (hψ : ψ 1 ≠ 0)
    (θ : L →ₗ[E] E) (hθ : θ ≠ 0)
    (ht : ∀ z, z ∈ C ↔ ∀ y ∈ C, θ (z*y) ∈ (algebraMap B E).range)
    (hone : (1 : L) ∈ C) (hst : ∀ c ∈ C, ∀ a ∈ A, c • a ∈ A) :
    ∃ b : F, b ≠ 0 ∧ ∀ z,
      (∀ a ∈ A, φ (b*z*a) ∈ (algebraMap B E).range) ↔
      ∀ a ∈ A, ψ (z*a) ∈ C := by
  obtain ⟨b,hb⟩ := (pairing_bijective hφ).2 (θ.comp (ψ.restrictScalars E))
  have he (z : F) : φ (b*z) = θ (ψ z) := DFunLike.congr_fun hb z
  have hb' : b ≠ 0 := by
    intro h
    apply hθ
    ext c
    have hh := (he ((c / ψ 1) • (1 : F))).symm
    rwa [map_smul,smul_eq_mul,div_mul_cancel₀ _ hψ,h,zero_mul,map_zero] at hh
  refine ⟨b,hb',fun z => ?_⟩
  simp only [mul_assoc b,he]
  exact tower_test hone hst ht ψ z

theorem coefficient_test_subfield (L : Type u) [Field L] [Algebra B L] [Algebra E L]
    [Algebra L F] [IsScalarTower B E L] [IsScalarTower B L F] [IsScalarTower E L F]
    {A : Set F} (y : F) (hy : IsIntegral B y) (hl : ∃ x : L, algebraMap L F x = y)
    (hgen : ∀ t : L, algebraMap L F t ∈ Algebra.adjoin E {y})
    (hst : ∀ c ∈ Algebra.adjoin B {y}, ∀ a ∈ A, c*a ∈ A)
    (φ : F →ₗ[E] E) (hφ : φ 1 ≠ 0) (ψ : F →ₗ[L] L) (hψ : ψ 1 ≠ 0) :
    ∃ b : F, b ≠ 0 ∧ ∀ z,
      (∀ a ∈ A, φ (b*z*a) ∈ (algebraMap B E).range) ↔
      ∀ a ∈ A, algebraMap L F (ψ (z*a)) ∈ Algebra.adjoin B {y} := by
  obtain ⟨x,rfl⟩ := hl
  have hi : IsIntegral B x := (isIntegral_algHom_iff (IsScalarTower.toAlgHom B L F)
    (IsScalarTower.toAlgHom B L F).injective).mp hy
  have hg : Algebra.adjoin E {x} = ⊤ := top_unique fun t _ =>
    (in_adjoin (F := F) (R := E) x t).mpr (hgen t)
  have hs : ∀ c ∈ Algebra.adjoin B {x}, ∀ a ∈ A, c • a ∈ A :=
    fun c hc a ha => by
      rw [Algebra.smul_def]
      exact hst _ ((in_adjoin (F := F) (R := B) x c).mp hc) a ha
  obtain ⟨θ,hθ,ht⟩ := monogenic_generator hi hg
  obtain ⟨b,hb,he⟩ := coefficient_transition (A := A) (C := Algebra.adjoin B {x})
    φ hφ ψ hψ θ hθ ht (one_mem _) hs
  refine ⟨b,hb,fun z => ?_⟩
  rw [he]
  exact forall_congr' fun a => forall_congr' fun _ => in_adjoin (F := F) (R := B) _ _

end

variable {k F : Type u} [Field k] [Field F] [Algebra k F] {n : ℕ}

def PairTest (A : Subalgebra k F) (B : Subalgebra k F)
    {E : IntermediateField k F} (φ : F →ₗ[E] E) (z : F) : Prop :=
  ∀ a ∈ A, (φ (z*a)).val ∈ B

def CoordinateTest (A : Subalgebra k F) (x : Fin n → F)
    (φ : F →ₗ[IntermediateField.adjoin k (Set.range x)] IntermediateField.adjoin k (Set.range x)) :=
  PairTest A (Algebra.adjoin k (Set.range x)) φ

theorem joint_pair (x : Fin n → F) (y : F) (A : Subalgebra k F)
    (hx : AlgebraicIndependent k x) (ha : ∀ i, x i ∈ A) (hy : y ∈ A)
    (hi : IsIntegral (Algebra.adjoin k (Set.range x)) y)
    [Module.Finite (IntermediateField.adjoin k (Set.range x)) F]
    (φ : F →ₗ[IntermediateField.adjoin k (Set.range x)] IntermediateField.adjoin k (Set.range x))
    (hφ : φ 1 ≠ 0)
    (L' : IntermediateField k F) (hL : L' = IntermediateField.adjoin k (insert y (Set.range x)))
    (ψ : F →ₗ[L'] L') (hψ : ψ 1 ≠ 0) :
    ∃ b : F, b ≠ 0 ∧ ∀ z, CoordinateTest A x φ (b*z) ↔
      PairTest A (Algebra.adjoin k (insert y (Set.range x))) ψ z := by
  subst L'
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
  obtain ⟨b,hb',he⟩ := coefficient_test_subfield (B := B) (E := E) (A := A)
    L y hi hl hg hs φ hφ ψ hψ
  refine ⟨b,hb',fun z => ?_⟩
  specialize he z
  simp only [hb] at he
  refine he.trans (forall_congr' fun a => forall_congr' fun _ => ?_)
  exact joint_mem (k := k) x y _

theorem pair_update (x : Fin n → F) (i : Fin n) (y : F) (A : Subalgebra k F)
    (hx : AlgebraicIndependent k x) (hx' : AlgebraicIndependent k (Function.update x i y))
    (ha : ∀ i, x i ∈ A) (hy : y ∈ A)
    (hi : IsIntegral (Algebra.adjoin k (Set.range x)) y)
    (hi' : IsIntegral (Algebra.adjoin k (Set.range (Function.update x i y))) (x i))
    [Module.Finite (IntermediateField.adjoin k (Set.range x)) F]
    [Module.Finite (IntermediateField.adjoin k (Set.range (Function.update x i y))) F]
    (φ : F →ₗ[IntermediateField.adjoin k (Set.range x)] IntermediateField.adjoin k (Set.range x))
    (hφ : φ 1 ≠ 0)
    (φ' : F →ₗ[IntermediateField.adjoin k (Set.range (Function.update x i y))]
      IntermediateField.adjoin k (Set.range (Function.update x i y))) (hφ' : φ' 1 ≠ 0) :
    ∃ b : F, b ≠ 0 ∧ ∀ z, CoordinateTest A x φ (b*z) ↔
      CoordinateTest A (Function.update x i y) φ' z := by
  let x' := Function.update x i y
  let L := IntermediateField.adjoin k (insert y (Set.range x))
  obtain ⟨ψ,hψ⟩ := Module.Projective.exists_dual_ne_zero L (one_ne_zero (α := F))
  have ha' (j) : x' j ∈ A := by
    by_cases h : j = i
    · simpa [x',h] using hy
    · simpa [x',h] using ha j
  obtain ⟨b,hb,he⟩ := joint_pair x y A hx ha hy hi φ hφ L rfl ψ hψ
  obtain ⟨d,hd,he'⟩ := joint_pair x' (x i) A hx' ha' (ha i) hi' φ' hφ' L
    (by rw [show insert (x i) (Set.range x') = _ from joint_range x i y]) ψ hψ
  rw [show insert (x i) (Set.range x') = _ from joint_range x i y] at he'
  refine ⟨b/d,div_ne_zero hb hd,fun z => ?_⟩
  have hh := (he (z/d)).trans (he' (z/d)).symm
  rwa [mul_div_cancel₀ _ hd,← mul_div_assoc,← div_mul_eq_mul_div] at hh

end BCHM.Foundations.Projection
end

/-!
# A two-chart projection with prescribed pole

The degree form of Riemann–Roch gives a section with prescribed vanishing
at finitely many points and a prescribed exact order at one more point.
It also shows that every proper nonempty open of the curve is affine.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
namespace BCHM.Foundations.Localization
open Projection
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {K : Divisor X}

private theorem integral_sub {D E : Divisor X} (h : IntegralDiv D) (h' : IntegralDiv E) :
    IntegralDiv (D-E) := by
  intro Q
  obtain ⟨a,ha⟩ := h Q
  obtain ⟨b,hb⟩ := h' Q
  exact ⟨a-b,by simp [ha,hb]⟩

private theorem integral_point (P : Prime X) : IntegralDiv P.divisor := by
  intro Q
  exact ⟨if P = Q then 1 else 0,by simp [Prime.divisor,Finsupp.single_apply]⟩

private theorem weighted_point (P : Prime X) :
    weighted X P.divisor = X.toSpec.residueDegree P.val := by
  rw [weighted_eq]
  simp [Prime.divisor]

variable (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
  (hd : topologicalKrullDim X.S = 1) (hcl : ∀ P : Prime X, IsClosed ({P.val} : Set X.S))
  (hrr : ∀ D : Divisor X, IntegralDiv D →
    (hZero D : ℝ) - hZero (K-D) = weighted X D + 1 - hZero K)

include hp hcl in
private theorem point_positive (P : Prime X) : 0 < weighted X P.divisor := by
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  let R := X.S.presheaf.stalk P.val
  let E := IsLocalRing.ResidueField R
  let g := (Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop
  let : Algebra k R := (g ≫ X.S.presheaf.germ ⊤ P.val trivial).hom.toAlgebra
  have : Module.Finite k E := Session1.residueFinite X _ (hcl P)
  rw [weighted_point,X.toSpec.residueDegree_eq_finrank]
  exact_mod_cast (Module.finrank_pos (R := k) (M := E))

include hx hrr in
theorem weighted_linear {D : Divisor X} {t : X.F} (h : Principal D t) :
    weighted X D = 0 := by
  have h₁ : LinEq D 0 := ⟨t,by rwa [sub_zero]⟩
  have h₂ : LinEq K (K-D) := ⟨t,by rwa [sub_sub_cancel]⟩
  have h₃ := hrr D (fun P => ⟨ord P t,h.2 _⟩)
  have h₄ := hrr 0 (fun _ => ⟨0,by simp⟩)
  rw [hZero_of_linear hx h₁,← hZero_of_linear hx h₂] at h₃
  rw [map_zero,sub_zero] at h₄
  linarith

include hx hrr in
private theorem negative_zero (D : Divisor X) (h : weighted X D < 0) : hZero D = 0 := by
  have he : Submodule.span k {t : X.F | IsSection D ⊤ 1 t} = ⊥ := by
    apply Submodule.span_eq_bot.mpr
    intro t ht
    by_contra hn
    obtain ⟨G,hG,_⟩ := principalExists t hn
    have hpos : 0 ≤ weighted X (D+G) := by
      rw [weighted_eq,Finsupp.sum]
      refine Finset.sum_nonneg fun P _ => mul_nonneg ?_ (Nat.cast_nonneg _)
      rw [Finsupp.add_apply,hG.2,add_comm]
      simpa using (unroundedSectionTest D ⊤ 1 t hn).mp ht P trivial
    rw [map_add,weighted_linear hx hrr hG,add_zero] at hpos
    exact h.not_ge hpos
  rw [hZero,he]
  simp

include hx hp hcl hrr in
private theorem prescribe (P Q : Prime X) (T : Finset (Prime X)) (hP : P ∉ T) (hQ : Q ∉ T) :
    ∃ (m : ℕ) (f : X.F), 0 < m ∧ f ≠ 0 ∧ (∀ R : Prime X, R ≠ P → 0 ≤ ord R f) ∧
      (∀ R ∈ T, 0 < ord R f) ∧
      (if Q = P then ord Q f = -(m:ℤ) else ord Q f = 0) := by
  let A := ∑ R ∈ T, R.divisor
  have hA (R : Prime X) : A R = if R ∈ T then 1 else 0 := by
    simp [A,Finset.sum_apply',Prime.divisor,Finsupp.single_apply]
  have hp' := point_positive hp hcl P
  have hq' := point_positive hp hcl Q
  obtain ⟨n,hn⟩ := exists_nat_gt ((weighted X K + weighted X A + weighted X Q.divisor) /
    weighted X P.divisor)
  let m := n+1
  let D := m • P.divisor - A
  have hd : weighted X K < weighted X D - weighted X Q.divisor := by
    have hn' := (div_lt_iff₀ hp').mp hn
    simp only [D,m,map_sub,map_nsmul,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    linarith
  have hi : IntegralDiv D := by
    intro R
    refine ⟨(m:ℤ) * (if P = R then 1 else 0) - (if R ∈ T then 1 else 0),?_⟩
    simp [D,Finsupp.smul_apply,nsmul_eq_mul,Prime.divisor,Finsupp.single_apply,hA]
  have hne : hZero D ≠ hZero (D-Q.divisor) := by
    have hr := hrr D hi
    have hr' := hrr (D-Q.divisor) (integral_sub hi (integral_point _))
    rw [negative_zero hx hrr (K-D) (by rw [map_sub];linarith)] at hr
    rw [negative_zero hx hrr (K-(D-Q.divisor)) (by rw [map_sub,map_sub];linarith),map_sub] at hr'
    intro h
    rw [h] at hr
    linarith
  have hex : ∃ f : X.F, IsSection D ⊤ 1 f ∧ ¬ IsSection (D-Q.divisor) ⊤ 1 f := by
    by_contra! h
    apply hne
    have hs : {t : X.F | IsSection D ⊤ 1 t} =
        {t : X.F | IsSection (D-Q.divisor) ⊤ 1 t} := by
      ext t
      refine ⟨h t,fun ht => ?_⟩
      by_cases ht' : t = 0
      · exact Or.inl ht'
      refine (unroundedSectionTest _ _ _ _ ht').mpr fun R _ => ?_
      have hu := (unroundedSectionTest _ _ _ _ ht').mp ht R trivial
      have hv : 0 ≤ Q.divisor R := by simp [Prime.divisor,Finsupp.single_apply];split <;> simp
      rw [Finsupp.sub_apply,Nat.cast_one,one_mul] at hu
      rw [Nat.cast_one,one_mul]
      linarith
    rw [hZero,hZero,hs]
  obtain ⟨f,hf,hf'⟩ := hex
  have h0 : f ≠ 0 := fun hz => hf' (Or.inl hz)
  have hv (R : Prime X) : 0 ≤ (ord R f : ℝ) + D R := by
    simpa using (unroundedSectionTest _ _ _ _ h0).mp hf R trivial
  have he : (ord Q f : ℝ) + D Q = 0 := by
    by_contra hne
    apply hf'
    refine (unroundedSectionTest _ _ _ _ h0).mpr fun R _ => ?_
    by_cases h : Q = R
    · subst R
      obtain ⟨a,ha⟩ := hi Q
      have hh := lt_of_le_of_ne (hv Q) (Ne.symm hne)
      rw [ha,← Int.cast_add] at hh
      have hpos : 1 ≤ ord Q f + a := Int.add_one_le_iff.mpr (by exact_mod_cast hh)
      have : (1:ℝ) ≤ (ord Q f : ℝ) + a := by exact_mod_cast hpos
      simp only [Finsupp.sub_apply,Nat.cast_one,one_mul,Prime.divisor,Finsupp.single_eq_same,ha]
      linarith
    simpa [Prime.divisor,Finsupp.single_apply,h] using hv R
  refine ⟨m,f,Nat.succ_pos _,h0,fun R hR => ?_,fun R hR => ?_,?_⟩
  · have h := hv R
    simp [D,Prime.divisor,Finsupp.single_apply,Ne.symm hR,hA] at h
    split at h <;> exact_mod_cast (show (0:ℝ) ≤ ord R f by linarith)
  · have hne : P ≠ R := fun h => hP (h.symm ▸ hR)
    have h := hv R
    simp [D,Prime.divisor,Finsupp.single_apply,hne,hA,hR] at h
    exact_mod_cast (show (0:ℝ) < ord R f by linarith)
  · by_cases h : Q = P
    · subst Q
      simp [D,Prime.divisor,Finsupp.single_apply,hA,hP,nsmul_eq_mul] at he
      rw [if_pos rfl]
      exact_mod_cast eq_neg_of_add_eq_zero_left he
    simp [D,Prime.divisor,Finsupp.single_apply,Ne.symm h,hA,hQ] at he
    simp [h,he]

include hd in
private theorem coheight (x : X.S) (h : x ≠ genericPoint X.S) : Order.coheight x = 1 := by
  have hle : (Order.coheight x : WithBot ℕ∞) ≤ 1 := by
    rw [← hd,topologicalKrullDim,
      Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X.S))]
    exact Order.coheight_le_krullDim _
  refine le_antisymm (by exact_mod_cast hle) (Order.one_le_iff_ne_zero.mpr ?_)
  intro he
  have hm := Order.coheight_eq_zero.mp he
  exact h (((Scheme.le_iff_specializes.mp (hm
    (Scheme.le_iff_specializes.mpr (genericPoint_specializes x)))).antisymm
      (genericPoint_specializes x)).eq)

include hd hcl in
private theorem complement_finite (V : X.S.Opens) [Nonempty V] :
    {Q : Prime X | Q.val ∉ V}.Finite := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  obtain ⟨x,hx⟩ := Classical.arbitrary V
  have hg : genericPoint X.S ∈ V := (genericPoint_specializes x).mem_open V.isOpen hx
  obtain ⟨T,hT,hc,hir,hcov⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible V.isOpen.isClosed_compl
  have ht (s : Set X.S) (hs : s ∈ T) : s.Finite := by
    let y := (hir s hs).genericPoint
    have hy : IsGenericPoint y s := (hir s hs).isGenericPoint_genericPoint (hc s hs)
    have hn : y ≠ genericPoint X.S := by
      have hm : y ∈ (V : Set X.S)ᶜ := by rw [hcov];exact Set.mem_sUnion.mpr ⟨s,hs,hy.mem⟩
      exact fun he => hm (he.symm ▸ hg)
    have hcy : IsClosed ({y} : Set X.S) := hcl ⟨y,coheight hd y hn⟩
    exact (Set.finite_singleton y).subset (fun z hz => (hy.specializes hz).mem_closed hcy rfl)
  have hu : ((V : Set X.S)ᶜ).Finite := by rw [hcov];exact hT.sUnion ht
  exact hu.preimage Subtype.val_injective.injOn

include hx hp hd hcl hrr in
private theorem principal_affine {U : X.S.Opens} [Nonempty U]
    (P : Prime X) (hP : P.val ∉ U) (x : X.S) :
    ∃ t : Γ(X.S,U), IsAffineOpen (X.S.basicOpen t) ∧
      X.S.germToFunctionField U t ≠ 0 ∧ ∃ a : X.S.presheaf.stalk x,
        algebraMap _ X.S.functionField a = (X.S.germToFunctionField U t)⁻¹ := by
  obtain ⟨u,hu⟩ := Classical.arbitrary U
  let y := if x ∈ U then x else u
  have hy : y ∈ U := by unfold y;split <;> assumption
  obtain ⟨V,ha,hyV,hVU⟩ := exists_isAffineOpen_mem_and_subset hy
  have : Nonempty V := ⟨⟨_,hyV⟩⟩
  let T := (complement_finite hd hcl V).toFinset.filter (fun Q => Q.val ∈ U)
  have hT (Q) : Q ∈ T ↔ Q.val ∉ V ∧ Q.val ∈ U := by simp [T]
  have ht : P ∉ T := fun h => hP ((hT _).mp h).2
  have hq : ∃ Q : Prime X, Q ∉ T ∧ (x ≠ genericPoint X.S → Q.val = x) := by
    by_cases hg : x = genericPoint X.S
    · exact ⟨P,ht,fun h => (h hg).elim⟩
    refine ⟨⟨x,coheight hd x hg⟩,fun h => ?_,fun _ => rfl⟩
    obtain ⟨h₁,h₂⟩ := (hT _).mp h
    exact h₁ (by simpa [y,show x ∈ U from h₂] using hyV)
  obtain ⟨Q,hQ,hQx⟩ := hq
  obtain ⟨m,f,_,hf,hr,hz,he⟩ := prescribe hx hp hcl hrr P Q T ht hQ
  obtain ⟨t,ht',_⟩ := regularInCodimensionOne hx U f fun R hR =>
    hr R (fun h => hP (h ▸ hR))
  have hbasic : X.S.basicOpen t ≤ V := by
    intro p hp
    obtain ⟨hp',hv⟩ := (X.S.mem_basicOpen'' t p).mp hp
    by_contra hn
    have hpg : p ≠ genericPoint X.S := fun h => hn (h.symm ▸
      (genericPoint_specializes y).mem_open V.isOpen hyV)
    let R : Prime X := ⟨p,coheight hd p hpg⟩
    have hzero := Scheme.ord_algebraMap_eq_zero_of_isUnit hv
    rw [X.S.algebraMap_germ_eq_germToFunctionField hp',ht'] at hzero
    exact (hz R ((hT _).mpr ⟨hn,hp'⟩)).ne hzero.symm
  have ha' := ha.basicOpen (X.S.presheaf.map (homOfLE hVU).op t)
  have heq : X.S.basicOpen (X.S.presheaf.map (homOfLE hVU).op t) = V ⊓ X.S.basicOpen t :=
    X.S.basicOpen_res t (homOfLE hVU).op
  rw [heq,inf_eq_right.mpr hbasic] at ha'
  refine ⟨t,ha',by rw [ht'];exact hf,?_⟩
  rw [ht']
  by_cases hg : x = genericPoint X.S
  · subst x
    refine ⟨f⁻¹,?_⟩
    change X.S.presheaf.stalkSpecializes (specializes_refl _) _ = _
    rw [TopCat.Presheaf.stalkSpecializes_refl];rfl
  rw [← hQx hg]
  have := primeStalkDVR hx Q
  apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
  rw [Scheme.ord_inv]
  change 0 ≤ -ord Q f
  split at he <;> omega

include hx hp hd hcl hrr in
theorem affine_open {U : X.S.Opens} [Nonempty U] (P : Prime X) (hP : P.val ∉ U) :
    IsAffineOpen U := by
  choose t ht hn hi using principal_affine hx hp hd hcl hrr P hP
  apply isAffineOpen_of_isAffineOpen_basicOpen U (Set.range t)
  · let g := (X.S.germToFunctionField U).hom
    let e := RingEquiv.ofLeftInverse (f := g)
      (Function.leftInverse_invFun (X.S.germToFunctionField_injective U))
    let I := Ideal.span (Set.range t)
    by_contra hz
    have hne : I.comap e.symm.toRingHom ≠ ⊤ :=
      fun h => hz (Ideal.comap_eq_top_iff.mp h)
    obtain ⟨W,hA,hW⟩ := Ideal.image_subset_nonunits_valuationSubring (I.comap e.symm.toRingHom) hne
    have hk (c : k) : algebraMap k X.F c ∈ W := hA ((regularRing X U).algebraMap_mem c)
    obtain ⟨x,hx'⟩ := BB.valuationCenter hp W hk
    obtain ⟨r,hr⟩ := hi x
    have hnu : g (t x) ∈ W.nonunits := by
      refine hW ⟨e (t x),?_,rfl⟩
      change e.symm (e (t x)) ∈ I
      rw [RingEquiv.symm_apply_apply]
      exact Ideal.subset_span (Set.mem_range_self x)
    have hi := hx' r
    rw [hr] at hi
    exact (W.inv_mem_nonunits_iff.mp (by rw [inv_inv];exact hnu)).elim
      (inv_ne_zero (hn x)) (fun h => h hi)
  · rintro _ ⟨x,rfl⟩
    exact ht x

include hx hp hd hcl hrr in
theorem pole_projection (P : Prime X) :
    ∃ (H : Divisor X) (V : Rational.Atlas X 2) (a : Fin 2 → X.F),
      (∀ i, BB.Chart H (a i) (V.U i)) ∧ ∀ Q : Prime X, Q.val ∈ V.U 0 ↔ Q ≠ P := by
  obtain ⟨m,t,hm,ht,hreg,_,hto⟩ := prescribe hx hp hcl hrr P P ∅ (by simp) (by simp)
  rw [if_pos rfl] at hto
  let H := m • P.divisor
  have hHP : H P = (m:ℝ) := by simp [H,Prime.divisor,nsmul_eq_mul]
  have hHQ (Q : Prime X) (hq : Q ≠ P) : H Q = 0 := by
    simp [H,Prime.divisor,Finsupp.single_apply,Ne.symm hq]
  have hU : IsOpen ({P.val} : Set X.S)ᶜ := (hcl P).isOpen_compl
  let U : X.S.Opens := ⟨_,hU⟩
  have hPU : P.val ∉ U := fun h => h rfl
  have he (Q : Prime X) : Q.val ∈ U ↔ Q ≠ P := by
    change Q.val ≠ P.val ↔ Q ≠ P
    exact Subtype.val_injective.ne_iff
  have hne : Nonempty U := by
    refine ⟨⟨genericPoint X.S,fun h => ?_⟩⟩
    have hq := P.property
    rw [← (show genericPoint X.S = P.val from h),show Order.coheight (genericPoint X.S) = 0
      from Order.coheight_top _] at hq
    exact zero_ne_one hq
  have hu : BB.Chart H 1 U := by
    refine ⟨one_ne_zero,Or.inr fun Q _ => ?_,affine_open hx hp hd hcl hrr P hPU,fun y => ?_⟩
    · by_cases h : Q = P
      · simp [h,hHP,ord]
      · simp [hHQ Q h,ord]
    · refine ⟨fun h => ⟨one_ne_zero,U,h,fun Q hQ => by simp [ord,hHQ Q ((he _).mp hQ)]⟩,?_⟩
      rintro ⟨_,V,hV,h⟩ he'
      have hz := h P ((show y = P.val from he') ▸ hV)
      simp [ord,hHP,hm.ne'] at hz
  obtain ⟨G,hG,_⟩ := principalExists t ht
  have h0 : (G+H) P = 0 := by rw [Finsupp.add_apply,hG.2,hto,hHP];simp
  have hpos : 0 < weighted X (G+H) := by
    rw [map_add,weighted_linear hx hrr hG,zero_add,map_nsmul,nsmul_eq_mul]
    exact mul_pos (by exact_mod_cast hm) (point_positive hp hcl P)
  have hn : ∃ Q, (G+H) Q ≠ 0 := by
    by_contra! h
    have he : G+H = 0 := Finsupp.ext h
    rw [he,map_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨Q,hQ⟩ := hn
  let W := genOpen H t
  have hQW : Q.val ∉ W := by
    rintro ⟨_,B,hB,h⟩
    exact hQ (by rw [Finsupp.add_apply,hG.2];simpa using h Q hB)
  have hPW : P.val ∈ W := by
    let L := ⋃ Q ∈ (G+H).support, ({Q.val} : Set X.S)
    have hL : IsClosed L := isClosed_biUnion_finset fun Q _ => hcl Q
    refine ⟨ht,⟨_,hL.isOpen_compl⟩,?_,fun Q hQ => ?_⟩
    · intro hp
      obtain ⟨Q,hq,he⟩ := Set.mem_iUnion₂.mp hp
      exact Finsupp.mem_support_iff.mp hq ((Subtype.ext (show P.val = Q.val from he)) ▸ h0)
    · have hz := Finsupp.notMem_support_iff.mp
        (show Q ∉ (G+H).support from fun h => hQ (Set.mem_iUnion₂.mpr ⟨Q,h,rfl⟩))
      rw [Finsupp.add_apply,hG.2] at hz
      simpa using hz
  have hw : Nonempty W := ⟨⟨_,hPW⟩⟩
  have hW : BB.Chart H t W := by
    refine ⟨ht,Or.inr fun R _ => ?_,affine_open hx hp hd hcl hrr Q hQW,fun _ => Iff.rfl⟩
    by_cases hr : R = P
    · simp [hr,hHP,hto]
    simpa [hHQ R hr] using hreg R hr
  let V : Rational.Atlas X 2 :=
    ⟨![U,W],by intro i;fin_cases i;exact hu.2.2.1;exact hW.2.2.1,
      by intro i;fin_cases i;exact hne;exact hw,fun x => by
        by_cases h : x = P.val
        · subst x;exact ⟨1,hPW⟩
        exact ⟨0,h⟩⟩
  refine ⟨H,V,![1,t],fun i => ?_,he⟩
  fin_cases i
  · exact hu
  · exact hW

end BCHM.Foundations.Localization
end

/-!
# Reducing an inseparable finite projection to a separable one

Replace one coordinate at a time by a high power or its difference with
a separating coordinate. The coefficient pairing transports the entire
complementary lattice up to a single rational multiplier at each step.
-/

@[expose] public noncomputable section
open Algebra Polynomial KaehlerDifferential
open scoped Classical
namespace BCHM.Foundations.Projection
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {n : ℕ}

private theorem step_volume {v : Fin n → F} (i : Fin n) (b : F) (h : volume k v ≠ 0) :
    volume k (Function.update v i b) ≠ 0 ∨ volume k (Function.update v i (b-v i)) ≠ 0 := by
  by_cases hv : volume k (Function.update v i b) = 0
  · right
    intro h'
    have he := volume_add (k := k) v i (b-v i) (v i)
    rw [sub_add_cancel,Function.update_eq_self,h',zero_add,hv] at he
    exact h he.symm
  exact Or.inl hv

abbrev coordinateField (k : Type u) [Field k] [Algebra k F] (x : Fin n → F) :=
  IntermediateField.adjoin k (Set.range x)

theorem separable_replacement (A : Subalgebra k F)
    (hdata : ∀ x : Fin n → F, FiniteSystem A x →
      AlgebraicIndependent k x ∧ Module.Finite (coordinateField k x) F)
    (x y : Fin n → F) (hx : FiniteSystem A x) (hy : ∀ i, y i ∈ A)
    (hv : volume k y ≠ 0)
    (φ : F →ₗ[coordinateField k x] coordinateField k x) (hφ : φ 1 ≠ 0)
    (s : Finset (Fin n)) :
    ∃ (w : Fin n → F) (ψ : F →ₗ[coordinateField k w] coordinateField k w) (b : F),
      FiniteSystem A w ∧ ψ 1 ≠ 0 ∧ b ≠ 0 ∧
      (∀ z, CoordinateTest A x φ (b*z) ↔ CoordinateTest A w ψ z) ∧
      volume k (s.piecewise w y) ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x,φ,1,hx,hφ,one_ne_zero,by simp,by simpa using hv⟩
  | insert i s hi ih =>
    obtain ⟨w,ψ,b,hw,hψ,hb,he,hw'⟩ := ih
    let v := s.piecewise w y
    obtain ⟨m,hm⟩ := switch_integral w i (hw.integral _ (hy i))
    obtain ⟨l,hl⟩ := switch_integral w i (hw.integral 0 (zero_mem _))
    let N := m+l+1
    have h : ∃ q ∈ A,
        IsIntegral (Algebra.adjoin k (Set.range (Function.update w i q))) (w i) ∧
        volume k (Function.update v i q) ≠ 0 := by
      have hvi : v i = y i := by simp [v,hi]
      rcases step_volume i (w i ^ N) hw' with h|h
      · exact ⟨_,pow_mem (hw.mem i) N,by
          have hi := hl N (by unfold N;omega)
          rw [sub_zero] at hi
          exact hi,h⟩
      · rw [show s.piecewise w y i = y i from hvi] at h
        exact ⟨_,sub_mem (pow_mem (hw.mem i) N) (hy i),hm N (by unfold N;omega),h⟩
    obtain ⟨q,hq,hint,hvol⟩ := h
    let w' := Function.update w i q
    have hw'' := hw.update i hq hint
    obtain ⟨hw₁,hw₂⟩ := hdata w hw
    obtain ⟨hw₃,hw₄⟩ := hdata w' hw''
    obtain ⟨ψ',hψ'⟩ := Module.Projective.exists_dual_ne_zero (coordinateField k w')
      (one_ne_zero (α := F))
    obtain ⟨c,hc,hc'⟩ := pair_update w i q A hw₁ hw₃ hw.mem hq (hw.integral q hq) hint ψ hψ ψ' hψ'
    refine ⟨w',ψ',b*c,hw'',hψ',mul_ne_zero hb hc,fun z => ?_,?_⟩
    · rw [mul_assoc,he];exact hc' z
    · have eq : (insert i s).piecewise w' y = Function.update v i q := by
        funext j
        by_cases h : j = i <;> simp [v,w',Finset.piecewise,h]
      rwa [eq]

theorem reduction_to_trace [Module.Finite F (KaehlerDifferential k F)]
    (hd : Module.finrank F (KaehlerDifferential k F) = n)
    (A : Subalgebra k F)
    (hdata : ∀ x : Fin n → F, FiniteSystem A x →
      AlgebraicIndependent k x ∧ Module.Finite (coordinateField k x) F)
    (x y : Fin n → F) (hx : FiniteSystem A x) (hy : ∀ i, y i ∈ A)
    (hv : volume k y ≠ 0)
    (φ : F →ₗ[coordinateField k x] coordinateField k x) (hφ : φ 1 ≠ 0) :
    ∃ (w : Fin n → F) (b : F), FiniteSystem A w ∧ volume k w ≠ 0 ∧ b ≠ 0 ∧
      ∀ z, CoordinateTest A x φ (b*z) ↔ Test k w A z := by
  obtain ⟨w,ψ,b,hw,hψ,hb,he,hv'⟩ :=
    separable_replacement A hdata x y hx hy hv φ hφ Finset.univ
  have hw' : volume k w ≠ 0 := by simpa using hv'
  obtain ⟨_,hfin⟩ := hdata w hw
  let E := coordinateField k w
  have : Algebra.IsSeparable E F := volume_separable w hw' hd fun i =>
    ⟨⟨_,IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩,rfl⟩
  obtain ⟨c,hc⟩ := (pairing_bijective hψ).2 (Algebra.trace E F)
  have hc' : c ≠ 0 := fun h => Algebra.trace_ne_zero E F (hc.symm.trans
    (by rw [h,map_zero]))
  refine ⟨w,b*c,hw,hw',mul_ne_zero hb hc',fun z => ?_⟩
  rw [mul_assoc,he]
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  have h' : ψ (c * (z*a)) = Algebra.trace E F (z*a) := DFunLike.congr_fun hc _
  rw [mul_assoc,h']

end BCHM.Foundations.Projection
end

/-!
# Spreading a complementary lattice across a generic base field

Take a polynomial subring R of the base field. Clearing only elements of
R preserves the orders at the generic curve points. A finite algebra over
a localization then descends to a finite algebra over the polynomial
ring and its complementary module localizes along with it.
-/

@[expose] public noncomputable section
open Algebra
open scoped Classical
namespace BCHM.Foundations.Projection
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {n : ℕ}
  {R A B C : Subalgebra k F}

def Clears (R B : Subalgebra k F) (x : F) : Prop := ∃ d ∈ R, d ≠ 0 ∧ d*x ∈ B

theorem Clears.of_mem {x : F} (h : x ∈ B) : Clears R B x :=
  ⟨1,one_mem _,one_ne_zero,by rwa [one_mul]⟩

theorem Clears.add {x y : F} (hr : R ≤ B) (hx : Clears R B x) (hy : Clears R B y) :
    Clears R B (x+y) := by
  obtain ⟨a,ha,ha',hx⟩ := hx
  obtain ⟨b,hb,hb',hy⟩ := hy
  refine ⟨a*b,mul_mem ha hb,mul_ne_zero ha' hb',?_⟩
  rw [show (a*b)*(x+y) = b*(a*x)+a*(b*y) by ring]
  exact add_mem (mul_mem (hr hb) hx) (mul_mem (hr ha) hy)

theorem Clears.mul {x y : F} (hx : Clears R B x) (hy : Clears R B y) :
    Clears R B (x*y) := by
  obtain ⟨a,ha,ha',hx⟩ := hx
  obtain ⟨b,hb,hb',hy⟩ := hy
  refine ⟨a*b,mul_mem ha hb,mul_ne_zero ha' hb',?_⟩
  rw [mul_mul_mul_comm]
  exact mul_mem hx hy

theorem Clears.common {ι : Type*} [Finite ι] (hr : R ≤ B) {x : ι → F}
    (h : ∀ i, Clears R B (x i)) :
    ∃ d ∈ R, d ≠ 0 ∧ ∀ i, d * x i ∈ B := by
  let := Fintype.ofFinite ι
  choose c hc hc' hx using h
  refine ⟨∏ i, c i,prod_mem (fun i _ => hc i),Finset.prod_ne_zero_iff.mpr (fun i _ => hc' i),
    fun j => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),mul_assoc]
  exact mul_mem (prod_mem (fun i _ => hr (hc i))) (hx j)

def baseDenoms (R B : Subalgebra k F) : Submonoid B where
  carrier := {x | x.val ∈ R ∧ x.val ≠ 0}
  one_mem' := ⟨one_mem _,one_ne_zero⟩
  mul_mem' h h' := ⟨mul_mem h.1 h'.1,mul_ne_zero h.2 h'.2⟩

theorem clears_isLocalization (hr : R ≤ B) (hb : B ≤ C)
    (hi : ∀ d ∈ R, d ≠ 0 → d⁻¹ ∈ C) (hc : ∀ c ∈ C, Clears R B c) :
    letI : Algebra B C := (Subalgebra.inclusion hb).toAlgebra
    IsLocalization (baseDenoms R B) C := by
  let : Algebra B C := (Subalgebra.inclusion hb).toAlgebra
  rw [isLocalization_iff]
  refine ⟨fun d => ?_,fun x => ?_,fun {x y} h => ?_⟩
  · exact isUnit_iff_exists_inv.mpr
      ⟨⟨_,hi _ d.property.1 d.property.2⟩,Subtype.ext (mul_inv_cancel₀ d.property.2)⟩
  · obtain ⟨d,hd,hd',hx⟩ := hc _ x.property
    exact ⟨(⟨_,hx⟩,⟨⟨d,hr hd⟩,hd,hd'⟩),Subtype.ext (mul_comm _ _)⟩
  · exact ⟨1,by rw [show x = y from Subtype.ext (congrArg (fun t : C => t.val) h)]⟩

theorem clear_integral (hr : R ≤ B) (hb : B ≤ C)
    (hi : ∀ d ∈ R, d ≠ 0 → d⁻¹ ∈ C) (hc : ∀ c ∈ C, Clears R B c)
    {x : F} (hx : IsIntegral C x) :
    ∃ d ∈ R, d ≠ 0 ∧ IsIntegral B (d*x) := by
  let : Algebra B C := (Subalgebra.inclusion hb).toAlgebra
  have : IsScalarTower B C F := .of_algebraMap_eq' rfl
  have : IsLocalization (baseDenoms R B) C := clears_isLocalization hr hb hi hc
  obtain ⟨d,hd⟩ := hx.exists_multiple_integral_of_isLocalization (baseDenoms R B) x
  exact ⟨d.val.val,d.property.1,d.property.2,hd⟩

theorem clear_polynomial (u : Fin n → F) (x : F) :
    let R := Algebra.adjoin k (Set.range u)
    let B := Algebra.adjoin k (insert x (Set.range u))
    let E := IntermediateField.adjoin k (Set.range u)
    let C := (Algebra.adjoin E {x}).restrictScalars k
    R ≤ B ∧ B ≤ C ∧ (∀ d ∈ R, d ≠ 0 → d⁻¹ ∈ C) ∧ ∀ c ∈ C, Clears R B c := by
  let R := Algebra.adjoin k (Set.range u)
  let B := Algebra.adjoin k (insert x (Set.range u))
  let E := IntermediateField.adjoin k (Set.range u)
  let C := (Algebra.adjoin E {x}).restrictScalars k
  have hr : R ≤ B := Algebra.adjoin_mono (Set.subset_insert _ _)
  have hr' : R ≤ E.toSubalgebra := IntermediateField.algebra_adjoin_le_adjoin _ _
  refine ⟨hr,Algebra.adjoin_le ?_,fun d hd _ => ?_,fun c hc => ?_⟩
  · intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl|ht
    · exact Algebra.self_mem_adjoin_singleton _ _
    exact (Algebra.adjoin E {x}).algebraMap_mem
      (⟨t,IntermediateField.subset_adjoin _ _ ht⟩ : E)
  · exact (Algebra.adjoin E {x}).algebraMap_mem (⟨d⁻¹,inv_mem (hr' hd)⟩ : E)
  · change c ∈ Algebra.adjoin E {x} at hc
    induction hc using Algebra.adjoin_induction with
    | mem t ht =>
      obtain rfl : t = x := ht
      exact Clears.of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
    | algebraMap a =>
      by_cases h : a.val = 0
      · change Clears R B a.val
        rw [h];exact Clears.of_mem (zero_mem _)
      obtain ⟨p,hp,q,hq,he⟩ := IntermediateField.mem_adjoin_iff_div.mp a.property
      have hn : q ≠ 0 := fun hz => h (by rw [he,hz,div_zero])
      refine ⟨q,hq,hn,?_⟩
      change q*a.val ∈ B
      rw [he,mul_div_cancel₀ _ hn]
      exact hr hp
    | add _ _ _ _ h h' => exact h.add hr h'
    | mul _ _ _ _ h h' => exact h.mul h'

def FiniteSpan (A B : Subalgebra k F) : Prop :=
  ∃ (m : ℕ) (g : Fin m → F), (∀ i, g i ∈ A) ∧
    ∀ a ∈ A, a ∈ Submodule.span B (Set.range g)

theorem finiteSpan_of_finite (C : Subalgebra B F) [Module.Finite B C] :
    FiniteSpan (C.restrictScalars k) B := by
  obtain ⟨m,g,hg⟩ := Module.Finite.exists_fin (R := B) (M := C)
  refine ⟨m,fun i => (g i).val,fun i => (g i).property,fun a ha => ?_⟩
  have ht : (⟨a,ha⟩ : C) ∈ Submodule.span B (Set.range g) := by rw [hg];trivial
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp ht
  exact (Submodule.mem_span_range_iff_exists_fun B).mpr ⟨v,by
    have he := congrArg C.val.toLinearMap hv
    simp only [map_sum,map_smul] at he
    exact he⟩

theorem spread_algebra (hr : R ≤ B) (hb : B ≤ C)
    (hi : ∀ d ∈ R, d ≠ 0 → d⁻¹ ∈ C) (hc : ∀ c ∈ C, Clears R B c)
    (ha : C ≤ A) (hfin : FiniteSpan A C)
    (hint : ∀ a ∈ A, IsIntegral C a) :
    ∃ A₀ : Subalgebra k F, B ≤ A₀ ∧ A₀ ≤ A ∧ FiniteSpan A₀ B ∧
      (∀ a ∈ A₀, IsIntegral B a) ∧ ∀ a ∈ A, Clears R A₀ a := by
  obtain ⟨m,g,hg,hspan⟩ := hfin
  choose d hd hd' hy using fun i => clear_integral hr hb hi hc (hint _ (hg i))
  let y (i) := d i * g i
  let T := Algebra.adjoin B (Set.range y)
  have hf : Module.Finite B T := Algebra.finite_adjoin_of_finite_of_isIntegral
    (Set.finite_range y) (by rintro _ ⟨i,rfl⟩;exact hy i)
  let A₀ := T.restrictScalars k
  have hB : B ≤ A₀ := fun a h => T.algebraMap_mem (⟨a,h⟩ : B)
  have h₀ : A₀ ≤ A := by
    intro a ha'
    change a ∈ Algebra.adjoin B (Set.range y) at ha'
    induction ha' using Algebra.adjoin_induction with
    | mem a h => obtain ⟨i,rfl⟩ := h;exact mul_mem (ha (hb (hr (hd i)))) (hg i)
    | algebraMap c => exact ha (hb c.property)
    | add _ _ _ _ h h' => exact add_mem h h'
    | mul _ _ _ _ h h' => exact mul_mem h h'
  refine ⟨A₀,hB,h₀,finiteSpan_of_finite T,T.isIntegral_iff.mp inferInstance,
    fun a h => ?_⟩
  have hm := hspan a h
  clear h
  induction hm using Submodule.span_induction with
  | mem a h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨d i,hd i,hd' i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  | zero => exact Clears.of_mem (zero_mem _)
  | add _ _ _ _ h h' => exact h.add (hr.trans hB) h'
  | smul c a _ h =>
    obtain ⟨b,hb,hb',he⟩ := hc c c.property
    exact (show Clears R A₀ c.val from ⟨b,hb,hb',hB he⟩).mul h

variable {E : IntermediateField k F}

private theorem scale_pair (φ : F →ₗ[E] E) {z : F} (hz : z ∈ E) (a : F) :
    (φ (z*a)).val = z * (φ a).val :=
  congrArg Subtype.val (map_smul φ (⟨z,hz⟩ : E) a)

theorem spread_pair (hr : R ≤ B) (hb : B ≤ C) (he : B ≤ E.toSubalgebra)
    (hi : ∀ d ∈ R, d ≠ 0 → d⁻¹ ∈ C) (hc : ∀ c ∈ C, Clears R B c)
    {A₀ : Subalgebra k F} (hA : A₀ ≤ A) (hfin : FiniteSpan A₀ B)
    (ha : ∀ a ∈ A, Clears R A₀ a) (φ : F →ₗ[E] E) :
    (∀ z, PairTest A₀ B φ z → PairTest A C φ z) ∧
    ∀ z, PairTest A C φ z → ∃ d ∈ R, d ≠ 0 ∧ PairTest A₀ B φ (d*z) := by
  constructor
  · intro z hz a ha'
    obtain ⟨d,hd,hd',ht⟩ := ha a ha'
    have hh := hb (hz _ ht)
    rw [mul_left_comm,scale_pair φ (he (hr hd))] at hh
    simpa only [inv_mul_cancel_left₀ hd'] using mul_mem (hi d hd hd') hh
  · intro z hz
    obtain ⟨m,g,hg,hspan⟩ := hfin
    obtain ⟨d,hd,hd',ht⟩ := Clears.common hr fun i => hc _ (hz _ (hA (hg i)))
    refine ⟨d,hd,hd',fun a ha' => ?_⟩
    have h := hspan a ha'
    clear ha'
    induction h using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      rw [mul_assoc,scale_pair φ (he (hr hd))]
      exact ht i
    | zero => simp
    | add _ _ _ _ h h' =>
      rw [mul_add,map_add]
      exact add_mem h h'
    | smul c a _ h =>
      change (φ (d*z*(c.val*a))).val ∈ B
      rw [mul_left_comm,scale_pair φ (he c.property)]
      exact mul_mem c.property h

end BCHM.Foundations.Projection
end

/-!
# Complementary ideals and absolute canonical orders after localization

An arbitrary nonzero functional gives an absolute rational frame, including
when the original finite extension of rational function fields is inseparable.
Inverting a fixed set of base denominators preserves this common frame.
-/

@[expose] public noncomputable section
open AlgebraicGeometry KaehlerDifferential
open scoped Classical
namespace BCHM.Foundations.Projection
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [PerfectField k] {X : Variety k} {n : ℕ}
  {A R B C : Subalgebra k X.F} {P : Prime X}

def FrameMinimum {n : ℕ} (A : Subalgebra k X.F) (T : X.F → Prop)
    (ω : ⋀[X.F]^n (KaehlerDifferential k X.F)) : Prop :=
  ∀ P, LocalModel P A → ∃ m, Minimum T P m ∧ IsLeast (frameOrders P ω) m

theorem FrameMinimum.scale {T G : X.F → Prop} {ω : ⋀[X.F]^n (KaehlerDifferential k X.F)}
    (h : FrameMinimum A T ω) {b : X.F} (hb : b ≠ 0) (he : ∀ z, G z ↔ T (b*z)) :
    FrameMinimum A G (b • ω) := by
  intro P hP
  obtain ⟨m,hm,hf⟩ := h P hP
  exact ⟨_,hm.scale b hb he,frameLeast_smul P _ _ hb hf⟩

theorem minimum_of_finite (hx : IsNormal X.S) (hd : topologicalKrullDim X.S = n)
    (hP : LocalModel P A) {x : Fin n → X.F} (h : FiniteSystem A x)
    (φ : X.F →ₗ[coordinateField k x] coordinateField k x) (hφ : φ 1 ≠ 0) :
    ∃ ω : ⋀[X.F]^n (KaehlerDifferential k X.F), ω ≠ 0 ∧
      FrameMinimum A (CoordinateTest A x φ) ω := by
  have : IsFractionRing A X.F := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨a,ha,b,hb,he⟩ := hP.field z
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,he⟩
  obtain ⟨s,hs⟩ := exists_nonzero_wedge (algebraMap A X.F)
    span_fraction_derivatives (X.topLine n hd)
  obtain ⟨hΩ,hD⟩ := X.differentialDimension
  obtain ⟨w,b,hw,hv,hb,he⟩ := reduction_to_trace
    (by exact_mod_cast hD.symm.trans hd) A (fun _ h => finite_projection_data hP hd h)
    x (fun j => (s j).val) h (fun j => (s j).property) hs φ hφ
  have hm : FrameMinimum A (Test k w A) (volume k w) :=
    fun Q hQ => test_frame_minimum hx hd Q hQ hw hv
  refine ⟨_,smul_ne_zero (inv_ne_zero hb) hv,hm.scale (inv_ne_zero hb) (fun z => ?_)⟩
  simpa only [mul_inv_cancel_left₀ hb] using he (b⁻¹*z)

theorem LocalModel.ord_zero (hx : IsNormal X.S) (hP : LocalModel P A)
    {a : X.F} (ha : a ∈ A) (ha' : a⁻¹ ∈ A) : ord P a = 0 := by
  have := primeStalkDVR hx P
  have h₁ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp (hP.regular _ ha)
  have h₂ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp (hP.regular _ ha')
  rw [Scheme.ord_inv] at h₂
  exact le_antisymm (neg_nonneg.mp h₂) h₁

theorem Minimum.localize {T G : X.F → Prop} {m : ℤ} (h : Minimum T P m)
    (he : ∀ z, T z → G z)
    (hr : ∀ z, G z → ∃ d : X.F, d ≠ 0 ∧ ord P d = 0 ∧ T (d*z)) : Minimum G P m := by
  obtain ⟨⟨z,hz,hz',rfl⟩,h⟩ := h
  refine ⟨⟨z,he z hz,hz',rfl⟩,fun t ht ht' => ?_⟩
  obtain ⟨d,hd,hd',ht⟩ := hr t ht
  have hle := h _ ht (mul_ne_zero hd ht')
  unfold ord at *
  rwa [Scheme.ord_mul hd ht',hd',zero_add] at hle

theorem minimum_of_spread (hx : IsNormal X.S) (hd : topologicalKrullDim X.S = n)
    (hP : LocalModel P A) (x : Fin n → X.F)
    (hr : R ≤ B) (hb : B ≤ C) (hx' : B = Algebra.adjoin k (Set.range x))
    (hi : ∀ d ∈ R, d ≠ 0 → d⁻¹ ∈ C) (hc : ∀ c ∈ C, Clears R B c)
    (ha : C ≤ A) (hfin : FiniteSpan A C)
    (hint : ∀ a ∈ A, _root_.IsIntegral C a)
    (φ : X.F →ₗ[coordinateField k x] coordinateField k x) (hφ : φ 1 ≠ 0) :
    ∃ ω : ⋀[X.F]^n (KaehlerDifferential k X.F), ω ≠ 0 ∧
      FrameMinimum A (PairTest A C φ) ω := by
  subst B
  obtain ⟨A₀,hB,h₀,hs,ht,hclear⟩ := spread_algebra hr hb hi hc ha hfin hint
  have hsh (Q : Prime X) (hQ : LocalModel Q A) : LocalModel Q A₀ :=
    hQ.shrink h₀ (hr.trans hB) (fun _ h h' => ha (hi _ h h')) hclear
  have fs : FiniteSystem A₀ x :=
    ⟨fun j => hB (Algebra.subset_adjoin (Set.mem_range_self j)),ht⟩
  obtain ⟨ω,hω,hm⟩ := minimum_of_finite hx hd (hsh P hP) fs φ hφ
  obtain ⟨he,he'⟩ := spread_pair hr hb (IntermediateField.algebra_adjoin_le_adjoin _ _)
    hi hc h₀ hs hclear φ
  refine ⟨ω,hω,fun Q hQ => ?_⟩
  obtain ⟨m,hl,hf⟩ := hm Q (hsh Q hQ)
  refine ⟨m,hl.localize he (fun z hz => ?_),hf⟩
  obtain ⟨d,hd,hd',hz⟩ := he' z hz
  exact ⟨d,hd',hQ.ord_zero hx (ha (hb (hr hd))) (ha (hi d hd hd')),hz⟩

end BCHM.Foundations.Projection
end

/-!
# Changing the field of coefficients in a generic projection

The finite projection of the generic curve has polynomial coefficient
ring over the full base field. We first remove a primitive generator of
the finite extension of the purely transcendental field of constants.
-/

@[expose] public noncomputable section
open Algebra
open scoped Classical nonZeroDivisors
namespace BCHM.Foundations.Projection

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]
  {A B C D : Subalgebra k F} {E L : IntermediateField k F}

theorem finiteSpan_iff (h : B ≤ A) :
    letI : Algebra B A := (Subalgebra.inclusion h).toAlgebra
    FiniteSpan A B ↔ Module.Finite B A := by
  letI : Algebra B A := (Subalgebra.inclusion h).toAlgebra
  constructor
  · rintro ⟨m,g,hg,hs⟩
    let f (i) : A := ⟨_,hg i⟩
    refine ⟨Submodule.fg_iff_exists_fin_generating_family.mpr ⟨m,f,top_unique fun a _ => ?_⟩⟩
    obtain ⟨c,he⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp (hs _ a.property)
    refine (Submodule.mem_span_range_iff_exists_fun B).mpr ⟨c,Subtype.ext ?_⟩
    change A.val (∑ i, c i • f i) = _
    rw [map_sum]
    exact he
  · intro hf
    obtain ⟨m,g,hg⟩ := Module.Finite.exists_fin (R := B) (M := A)
    refine ⟨m,fun i => (g i).val,fun i => (g i).property,fun a ha => ?_⟩
    have ht : (⟨a,ha⟩ : A) ∈ Submodule.span B (Set.range g) := by rw [hg];trivial
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp ht
    refine (Submodule.mem_span_range_iff_exists_fun B).mpr ⟨c,?_⟩
    have hh := congrArg A.val hc
    rw [map_sum] at hh
    exact hh

theorem FiniteSpan.trans (hc : C ≤ A) (hb : B ≤ C) (h : FiniteSpan A C) (h' : FiniteSpan C B) :
    FiniteSpan A B := by
  letI : Algebra B C := (Subalgebra.inclusion hb).toAlgebra
  letI : Algebra C A := (Subalgebra.inclusion hc).toAlgebra
  letI : Algebra B A := (Subalgebra.inclusion (hb.trans hc)).toAlgebra
  have : IsScalarTower B C A := .of_algebraMap_eq' rfl
  have : Module.Finite B C := (finiteSpan_iff hb).mp h'
  have : Module.Finite C A := (finiteSpan_iff hc).mp h
  exact (finiteSpan_iff (hb.trans hc)).mpr (Module.Finite.trans C A)

theorem FiniteSpan.integral (hb : B ≤ A) (h : FiniteSpan A B) {a : F} (ha : a ∈ A) :
    IsIntegral B a := by
  letI : Algebra B A := (Subalgebra.inclusion hb).toAlgebra
  have : Module.Finite B A := (finiteSpan_iff hb).mp h
  have : IsScalarTower B A F := .of_algebraMap_eq' rfl
  exact (Algebra.IsIntegral.isIntegral (R := B) (⟨a,ha⟩ : A)).map (IsScalarTower.toAlgHom B A F)

theorem remove_generator (hc : C ≤ E.toSubalgebra) (hl : E ≤ L)
    (hf : ∀ z ∈ E, ∃ a ∈ C, ∃ b ∈ C, z = a/b)
    (hf' : ∀ z ∈ L, ∃ a ∈ D, ∃ b ∈ D, z = a/b)
    (hd : D ≤ A) (hd' : D ≤ L.toSubalgebra) {y : F} (hy : IsIntegral C y)
    (hg : D = (Algebra.adjoin C {y}).restrictScalars k)
    [IsIntegrallyClosed C] [Module.Finite E F]
    (φ : F →ₗ[E] E) (hφ : φ 1 ≠ 0) (ψ : F →ₗ[L] L) (hψ : ψ 1 ≠ 0) :
    ∃ b : F, b ≠ 0 ∧ ∀ z, PairTest A C φ (b*z) ↔ PairTest A D ψ z := by
  letI : Algebra C E := (Subalgebra.inclusion hc).toAlgebra
  have : FaithfulSMul C E := Subalgebra.inclusion.faithfulSMul hc
  have : IsFractionRing C E := by
    apply IsFractionRing.of_field
    rintro ⟨z,hz⟩
    obtain ⟨a,ha,b,hb,he⟩ := hf z hz
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,Subtype.ext he⟩
  letI : Algebra E L := (IntermediateField.inclusion hl).toAlgebra
  letI : Algebra C L := ((algebraMap E L).comp (algebraMap C E)).toAlgebra
  have : IsScalarTower C E L := .of_algebraMap_eq' rfl
  have : IsScalarTower C L F := .of_algebraMap_eq' rfl
  have : IsScalarTower E L F := .of_algebraMap_eq' rfl
  have : Module.Finite L F := Module.Finite.of_restrictScalars_finite E L F
  subst D
  have hgen (a : F) (ha : a ∈ Algebra.adjoin C {y}) : a ∈ IntermediateField.adjoin E {y} := by
    induction ha using Algebra.adjoin_induction with
    | mem t ht => exact IntermediateField.subset_adjoin _ _ ht
    | algebraMap c => exact (IntermediateField.adjoin E {y}).algebraMap_mem (algebraMap C E c)
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | mul _ _ _ _ ha hb => exact mul_mem ha hb
  have hgen' (t : L) : algebraMap L F t ∈ Algebra.adjoin E {y} := by
    rw [← IntermediateField.adjoin_toSubalgebra]
    change t.val ∈ IntermediateField.adjoin E {y}
    obtain ⟨a,ha,b,hb,he⟩ := hf' _ t.property
    rw [he]
    exact div_mem (hgen a ha) (hgen b hb)
  have hyl : y ∈ L := hd' (Algebra.self_mem_adjoin_singleton _ _)
  obtain ⟨b,hb,he⟩ := coefficient_test_subfield (B := C) (E := E) (A := A)
    L y hy ⟨⟨y,hyl⟩,rfl⟩ hgen' (fun _ h _ h' => mul_mem (hd h) h') φ hφ ψ hψ
  have hr (v : E) : v ∈ (algebraMap C E).range ↔ v.val ∈ C :=
    ⟨fun ⟨b,h⟩ => by rw [← h];exact b.property,fun h => ⟨⟨_,h⟩,Subtype.ext rfl⟩⟩
  refine ⟨b,hb,fun z => ?_⟩
  specialize he z
  simp only [hr] at he
  exact he

end

open AlgebraicGeometry KaehlerDifferential
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [PerfectField k] {X : Variety k} {n : ℕ}
  {A R B C D : Subalgebra k X.F} {P : Prime X}

theorem minimum_of_generator (hx : IsNormal X.S) (hd : topologicalKrullDim X.S = n)
    (hP : LocalModel P A) (x : Fin n → X.F)
    (hr : R ≤ B) (hb : B ≤ C) (hx' : B = Algebra.adjoin k (Set.range x))
    (hi : ∀ d ∈ R, d ≠ 0 → d⁻¹ ∈ C) (hc : ∀ c ∈ C, Clears R B c)
    (ha : D ≤ A) (hfin : FiniteSpan A D)
    {y : X.F} (hy : _root_.IsIntegral C y)
    (hg : D = (Algebra.adjoin C {y}).restrictScalars k)
    {L : IntermediateField k X.F} (hl : D ≤ L.toSubalgebra)
    (hf : ∀ z ∈ L, ∃ a ∈ D, ∃ b ∈ D, z = a/b)
    (ψ : X.F →ₗ[L] L) (hψ : ψ 1 ≠ 0) :
    ∃ ω : ⋀[X.F]^n (KaehlerDifferential k X.F), ω ≠ 0 ∧
      FrameMinimum A (PairTest A D ψ) ω := by
  have hCD : C ≤ D := by
    rw [hg]
    exact fun c h => (Algebra.adjoin C {y}).algebraMap_mem (⟨c,h⟩ : C)
  have : Module.Finite C (Algebra.adjoin C {y}) :=
    Algebra.finite_adjoin_simple_of_isIntegral hy
  have hDC : FiniteSpan D C := by rw [hg];exact finiteSpan_of_finite _
  have hA := FiniteSpan.trans ha hCD hfin hDC
  have hAC := hCD.trans ha
  subst B
  let B := Algebra.adjoin k (Set.range x)
  let E := coordinateField k x
  obtain ⟨A₀,hB,h₀,_,ht,hclear⟩ :=
    spread_algebra hr hb hi hc hAC hA (fun _ h => hA.integral hAC h)
  have h₀' := hP.shrink h₀ (hr.trans hB) (fun _ h h' => hAC (hi _ h h')) hclear
  have fs : FiniteSystem A₀ x :=
    ⟨fun j => hB (Algebra.subset_adjoin (Set.mem_range_self j)),ht⟩
  obtain ⟨hxi,hxf⟩ := finite_projection_data h₀' hd fs
  have hBE : B ≤ E.toSubalgebra := IntermediateField.algebra_adjoin_le_adjoin _ _
  have hCE : C ≤ E.toSubalgebra := by
    intro c h
    obtain ⟨d,hd,hd',hdc⟩ := hc c h
    have h' : (d*c)/d ∈ E := div_mem (hBE hdc) (hBE (hr hd))
    rwa [mul_div_cancel_left₀ _ hd'] at h'
  have hEL : E ≤ L := by
    apply IntermediateField.adjoin_le_iff.mpr
    exact fun _ h => hl (hCD (hb (Algebra.subset_adjoin h)))
  have : IsIntegrallyClosed B := adjoin_closed x hxi
  letI : Algebra B C := (Subalgebra.inclusion hb).toAlgebra
  have : IsLocalization (baseDenoms R B) C := clears_isLocalization hr hb hi hc
  have : IsIntegrallyClosed C := isIntegrallyClosed_of_isLocalization C (baseDenoms R B)
    (fun d h => mem_nonZeroDivisors_iff_ne_zero.mpr fun e => h.2 (congrArg Subtype.val e))
  have hfrac (t : X.F) (ht : t ∈ E) : ∃ a ∈ C, ∃ b ∈ C, t = a/b := by
    obtain ⟨a,ha,b,hb',he⟩ := IntermediateField.mem_adjoin_iff_div.mp ht
    exact ⟨a,hb ha,b,hb hb',he⟩
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero E (one_ne_zero (α := X.F))
  obtain ⟨b,hb',he⟩ := remove_generator hCE hEL hfrac hf ha hl hy hg φ hφ ψ hψ
  obtain ⟨ω,hω,hm⟩ := minimum_of_spread hx hd hP x hr hb rfl hi hc hAC hA
    (fun _ h => hA.integral hAC h) φ hφ
  exact ⟨_,smul_ne_zero hb' hω,hm.scale hb' (fun z => (he z).symm)⟩

end BCHM.Foundations.Projection
end

/-!
# Relative projections over a finitely generated field

A separating transcendence basis of the field of constants and a
primitive element turn a polynomial algebra over it into the extension
treated by the change of coefficients.
-/

@[expose] public noncomputable section
open Algebra
open scoped Classical
namespace BCHM.Foundations.Projection

section
variable {k K F : Type u} [Field k] [Field K] [Field F]
  [Algebra k K] [Algebra k F] [Algebra K F] [IsScalarTower k K F]

theorem base_generators [PerfectField k] [Algebra.EssFiniteType k K] :
    ∃ (u : Fin (Cardinal.toNat (Algebra.trdeg k K)) → F) (y : F),
      let E' := IntermediateField.adjoin k (Set.range u)
      (∀ i, u i ∈ (algebraMap K F).range) ∧ y ∈ (algebraMap K F).range ∧
      IsIntegral E' y ∧ ∀ a : K, algebraMap K F a ∈ Algebra.adjoin E' {y} := by
  obtain ⟨s,hs,hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  let L := IntermediateField.adjoin k (s : Set K)
  have : Algebra.IsAlgebraic L K := by
    convert! hs.isAlgebraic_field <;> simp [L]
  have : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp k L K
  have : Module.Finite L K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨w,hw⟩ := Field.exists_primitive_element L K
  have hw' (a : K) : a ∈ Algebra.adjoin L {w} := by
    rw [← IntermediateField.adjoin_toSubalgebra,hw]
    exact trivial
  let m := Cardinal.toNat (Algebra.trdeg k K)
  have hm : Fintype.card s = m := by
    unfold m
    rw [← hs.cardinalMk_eq_trdeg,Cardinal.mk_fintype,Cardinal.toNat_natCast]
  let e := Fintype.equivFinOfCardEq hm
  let u (i : Fin m) := algebraMap K F (e.symm i).val
  let E := IntermediateField.adjoin k (Set.range u)
  let g := IsScalarTower.toAlgHom k K F
  have hLE : L.map g ≤ E := by
    unfold L
    rw [IntermediateField.adjoin_map]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨e ⟨a,ha⟩,by simp [u,g]⟩
  let f : L →ₐ[k] F := g.comp L.val
  let q : L →ₐ[k] E := f.codRestrict E.toSubalgebra fun a => hLE ⟨_,a.property,rfl⟩
  let y := algebraMap K F w
  have hy : IsIntegral E y :=
    (Algebra.IsIntegral.isIntegral (R := L) w).map_of_comp_eq q.toRingHom (algebraMap K F) rfl
  refine ⟨u,y,fun i => ⟨_,rfl⟩,⟨w,rfl⟩,hy,fun a => ?_⟩
  have h := hw' a
  induction h using Algebra.adjoin_induction with
  | mem t ht =>
    obtain rfl : t = w := ht
    exact Algebra.self_mem_adjoin_singleton _ _
  | algebraMap c => exact (Algebra.adjoin E {y}).algebraMap_mem (q c)
  | add _ _ _ _ ha hb => rw [map_add];exact add_mem ha hb
  | mul _ _ _ _ ha hb => rw [map_mul];exact mul_mem ha hb

theorem constants_adjoin {n : ℕ} {u : Fin n → F} {y : F} (x : F)
    (hu : ∀ i, u i ∈ (algebraMap K F).range) (hy : y ∈ (algebraMap K F).range)
    (hi : IsIntegral (IntermediateField.adjoin k (Set.range u)) y)
    (hg : ∀ a : K, algebraMap K F a ∈ Algebra.adjoin
      (IntermediateField.adjoin k (Set.range u)) {y}) :
    let E := IntermediateField.adjoin k (Set.range u)
    let C := (Algebra.adjoin E {x}).restrictScalars k
    IsIntegral C y ∧ (Algebra.adjoin K {x}).restrictScalars k =
      (Algebra.adjoin C {y}).restrictScalars k := by
  let E := IntermediateField.adjoin k (Set.range u)
  let C := (Algebra.adjoin E {x}).restrictScalars k
  let D := (Algebra.adjoin K {x}).restrictScalars k
  let T := (Algebra.adjoin C {y}).restrictScalars k
  let f : E →ₐ[k] F := E.val
  let g : E →ₐ[k] C := f.codRestrict C fun a =>
    (Algebra.adjoin E {x}).algebraMap_mem a
  letI : Algebra E C := g.toAlgebra
  have : IsScalarTower E C F := .of_algebraMap_eq' rfl
  have hE (a : E) : a.val ∈ (algebraMap K F).range := by
    obtain ⟨a,h⟩ := a
    change a ∈ IntermediateField.adjoin k (Set.range u) at h
    change a ∈ (algebraMap K F).range
    clear hi hg
    induction h using IntermediateField.adjoin_induction with
    | mem t ht => obtain ⟨i,rfl⟩ := ht;exact hu i
    | algebraMap c => exact ⟨_,(IsScalarTower.algebraMap_apply k K F c).symm⟩
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | mul _ _ _ _ ha hb => exact mul_mem ha hb
    | inv t _ ht =>
      obtain ⟨z,rfl⟩ := ht
      exact ⟨z⁻¹,map_inv₀ _ _⟩
  have hCD : C ≤ D := by
    intro a ha
    change a ∈ Algebra.adjoin E {x} at ha
    induction ha using Algebra.adjoin_induction with
    | mem t ht => exact Algebra.subset_adjoin ht
    | algebraMap c =>
      obtain ⟨b,hb⟩ := hE c
      change c.val ∈ D
      rw [← hb]
      exact (Algebra.adjoin K {x}).algebraMap_mem b
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | mul _ _ _ _ ha hb => exact mul_mem ha hb
  have hCT : C ≤ T := fun a ha => (Algebra.adjoin C {y}).algebraMap_mem (⟨a,ha⟩ : C)
  have hET : (Algebra.adjoin E {y}).restrictScalars k ≤ T := by
    intro a ha
    change a ∈ Algebra.adjoin E {y} at ha
    induction ha using Algebra.adjoin_induction with
    | mem t ht => exact Algebra.subset_adjoin ht
    | algebraMap c => exact hCT (g c).property
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | mul _ _ _ _ ha hb => exact mul_mem ha hb
  refine ⟨hi.tower_top,le_antisymm ?_ ?_⟩
  · intro a ha
    change a ∈ Algebra.adjoin K {x} at ha
    induction ha using Algebra.adjoin_induction with
    | mem t ht => exact hCT (Algebra.subset_adjoin ht)
    | algebraMap c => exact hET (hg c)
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | mul _ _ _ _ ha hb => exact mul_mem ha hb
  · intro a ha
    change a ∈ Algebra.adjoin C {y} at ha
    induction ha using Algebra.adjoin_induction with
    | mem t ht =>
      obtain rfl : t = y := ht
      obtain ⟨c,hc⟩ := hy
      exact hc ▸ (Algebra.adjoin K {x}).algebraMap_mem c
    | algebraMap c => exact hCD c.property
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | mul _ _ _ _ ha hb => exact mul_mem ha hb

end

open AlgebraicGeometry KaehlerDifferential
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [PerfectField k] {X : Variety k}
  {A : Subalgebra k X.F} {P : Prime X}

theorem minimum_relative (hx : IsNormal X.S)
    {K : Type u} [Field K] [Algebra k K] [Algebra K X.F] [IsScalarTower k K X.F]
    [Algebra.EssFiniteType k K]
    (hd : topologicalKrullDim X.S = ((Cardinal.toNat (Algebra.trdeg k K) + 1 : ℕ) : WithBot ℕ∞))
    (hP : LocalModel P A) (x : X.F)
    (ha : (Algebra.adjoin K {x}).restrictScalars k ≤ A)
    (hfin : FiniteSpan A ((Algebra.adjoin K {x}).restrictScalars k))
    (ψ : X.F →ₗ[(IntermediateField.adjoin K {x}).restrictScalars k]
      (IntermediateField.adjoin K {x}).restrictScalars k) (hψ : ψ 1 ≠ 0) :
    ∃ ω : ⋀[X.F]^(Cardinal.toNat (Algebra.trdeg k K)+1) (KaehlerDifferential k X.F), ω ≠ 0 ∧
      FrameMinimum A (PairTest A ((Algebra.adjoin K {x}).restrictScalars k) ψ) ω := by
  let m := Cardinal.toNat (Algebra.trdeg k K)
  obtain ⟨u,y,hu,hy,hi,hg⟩ := base_generators (k := k) (K := K) (F := X.F)
  obtain ⟨hi',hg'⟩ := constants_adjoin x hu hy hi hg
  obtain ⟨hr,hb,hc,hclear⟩ := clear_polynomial (k := k) u x
  let v : Fin (m+1) → X.F := Fin.cons (α := fun _ => X.F) x u
  have hev : Set.range v = insert x (Set.range u) := by
    ext t
    constructor
    · rintro ⟨j,rfl⟩
      cases j using Fin.cases with
      | zero => exact Set.mem_insert _ _
      | succ i => exact Set.mem_insert_of_mem _ (Set.mem_range_self i)
    · rintro (rfl|⟨i,rfl⟩)
      · exact ⟨0,rfl⟩
      · exact ⟨i.succ,rfl⟩
  refine minimum_of_generator (L := (IntermediateField.adjoin K {x}).restrictScalars k) hx hd hP v hr hb (by rw [hev]) hc hclear ha hfin hi' hg'
    (fun _ h => IntermediateField.algebra_adjoin_le_adjoin K {x} h) ?_ ψ hψ
  exact fun _ h => IntermediateField.mem_adjoin_iff_div.mp h

end BCHM.Foundations.Projection
end

/-!
# On a chart of the ordinary generic curve

Transport regular functions, a basis of the finite module and the
coefficient pairing to the total function field. No separability of the
extension along the curve is required.
-/

@[expose] public noncomputable section
open AlgebraicGeometry Stacks.HProjective
open scoped Classical
namespace BCHM.Foundations.Projection
attribute [local instance] Variety.scalars
variable {k K F G : Type u} [Field k] [Field K] [Field F] [Field G]

section
variable [Algebra k K] [Algebra k G] [Algebra K F] [Algebra K G] [IsScalarTower k K G]
  {A B : Subalgebra K F}

def transport (k : Type u) [Field k] [Algebra k K] [Algebra k G] [IsScalarTower k K G]
    (e : F ≃ₐ[K] G) (A : Subalgebra K F) : Subalgebra k G :=
  (A.map e.toAlgHom).restrictScalars k

theorem mem_transport (e : F ≃ₐ[K] G) {z : F} :
    e z ∈ transport k e A ↔ z ∈ A := by
  constructor
  · rintro ⟨w,hw,he⟩
    exact e.injective he ▸ hw
  · exact fun h => ⟨_,h,rfl⟩

theorem transport_le (e : F ≃ₐ[K] G) (h : B ≤ A) : transport k e B ≤ transport k e A := by
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,h hw,rfl⟩

theorem transport_finite (e : F ≃ₐ[K] G) (h : FiniteSpan A B) :
    FiniteSpan (transport k e A) (transport k e B) := by
  obtain ⟨m,g,hg,hspan⟩ := h
  refine ⟨m,fun i => e (g i),fun i => (mem_transport e).mpr (hg i),?_⟩
  rintro _ ⟨a,ha,rfl⟩
  change e a ∈ _
  have hh := hspan _ ha
  clear ha
  induction hh using Submodule.span_induction with
  | mem z h => obtain ⟨i,rfl⟩ := h;exact Submodule.subset_span (Set.mem_range_self i)
  | zero => rw [map_zero];exact zero_mem _
  | add _ _ _ _ h h' => rw [map_add];exact add_mem h h'
  | smul b a _ h =>
    change e (b.val * a) ∈ _
    rw [map_mul]
    exact Submodule.smul_mem _ (⟨_,(mem_transport e).mpr b.property⟩ : transport k e B) h

theorem transport_linear (e : F ≃ₐ[K] G) {E : IntermediateField K F} {L : IntermediateField k G}
    (he : ∀ z, e z ∈ L ↔ z ∈ E) (φ : F →ₗ[E] E) (hφ : φ 1 ≠ 0) :
    ∃ ψ : G →ₗ[L] L, ψ 1 ≠ 0 ∧ ∀ z, (ψ (e z)).val = e (φ z).val := by
  let f (z : G) : L := ⟨_,(he _).mpr (φ (e.symm z)).property⟩
  have hf (z : G) : (f z).val = e (φ (e.symm z)).val := rfl
  let ψ : G →ₗ[L] L := {
    toFun := f
    map_add' := fun a b => Subtype.ext (by rw [hf,map_add,map_add];simp [hf])
    map_smul' := fun c a => by
      have h : e.symm c.val ∈ E := (he _).mp (by rw [e.apply_symm_apply];exact c.property)
      let d : E := ⟨_,h⟩
      apply Subtype.ext
      change (f (c.val*a)).val = c.val * (f a).val
      rw [hf,hf,map_mul,show e.symm c.val * e.symm a = d • e.symm a from rfl,map_smul]
      change e (e.symm c.val * (φ (e.symm a)).val) = _
      rw [map_mul,e.apply_symm_apply] }
  have h (z : F) : (ψ (e z)).val = e (φ z).val := by
    change (f _).val = _
    rw [hf,e.symm_apply_apply]
  refine ⟨ψ,fun h' => hφ (Subtype.ext (e.injective ?_)),h⟩
  rw [← h,map_one,h']
  exact (map_zero e).symm

end

variable {Y : Variety K} {M : Divisor Y} {V : Rational.Atlas Y 2}
  {a : Fin 2 → Y.F}

theorem finite_regular (h : ∀ i, BB.Chart M (a i) (V.U i)) (hx : IsNormal Y.S)
    (hp : IsHProjective Y.toSpec) (i : Fin 2) [Nonempty (V.U i)] :
    polynomial K a i ≤ regularRing Y (V.U i) ∧
    FiniteSpan (regularRing Y (V.U i)) (polynomial K a i) := by
  obtain ⟨f,hf,he⟩ := chart_finite V h hx hp i
  let B := polynomial K a i
  let A := Γ(Y.S,V.U i)
  letI := f.toAlgebra
  have : Module.Finite B A := hf
  let g := algebraMap A Y.F
  have hB : B ≤ regularRing Y (V.U i) :=
    fun b hb => ⟨f ⟨b,hb⟩,he _⟩
  obtain ⟨m,t,ht⟩ := Module.Finite.exists_fin (R := B) (M := A)
  refine ⟨hB,m,fun i => g (t i),fun i => ⟨t i,rfl⟩,?_⟩
  intro z hz
  obtain ⟨u,rfl⟩ := mem_regularRing.mp hz
  change g u ∈ _
  clear hz
  have hmem : u ∈ Submodule.span B (Set.range t) := by rw [ht];trivial
  induction hmem using Submodule.span_induction with
  | mem z hz => obtain ⟨j,rfl⟩ := hz;exact Submodule.subset_span (Set.mem_range_self j)
  | zero => rw [map_zero];exact zero_mem _
  | add _ _ _ _ ha hb => rw [map_add];exact add_mem ha hb
  | smul c u _ hu =>
    change g (f c * u) ∈ _
    rw [map_mul,show g (f c) = c.val from he c]
    exact Submodule.smul_mem _ c hu

variable [Algebra k K] [Algebra k G] [Algebra K G] [IsScalarTower k K G]

theorem transport_polynomial (e : Y.F ≃ₐ[K] G) (a : Fin 2 → Y.F) :
    transport k e (polynomial K a 0) =
      (Algebra.adjoin K {e (coordinate a 0 0)}).restrictScalars k := by
  unfold transport polynomial
  rw [AlgHom.map_adjoin]
  have he : e.toAlgHom '' Set.range (coordinate a 0) = {e (coordinate a 0 0)} := by
    ext t
    constructor
    · rintro ⟨u,⟨j,rfl⟩,rfl⟩
      rw [Subsingleton.elim j 0]
      exact rfl
    · rintro rfl
      exact ⟨_,Set.mem_range_self 0,rfl⟩
  rw [he]

theorem transport_projection (e : Y.F ≃ₐ[K] G)
    (hh : ∀ i, BB.Chart M (a i) (V.U i)) (hx : IsNormal Y.S)
    [Nonempty (V.U 0)] (φ : Y.F →ₗ[LaurentField K a] LaurentField K a) (hφ : φ 1 ≠ 0) :
    let x := e (coordinate a 0 0)
    let L := (IntermediateField.adjoin K {x}).restrictScalars k
    let A := transport k e (regularRing Y (V.U 0))
    let D := (Algebra.adjoin K {x}).restrictScalars k
    ∃ ψ : G →ₗ[L] L, ψ 1 ≠ 0 ∧ ∀ z, Admissible V a φ 0 z ↔ PairTest A D ψ (e z) := by
  let E := LaurentField K a
  let x := e (coordinate a 0 0)
  let L := (IntermediateField.adjoin K {x}).restrictScalars k
  have ha : ∀ i, a i ≠ 0 := fun i => (hh i).1
  have he (z : Y.F) : e z ∈ L ↔ z ∈ E := by
    have h' : e.toAlgHom '' Set.range (coordinate a 0) = {x} := by
      ext y
      constructor
      · rintro ⟨u,⟨j,rfl⟩,rfl⟩
        rw [Subsingleton.elim j 0]
        exact rfl
      · rintro rfl
        exact ⟨_,Set.mem_range_self 0,rfl⟩
    change e z ∈ IntermediateField.adjoin K {x} ↔ _
    unfold E
    rw [field_eq K ha 0,← h',← IntermediateField.adjoin_map]
    exact ⟨fun ⟨_,h,h'⟩ => e.injective h' ▸ h,fun h => ⟨_,h,rfl⟩⟩
  let c : E := ⟨Laurent a (twist 0),Laurent_in_field K _ _⟩
  have hc : c ≠ 0 := fun h => Laurent_ne ha _ (congrArg Subtype.val h)
  let φ' := c⁻¹ • φ
  have hφ' : φ' 1 ≠ 0 := smul_ne_zero (inv_ne_zero hc) hφ
  obtain ⟨ψ,hψ,ht⟩ := transport_linear e he φ' hφ'
  have ht' (u : Y.F) : (ψ (e u)).val = e ((φ u).val / c.val) := by
    rw [ht,div_eq_mul_inv,mul_comm];rfl
  refine ⟨ψ,hψ,fun z => ?_⟩
  rw [← transport_polynomial e]
  constructor
  · rintro hz _ ⟨w,hw,rfl⟩
    change (ψ (e z * e w)).val ∈ _
    rw [← map_mul,ht',mem_transport]
    exact hz w ((regular_iff_integer hx _).mpr hw)
  · intro hz w hw
    have h := hz (e w) ((mem_transport e).mpr ((regular_iff_integer hx _).mp hw))
    rw [← map_mul,ht',mem_transport] at h
    exact h

end BCHM.Foundations.Projection
end

/-!
# The generic curve inside the total function field

The stalk maps are isomorphisms. This identifies both the affine models
and the orders used for the minima of rational sections.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
namespace BCHM.Foundations.Localization
open Projection
attribute [local instance] Variety.scalars

variable {k K : Type u} [Field k] [Field K] {X U : Variety k} {Y : Variety K}

section
variable (i : Y.S ⟶ X.S) [IsDominant i] [IsPreimmersion i]

def primeImage (P : Prime Y) : Prime X :=
  ⟨i P.val,by rw [coheight_eq_of_isDominant_of_isPreimmersion i,P.property]⟩

theorem primeImage_injective : Function.Injective (primeImage (X := X) (Y := Y) i) := by
  exact fun _ _ h => Subtype.ext (i.isEmbedding.injective (congrArg Subtype.val h))

theorem order_preserved (P : Prime Y) (z : X.F) :
    ord P (dominantFunctionFieldMap i z) = ord (primeImage i P) z :=
  ord_dominantFunctionFieldMap_of_isPreimmersion i _ _

theorem pullMinimum {TY : Y.F → Prop} {TX : X.F → Prop} (P : Prime Y) {m : ℤ}
    (h : Minimum TX (primeImage i P) m)
    (ht : ∀ z, TX z ↔ TY (dominantFunctionFieldMap i z)) :
    Minimum TY P m := by
  let f := dominantFunctionFieldMap i
  obtain ⟨⟨z,hz,hz',rfl⟩,h⟩ := h
  refine ⟨⟨f z,(ht z).mp hz,(map_ne_zero_iff _ f.injective).mpr hz',order_preserved i P z⟩,
    fun t h₁ h₂ => ?_⟩
  obtain ⟨w,rfl⟩ := (functionFieldEquivOfIsDominantOfIsPreimmersion i).surjective t
  change ord _ _ ≤ ord P (dominantFunctionFieldMap i w)
  rw [order_preserved]
  exact h w ((ht w).mpr h₁) ((map_ne_zero_iff _ f.injective).mp h₂)

variable [Algebra k K] [Algebra K X.F] [IsScalarTower k K X.F]

theorem model_transport (P : Prime Y) {A : Subalgebra K Y.F}
    (e : Y.F ≃ₐ[K] X.F) (he : ∀ t, e (dominantFunctionFieldMap i t) = t)
    (h : LocalModel P A) : LocalModel (primeImage i P) (transport k e A) := by
  let S := Y.S.presheaf.stalk P.val
  let T := X.S.presheaf.stalk (i P.val)
  let φ := (i.stalkMap P.val).hom
  let g := algebraMap T X.F
  let j := algebraMap S Y.F
  have hj (t : T) : e (j (φ t)) = g t := by
    rw [← show dominantFunctionFieldMap i (g t) = j (φ t) from
      dominantFunctionFieldMap_algebraMap i P.val t,he]
  refine ⟨?_,fun t => ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨s,rfl⟩ := h.regular _ hz
    obtain ⟨t,rfl⟩ := i.stalkMap_surjective P.val s
    exact ⟨t,(hj t).symm⟩
  · change T at t
    obtain ⟨u,hu,hu',ht⟩ := h.fraction (φ t)
    obtain ⟨v,hv⟩ := i.stalkMap_surjective P.val u
    have hv' : φ v = u := hv
    subst u
    refine ⟨v,(isUnit_map_iff φ v).mp hu,⟨_,hu',hj v⟩,⟨_,ht,?_⟩⟩
    change e (j (φ t * φ v)) = g (t*v)
    rw [← map_mul]
    exact hj _

end
open Stacks.HProjective KaehlerDifferential

variable {π : X.S ⟶ U.S} {C : Variety U.F} {i : C.S ⟶ X.S}

theorem dimension_add [Algebra U.F X.F] [IsScalarTower k U.F X.F]
    (e : C.F ≃ₐ[U.F] X.F) (hd : topologicalKrullDim C.S = 1) :
    topologicalKrullDim X.S = ((Cardinal.toNat (Algebra.trdeg k U.F) + 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨hU,_⟩ := U.genericDimension
  obtain ⟨hC,hD⟩ := C.genericDimension
  have he : Cardinal.toNat (Algebra.trdeg U.F C.F) = 1 := by exact_mod_cast hD.symm.trans hd
  rw [X.genericDimension.2,← trdeg_add_eq k U.F (A := X.F),← e.trdeg_eq,
    Cardinal.toNat_add (trdeg_lt_aleph0 k U.F) (trdeg_lt_aleph0 U.F C.F),he]

theorem generic_minima [PerfectField k] (hx : IsNormal X.S) (hc : Contraction π)
    (hs : IsPullback i C.toSpec π (U.S.fromSpecStalk (genericPoint U.S)))
    [IsDominant i] [IsPreimmersion i]
    (hn : IsNormal C.S) (hp : IsHProjective C.toSpec) (hd : topologicalKrullDim C.S = 1)
    {M : Divisor C} {V : Rational.Atlas C 2} {a : Fin 2 → C.F}
    (hh : ∀ j, BB.Chart M (a j) (V.U j)) {P : Prime C} (hP : P.val ∈ V.U 0)
    (φ : C.F →ₗ[LaurentField U.F a] LaurentField U.F a) (hφ : φ 1 ≠ 0) :
    ∃ (n : ℕ) (_ : topologicalKrullDim X.S = n)
      (ω : ⋀[X.F]^n (KaehlerDifferential k X.F)), ω ≠ 0 ∧ ∀ Q : Prime C, Q.val ∈ V.U 0 →
      ∃ m : ℤ, Minimum (Admissible V a φ 0) Q m ∧ IsLeast (frameOrders (primeImage i Q) ω) m := by
  let g := functionFieldEquivOfIsDominantOfIsPreimmersion i
  letI : Algebra U.F X.F := (g.symm.toRingHom.comp (algebraMap U.F C.F)).toAlgebra
  let e : C.F ≃ₐ[U.F] X.F := AlgEquiv.ofCommutes g.symm fun _ => rfl
  have he (t : X.F) : e (dominantFunctionFieldMap i t) = t := g.symm_apply_apply t
  have : IsScalarTower k U.F X.F := IsScalarTower.of_algebraMap_eq fun t => by
    rw [← he (algebraMap k X.F t),constant_map hc hs]
    rfl
  have := U.genericDimension.1
  have := V.live 0
  let A := transport k e (regularRing C (V.U 0))
  have hA (Q : Prime C) (hQ : Q.val ∈ V.U 0) : LocalModel (primeImage i Q) A :=
    model_transport i Q e he (regular_model (V.aff 0) Q hQ)
  obtain ⟨hle,hfin⟩ := finite_regular hh hn hp 0
  have hle' := transport_le (k := k) e hle
  have hfin' := transport_finite (k := k) e hfin
  rw [transport_polynomial] at hle' hfin'
  obtain ⟨ψ,hψ,hh'⟩ := transport_projection (k := k) e hh hn φ hφ
  have hd' := dimension_add e hd
  obtain ⟨ω,hω,hm⟩ := minimum_relative hx hd' (hA P hP) _ hle' hfin' ψ hψ
  refine ⟨_,hd',ω,hω,fun Q hQ => ?_⟩
  obtain ⟨m,ht,hf⟩ := hm _ (hA Q hQ)
  refine ⟨m,pullMinimum i Q ht (fun z => ?_),hf⟩
  rw [hh',he]

end BCHM.Foundations.Localization
end

/-!
# Recovering the missing order by degree

Compare the dualizing lattice to a fixed canonical frame on the complement
of one point. Its degree is independent of the projection used to define
it. Choosing the exceptional point of sufficiently large degree therefore
forces equality there as well.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow Stacks.HProjective
open scoped Classical
namespace BCHM.Foundations.Localization
open Projection
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X U : Variety k}

def CurveDual (hx : IsNormal X.S) (D : Divisor X) : Prop :=
  IntegralDiv D ∧ ∀ E : Divisor X, Cartier E → hZero (D-E) = Rational.dimension hx E 1

theorem CurveDual.principal_add {hx : IsNormal X.S} {D E : Divisor X} {g : X.F}
    (h : CurveDual hx D) (he : Principal E g) : CurveDual hx (D+E) := by
  constructor
  · intro P
    obtain ⟨m,hm⟩ := h.1 P
    exact ⟨m+ord P g,by simp [hm,he.2]⟩
  · intro G hG
    rw [← h.2 G hG]
    apply hZero_of_linear hx
    unfold LinEq
    rw [sub_sub_sub_cancel_right,add_sub_cancel_left]
    exact ⟨g,he⟩

variable {π : X.S ⟶ U.S} {C : Variety U.F} {i : C.S ⟶ X.S}
  [PerfectField k] [IsDominant i] [IsPreimmersion i]

theorem except_pole (hx : IsNormal X.S) (hc : Contraction π)
    (hs : IsPullback i C.toSpec π (U.S.fromSpecStalk (genericPoint U.S)))
    (hn : IsNormal C.S) (hp : IsHProjective C.toSpec) (hd : topologicalKrullDim C.S = 1)
    (hcl : ∀ P : Prime C, IsClosed ({P.val} : Set C.S))
    {J : Divisor C} (hrr : ∀ D : Divisor C, IntegralDiv D →
      (hZero D : ℝ) - hZero (J-D) = weighted C D + 1 - hZero J)
    {K : Divisor X} (hk : IsCanonical K) (P : Prime C) :
    ∃ D : Divisor C, CurveDual hn D ∧ ∀ Q : Prime C, Q ≠ P → D Q = K (primeImage i Q) := by
  obtain ⟨M,V,a,ha,hP⟩ := pole_projection hn hp hd hcl hrr P
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero
    (LaurentField U.F a) (one_ne_zero (α := C.F))
  have hd' : topologicalKrullDim C.S = (0+1 : ℕ) := by simpa using hd
  obtain ⟨L,hL,hm⟩ := simultaneous_minima ha hn hp hd' hφ
  have hl : CurveDual hn L := ⟨hL,fun _ h => canonical_dimension ha hn hp hd' hφ hm h⟩
  by_cases he : ∃ Q : Prime C, Q ≠ P
  · obtain ⟨Q,hQ⟩ := he
    obtain ⟨n,hdx,ω,hω,hmin⟩ := generic_minima hx hc hs hn hp hd ha ((hP Q).mpr hQ) φ hφ
    obtain ⟨r,hr,ν,hν,hord⟩ := hk
    obtain rfl : n = r := by exact_mod_cast hdx.symm.trans hr
    obtain ⟨f,rfl⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hdx) hω ν
    have hf : f ≠ 0 := fun h => hν (by simp [h])
    have hf' := (map_ne_zero_iff _ (dominantFunctionFieldMap i).injective).mpr hf
    obtain ⟨E,hE,-⟩ := principalExists _ hf'
    refine ⟨L+E,hl.principal_add hE,fun R hR => ?_⟩
    obtain ⟨m,hM,hm⟩ := hm 0 R ((hP R).mpr hR)
    obtain ⟨l,hl,hf⟩ := hmin R ((hP R).mpr hR)
    obtain rfl := hm.unique hl
    obtain ⟨j,hj,hj'⟩ := hord (primeImage i R)
    have e : -j = m - ord (primeImage i R) f :=
      IsLeast.unique hj' (frameLeast_smul _ _ _ ‹f ≠ 0› hf)
    rw [Finsupp.add_apply,hM,hE.2,order_preserved,hj,← Int.cast_neg,← Int.cast_add]
    exact congrArg (Int.cast : ℤ → ℝ) (by omega)
  exact ⟨L,hl,fun Q hQ => False.elim (he ⟨Q,hQ⟩)⟩

theorem large_point_equality {L : Type u} [Field L] {Y : Variety L} {D G : Divisor Y} (hD : IntegralDiv D)
    (hG : IntegralDiv G) (P : Prime Y)
    (h : ∀ Q : Prime Y, Q ≠ P → D Q = G Q)
    (hdeg : |weighted Y D - weighted Y G| < Y.toSpec.residueDegree P.val) : D = G := by
  obtain ⟨a,ha⟩ := hD P
  obtain ⟨b,hb⟩ := hG P
  have he : D - G = Finsupp.single P ((a-b : ℤ) : ℝ) := by
    ext Q
    by_cases hQ : Q = P
    · subst Q;simp [ha,hb]
    simp [h Q hQ,Ne.symm hQ]
  rw [← map_sub,he,weighted_eq,Finsupp.sum_single_index (by simp),abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (Y.toSpec.residueDegree P.val) (α := ℝ))] at hdeg
  have hz : a-b = 0 := by
    by_contra hn
    have hle : (1 : ℝ) ≤ |((a-b : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hn
    exact hdeg.not_ge (le_mul_of_one_le_left (Nat.cast_nonneg (Y.toSpec.residueDegree P.val)) hle)
  rw [hz,Int.cast_zero,Finsupp.single_zero] at he
  exact sub_eq_zero.mp he

theorem all_orders (hx : IsNormal X.S) (hc : Contraction π)
    (hs : IsPullback i C.toSpec π (U.S.fromSpecStalk (genericPoint U.S)))
    (hn : IsNormal C.S) (hp : IsHProjective C.toSpec) (hd : topologicalKrullDim C.S = 1)
    (hcl : ∀ P : Prime C, IsClosed ({P.val} : Set C.S))
    {J : Divisor C} (hrr : ∀ D : Divisor C, IntegralDiv D →
      (hZero D : ℝ) - hZero (J-D) = weighted C D + 1 - hZero J)
    {K : Divisor X} (hk : IsCanonical K) (Q : Prime U)
    (hdeg : ∀ D : Divisor C, CurveDual hn D →
      weighted C D = 2 * (hZero D : ℝ) - 2) :
    ∃ D : Divisor C, CurveDual hn D ∧ ∀ P : Prime C, D P = K (primeImage i P) := by
  by_cases hne : Nonempty (Prime C)
  · let G := Finsupp.comapDomain (primeImage i) K (primeImage_injective i).injOn
    have hG : IntegralDiv G := by
      obtain ⟨n,hd,ω,hω,hK⟩ := hk
      intro P
      obtain ⟨m,hm,-⟩ := hK (primeImage i P)
      exact ⟨m,hm⟩
    let b := 2 * (Rational.dimension hn 0 1 : ℝ) - 2
    obtain ⟨n,hn'⟩ := exists_nat_gt |b - weighted C G|
    have hn'' : 0 < n := by exact_mod_cast (abs_nonneg _).trans_lt hn'
    obtain ⟨P,hP⟩ := high_degree hc.2.1 Q hn hp (constants hx hc hs) hcl n hn''
    obtain ⟨D,hD,he⟩ := except_pole hx hc hs hn hp hd hcl hrr hk P
    have hz : Cartier (0 : Divisor C) := fun x =>
      ⟨⊤,1,Opens.mem_top _,one_ne_zero,fun P _ => by simp [ord]⟩
    have h₀ := hD.2 0 hz
    rw [sub_zero] at h₀
    have hdeg' : weighted C D = b := by rw [hdeg D hD,h₀]
    refine ⟨G,?_,fun _ => rfl⟩
    have hle : (n:ℝ) ≤ C.toSpec.residueDegree P.val := by exact_mod_cast hP
    have he' : D = G := large_point_equality hD.1 hG P he
      (by rw [hdeg'];exact hn'.trans_le hle)
    exact he' ▸ hD
  obtain ⟨D,hD,ht⟩ := canonical_exists hn hp 0 (by simpa using hd)
  exact ⟨D,⟨hD,ht⟩,fun P => False.elim (hne ⟨P⟩)⟩

end BCHM.Foundations.Localization
end

/-!
# The zero-dimensional base

If the base has no prime divisor, its entire function field is regular
on each nonempty affine open. Zariski's lemma then makes that field
algebraic over the ground field. The Kähler differential map transports
rational one-forms and the stalk calculation transports their orders.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow Stacks.HProjective
open scoped Classical
namespace BCHM.Foundations.Localization
open Projection
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X U : Variety k}

theorem no_primes_algebraic (hu : IsNormal U.S) (h : ¬ Nonempty (Prime U)) :
    Algebra.IsAlgebraic k U.F := by
  obtain ⟨O,hO,ho,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (genericPoint U.S))
  have : Nonempty O := ⟨⟨_,ho⟩⟩
  have := U.locallyFiniteType
  let g := (U.S.germToFunctionField O).hom
  let r := (Scheme.ΓSpecIso (.of k)).inv
  let q := U.toSpec.appLE ⊤ O (by simp)
  have hr : r.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso r).2
  have hq : (q.hom.comp r.hom).FiniteType :=
    (U.toSpec.finiteType_appLE (isAffineOpen_top _) hO _).comp hr
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨t,ht,-⟩ := regularInCodimensionOne hu O z (fun P _ => False.elim (h ⟨P⟩))
    exact ⟨t,ht⟩
  have he : g.comp (q.hom.comp r.hom) = algebraMap k U.F := by
    apply RingHom.ext
    intro c
    exact U.S.presheaf.germ_res_apply (homOfLE (show O ≤ ⊤ from le_top)) (genericPoint U.S)
      ho (U.toSpec.appTop (r c))
  have hft : (algebraMap k U.F).FiniteType := he ▸ (RingHom.FiniteType.of_surjective g hg).comp hq
  have : Algebra.FiniteType k U.F := hft
  have := finite_of_finite_type_of_isJacobsonRing k U.F
  infer_instance

section
variable {L F G : Type u} [Field L] [Field F] [Field G]
  [Algebra k L] [Algebra k F] [Algebra L G]

private theorem transport_one (e : F ≃+* G)
    (he : ∀ t, e (algebraMap k F t) = algebraMap L G (algebraMap k L t)) :
    ∃ g : (⋀[F]^1 (KaehlerDifferential k F)) → (⋀[G]^1 (KaehlerDifferential L G)),
      (∀ x v, g (x • v) = e x • g v) ∧
      ∀ t : Fin 1 → F, g (volume k t) = volume L (e ∘ t) := by
  letI : Algebra F G := e.toRingHom.toAlgebra
  letI : Algebra k G := ((algebraMap L G).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L G := .of_algebraMap_eq' rfl
  have : IsScalarTower k F G := IsScalarTower.of_algebraMap_eq fun t => (he t).symm
  let m := KaehlerDifferential.map k L F G
  let a := exteriorPower.oneEquiv F (KaehlerDifferential k F)
  let b := exteriorPower.oneEquiv G (KaehlerDifferential L G)
  refine ⟨fun v => b.symm (m (a v)),fun x v => ?_,fun t => ?_⟩
  · change b.symm (m (a (x • v))) = e x • b.symm (m (a v))
    rw [map_smul,map_smul,← IsScalarTower.algebraMap_smul G,map_smul]
    rfl
  · apply b.injective
    rw [b.apply_symm_apply]
    unfold a b volume m
    rw [exteriorPower.oneEquiv_ιMulti,exteriorPower.oneEquiv_ιMulti,KaehlerDifferential.map_D]
    rfl

end

variable {π : X.S ⟶ U.S} {C : Variety U.F} {i : C.S ⟶ X.S}
  [PerfectField k] [IsDominant i] [IsPreimmersion i]

theorem regular_pull (P : Prime C) (z : X.F) :
    dominantFunctionFieldMap i z ∈ Set.range (algebraMap (C.S.presheaf.stalk P.val) C.F) ↔
      z ∈ Set.range (algebraMap (X.S.presheaf.stalk (i P.val)) X.F) := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨t,rfl⟩ := i.stalkMap_surjective P.val u
    exact ⟨t,(dominantFunctionFieldMap i).injective
      ((dominantFunctionFieldMap_algebraMap i P.val t).trans hu)⟩
  · rintro ⟨t,rfl⟩
    exact ⟨_,(dominantFunctionFieldMap_algebraMap i P.val t).symm⟩

theorem base_zero (hc : Contraction π)
    (hs : IsPullback i C.toSpec π (U.S.fromSpecStalk (genericPoint U.S)))
    (hn : IsNormal C.S) (hp : IsHProjective C.toSpec) (hd : topologicalKrullDim C.S = 1)
    {K : Divisor X} (hk : IsCanonical K) (hu : ¬ Nonempty (Prime U)) :
    ∃ D : Divisor C, CurveDual hn D ∧ ∀ P : Prime C, D P = K (primeImage i P) := by
  have := no_primes_algebraic hc.2.1 hu
  have : PerfectField U.F := Algebra.IsAlgebraic.perfectField k
  let e := functionFieldEquivOfIsDominantOfIsPreimmersion i
  have he (t : k) : e (algebraMap k X.F t) = algebraMap U.F C.F (algebraMap k U.F t) :=
    constant_map hc hs t
  have hx : topologicalKrullDim X.S = (1 : ℕ) := by
    letI : Algebra U.F X.F := (e.symm.toRingHom.comp (algebraMap U.F C.F)).toAlgebra
    let f : C.F ≃ₐ[U.F] X.F := AlgEquiv.ofCommutes e.symm fun _ => rfl
    have : IsScalarTower k U.F X.F := IsScalarTower.of_algebraMap_eq fun t => by
      rw [← e.symm_apply_apply (algebraMap k X.F t),he]
      rfl
    simpa [trdeg_eq_zero] using dimension_add f hd
  obtain ⟨n,hdx,ω,hω,ht⟩ := hk
  obtain rfl : n = 1 := by exact_mod_cast hdx.symm.trans hx
  obtain ⟨g,hsmul,hdiff⟩ := transport_one e he
  have hnz : g ω ≠ 0 := by
    obtain ⟨s,hs⟩ := exists_nonzero_wedge (fun x : C.F => x)
      (KaehlerDifferential.span_range_derivation U.F C.F) (C.topLine 1 (by simpa using hd))
    obtain ⟨r,hr⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine 1 hx) hω
      (volume k (e.symm ∘ s))
    have he' := hdiff (e.symm ∘ s)
    rw [← hr,hsmul] at he'
    intro h
    change volume U.F s ≠ 0 at hs
    exact hs (by simpa [h,Function.comp_def] using he'.symm)
  have hinj : Function.Injective g := by
    intro v w hw
    obtain ⟨a,rfl⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine 1 hx) hω v
    obtain ⟨b,rfl⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine 1 hx) hω w
    rw [hsmul,hsmul] at hw
    rw [e.injective (smul_left_injective C.F hnz hw)]
  let D := Finsupp.comapDomain (primeImage i) K (primeImage_injective i).injOn
  have hD : IsCanonical D := by
    refine ⟨1,by simpa using hd,g ω,hnz,fun P => ?_⟩
    obtain ⟨m,hm,hm'⟩ := ht (primeImage i P)
    refine ⟨m,hm,?_⟩
    change IsLeast (frameOrders P (g ω)) _
    suffices hf : frameOrders P (g ω) = frameOrders (primeImage i P) ω by rw [hf];exact hm'
    have hord (z : X.F) : ord P (e z) = ord (primeImage i P) z := order_preserved i P z
    ext z
    constructor
    · rintro ⟨s,r,hs,hr,hv,rfl⟩
      refine ⟨e.symm ∘ s,e.symm r,fun j => ?_,(map_ne_zero_iff _ e.symm.injective).mpr hr,?_,?_⟩
      · apply (regular_pull (i := i) P _).mp
        change e (e.symm (s j)) ∈ _
        rw [e.apply_symm_apply]
        exact hs j
      · apply hinj
        change g (volume k _) = g _
        rw [hdiff,hsmul]
        change volume U.F s = _ at hv
        simpa only [Function.comp_def,e.apply_symm_apply] using hv
      · rw [← hord,e.apply_symm_apply]
    · rintro ⟨s,r,hs,hr,hv,rfl⟩
      refine ⟨e ∘ s,e r,fun j => (regular_pull (i := i) P _).mpr (hs j),
        (map_ne_zero_iff _ e.injective).mpr hr,?_,(hord r).symm⟩
      change volume U.F _ = _
      change volume k s = _ at hv
      rw [← hdiff,hv,hsmul]
  refine ⟨D,⟨fun P => ?_,fun _ h => canonical_duality hn hp (s := 0)
      (by simpa using hd) hD h⟩,fun _ => rfl⟩
  obtain ⟨m,hm,-⟩ := ht (primeImage i P)
  exact ⟨m,hm⟩

end BCHM.Foundations.Localization
end
