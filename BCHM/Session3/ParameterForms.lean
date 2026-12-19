module

public import BCHM.Session3.Lattices
import Mathlib.RingTheory.LocalRing.Module
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import StacksFrontier.FieldTheory.KaehlerDifferential.CartierEquality
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Data.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSpecialization
public import BCHM.Session3.Weil
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Ring

/-! Generating differentials over a local ring using generators of the
maximal ideal and lifts of a differential basis of the residue field. -/
@[expose] public noncomputable section
open IsLocalRing KaehlerDifferential TensorProduct
open scoped Classical TensorProduct
universe u
namespace BCHM
variable {k R : Type u} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
  [Algebra k (ResidueField R)] [IsScalarTower k R (ResidueField R)]
  {ι ι' : Type*}

theorem local_spanning_differentials [Module.Finite R (KaehlerDifferential k R)]
    (t : ι → R) (ht : Ideal.span (Set.range t) = maximalIdeal R)
    (a : ι' → R) (ha : Submodule.span (ResidueField R)
      (Set.range fun i => D k (ResidueField R) (algebraMap R (ResidueField R) (a i))) = ⊤) :
    Submodule.span R (Set.range fun i => D k R (Sum.elim t a i)) = ⊤ := by
  let κ := ResidueField R
  let f := mapBaseChange k R κ
  let J := RingHom.ker (algebraMap R κ)
  have hJ : J = maximalIdeal R := Ideal.mk_ker
  let T := TensorProduct.mk R κ (KaehlerDifferential k R) 1
  let V := (Submodule.span R (Set.range fun i => D k R (Sum.elim t a i))).map T
  have hmem (i : ι ⊕ ι') : T (D k R (Sum.elim t a i)) ∈ V :=
    Submodule.mem_map_of_mem (Submodule.subset_span ⟨i,rfl⟩)
  have hker : ∀ x : R, x ∈ J → T (D k R x) ∈ V := by
    have he : Submodule.span R (Set.range t) = J := ht.trans hJ.symm
    intro x hx
    rw [← he] at hx
    induction hx using Submodule.span_induction with
    | mem _ hi => obtain ⟨i,rfl⟩ := hi; exact hmem (.inl i)
    | zero => rw [map_zero, map_zero]; exact V.zero_mem
    | add _ _ _ _ h₁ h₂ => rw [map_add, map_add]; exact V.add_mem h₁ h₂
    | smul c x hx H =>
      have hx0 : algebraMap R κ x = 0 := RingHom.mem_ker.mp (show x ∈ J by rwa [← he])
      have hz : x • T (D k R c) = 0 := by
        change x • ((1 : κ) ⊗ₜ[R] D k R c) = 0
        rw [TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one, hx0, zero_tmul]
      rw [smul_eq_mul, Derivation.leibniz, map_add, map_smul, map_smul, hz, add_zero]
      exact V.smul_mem c H
  have hsurj (y : KaehlerDifferential k κ) : ∃ w ∈ V, f w = y := by
    have hy : y ∈ Submodule.span κ
        (Set.range fun i => D k κ (algebraMap R κ (a i))) := by rw [ha]; trivial
    induction hy using Submodule.span_induction with
    | mem _ hi =>
      obtain ⟨i,rfl⟩ := hi
      refine ⟨_, hmem (.inr i), ?_⟩
      change mapBaseChange k R κ ((1 : κ) ⊗ₜ[R] D k R (a i)) = _
      rw [mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    | zero => exact ⟨_, V.zero_mem, map_zero _⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨u,hu,rfl⟩ := h₁
      obtain ⟨v,hv,rfl⟩ := h₂
      exact ⟨u+v, V.add_mem hu hv, map_add ..⟩
    | smul c x _ H =>
      obtain ⟨u, hu, rfl⟩ := H
      obtain ⟨r, rfl⟩ := (show Function.Surjective (algebraMap R κ) from
        Ideal.Quotient.mk_surjective) c
      exact ⟨r • u, V.smul_mem _ hu, by rw [← IsScalarTower.algebraMap_smul κ, map_smul]⟩
  apply IsLocalRing.map_tensorProduct_mk_eq_top.mp
  apply top_unique
  intro z _
  obtain ⟨w, hw, hw'⟩ := hsurj (f z)
  have hzw : z - w ∈ V := by
    obtain ⟨q, hq⟩ := (exact_kerCotangentToTensor_mapBaseChange k R κ Ideal.Quotient.mk_surjective
      (z-w)).mp (show f (z-w) = 0 by rw [map_sub,hw',sub_self])
    obtain ⟨v, rfl⟩ := Ideal.toCotangent_surjective _ q
    rw [← hq, kerCotangentToTensor_toCotangent]
    exact hker v.val v.property
  exact sub_add_cancel z w ▸ V.add_mem hzw hw

end BCHM
end

/-! At a point with a regular system of parameters, these parameters
extend to a generating tuple for absolute differentials over the field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem differential_coordinates [PerfectField k] [Algebra.EssFiniteType k K] :
    ∃ (d : ℕ) (u : Fin d → K),
      (Cardinal.toENat (Algebra.trdeg k K) : WithBot ℕ∞) = d ∧
      Submodule.span K (Set.range fun i => D k K (u i)) = ⊤ := by
  have : Algebra.FormallySmooth k K := Algebra.formallySmooth_of_perfectField _ _
  have h0 : Module.finrank K (Algebra.H1Cotangent k K) = 0 :=
    Module.finrank_zero_of_subsingleton
  obtain ⟨hΩ, _, h⟩ := trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent k K
  rw [h0, Nat.cast_zero, sub_zero] at h
  obtain ⟨ι, u, _, hs, hl⟩ := exists_linearIndependent' K (D k K)
  rw [span_range_derivation] at hs
  let b := Module.Basis.mk hl hs.ge
  have : Finite ι := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, u ∘ e, ?_, ?_⟩
  · rw [Cardinal.toENat_eq_natCast.mpr
      (Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k K)).symm,
      Int.ofNat_inj.mp h, Module.finrank_eq_card_basis b]
    rfl
  · exact (congrArg (Submodule.span K)
      (e.surjective.range_comp (D k K ∘ u))).trans hs

variable {X : Variety k}
attribute [local instance] Variety.scalars

abbrev Variety.stalkScalars (X : Variety k) (x : X.S) : Algebra k (X.S.presheaf.stalk x) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop ≫
    X.S.presheaf.germ ⊤ x (Opens.mem_top _)).hom.toAlgebra

theorem Variety.stalk_essFinite (X : Variety k) (x : X.S) :
    letI := X.stalkScalars x
    Algebra.EssFiniteType k (X.S.presheaf.stalk x) := by
  let := X.stalkScalars x
  have := X.locallyFiniteType
  obtain ⟨U, hu, hx, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let a := X.toSpec.appLE ⊤ U (by simp)
  let : Algebra k Γ(X.S,U) := (a.hom.comp e.hom).toAlgebra
  have he : e.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso e).2
  have : Algebra.FiniteType k Γ(X.S,U) :=
    (X.toSpec.finiteType_appLE (isAffineOpen_top _) hu _).comp he
  let R := X.S.presheaf.stalk x
  let : Algebra Γ(X.S,U) R := X.S.presheaf.algebra_section_stalk ⟨x,hx⟩
  have hc (z : k) : (X.S.presheaf.germ U x hx).hom (algebraMap k Γ(X.S,U) z) =
      algebraMap k R z := TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have : IsScalarTower k Γ(X.S,U) R := IsScalarTower.of_algebraMap_eq fun z => (hc z).symm
  let M := (hu.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
  have : IsLocalization M R := hu.isLocalization_stalk ⟨x,hx⟩
  have : Algebra.EssFiniteType Γ(X.S,U) R := .of_isLocalization R M
  exact Algebra.EssFiniteType.comp k Γ(X.S,U) R

theorem Variety.parameters [PerfectField k] (X : Variety k) (x : X.S) {n r : ℕ}
    (hn : topologicalKrullDim X.S = n)
    (t : Fin r → X.S.presheaf.stalk x) (hr : ringKrullDim (X.S.presheaf.stalk x) = r)
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _) :
    letI := X.stalkScalars x
    ∃ (s : Fin n → X.S.presheaf.stalk x) (j : Fin r ↪ Fin n),
      (∀ i, s (j i) = t i) ∧
      Submodule.span (X.S.presheaf.stalk x) (Set.range fun i =>
        D k (X.S.presheaf.stalk x) (s i)) = ⊤ := by
  let := X.stalkScalars x
  have := X.stalk_essFinite x
  have := X.locallyFiniteType
  let R := X.S.presheaf.stalk x
  let κ := IsLocalRing.ResidueField R
  let : Algebra k κ :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra
  have : IsScalarTower k R κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType k κ := residueField_essFiniteType k X.toSpec x
  obtain ⟨d, u, hd, hs⟩ := differential_coordinates (k := k) (K := κ)
  have hdim := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X.S X.toSpec x
  rw [← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X.S X.toSpec,
    hn, hr] at hdim
  change (n : WithBot ℕ∞) = (Cardinal.toENat (Algebra.trdeg k κ) : WithBot ℕ∞) + r at hdim
  rw [hd] at hdim
  have he : r + d = n := by rw [add_comm]; exact_mod_cast hdim.symm
  choose v hv using fun i => (show Function.Surjective (algebraMap R κ) from
    Ideal.Quotient.mk_surjective) (u i)
  have hv' : (fun i => algebraMap R κ (v i)) = u := funext hv
  rw [← hv'] at hs
  have hV := local_spanning_differentials (k := k) t ht v hs
  let e : (Fin r ⊕ Fin d) ≃ Fin n := finSumFinEquiv.trans (finCongr he)
  exact ⟨Sum.elim t v ∘ e.symm, (Function.Embedding.inl.trans e.toEmbedding),
    fun i => by simp, (congrArg (Submodule.span R)
      (e.symm.surjective.range_comp (fun j => D k R (Sum.elim t v j)))).trans hV⟩

end BCHM
end

/-! In a determinant of logarithmic differentials only one copy of the
logarithmic differential of a local uniformizer can survive. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM
variable {R K M : Type u} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup M] [Module K M] {n : ℕ}

theorem determinant_simple_pole
    (b : R) (hb : algebraMap R K b ≠ 0) (g : Fin n → M) (t : M) (a : Fin n → R)
    (ω : ⋀[K]^n M)
    (hg : ∃ x : R, exteriorPower.ιMulti K n g = algebraMap R K x • ω)
    (ht : ∀ i, ∃ x : R, exteriorPower.ιMulti K n (Function.update g i t) = algebraMap R K x • ω) :
    ∃ c : R, algebraMap R K b • exteriorPower.ιMulti K n (fun i =>
      (algebraMap R K (a i) / algebraMap R K b) • t + g i) = algebraMap R K c • ω := by
  let q := fun i => algebraMap R K (a i) / algebraMap R K b
  let y := fun i => q i • t
  let w := exteriorPower.ιMulti K n (M := M)
  have term (s : Finset (Fin n)) : ∃ c : R, algebraMap R K b • w (s.piecewise y g) =
      algebraMap R K c • ω := by
    rcases lt_trichotomy s.card 1 with h | h | h
    · obtain rfl : s = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h)
      obtain ⟨x,hx⟩ := hg
      exact ⟨b*x, by rw [Finset.piecewise_empty, show w g = _ from hx, smul_smul, map_mul]⟩
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
      obtain ⟨x,hx⟩ := ht i
      refine ⟨a i * x, ?_⟩
      rw [Finset.piecewise_singleton]
      change algebraMap R K b • w (Function.update g i (q i • t)) = _
      rw [AlternatingMap.map_update_smul, smul_smul, show algebraMap R K b * q i =
        algebraMap R K (a i) from mul_div_cancel₀ _ hb, show w _ = _ from hx, smul_smul, map_mul]
    · obtain ⟨i,j,hi,hj,hij⟩ := Finset.one_lt_card_iff.mp h
      let v := s.piecewise (fun _ => t) g
      let d := s.piecewise q (fun _ => 1)
      have hd : s.piecewise y g = fun i => d i • v i := by
        ext i
        by_cases he : i ∈ s <;> simp [y, d, v, Finset.piecewise, he]
      have hv : w v = 0 := w.map_eq_zero_of_eq v
        (show v i = v j by simp [v, Finset.piecewise, hi, hj]) hij
      exact ⟨0, by rw [hd, AlternatingMap.map_smul_univ, hv]; simp⟩
  choose c hc using term
  refine ⟨∑ s, c s, ?_⟩
  change algebraMap R K b • w (y + g) = _
  rw [AlternatingMap.map_add_univ, Finset.smul_sum, map_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl (fun s _ => hc s)

end BCHM
end

/-! A tuple generating the differentials gives a frame on the local scheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical nonZeroDivisors
universe u
namespace BCHM
variable {k K R S : Type u} [Field k] [Field K] [CommRing R] [CommRing S]
  [Algebra k K] [Algebra k R] [Algebra R K] [IsScalarTower k R K] {n : ℕ}

theorem generator_integral [Algebra S K] [Algebra R S] [IsScalarTower R S K]
    (M : Submonoid R) [IsLocalization M S]
    (t : Fin n → R) (ht : Submodule.span R (Set.range fun i => D k R (t i)) = ⊤)
    (u : Fin n → S) :
    ∃ c : S, exteriorPower.ιMulti K n (fun i => D k K (algebraMap S K (u i))) =
      algebraMap S K c • exteriorPower.ιMulti K n (fun i => D k K (algebraMap R K (t i))) := by
  let v (i : Fin n) := D k K (algebraMap R K (t i))
  have hg (q : Fin n → Fin n) : ∃ c : S, (1 : K) • exteriorPower.ιMulti K n (v ∘ q) =
      algebraMap S K c • exteriorPower.ιMulti K n v := by
    by_cases h : Function.Injective q
    · let e := Equiv.ofBijective q (Finite.injective_iff_bijective.mp h)
      refine ⟨((Equiv.Perm.sign e).val : S), ?_⟩
      change (1 : K) • exteriorPower.ιMulti K n (v ∘ e) = _
      rw [one_smul, AlternatingMap.map_perm, Units.smul_def, map_intCast, Int.cast_smul_eq_zsmul]
    · have h' : ¬ Function.Injective (v ∘ q) := fun hi => h (fun _ _ he => hi (congrArg v he))
      exact ⟨0, by rw [AlternatingMap.map_eq_zero_of_not_injective _ _ h']; simp⟩
  have hu (i) : D k K (algebraMap S K (u i)) ∈ Submodule.span S (Set.range v) := by
    simpa only [v, KaehlerDifferential.map_D] using localized_generators (K := K)
      (g := fun j => D k R (t j)) M ht (u i)
  obtain ⟨c, hc⟩ := integral_determinants v 1 _ hg _ hu
  exact ⟨c, (one_smul _ _).symm.trans hc⟩

theorem generator_nonzero [IsFractionRing R K]
    (t : Fin n → R) (ht : Submodule.span R (Set.range fun i => D k R (t i)) = ⊤)
    (hd : Module.finrank K (⋀[K]^n (KaehlerDifferential k K)) = 1) :
    exteriorPower.ιMulti K n (fun i => D k K (algebraMap R K (t i))) ≠ 0 := by
  obtain ⟨s,hs⟩ := exists_nonzero_wedge (fun x : K => x) (span_range_derivation k K) hd
  obtain ⟨c,hc⟩ := generator_integral (K := K) (nonZeroDivisors R) t ht s
  intro he
  rw [he, smul_zero] at hc
  exact hs hc

variable {X : Variety k}
attribute [local instance] Variety.scalars

theorem stalk_frame_unit (x : X.S) (s : Fin n → X.S.presheaf.stalk x)
    (hs : letI := X.stalkScalars x
          Submodule.span (X.S.presheaf.stalk x)
            (Set.range fun i => D k (X.S.presheaf.stalk x) (s i)) = ⊤)
    (P : Prime X) (hp : P.val ⤳ x) (u : Fin n → X.S.presheaf.stalk P.val) :
    ∃ c : X.S.presheaf.stalk P.val,
      exteriorPower.ιMulti X.F n (fun i => D k X.F (algebraMap
        (X.S.presheaf.stalk P.val) X.S.functionField (u i))) =
      algebraMap (X.S.presheaf.stalk P.val) X.S.functionField c •
        exteriorPower.ιMulti X.F n (fun i => D k X.F (algebraMap
          (X.S.presheaf.stalk x) X.S.functionField (s i))) := by
  let R := X.S.presheaf.stalk x
  let S := X.S.presheaf.stalk P.val
  let := X.stalkScalars x
  let : Algebra R S := (X.S.presheaf.stalkSpecializes hp).hom.toAlgebra
  let p := (IsLocalRing.maximalIdeal S).under R
  have : p.IsPrime := Ideal.comap_isPrime _ _
  have : IsLocalization.AtPrime S p := Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes hp
  have : IsScalarTower k R X.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _).symm
  have : IsScalarTower R S X.S.functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro t
    obtain ⟨V,hv,r,rfl⟩ := X.S.presheaf.exists_germ_eq t
    have he := TopCat.Presheaf.germ_stalkSpecializes X.S.presheaf hv hp
    have he' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) r
    change _ = algebraMap S X.S.functionField
      (X.S.presheaf.stalkSpecializes hp (X.S.presheaf.germ V x hv r))
    have : Nonempty V := ⟨⟨x,hv⟩⟩
    rw [X.S.algebraMap_germ_eq_germToFunctionField hv]
    exact ((congrArg (algebraMap S X.S.functionField) he').trans
      (X.S.algebraMap_germ_eq_germToFunctionField (hp.mem_open V.isOpen hv) r)).symm
  exact generator_integral p.primeCompl s hs u

end BCHM
end

/-! Computing a canonical divisor near a regular point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical 
universe u
namespace BCHM
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}
attribute [local instance] Variety.scalars

theorem equation_of_generization (D : Divisor X) (x : X.S) {f : X.F} (hf : f ≠ 0)
    (h : ∀ P : Prime X, P.val ⤳ x → D P = (ord P f : ℝ)) :
    LocalEquation D x f := by
  have hfin : (Function.support fun P : Prime X => (ord P f : ℝ)).Finite :=
    (finiteOrderSupport f).subset fun P hp h0 => hp (by simp [h0])
  let H : Divisor X := Finsupp.ofSupportFinite _ hfin
  have hH : Principal H f := ⟨hf,fun _ => rfl⟩
  have hc : IsClosed (support (D-H)) :=
    isClosed_biUnion_finset (fun _ _ => isClosed_closure)
  refine ⟨⟨_,hc.isOpen_compl⟩,?_,hf,?_⟩
  · intro hx
    obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Finsupp.mem_support_iff.mp hP (by rw [Finsupp.sub_apply,
      h P (specializes_iff_mem_closure.mpr hx), hH.2 P, sub_self])
  · intro P hp
    have hn : P ∉ (D-H).support :=
      fun hP => hp (Set.mem_iUnion₂.mpr ⟨P,hP,subset_closure rfl⟩)
    have hz := Finsupp.notMem_support_iff.mp hn
    rwa [Finsupp.sub_apply,hH.2,sub_eq_zero] at hz

theorem parameter_frame_order (hn : IsNormal X.S)
    (x : X.S) (s : Fin n → X.S.presheaf.stalk x)
    (hs : letI := X.stalkScalars x
          Submodule.span (X.S.presheaf.stalk x)
            (Set.range fun i => D k (X.S.presheaf.stalk x) (s i)) = ⊤)
    (ω : ⋀[X.F]^n (KaehlerDifferential k X.F)) (hω : ω ≠ 0)
    {f : X.F} (hf : f ≠ 0)
    (hframe : exteriorPower.ιMulti X.F n
      (fun i => D k X.F (algebraMap (X.S.presheaf.stalk x) X.S.functionField (s i))) =
      f • ω)
    (P : Prime X) (hp : P.val ⤳ x) : IsLeast (frameOrders P ω) (ord P f) := by
  have hreg (a : X.S.presheaf.stalk x) :
      algebraMap (X.S.presheaf.stalk x) X.S.functionField a ∈
      Set.range (algebraMap (X.S.presheaf.stalk P.val) X.S.functionField) := by
    obtain ⟨V,hv,b,rfl⟩ := X.S.presheaf.exists_germ_eq a
    have : Nonempty V := ⟨⟨x,hv⟩⟩
    rw [X.S.algebraMap_germ_eq_germToFunctionField hv]
    exact ⟨_,X.S.algebraMap_germ_eq_germToFunctionField (hp.mem_open V.isOpen hv) b⟩
  refine ⟨⟨_,f,fun i => hreg (s i),hf,hframe,rfl⟩,?_⟩
  rintro _ ⟨t,g,ht,hg,he,rfl⟩
  choose u hu using ht
  obtain ⟨c,hc⟩ := stalk_frame_unit x s hs P hp u
  rw [← funext hu] at he
  rw [he,hframe,smul_smul] at hc
  have hgf := smul_left_injective X.F hω hc
  have hc0 : c ≠ 0 := fun h => hg (by rw [hgf,h,map_zero,zero_mul])
  have ho := Scheme.ord_algebraMap_nonneg hc0
  rw [hgf,ord,ord,Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero hc0) hf]
  exact le_add_of_nonneg_left ho

theorem canonicalParameterEquation (hn : IsNormal X.S)
    (x : X.S) (s : Fin n → X.S.presheaf.stalk x)
    (hs : letI := X.stalkScalars x
          Submodule.span (X.S.presheaf.stalk x)
            (Set.range fun i => D k (X.S.presheaf.stalk x) (s i)) = ⊤)
    (ω : ⋀[X.F]^n (KaehlerDifferential k X.F)) (hω : ω ≠ 0)
    {K : Divisor X} (hk : ∀ P, ∃ m : ℤ, K P = (m : ℝ) ∧ IsLeast (frameOrders P ω) (-m))
    {f : X.F} (hf : f ≠ 0)
    (hframe : exteriorPower.ιMulti X.F n
      (fun i => D k X.F (algebraMap (X.S.presheaf.stalk x) X.S.functionField (s i))) =
      f • ω) : LocalEquation K x f⁻¹ := by
  refine equation_of_generization K x (inv_ne_zero hf) fun P hp => ?_
  obtain ⟨m,hm,hmin⟩ := hk P
  have he := hmin.unique (parameter_frame_order hn x s hs ω hω hf hframe P hp)
  rw [hm,ord,Scheme.ord_inv]
  exact congrArg (Int.cast : ℤ → ℝ) (neg_eq_iff_eq_neg.mp he)
end BCHM
end

/-! Divisorial pole bound for absolute logarithmic forms. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM

theorem logarithmic_expansion {k R K : Type u} [Field k] [Field K] [CommRing R]
    [Algebra k K] [Algebra R K] (p b : R) (hp : algebraMap R K p ≠ 0) (z : ℤ) :
    D k K (algebraMap R K b * (algebraMap R K p) ^ z) =
      (algebraMap R K p) ^ z •
        ((algebraMap R K ((z : R) * b) / algebraMap R K p) • D k K (algebraMap R K p) +
        D k K (algebraMap R K b)) := by
  rw [Derivation.leibniz, Derivation.leibniz_zpow, smul_add, ← Int.cast_smul_eq_zsmul K,
    smul_smul, smul_smul, smul_smul, map_mul, map_intCast, zpow_sub₀ hp, zpow_one]
  congr 2
  ring

variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}
attribute [local instance] Variety.scalars

/-- The order of the determinant of logarithmic derivatives is at least −1. -/
theorem determinant_order_bound [PerfectField k] (hd : topologicalKrullDim X.S = n)
    (P : Prime X) [IsDiscreteValuationRing (X.S.presheaf.stalk P.val)]
    (ω : ⋀[X.F]^n (KaehlerDifferential k X.F)) (hω : ω ≠ 0)
    (m : ℤ) (hm : IsLeast (frameOrders P ω) m)
    (t : Fin n → X.F) (f : X.F) (hf : f ≠ 0)
    (ht : exteriorPower.ιMulti X.F n (fun i => D k X.F (t i)) = f • ω) :
    (∑ i, ord P (t i)) ≤ 1 + ord P f - m := by
  let R := X.S.presheaf.stalk P.val
  let j := algebraMap R X.S.functionField
  obtain ⟨p,hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hp0 : j p ≠ 0 := Scheme.algebraMap_functionField_ne_zero hp.ne_zero
  have hpz (z : ℤ) : ord P (j p ^ z) = z :=
    Scheme.ord_zpow_algebraMap_irreducible hp z
  have hdiv (x : X.F) (z : ℤ) (hz : x ≠ 0 → z ≤ ord P x) :
      ∃ u : R, x = j u * j p ^ z := by
    by_cases hx : x = 0
    · exact ⟨0, by rw [hx, map_zero, zero_mul]⟩
    have hn : 0 ≤ ord P (x / j p ^ z) := by
      rw [ord, Scheme.ord_div P.val hx (zpow_ne_zero z hp0)]
      exact sub_nonneg.mpr ((hpz z).le.trans (hz hx))
    obtain ⟨u,hu⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr hn
    exact ⟨u, (div_eq_iff (zpow_ne_zero z hp0)).mp hu.symm⟩
  have hreg (s : Fin n → R) :
      ∃ u : R, exteriorPower.ιMulti X.F n (fun i => D k X.F (j (s i))) =
        j u • (j p ^ m • ω) := by
    obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hd) hω
      (exteriorPower.ιMulti X.F n fun i => D k X.F (j (s i)))
    obtain ⟨u,hu⟩ := hdiv a m fun ha0 =>
      hm.2 ⟨_,a,fun i => ⟨s i,rfl⟩,ha0,ha.symm,rfl⟩
    exact ⟨u, by rw [← ha,smul_smul,← hu]⟩
  let e (i : Fin n) := ord P (t i)
  choose b hb using fun i => hdiv (t i) (e i) (fun _ => le_rfl)
  let g (i : Fin n) := D k X.F (j (b i))
  let a (i : Fin n) : R := e i * b i
  let v (i : Fin n) := (j (a i) / j p) • D k X.F (j p) + g i
  have hexp (i) : D k X.F (t i) = j p ^ e i • v i := by
    rw [hb i]
    exact logarithmic_expansion p (b i) hp0 (e i)
  have hh (i : Fin n) : ∃ c : R,
      exteriorPower.ιMulti X.F n (Function.update g i (D k X.F (j p))) =
        j c • (j p ^ m • ω) := by
    have he : Function.update g i (D k X.F (j p)) = fun l =>
        D k X.F (j (Function.update b i p l)) := by
      funext l
      by_cases h : l = i <;> simp [h,g]
    rw [he]
    exact hreg _
  obtain ⟨c,hc⟩ := determinant_simple_pole p hp0 g (D k X.F (j p)) a (j p ^ m • ω)
    (hreg b) hh
  change j p • exteriorPower.ιMulti X.F n v = j c • (j p ^ m • ω) at hc
  simp only [hexp] at ht
  rw [AlternatingMap.map_smul_univ] at ht
  let q := ∏ i, j p ^ e i
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ hp0
  have hoq : ord P q = ∑ i, e i := by
    unfold q ord
    rw [Scheme.ord_prod _ _ _ (fun i _ => zpow_ne_zero _ hp0)]
    exact Finset.sum_congr rfl fun i _ => hpz _
  change q • exteriorPower.ιMulti X.F n v = f • ω at ht
  have he : j p * f = q * (j c * j p ^ m) := by
    apply smul_left_injective X.F hω
    change (j p * f) • ω = (q * (j c * j p ^ m)) • ω
    rw [mul_smul, ← ht, smul_comm (j p), hc, smul_smul, smul_smul, mul_assoc]
  have hc0 : j c ≠ 0 := fun h => mul_ne_zero hp0 hf
    (by rw [he,h,zero_mul,mul_zero])
  have hco := Scheme.ord_algebraMap_nonneg (show c ≠ 0 from fun h =>
    hc0 (by rw [h,map_zero]))
  have he' := congrArg (ord P) he
  unfold ord at he'
  rw [Scheme.ord_mul hp0 hf, Scheme.ord_algebraMap_irreducible hp,
    Scheme.ord_mul hq (mul_ne_zero hc0 (zpow_ne_zero _ hp0)),
    Scheme.ord_mul hc0 (zpow_ne_zero _ hp0)] at he'
  change 1 + ord P f = ord P q + (ord P (j c) + ord P (j p ^ m)) at he'
  rw [hoq,hpz] at he'
  change 0 ≤ ord P (j c) at hco
  change (∑ i, e i) ≤ 1 + ord P f - m
  omega

end BCHM
end
