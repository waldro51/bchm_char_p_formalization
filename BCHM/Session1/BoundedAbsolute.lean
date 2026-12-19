module

public import BCHM.BoundedSteps
public import BCHM.Session1.BBTraceOperator
public import BCHM.Session1.BoundedHilbert
public import BCHM.Session1.BoundedOperator
public import BCHM.Session1.BoundedPowers
public import BCHM.Session1.BoundedResolveLocal
public import BCHM.Session1.BoundedSelection
import BCHM.Session1.BoundedLoss
import BCHM.Session1.BoundedPairing
import BCHM.Session1.BoundedResolveCharts
import BCHM.Session1.BoundedSeparation
import BCHM.Session1.FrameRelations
import BCHM.Session2.TraceCoordinates
import BCHM.Session3.ParameterForms
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import StacksFrontier.FieldTheory.KaehlerDifferential.CartierEquality

/-! # Absolute coordinates on regular local rings with arbitrary residue fields -/
@[expose] public noncomputable section
open IsLocalRing KaehlerDifferential AlgebraicGeometry
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
open BB
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {n q p e : ℕ}

private theorem adjoinParameters {r : ℕ} [Algebra.EssFiniteType k A] [IsLocalRing A]
    (x : Fin n → A) (t : Fin r → A) (ht : Ideal.span (Set.range t) = maximalIdeal A)
    (hxt : Set.range t ⊆ Set.range x)
    (hq : 0 < q)
    (hz : ∀ a : A, ∃ c ∈ Algebra.adjoin k (Set.range x ∪ Set.range fun b : A => b^q),
      a-c ∈ maximalIdeal A) :
    Algebra.adjoin k (Set.range x ∪ Set.range fun b : A => b^q) = ⊤ := by
  let R := Algebra.adjoin k (Set.range x ∪ Set.range fun b : A => b^q)
  have h (b : A) : b^q ∈ R := Algebra.subset_adjoin (Or.inr ⟨b,rfl⟩)
  have := fgOverPowers R hq h
  have hunit (r : R) (hu : IsUnit (r : A)) : IsUnit r := by
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hu
    exact isUnit_iff_exists_inv.mpr ⟨⟨b,invertInPowerRing R hq h r.property hb⟩,Subtype.ext hb⟩
  have : IsLocalRing R := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a =>
    (IsLocalRing.isUnit_or_isUnit_one_sub_self (a : A)).imp (hunit a) (hunit (1-a))
  let N := LinearMap.range (Algebra.linearMap R A)
  have hm : maximalIdeal A ≤ (maximalIdeal R).map (algebraMap R A) := by
    rw [← ht]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    let r : R := ⟨t i,Algebra.subset_adjoin (Or.inl (hxt (Set.mem_range_self i)))⟩
    have hr : r ∈ maximalIdeal R := by
      rw [mem_maximalIdeal,mem_nonunits_iff]
      intro hu
      have hi : t i ∈ maximalIdeal A := ht ▸ Ideal.subset_span (Set.mem_range_self i)
      exact (mem_nonunits_iff.mp hi) (hu.map (algebraMap R A))
    exact Ideal.mem_map_of_mem (algebraMap R A) hr
  have hle : (⊤ : Submodule R A) ≤ N ⊔ maximalIdeal R • (⊤ : Submodule R A) := by
    intro a _
    obtain ⟨c,hc,hc'⟩ := hz a
    refine Submodule.mem_sup.mpr ⟨_,⟨(⟨c,hc⟩ : R),rfl⟩,_,?_,
      show c + (a-c) = a by ring⟩
    rw [Ideal.smul_top_eq_map]
    exact hm hc'
  have e : (⊤ : Submodule R A) ≤ N :=
    Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (ringJacobson_eq_maximalIdeal R).symm.le hle
  refine eq_top_iff.mpr fun a _ => ?_
  obtain ⟨b,rfl⟩ := e (show a ∈ (⊤ : Submodule R A) from trivial)
  exact b.property

private theorem expansion_of_adjoin
    (x : Fin n → A)
    (hx : Algebra.adjoin k (Set.range x ∪ Set.range fun b : A => b^q) = ⊤)
    (hq : 1 < q) (hc : ∀ a b : A, (a+b)^q = a^q + b^q)
    (hp : ∀ c : k, ∃ t : k, t^q = c) (a : A) :
    ∃ b : (Fin n → Fin q) → A, a = ∑ i, b i ^ q * ∏ j, x j ^ (i j).val := by
  have hq' : 0 < q := Nat.zero_lt_of_lt hq
  have hzero (a : A) : expands x q (a^q) := by
    simpa using expandsTerm x hq' a (fun _ => 0)
  have hadd {a b : A} (h : expands x q a) (h' : expands x q b) : expands x q (a+b) := by
    obtain ⟨f,rfl⟩ := h
    obtain ⟨g,rfl⟩ := h'
    exact ⟨fun i => f i+g i,by simp only [hc,add_mul,Finset.sum_add_distrib]⟩
  have hsum {ι : Type} [Fintype ι] (f : ι → A) (h : ∀ i, expands x q (f i)) :
      expands x q (∑ i, f i) := by
    suffices ∀ s : Finset ι, expands x q (∑ i ∈ s, f i) from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [zero_pow hq'.ne'] using hzero 0
    | @insert i s hi ih => rw [Finset.sum_insert hi]; exact hadd (h i) ih
  have hmem : a ∈ Algebra.adjoin k (Set.range x ∪ Set.range fun b : A => b^q) :=
    hx.ge trivial
  change expands x q a
  induction hmem using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ⟨i,rfl⟩ | ⟨a,rfl⟩
    · simpa using expandsTerm x hq' 1 (fun j => if j = i then 1 else 0)
    exact hzero a
  | algebraMap c =>
    obtain ⟨t,rfl⟩ := hp c
    rw [map_pow]
    exact hzero _
  | add z w _ _ h h' => exact hadd h h'
  | mul z w _ _ h h' =>
    obtain ⟨f,rfl⟩ := h
    obtain ⟨g,rfl⟩ := h'
    rw [Finset.sum_mul]
    apply hsum
    intro i
    rw [Finset.mul_sum]
    apply hsum
    intro j
    rw [mul_mul_mul_comm, ← mul_pow, ← Finset.prod_mul_distrib]
    simp only [← pow_add]
    exact expandsTerm x hq' _ _

theorem field_power_basis (k K : Type u) [Field k] [Field K] [Algebra k K]
    [IsAlgClosed k] [Algebra.EssFiniteType k K] [CharP k p] (hp : p.Prime) :
    ∃ b : ℕ, (Cardinal.toENat (Algebra.trdeg k K) : WithBot ℕ∞) = b ∧
      ∃ t : Fin b → K, Powers.Basis t p := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective _
  have : Algebra.FormallySmooth k K := Algebra.formallySmooth_of_perfectField _ _
  have h0 : Module.finrank K (Algebra.H1Cotangent k K) = 0 :=
    Module.finrank_zero_of_subsingleton
  obtain ⟨hΩ, _, h⟩ := trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent k K
  rw [h0, Nat.cast_zero, sub_zero] at h
  let b := Module.finrank K Ω[K⁄k]
  refine ⟨b,?_,?_⟩
  · rw [Cardinal.toENat_eq_natCast.mpr
      (Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k K)).symm,
      Int.ofNat_inj.mp h]
    rfl
  have ht : Module.finrank K (⋀[K]^b Ω[K⁄k]) = 1 := by
    rw [exteriorPower.finrank_eq,Nat.choose_self]
  obtain ⟨t,ht⟩ := exists_nonzero_wedge (fun x : K => x)
    (span_range_derivation k K) ht
  have hi : LinearIndependent K (fun i => D k K (t i)) := by
    by_contra hh
    exact ht ((exteriorPower.ιMulti K b).map_linearDependent _ hh)
  have hpB : PBasis k t p := by
    apply (pBasis_iff_basis_differentials (k := k) t p).mpr
    exact ⟨hi,(hi.span_eq_top_of_card_eq_finrank' (Fintype.card_fin b)).ge⟩
  have hf : Function.Bijective (Comparison.Frobenius.evaluate t p) :=
    Comparison.Frobenius.coordinatesOfBasis t hpB
  refine ⟨t,fun z => ?_⟩
  obtain ⟨c,hc⟩ := hf.2 z
  exact ⟨c,hc.symm,fun c' hc' => hf.1 (hc'.symm.trans hc.symm)⟩

theorem local_power_basis (k : Type u) [Field k] [Algebra k A]
    [IsAlgClosed k] [CharP k p] [Algebra.EssFiniteType k A] [IsLocalRing A]
    [Algebra k (ResidueField A)] [Algebra.EssFiniteType k (ResidueField A)]
    (hp : p.Prime) (he : 0 < e) {r d : ℕ}
    (t : Fin r → A) (ht : Ideal.span (Set.range t) = maximalIdeal A)
    (hd : (Cardinal.toENat (Algebra.trdeg k (ResidueField A)) : WithBot ℕ∞) + r = d) :
    ∃ x : Fin d → A, PowerCoordinates x (p^e) := by
  let K := ResidueField A
  have : Fact p.Prime := ⟨hp⟩
  have : CharP A p := CharP.of_ringHom_of_ne_zero (algebraMap k A) p hp.ne_zero
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective _
  obtain ⟨b,hb,y,hy⟩ := field_power_basis k K hp
  rw [hb] at hd
  have heq : r + b = d := by rw [add_comm]; exact_mod_cast hd
  let σ : (Fin r ⊕ Fin b) ≃ Fin d := finSumFinEquiv.trans (finCongr heq)
  let f := algebraMap A K
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  choose v hv using fun i => hf (y i)
  let x : Fin d → A := Sum.elim t v ∘ σ.symm
  have hxt : Set.range t ⊆ Set.range x := by
    rintro _ ⟨i,rfl⟩
    exact ⟨σ (.inl i),by simp [x]⟩
  have hxv : Set.range v ⊆ Set.range x := by
    rintro _ ⟨i,rfl⟩
    exact ⟨σ (.inr i),by simp [x]⟩
  let R := Algebra.adjoin k (Set.range x ∪ Set.range fun a : A => a^(p^e))
  have hR (z : K) : ∃ a ∈ R, f a = z := by
    refine Powers.span hp y hy e (fun z => ∃ a ∈ R, f a = z)
      ⟨0,R.zero_mem,map_zero _⟩ ?_ ?_ z
    · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      exact ⟨a+b,R.add_mem ha hb,map_add _ _ _⟩
    · intro z a _
      obtain ⟨w,rfl⟩ := hf z
      refine ⟨w^(p^e) * ∏ j, v j ^ a j,
        R.mul_mem (Algebra.subset_adjoin (Or.inr ⟨w,rfl⟩))
          (R.prod_mem (fun j _ => R.pow_mem
            (Algebra.subset_adjoin (Or.inl (hxv (Set.mem_range_self j)))) _)),?_⟩
      simp only [monomial,map_mul,map_pow,map_prod,hv]
  have hA : R = ⊤ := by
    apply adjoinParameters x t ht hxt (pow_pos hp.pos e)
    intro a
    obtain ⟨c,hc,he⟩ := hR (f a)
    refine ⟨c,hc,?_⟩
    rw [← show RingHom.ker f = maximalIdeal A from Ideal.mk_ker]
    exact RingHom.mem_ker.mpr (by rw [map_sub,he,sub_self])
  refine ⟨x,expansion_of_adjoin x hA (one_lt_pow₀ hp.one_lt he.ne')
    (fun a b => add_pow_char_pow ..) ?_⟩
  intro c
  exact IsAlgClosed.exists_pow_nat_eq c (pow_pos hp.pos e)

end BCHM.Bounded.Assembly
end

/-! # Absolute powers on a regular model over a parameter field -/
@[expose] public noncomputable section
open IsLocalRing KaehlerDifferential AlgebraicGeometry TopologicalSpace CategoryTheory
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
open BB
attribute [local instance] Variety.scalars
variable {k L : Type u} [Field k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
  [IsAlgClosed k] {p e d : ℕ} [CharP k p]

theorem stalk_power_basis (W : Variety L) [Algebra k W.F] [IsScalarTower k L W.F]
    (hp : p.Prime) (he : 0 < e)
    (hd : (Cardinal.toENat (Algebra.trdeg k W.F) : WithBot ℕ∞) = d)
    (x : W.S) [IsRegularLocalRing (W.S.presheaf.stalk x)] :
    ∃ t : Fin d → W.S.presheaf.stalk x, PowerCoordinates t (p^e) := by
  have := W.locallyFiniteType
  let := W.stalkScalars x
  have := W.stalk_essFinite x
  let R := W.S.presheaf.stalk x
  let K := ResidueField R
  let : Algebra k R := ((algebraMap L R).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType k R := Algebra.EssFiniteType.comp k L R
  let : Algebra L K :=
    ((Scheme.ΓSpecIso (.of L)).inv ≫ W.toSpec.appTop ≫ W.S.Γevaluation x).hom.toAlgebra
  let : Algebra k K := ((algebraMap L K).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType L K := residueField_essFiniteType L W.toSpec x
  have : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k L K
  obtain ⟨r,t,_,hr,ht,_⟩ := Resolve.extendParams (R := R) (fun _ : Fin 0 => 0)
    (linearIndependent_empty_type)
  refine local_power_basis k hp he t ht ?_
  have h := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk L W.S W.toSpec x
  rw [← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible L W.S W.toSpec,hr] at h
  change topologicalKrullDim W.S = (Cardinal.toENat (Algebra.trdeg L K) : WithBot ℕ∞) + r at h
  have := W.genericDimension.1
  have hf : (Cardinal.toENat (Algebra.trdeg L W.F) : WithBot ℕ∞) = topologicalKrullDim W.S := by
    rw [W.genericDimension.2,Cardinal.toENat_eq_natCast.mpr
      (Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 L W.F)).symm]
    rfl
  rw [← trdeg_add_eq k L (A := W.F),map_add,WithBot.coe_add,hf,h] at hd
  change (Cardinal.toENat (Algebra.trdeg k K) : WithBot ℕ∞) + r = d
  rw [← trdeg_add_eq k L (A := K),map_add,WithBot.coe_add,add_assoc]
  exact hd

end BCHM.Bounded.Assembly
end

/-! # Uniform bounds for derivations of coordinates

Linear equations on an absolute derivation presented by polynomials of
bounded degree determine values in the small fraction field. To see
this, compose the derivation with an arbitrary linear functional killing
that field. Lift the resulting derivation by the same argument used for
tangent independence.
-/
@[expose] public noncomputable section
open Filter
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000
open Resolve Ultra
variable {P F : Type u} [CommRing P] [Field F]

private lemma detect (ρ : P →+* F) (x : F)
    (h : ∀ f : F →+ F, (∀ a b, f (ρ a * b) = ρ a * f b) → f 1 = 0 → f x = 0) :
    ∃ a b, ρ b ≠ 0 ∧ ρ a = ρ b*x := by
  let K := Subfield.closure (Set.range ρ)
  have hx : x ∈ K := by
    by_contra hn
    let S := Submodule.span K ({1} : Set F)
    have hne : S.mkQ x ≠ 0 := by
      intro h
      obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
        ((Submodule.Quotient.mk_eq_zero S).mp h)
      have ha' : a.val = x := (mul_one a.val).symm.trans ha
      exact hn (ha' ▸ a.property)
    obtain ⟨L,hL⟩ := Module.Projective.exists_dual_ne_zero K hne
    let f := (K.subtype.toAddMonoidHom).comp (L.comp S.mkQ).toAddMonoidHom
    have hf (a : P) (b : F) : f (ρ a * b) = ρ a * f b := by
      let c : K := ⟨ρ a,Subfield.subset_closure (Set.mem_range_self _)⟩
      exact congrArg Subtype.val (map_smul (L.comp S.mkQ) c b)
    have hz : S.mkQ 1 = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span rfl)
    have he := h f hf (by change (L (S.mkQ 1)).val = 0; rw [hz,map_zero];rfl)
    exact hL (Subtype.ext he)
  obtain ⟨a,ha,b,hb,he⟩ := Subfield.mem_closure_iff.mp hx
  have hle : Subring.closure (Set.range ρ) ≤ ρ.range := Subring.closure_le.mpr Set.Subset.rfl
  obtain ⟨u,rfl⟩ := hle ha
  obtain ⟨v,rfl⟩ := hle hb
  by_cases hv : ρ v = 0
  · exact ⟨0,1,by simp,by simp [← he,hv]⟩
  exact ⟨u,v,hv,by rw [← he,mul_div_cancel₀ _ hv]⟩

variable {n b p d m : ℕ}

structure Tests (L F : Type u) [Field L] [Field F] (n d m : ℕ) where
  ev : Bounded.Poly n L →+* F
  test : Fin m → Bounded.Poly n L
  val : Bounded.Poly n L
  cost : ∀ j, (test j).totalDegree ≤ d
  cost' : val.totalDegree ≤ d
  deriv : Bounded.Poly n L → F
  derivation : Abs ev deriv
  fixed : ∀ j, deriv (test j) = 0 ∨ deriv (test j) = 1
  rigid : ∀ D, Abs ev D → (∀ j, D (test j) = 0) → D val = 0

def Tests.Bound {L : Type u} [Field L] (T : Tests L F n d m) (N : ℕ) : Prop :=
  ∃ a b : Bounded.Poly n L, a.totalDegree ≤ N ∧ b.totalDegree ≤ N ∧ T.ev b ≠ 0 ∧ T.ev a = T.ev b * T.deriv T.val

variable (U : Ultrafilter ℕ) (k E : ℕ → Type u) [∀ i, Field (k i)] [∀ i, Field (E i)]
  (T : ∀ i, Tests (k i) (E i) n d m)

private theorem induce_deriv :
    ∃ D, Abs (induce U (fun i => (T i).ev)) D ∧
      ∀ a, D (mk U _ a) = mk U E (fun i => (T i).deriv (a i)) := by
  choose z hz using onto U (Ultra.Poly k (Fin n))
  let D := fun x => mk U E (fun i => (T i).deriv (z x i))
  have hd (a) : D (mk U _ a) = mk U E (fun i => (T i).deriv (a i)) :=
    (mk_eq_iff U).mpr (((mk_eq_iff U).mp (hz (mk U _ a))).mono fun i h => congrArg (T i).deriv h)
  refine ⟨D,⟨fun x y => ?_,fun x y => ?_⟩,hd⟩ <;>
    obtain ⟨a,rfl⟩ := onto U _ x <;> obtain ⟨b,rfl⟩ := onto U _ y
  · rw [← map_add,hd,hd,hd,← map_add,mk_eq_iff]
    exact Eventually.of_forall fun i => (T i).derivation.1 _ _
  simp only [← map_mul,hd,induce_mk,← map_add,mk_eq_iff]
  exact Eventually.of_forall fun i => (T i).derivation.2 _ _

theorem bound_deriv (hu : (U : Filter ℕ) ≤ atTop) (hp : p.Prime) [∀ i, CharP (k i) p]
    (hr : ∀ i, pRankBound (k i) p b) :
    ∀ᶠ i in U, (T i).Bound i := by
  let R := Ultra.Poly k (Fin n)
  let P := Bounded.Poly n (Star U k)
  let g := embed U k (Fin n)
  let ρ := fun i => (T i).ev
  let a := (induce U ρ).comp g
  have : ∀ i, CharP (E i) p := fun i => CharP.of_ringHom_of_ne_zero (ρ i) p hp.ne_zero
  have : CharP (Star U E) p := star_char U E hp
  obtain ⟨D,hD,hD'⟩ := induce_deriv U k E T
  choose y hy using fun j => bounded_lift U k (Fin n) (fun i => (T i).test j) d
    (Eventually.of_forall fun i => (T i).cost j)
  obtain ⟨v,hv⟩ := bounded_lift U k (Fin n) (fun i => (T i).val) d
    (Eventually.of_forall fun i => (T i).cost')
  have hs : ∃ r s, a s ≠ 0 ∧ a r = a s * D (g v) := by
    apply detect
    intro f hf hf'
    let Δ : P → Star U E := fun t => f (D (g t))
    have he : Abs a Δ :=
      ⟨fun x y => by simp only [Δ,map_add,hD.1], fun x y => by
        simp only [Δ,map_mul,hD.2,map_add,a,RingHom.comp_apply]
        exact congrArg₂ (· + ·) (hf x _) (hf y _)⟩


    obtain ⟨δ,hδ,hδ'⟩ := lift_poly U k E hp hr ρ Δ he
    have hz : ∀ᶠ i in U, ∀ j, δ i ((T i).test j) = 0 := by
      apply eventually_all.mpr
      intro j
      have h01 : D (g (y j)) = 0 ∨ D (g (y j)) = 1 := by
        rw [show g (y j) = _ from hy j,hD',mk_zero_iff,← map_one (mk U E),mk_eq_iff]
        exact Ultrafilter.eventually_or.mp (Eventually.of_forall fun i => (T i).fixed j)
      apply (mk_zero_iff U).mp
      rw [← hδ' _ _ (hy j)]
      unfold Δ
      rcases h01 with e|e
      · rw [e,map_zero]
      rw [e,hf']
    change Δ v = 0
    rw [hδ' _ _ hv,mk_zero_iff]
    exact hz.mono fun i hi => (T i).rigid _ (hδ i) hi
  obtain ⟨r,s,hs,hr⟩ := hs
  obtain ⟨B,u,hu',hu''⟩ := bounded U k (Fin n) r
  obtain ⟨C,w,hw',hw''⟩ := bounded U k (Fin n) s
  unfold a g at hs hr
  rw [RingHom.comp_apply,hw'',induce_mk,mk_ne_zero_iff] at hs
  rw [RingHom.comp_apply,RingHom.comp_apply,hu'',hw'',induce_mk,induce_mk,hv,hD',
    ← map_mul,mk_eq_iff] at hr
  filter_upwards [hs,hr,(eventually_ge_atTop B).filter_mono hu,
    (eventually_ge_atTop C).filter_mono hu] with i hs hr hb hc
  exact ⟨u i,w i,(hu' i).trans hb,(hw' i).trans hc,hs,hr⟩

theorem uniform_deriv (p b n d m : ℕ) (hp : p.Prime) :
    ∃ N : ℕ, ∀ (k F : Type u) [Field k] [Field F] [CharP k p],
      pRankBound k p b → ∀ T : Tests k F n d m, T.Bound N := by
  by_contra! hn
  choose k F hk hF hchar hr T hn using hn
  obtain ⟨U,hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨i,hi⟩ := (bound_deriv U k F T hu hp hr).exists
  exact hn i hi

end BCHM.Bounded.Assembly
end

/-! # Absolute polynomial derivations and a separating tuple -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000
open Resolve
variable {P F : Type u} [CommRing P] [Field F] {p n r d m : ℕ}

def Fractional (ρ : P →+* F) : Prop :=
  ∀ x, ∃ a b, ρ b ≠ 0 ∧ ρ a = ρ b*x

lemma Fractional.common {ρ : P →+* F} (h : Fractional ρ)
    {ι : Type} [Fintype ι] (x : ι → F) :
    ∃ b, ρ b ≠ 0 ∧ ∃ a : ι → P, ∀ i, ρ (a i) = ρ b * x i := by
  choose a b hn he using fun i => h (x i)
  refine ⟨∏ i, b i,by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hn i,?_⟩
  choose c hc using fun i => Finset.dvd_prod_of_mem b (Finset.mem_univ i)
  refine ⟨fun i => c i * a i,fun i => ?_⟩
  rw [map_mul,he,hc i,map_mul]
  ring

theorem rigid [CharP F p] (hp : p.Prime) {ρ : P →+* F} (h : Fractional ρ)
    (z : Fin d → P) (hz : Powers.Basis (ρ ∘ z) p)
    (f : Fin r → P) (hf : RingHom.ker ρ = Ideal.span (Set.range f))
    (D : P → F) (hD : Abs ρ D) (h₀ : ∀ i, D (f i) = 0) (h₁ : ∀ i, D (z i) = 0)
    (x : P) : D x = 0 := by
  have hd (u v : P) (he : ρ u = ρ v) : D u = D v := by
    have hv : u-v ∈ Ideal.span (Set.range f) :=
      hf ▸ RingHom.mem_ker.mpr (by rw [map_sub,he,sub_self])
    obtain ⟨w,hw⟩ := Ideal.mem_span_range_iff_exists_fun.mp hv
    have hz (i) : ρ (f i) = 0 := RingHom.mem_ker.mp (hf.symm ▸
      Ideal.subset_span (Set.mem_range_self i))
    change addD ρ D hD u = addD ρ D hD v
    rw [← sub_eq_zero,← map_sub,← hw,map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    change D (w i * f i) = _
    rw [hD.2,h₀,hz,mul_zero,zero_mul,zero_add]
  obtain ⟨u,hu⟩ := (hz (ρ x)).exists
  obtain ⟨b,hb,a,ha⟩ := h.common u
  let v (i : Fin d → Fin p) := ∏ j, z j ^ (i j).val
  have he : ρ (b^p*x) = ρ (∑ i, a i ^ p * v i) := by
    rw [map_mul,map_pow,map_sum,hu,Powers.expansion,Finset.mul_sum]
    simp only [map_mul,v,map_prod,map_pow,ha,mul_pow,mul_assoc,monomial,Function.comp_apply]
  have hu (i : Fin d → Fin p) : D (v i) = 0 := by
    have hs (j) (m : ℕ) : D (z j ^ m) = 0 := by
      cases m with
      | zero =>
        rw [pow_zero]
        have h := hD.2 1 1
        simpa using h
      | succ n => rw [hD.power,h₁,mul_zero]
    unfold v
    generalize (Finset.univ : Finset (Fin d)) = s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; simpa using hD.2 1 1
    | @insert j s hj ih => rw [Finset.prod_insert hj,hD.2,hs,ih,mul_zero,mul_zero,zero_add]
  have h' := hd _ _ he
  rw [hD.2,hD.frob hp.pos,mul_zero,add_zero,map_pow] at h'
  apply (mul_eq_zero.mp (show (ρ b)^p * D x = 0 from ?_)).resolve_left (pow_ne_zero _ hb)
  rw [h']
  change addD _ _ hD _ = _
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  change D _ = _
  rw [hD.2,hD.frob hp.pos,hu,mul_zero,mul_zero,zero_add]

variable {L : Type u} [Field L] [CharP L p]
open MvPolynomial in
theorem derive_ratio (hp : p.Prime) (hr : pRankBound L p m)
    (ρ : Bounded.Poly n L →+* F) (h : Fractional ρ)
    (z : Fin d → Bounded.Poly n L) (hz : Powers.Basis (ρ ∘ z) p)
    (hdeg : ∀ j, (z j).totalDegree ≤ r) (he : Equations (RingHom.ker ρ) r)
    (D : F → F) (hD : Abs (RingHom.id F) D) (hD' : ∀ j, D (ρ (z j)) = 0 ∨ D (ρ (z j)) = 1)
    (g : Bounded.Poly n L) (hg : g.totalDegree ≤ r) :
    let N := (uniform_deriv.{u} p m n r (r+d) hp).choose
    ∃ a b : Bounded.Poly n L, a.totalDegree ≤ N ∧ b.totalDegree ≤ N ∧ ρ b ≠ 0 ∧
      ρ a = ρ b * D (ρ g) := by
  have : CharP F p := CharP.of_ringHom_of_ne_zero ρ p hp.ne_zero
  obtain ⟨f,hf,hker⟩ := he
  let T : Tests L F n r (r+d) := {
    ev := ρ
    test := Fin.append f z
    val := g
    cost := by
      intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa using hf i
      simpa using hdeg i
    cost' := hg
    deriv := D ∘ ρ
    derivation := hD.comp ρ
    fixed := by
      intro j
      refine Fin.addCases (fun i => Or.inl ?_) (fun i => ?_) j
      · have he : ρ (f i) = 0 := RingHom.mem_ker.mp
          (hker.symm ▸ Ideal.subset_span (Set.mem_range_self i))
        simp only [Fin.append_left,Function.comp_apply,he]
        exact map_zero (addD _ D hD)
      simpa using hD' i
    rigid := fun E hE h₀ => rigid hp h z hz f hker E hE
      (fun i => by simpa using h₀ (Fin.castAdd d i))
      (fun i => by simpa using h₀ (Fin.natAdd r i)) g }
  exact (uniform_deriv.{u} p m n r (r+d) hp).choose_spec L F hr T

end BCHM.Bounded.Assembly
end

/-! # A basis from chart derivatives -/
@[expose] public noncomputable section
open KaehlerDifferential MvPolynomial
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
open Resolve
variable {k L F : Type u} [Field k] [Field L] [Field F] [Algebra L F] [Algebra k F]
  [IsAlgClosed k] {p n m d : ℕ} [CharP k p]

def family (L : Type u) [Field L] (n : ℕ) (v : Fin m → L) : (Fin n ⊕ Fin m) → Bounded.Poly n L :=
  Sum.elim X C' where
  C' j := C (v j)

def PSpan (v : Fin m → L) (p : ℕ) := ∀ c : L, ∃ a : Fin m → L, c = ∑ i, a i ^ p * v i

theorem family_span (k : Type u) [Field k] [Algebra k F] [CharP k p]
    (hp : p.Prime) (v : Fin m → L) (hv : PSpan v p) (x : Fin n → F)
    (hf : Fractional (aeval (R := L) x).toRingHom) :
    Submodule.span F (Set.range fun j =>
      D k F (aeval x (family L n v j))) = ⊤ := by
  let V := Submodule.span F (Set.range fun j => D k F (aeval x (family L n v j)))
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap k F) p hp.ne_zero
  have h (a : Bounded.Poly n L) : D k F (aeval x a) ∈ V := by
    induction a using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨b,rfl⟩ := hv c
      rw [map_sum,map_sum,map_sum]
      refine V.sum_mem (fun j _ => ?_)
      rw [map_mul,map_mul,map_pow,map_pow,Derivation.leibniz,Derivation.leibniz_pow,
        ← Nat.cast_smul_eq_nsmul F,CharP.cast_eq_zero F p,zero_smul,smul_zero,add_zero]
      exact V.smul_mem _ (Submodule.subset_span ⟨.inr j,rfl⟩)
    | add a b ha hb => rw [map_add,map_add]; exact V.add_mem ha hb
    | mul_X a j ha =>
      rw [map_mul,Derivation.leibniz]
      exact V.add_mem (V.smul_mem _ (Submodule.subset_span ⟨.inl j,rfl⟩)) (V.smul_mem _ ha)
  apply top_unique
  rw [← span_range_derivation k F,Submodule.span_le]
  rintro _ ⟨z,rfl⟩
  obtain ⟨a,b,hb,he⟩ := hf z
  have hz : z = aeval x a / aeval x b := (div_eq_iff hb).mpr (he.trans (mul_comm _ _)) |>.symm
  rw [hz,Derivation.leibniz_div]
  exact V.smul_mem _ (V.sub_mem (V.smul_mem _ (h _)) (V.smul_mem _ (h _)))

def component (k : Type u) [Field k] [Algebra k F] (B : Module.Basis (Fin d) F Ω[F⁄k])
    (i : Fin d) (x : F) := B.repr (D k F x) i

omit [IsAlgClosed k] in
theorem component_deriv (B : Module.Basis (Fin d) F Ω[F⁄k]) (i : Fin d) :
    Abs (RingHom.id F) (component k B i) := by
  constructor
  · intro x y
    simp [component]
  intro x y
  simp [component,Derivation.leibniz]

theorem choose_tuple (hp : p.Prime) (v : Fin m → L) (hv : PSpan v p) (x : Fin n → F)
    (hf : Fractional (aeval (R := L) x).toRingHom)
    [Module.Finite F Ω[F⁄k]] (hd : Module.finrank F Ω[F⁄k] = d) :
    ∃ (z : Fin d → Bounded.Poly n L) (B : Module.Basis (Fin d) F Ω[F⁄k]),
      (∀ i, z i ∈ Set.range (family L n v)) ∧
      (∀ i, B i = D k F (aeval x (z i))) ∧
      Powers.Basis (fun i => aeval x (z i)) p := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap k F) p hp.ne_zero
  have ht : Module.finrank F (⋀[F]^d Ω[F⁄k]) = 1 := by
    rw [exteriorPower.finrank_eq,hd,Nat.choose_self]
  let t (j : ULift.{u} (Fin n ⊕ Fin m)) := aeval x (family L n v j.down)
  have ht' : Submodule.span F (Set.range fun j => D k F (t j)) = ⊤ := by
    exact (congrArg (Submodule.span F)
      (ULift.down_surjective.range_comp (fun j => D k F (aeval x (family L n v j))))).trans
        (family_span k hp v hv x hf)
  obtain ⟨u,hu⟩ := exists_nonzero_wedge t ht' ht
  let z := fun i => family L n v (u i).down
  let w := fun i => aeval x (z i)
  have hi : LinearIndependent F (fun i => D k F (w i)) := by
    by_contra hh
    exact hu ((exteriorPower.ιMulti F d).map_linearDependent _ hh)
  have hs := hi.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin d).trans hd.symm)
  let B := Module.Basis.mk hi hs.ge
  refine ⟨z,B,fun i => Set.mem_range_self _,fun i => Module.Basis.mk_apply _ _ _,?_⟩
  have hpB := (pBasis_iff_basis_differentials (k := k) w p).mpr ⟨hi,hs.ge⟩
  have hf : Function.Bijective (Comparison.Frobenius.evaluate w p) :=
    Comparison.Frobenius.coordinatesOfBasis w hpB
  intro a
  obtain ⟨c,hc⟩ := hf.2 a
  exact ⟨c,hc.symm,fun c' hc' => hf.1 (hc'.symm.trans hc.symm)⟩

theorem chosen_deriv {B : Module.Basis (Fin d) F Ω[F⁄k]} {z : Fin d → F}
    (h : ∀ i, B i = D k F (z i)) (i j : Fin d) :
    component k B i (z j) = 0 ∨ component k B i (z j) = 1 := by
  rw [component,← h,B.repr_self]
  by_cases he : j = i <;> simp [he]

end BCHM.Bounded.Assembly
end

/-! # Clearing the denominators of absolute coordinate derivatives -/
@[expose] public noncomputable section
open KaehlerDifferential MvPolynomial AlgebraicGeometry
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000
open GrowthBound
attribute [local instance] Variety.scalars
variable {k L F : Type u} [Field k] [Field L] [Field F] [Algebra L F] [Algebra k F]
  {W : Variety L} {H : Divisor W} {p b n m d r : ℕ} {s : Fin n → W.F}

theorem common_section {ι : Type} [Fintype ι] (x : ι → W.F)
    (h : ∀ i, ∃ u ∈ complete H m, u ≠ 0 ∧ u * x i ∈ complete H m) :
    ∃ u ∈ complete H (Fintype.card ι * m), u ≠ 0 ∧
      ∀ i, u * x i ∈ complete H (Fintype.card ι * m) := by
  choose v hv hn he using h
  have prod (z : ι → W.F) (hz : ∀ i, z i ∈ complete H m) (A : Finset ι) :
      ∏ i ∈ A, z i ∈ complete H (A.card * m) := by
    induction A using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty,Finset.card_empty,zero_mul]
      exact (unroundedSectionTest _ _ _ _ one_ne_zero).mpr (fun Q _ => by simp [ord])
    | @insert i A hi ih =>
      rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul,add_comm]
      exact Separation.cmul (hz _) ih
  refine ⟨∏ i, v i,prod v hv _,Finset.prod_ne_zero_iff.mpr fun i _ => hn i,fun i => ?_⟩
  let z (j) := v j * if j = i then x j else 1
  have hz (j) : z j ∈ complete H m := by
    unfold z
    split
    · exact he _
    rw [mul_one]
    exact hv _
  simpa only [z,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,
    ↓reduceIte,Finset.card_univ] using prod z hz Finset.univ

theorem coordinate_map {E : Type u} [Field E] [Algebra L E] (τ : F ≃ₐ[L] E)
    (x : Fin n → F) (a : Bounded.Poly n L) :
    τ (aeval x a) = aeval (fun i => τ (x i)) a := by
  have he : τ.toAlgHom.comp (aeval (R := L) x) = aeval (fun i => τ (x i)) := by
    ext i
    simp
  exact DFunLike.congr_fun he a

theorem fraction_chart (he : Embedding H s) (i : Fin n) (τ : F ≃ₐ[L] W.F) :
    Fractional (aeval (R := L) (fun j => τ.symm (s j/s i))).toRingHom := by
  obtain ⟨U,hU,hf,_,hr⟩ := he.2.2.2 i
  have := functionField_isFractionRing_of_isAffineOpen W.S U hf
  have h (x : Γ(W.S,U)) :
      ∃ a : Bounded.Poly n L, aeval (fun j => τ.symm (s j/s i)) a =
        τ.symm (W.S.germToFunctionField U x) := by
    have h : W.S.germToFunctionField U x ∈ Algebra.adjoin L (Set.range fun j => s j/s i) :=
      (Set.ext_iff.mp hr _).mp ⟨x,rfl⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    obtain ⟨a,ha⟩ := h
    refine ⟨a,?_⟩
    rw [← ha]
    exact (coordinate_map τ.symm _ _).symm
  intro z
  obtain ⟨x,y,hy,hz⟩ := IsFractionRing.div_surjective Γ(W.S,U) (τ z)
  obtain ⟨a,ha⟩ := h x
  obtain ⟨b,hb⟩ := h y
  have hy' : W.S.germToFunctionField U y ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Γ(W.S,U) W.F)).mpr (nonZeroDivisors.ne_zero hy)
  refine ⟨a,b,hb.symm ▸ (map_ne_zero_iff _ τ.symm.injective).mpr hy',?_⟩
  apply τ.injective
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_mul,ha,hb,AlgEquiv.apply_symm_apply]
  exact (div_eq_iff hy').mp hz |>.trans (mul_comm _ _)

def cost (p b n d r : ℕ) (hp : p.Prime) : ℕ :=
  d * (n + p^b) * (uniform_deriv.{u} p b n r (r+d) hp).choose

structure Bounds (k : Type u) [Field k] [Algebra k F] (p b d m : ℕ)
    (H : Divisor W) (s : Fin n → W.F) (τ : F ≃ₐ[L] W.F) where
  i : Fin n
  v : Fin (p^b) → L
  spans : PSpan v p
  B : Module.Basis (Fin d) F Ω[F⁄k]
  z : Fin d → F
  power : Powers.Basis z p
  frame : ∀ j, B j = D k F (z j)
  regular : ∀ j, z j ∈ Set.range (fun j => τ.symm (s j/s i)) ∪
    Set.range (fun j => algebraMap L F (v j))
  u : W.F
  mem : u ∈ complete H m
  nz : u ≠ 0
  slopes : ∀ a j, u * τ (component k B a (τ.symm (s j/s i))) ∈ complete H m
  ground : ∀ a j, u * τ (component k B a (algebraMap L F (v j))) ∈ complete H m

theorem denominator [IsAlgClosed k] [CharP k p] [CharP L p]
    [Module.Finite F Ω[F⁄k]] (hp : p.Prime) (hl : pRankBound L p b)
    (hd : Module.finrank F Ω[F⁄k] = d) (τ : F ≃ₐ[L] W.F)
    (hx : IsNormal W.S) (he : Embedding H s) (i : Fin n)
    (hr : 0 < r)
    (heq : Equations (RingHom.ker (aeval (R := L) (fun j => τ.symm (s j/s i))).toRingHom) r) :
    Nonempty (Bounds k p b d (cost.{u} p b n d r hp) H s τ) := by
  obtain ⟨v,hv⟩ := hl
  let x (j) := τ.symm (s j/s i)
  let ρ := (aeval (R := L) x).toRingHom
  let t := family L n v
  have hf : Fractional ρ := fraction_chart he i τ
  obtain ⟨z,B,hz,hB,hpB⟩ := choose_tuple hp v hv x hf hd
  have ht (j) : (t j).totalDegree ≤ r := by
    rcases j with j|j
    · change (X (R := L) j).totalDegree ≤ r
      simpa using Nat.succ_le_of_lt hr
    change (C (v j) : Bounded.Poly n L).totalDegree ≤ r
    simp
  have hdeg (j) : (z j).totalDegree ≤ r := by
    obtain ⟨l,e⟩ := hz j
    exact e ▸ ht l
  let N := (uniform_deriv.{u} p b n r (r+d) hp).choose
  let y (j : Fin d × (Fin n ⊕ Fin (p^b))) := τ (component k B j.1 (ρ (t j.2)))
  have hy (j) : ∃ u ∈ complete H N, u ≠ 0 ∧ u * y j ∈ complete H N := by
    obtain ⟨a,c,ha,hc,hn,h⟩ := derive_ratio hp (m := b) ⟨v,hv⟩ ρ hf z hpB hdeg heq
      _ (component_deriv B j.1) (chosen_deriv hB j.1) (t j.2) (ht _)
    have hs (q : Bounded.Poly n L) (hq : q.totalDegree ≤ N) :
        (s i)^N * τ (ρ q) ∈ complete H N := by
      rw [← nsmul_complete]
      have hτ : τ (ρ q) = aeval (fun j => s j/s i) q := by
        change τ (aeval x q) = _
        rw [coordinate_map]
        simp [x,Function.comp_def]
      rw [hτ]
      exact bounded_eval hx he i _ (fun j => ⟨j,rfl⟩) N q hq
    refine ⟨_,hs c hc,mul_ne_zero (pow_ne_zero _ (he.2.1 i).1)
      ((map_ne_zero_iff _ τ.injective).mpr hn),?_⟩
    rw [mul_assoc,show τ (ρ c) * y j = τ (ρ a) from by rw [h,map_mul]]
    exact hs a ha
  obtain ⟨u,hu,hn,hs⟩ := common_section y hy
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] at hu hs
  refine ⟨⟨i,v,hv,B,ρ ∘ z,hpB,hB,fun j => ?_,u,hu,hn,fun a j => ?_,fun a j => ?_⟩⟩
  · obtain ⟨l,hl⟩ := hz j
    rw [Function.comp_apply,← hl]
    rcases l with l|l
    · exact Or.inl ⟨l,(aeval_X (R := L) x l).symm⟩
    exact Or.inr ⟨l,(aeval_C x (v l)).symm⟩
  · simpa [y,ρ,t,family,x,cost,N] using hs (a,.inl j)
  · simpa [y,ρ,t,family,family.C',cost,N] using hs (a,.inr j)

end BCHM.Bounded.Assembly
end

/-! # Control of a derivation in all regular local rings -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
open Resolve
attribute [local instance] Variety.scalars
variable {k L F : Type u} [Field k] [Field L] [Field F] [Algebra L F] [Algebra k F]
  {W : Variety L} {H : Divisor W} {p b n m d : ℕ} {s : Fin n → W.F}
  {R : Subring F} {D : F → F} {α : F}

def stable (R : Subring F) (D : F → F) (hD : Abs (RingHom.id F) D) (α : F) : Subring F where
  carrier := {x | x ∈ R ∧ α*D x ∈ R}
  zero_mem' := ⟨R.zero_mem,by rw [show D 0 = 0 from map_zero (addD _ _ hD),mul_zero];exact R.zero_mem⟩
  add_mem' := fun {x y} hx hy => ⟨R.add_mem hx.1 hy.1,by
    rw [hD.1,mul_add]; exact R.add_mem hx.2 hy.2⟩
  neg_mem' := fun {x} hx => ⟨R.neg_mem hx.1,by
    rw [show D (-x) = -D x from map_neg (addD _ _ hD) x,mul_neg]; exact R.neg_mem hx.2⟩
  one_mem' := ⟨R.one_mem,by
    have h : D 1 = 0 := by simpa using hD.2 1 1
    rw [h,mul_zero];exact R.zero_mem⟩
  mul_mem' := fun {x y} hx hy => ⟨R.mul_mem hx.1 hy.1,by
    rw [hD.2,RingHom.id_apply,RingHom.id_apply,mul_add,mul_left_comm α x,mul_left_comm α y]
    exact R.add_mem (R.mul_mem hx.1 hy.2) (R.mul_mem hy.1 hx.2)⟩

theorem stable_fraction (hD : Abs (RingHom.id F) D) {x y w : F} (hy : y ∈ R)
    (hw : w ∈ R) (he : w * y = 1) (hx : x*y ∈ stable R D hD α)
    (hy' : α * D y ∈ R) : x ∈ stable R D hD α := by
  have hx' : x ∈ R := by
    simpa [mul_comm w y ▸ he,mul_assoc] using R.mul_mem hx.1 hw
  have h : α*D x = w*(α*D (x*y) - x*(α*D y)) := by
    rw [hD.2,RingHom.id_apply,RingHom.id_apply]
    linear_combination -(α*D x) * he
  exact ⟨hx',h.symm ▸ R.mul_mem hw (R.sub_mem hx.2 (R.mul_mem hx' hy'))⟩

theorem coordinate_change (hD : Abs (RingHom.id F) D) (t : Fin n → F) (i j : Fin n)
    (hn : ∀ a, t a ≠ 0) (ht : ∀ a, t a / t j ∈ R)
    (hs : ∀ a, α * D (t a / t i) ∈ R) (a : Fin n) :
    t a / t j ∈ stable R D hD α := by
  have h : D (t a / t i) =
      (t a/t j)*D (t j/t i) + (t j/t i)*D (t a/t j) := by
    rw [← show (t a/t j)*(t j/t i) = t a/t i from div_mul_div_cancel₀ (hn j),hD.2]
    rfl
  have he : α * D (t a/t j) = t i/t j * (α*D (t a/t i) - t a/t j*(α*D (t j/t i))) := by
    rw [h,mul_add,mul_left_comm α (t a/t j),add_sub_cancel_left,
      mul_left_comm α (t j/t i),← mul_assoc,div_mul_div_cancel₀ (hn j),div_self (hn i),one_mul]
  exact ⟨ht a,he.symm ▸ R.mul_mem (ht _) (R.sub_mem (hs a) (R.mul_mem (ht a) (hs j)))⟩

theorem stable_adjoin [CharP F p] (hp : p.Prime) (hD : Abs (RingHom.id F) D)
    (v : Fin m → L) (hv : PSpan v p) (x : Fin n → F)
    (h₀ : ∀ c, algebraMap L F c ∈ R)
    (h₁ : ∀ j, α * D (algebraMap L F (v j)) ∈ R)
    (hx : ∀ i, x i ∈ stable R D hD α) :
    ∀ z ∈ Algebra.adjoin L (Set.range x), z ∈ stable R D hD α := by
  let S := stable R D hD α
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz => obtain ⟨i,rfl⟩ := hz; exact hx i
  | algebraMap c =>
    obtain ⟨a,rfl⟩ := hv c
    rw [map_sum]
    refine S.sum_mem (fun j _ => ?_)
    rw [map_mul,map_pow]
    refine S.mul_mem ⟨R.pow_mem (h₀ _) _,?_⟩ ⟨h₀ _,h₁ j⟩
    rw [hD.frob hp.pos,mul_zero]
    exact R.zero_mem
  | add _ _ _ _ h h' => exact S.add_mem h h'
  | mul _ _ _ _ h h' => exact S.mul_mem h h'

variable {τ : F ≃ₐ[L] W.F}

def germ (τ : F ≃ₐ[L] W.F) (y : W.S) : W.S.presheaf.stalk y →+* F :=
  τ.symm.toRingHom.comp (algebraMap _ W.S.functionField)

theorem germ_scalar (y : W.S) (c : L) : algebraMap L F c ∈ (germ τ y).range := by
  let z := W.toSpec.appTop ((Scheme.ΓSpecIso (.of L)).inv c)
  refine ⟨W.S.presheaf.germ ⊤ y trivial z,?_⟩
  unfold germ
  rw [RingHom.comp_apply,W.S.algebraMap_germ_eq_germToFunctionField trivial]
  exact τ.symm.commutes _

theorem germ_fraction (he : Embedding H s) {i : Fin n} {y : W.S}
    (hi : GeneratesAt H 1 (s i) y) (hD : Abs (RingHom.id F) D)
    (hs : ∀ z ∈ Algebra.adjoin L (Set.range fun j => τ.symm (s j/s i)),
      z ∈ stable (germ τ y).range D hD α) (x : W.S.presheaf.stalk y) :
    α * D (germ τ y x) ∈ (germ τ y).range := by
  obtain ⟨U,hU,hf,hg,hu⟩ := he.2.2.2 i
  have hy : y ∈ U := (hg y).mpr hi
  let A := Γ(W.S,U)
  let R := W.S.presheaf.stalk y
  let φ := W.S.presheaf.germ U y hy
  let := W.S.presheaf.algebra_section_stalk ⟨y,hy⟩
  let M := (hf.primeIdealOf ⟨y,hy⟩).asIdeal.primeCompl
  have : IsLocalization M R := hf.isLocalization_stalk ⟨y,hy⟩
  have hφ (z : A) : germ τ y (algebraMap A R z) ∈ stable (germ τ y).range D hD α := by
    have hz : W.S.germToFunctionField U z ∈ Algebra.adjoin L (Set.range fun j => s j/s i) :=
      hu.le (Set.mem_range_self _)
    rw [Algebra.adjoin_range_eq_range_aeval] at hz
    obtain ⟨a,ha⟩ := hz
    apply hs
    rw [Algebra.adjoin_range_eq_range_aeval]
    refine ⟨a,?_⟩
    change MvPolynomial.aeval (fun j => τ.symm (s j / s i)) a = τ.symm (algebraMap _ W.S.functionField (φ z))
    rw [W.S.algebraMap_germ_eq_germToFunctionField hy,← ha]
    exact (coordinate_map τ.symm (fun j => s j/s i) a).symm
  obtain ⟨⟨a,b⟩,hb⟩ := IsLocalization.surj M x
  obtain ⟨c,hc⟩ := (IsLocalization.map_units R b).exists_left_inv
  have hz : germ τ y x * germ τ y (algebraMap A R b.val) ∈ stable (germ τ y).range D hD α := by
    rw [← map_mul,hb]
    exact hφ a
  exact (stable_fraction hD (hφ b.val).1 (show germ τ y c ∈ (germ τ y).range from ⟨c,rfl⟩)
    (by rw [← map_mul,hc,map_one]) hz (hφ b.val).2).2

end BCHM.Bounded.Assembly
end

/-! # Bounds on the determinant of a change of frame -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000
open scoped Matrix
open Resolve
attribute [local instance] Variety.scalars
variable {k L F : Type u} [Field k] [Field L] [Field F] [Algebra L F] [Algebra k F]
  {W : Variety L} {H : Divisor W} {p b n m d : ℕ} {s : Fin n → W.F} {τ : F ≃ₐ[L] W.F}

theorem localize_section (hx : IsNormal W.S) (he : Embedding H s) {y : W.S} {i : Fin n}
    (hi : GeneratesAt H 1 (s i) y) {v : W.F} (hv : v ∈ complete H m) :
    τ.symm (v / (s i)^m) ∈ (germ τ y).range := by
  rw [← GrowthBound.nsmul_complete] at hv
  obtain ⟨z,hz⟩ := Pairing.section_germ hx
    (Loss.power_equation (base_equation he _ _ hi) m) hv
  refine ⟨z,congrArg τ.symm ?_⟩
  rw [hz,inv_pow,mul_comm,div_eq_mul_inv]

theorem localize_ratio (hx : IsNormal W.S) (he : Embedding H s) {y : W.S} {i : Fin n}
    (hi : GeneratesAt H 1 (s i) y) (j : Fin n) :
    τ.symm (s j / s i) ∈ (germ τ y).range := by
  simpa only [pow_one] using (localize_section (τ := τ) hx he hi (he.2.1 j).2)

theorem Bounds.atPoint [CharP F p] (C : Bounds k p b d m H s τ) (hp : p.Prime)
    (hx : IsNormal W.S) (he : Embedding H s) {y : W.S} {i : Fin n}
    (hi : GeneratesAt H 1 (s i) y) (j : Fin d) (t : W.S.presheaf.stalk y) :
    τ.symm (C.u / (s i)^m) * component k C.B j (germ τ y t) ∈ (germ τ y).range := by
  let D := component k C.B j
  let δ := τ.symm (C.u / (s i)^m)
  have hs (x) (h : C.u * τ x ∈ complete H m) : δ * x ∈ (germ τ y).range := by
    have h' := localize_section (τ := τ) hx he hi h
    rw [mul_div_right_comm,map_mul,AlgEquiv.symm_apply_apply] at h'
    exact h'
  refine germ_fraction he hi (component_deriv C.B j)
    (stable_adjoin hp _ C.v C.spans _ (germ_scalar y) (fun a => hs _ (C.ground j a)) ?_) t
  let r := τ.symm ∘ s
  have hn (a) : r a ≠ 0 := (map_ne_zero_iff _ τ.symm.injective).mpr (he.2.1 a).1
  have ht (a) : r a / r i ∈ (germ τ y).range := by
    simpa only [map_div₀,D,r,Function.comp_apply] using localize_ratio (τ := τ) hx he hi a
  have h (a) : δ * D (r a / r C.i) ∈ (germ τ y).range := by
    simpa only [map_div₀,D,r,Function.comp_apply] using hs _ (C.slopes j a)
  intro a
  rw [map_div₀]
  exact coordinate_change (component_deriv C.B j) r C.i i hn ht h a

private theorem wedge_scaled (B : Module.Basis (Fin d) F Ω[F⁄k]) (w z : Fin d → F)
    (hb : ∀ i, B i = D k F (z i)) (δ : F) :
    δ^d • BB.wedgeDeriv k w = (Matrix.of fun i j => δ * component k B j (w i)).det •
      BB.wedgeDeriv k z := by
  let f := exteriorPower.ιMulti F d (M := Ω[F⁄k])
  have hf : f = B.det.smulRight (f B) := by
    refine Module.Basis.ext_alternating B fun i h => ?_
    let σ : Equiv.Perm (Fin d) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change f (B ∘ σ) = (B.det.smulRight (f B)) (B ∘ σ)
    simp [AlternatingMap.map_perm,Module.Basis.det_self]
  let v := fun i => δ • D k F (w i)
  have h : f v = δ^d • BB.wedgeDeriv k w := by
    unfold v
    simpa only [f,BB.wedgeDeriv,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      f.map_smul_univ (fun _ => δ) (fun i => D k F (w i))
  rw [← h,congrArg (fun g => g v) hf,AlternatingMap.smulRight_apply]
  have he : f B = BB.wedgeDeriv k z := by
    exact congrArg f (funext hb)
  rw [he]
  congr 1
  rw [Module.Basis.det_apply]
  have hmat : B.toMatrix v = (Matrix.of fun i j => δ * component k B j (w i))ᵀ := by
    ext i j
    simp [Module.Basis.toMatrix_apply,v,component]
  rw [hmat,Matrix.det_transpose]

theorem Bounds.wedge [CharP F p] (C : Bounds k p b d m H s τ) (hp : p.Prime)
    (hx : IsNormal W.S) (he : Embedding H s) {y : W.S} {i : Fin n}
    (hi : GeneratesAt H 1 (s i) y) (w : Fin d → W.S.presheaf.stalk y) :
    ∃ c : W.S.presheaf.stalk y, τ.symm (C.u / (s i)^m)^d • BB.wedgeDeriv k (germ τ y ∘ w) =
      germ τ y c • BB.wedgeDeriv k C.z := by
  choose t ht using fun a j => C.atPoint hp hx he hi j (w a)
  refine ⟨(Matrix.of t).det,?_⟩
  rw [wedge_scaled C.B _ C.z C.frame,RingHom.map_det]
  congr 2
  ext a j
  exact (ht a j).symm

end BCHM.Bounded.Assembly
end

/-! # Absolute differential lattices on a variety over a parameter field -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory KaehlerDifferential TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000
open BB
attribute [local instance] Variety.scalars
variable {k L F : Type u} [Field k] [Field L] [Field F] [Algebra L F] [Algebra k F]
  {W : Variety L} {p e n d q : ℕ} {τ : F ≃ₐ[L] W.F} {ω : ⋀[F]^d Ω[F⁄k]}

def FrameAt (τ : F ≃ₐ[L] W.F) (ω : ⋀[F]^d Ω[F⁄k]) (y : W.S) (a : F) : Prop :=
  ∃ (q : ℕ) (w : Fin d → W.S.presheaf.stalk y), 0 < q ∧ (q : F) = 0 ∧
    PowerCoordinates w q ∧ ω = a • wedgeDeriv k (germ τ y ∘ w)

lemma generic (τ : F ≃ₐ[L] W.F) {y : W.S} {w : Fin d → W.S.presheaf.stalk y}
    (hq : 0 < q) (hw : PowerCoordinates w q) : PowerCoordinates (germ τ y ∘ w) q := by
  intro x
  obtain ⟨v,hv⟩ := genericCoordinates (X := W) hq hw (τ x)
  refine ⟨τ.symm ∘ v,?_⟩
  have h := congrArg τ.symm hv
  simp only [Function.comp_apply]
  simp only [AlgEquiv.symm_apply_apply,map_sum,map_mul,map_pow,map_prod] at h
  exact h


lemma FrameAt.specialize {x y : W.S} (h : y ⤳ x) {a : F}
    (ha : FrameAt τ ω x a) : FrameAt τ ω y a := by
  obtain ⟨q,w,hq,hc,hw,ha⟩ := ha
  obtain ⟨v,hv,he⟩ := localizedCoordinates (X := W) hq hw h
  refine ⟨q,v,hq,hc,hv,?_⟩
  exact ha.trans (congrArg (fun f : Fin d → W.F => a • wedgeDeriv k (τ.symm ∘ f)) he.symm)

lemma FrameAt.ne_zero {y : W.S} {a : F} (h : FrameAt τ ω y a) (hω : ω ≠ 0) : a ≠ 0 := by
  obtain ⟨_,_,_,_,_,he⟩ := h
  exact fun ha => hω (by rw [he,ha,zero_smul])

lemma FrameAt.le (hω : ω ≠ 0) (P : Prime W) {a b : F} (ha : FrameAt τ ω P.val a)
    (z : Fin d → F) (hz : ∀ i, z i ∈ (germ τ P.val).range)
    (hb : ω = b • wedgeDeriv k z) : ord P (τ b) ≤ ord P (τ a) := by
  obtain ⟨q,w,_,hc,hw,he⟩ := ha
  let R := W.S.presheaf.stalk P.val
  letI : Algebra R F := (germ τ P.val).toAlgebra
  choose v hv using hz
  obtain ⟨c,hc'⟩ := hw.wedge k hc v
  have hh : wedgeDeriv k z = germ τ P.val c • wedgeDeriv k (germ τ P.val ∘ w) := by
    rw [← funext hv]
    exact hc'
  have hn : wedgeDeriv k (germ τ P.val ∘ w) ≠ 0 :=
    fun h => hω (by rw [he,h,smul_zero])
  rw [hh,← mul_smul] at hb
  have heq := smul_left_injective F hn (hb.symm.trans he)
  have h₀ : b ≠ 0 := fun h => hω (by rw [hb,h,zero_mul,zero_smul])
  have h₁ : c ≠ 0 := fun h => hω (by rw [hb,h,map_zero,mul_zero,zero_smul])
  have he' : τ a = τ b * algebraMap R W.S.functionField c := by
    rw [← heq,map_mul]
    exact congrArg (τ b * ·) (τ.apply_symm_apply _)
  rw [he',ord,ord,Scheme.ord_mul ((map_ne_zero_iff _ τ.injective).mpr h₀)
    (Scheme.algebraMap_functionField_ne_zero h₁)]
  exact le_add_of_nonneg_right (Scheme.ord_algebraMap_nonneg h₁)

lemma FrameAt.eq_order (hω : ω ≠ 0) (P : Prime W) {a b : F}
    (ha : FrameAt τ ω P.val a) (hb : FrameAt τ ω P.val b) : ord P (τ a) = ord P (τ b) := by
  have h (a b : F) (ha : FrameAt τ ω P.val a) (hb : FrameAt τ ω P.val b) :
      ord P (τ a) ≤ ord P (τ b) := by
    obtain ⟨_,w,_,_,_,he⟩ := ha
    exact hb.le hω P _ (fun i => ⟨w i,rfl⟩) he
  exact le_antisymm (h a b ha hb) (h b a hb ha)

def AbsoluteFrame (τ : F ≃ₐ[L] W.F) (ω : ⋀[F]^d Ω[F⁄k]) (K : Divisor W) : Prop :=
  ∀ P : Prime W, ∃ a, FrameAt τ ω P.val a ∧ K P = (ord P (τ a) : ℝ)

theorem AbsoluteFrame.equation {K : Divisor W} (h : AbsoluteFrame τ ω K)
    (hω : ω ≠ 0) {y : W.S} {a : F} (ha : FrameAt τ ω y a) :
    LocalEquation K y (τ a) := by
  apply equationOfOrder _ _ _ ((map_ne_zero_iff _ τ.injective).mpr (ha.ne_zero hω))
  intro P hP
  obtain ⟨b,hb,he⟩ := h P
  rw [he,hb.eq_order hω P (ha.specialize hP)]

section
variable [Algebra k L] [IsScalarTower k L F] [Algebra.EssFiniteType k L]
  [IsAlgClosed k] [CharP k p] {X : Variety k}

theorem powers_on_model (τ : F ≃ₐ[L] W.F)
    (hp : p.Prime) (he : 0 < e)
    (hd : (Cardinal.toENat (Algebra.trdeg k F) : WithBot ℕ∞) = d)
    (x : W.S) [IsRegularLocalRing (W.S.presheaf.stalk x)] (ω : ⋀[F]^d Ω[F⁄k]) :
    ∃ (a : F) (w : Fin d → W.S.presheaf.stalk x), PowerCoordinates w (p^e) ∧
      ω = a • wedgeDeriv k (germ τ x ∘ w) ∧ FrameAt τ ω x a := by
  letI : Algebra k W.F := (τ.toRingEquiv.toRingHom.comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k L W.F := IsScalarTower.of_algebraMap_eq fun c => by
    change τ (algebraMap k F c) = _
    rw [IsScalarTower.algebraMap_apply k L F,τ.commutes]
  let ρ : F ≃ₐ[k] W.F := AlgEquiv.ofCommutes τ.toRingEquiv fun _ => rfl
  rw [ρ.trdeg_eq] at hd
  obtain ⟨w,hw⟩ := stalk_power_basis W hp he hd x
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap k F) p hp.ne_zero
  have hc : ((p^e:ℕ) : F) = 0 := by simp [CharP.cast_eq_zero F p,zero_pow he.ne']
  have hq := pow_pos hp.pos e
  obtain ⟨a,ha⟩ := (generic τ hq hw).frame k hc ω
  exact ⟨a,w,hw,ha,_,w,hq,hc,hw,ha⟩

theorem AbsoluteFrame.cartier {K : Divisor W} (h : AbsoluteFrame τ ω K)
    (hp : p.Prime) (hω : ω ≠ 0)
    (hd : (Cardinal.toENat (Algebra.trdeg k F) : WithBot ℕ∞) = d)
    (hw : ∀ x : W.S, IsRegularLocalRing (W.S.presheaf.stalk x)) : Cartier K := by
  refine Session1.cartier_of_frames fun x => ?_
  have := hw x
  obtain ⟨a,_,_,_,ha⟩ := powers_on_model τ hp (Nat.succ_pos 0) hd x ω
  exact ⟨τ a,h.equation hω ha⟩

end
end BCHM.Bounded.Assembly
end

/-! # The absolute canonical divisor and its uniform upper bound -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory KaehlerDifferential TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000
open BB
attribute [local instance] Variety.scalars
variable {k L F : Type u} [Field k] [Field L] [Field F] [Algebra L F] [Algebra k F]
  {W : Variety L} {p e n d b m : ℕ} {τ : F ≃ₐ[L] W.F} {ω : ⋀[F]^d Ω[F⁄k]}
  {s : Fin n → W.F} {H : Divisor W}

theorem Bounds.upper [CharP F p] (C : Bounds k p b d m H s τ)
    (hp : p.Prime) (hx : IsNormal W.S) (he : Embedding H s)
    (hω : ω ≠ 0) {a : F} (ha : ω = a • wedgeDeriv k C.z)
    (P : Prime W) {f : F} (hf : FrameAt τ ω P.val f) :
    (ord P (τ f) : ℝ) ≤ (ord P (τ a) : ℝ) + d * ((ord P C.u : ℝ) + m * H P) := by
  obtain ⟨i,hi,U,hU,hg⟩ := he.2.2.1 P.val
  let u := C.u / s i ^ m
  have hn : u ≠ 0 := div_ne_zero C.nz (pow_ne_zero _ hi)
  have heq : (ord P u : ℝ) = (ord P C.u : ℝ) + m * H P := by
    have h := hg P hU
    rw [Nat.cast_one,one_mul] at h
    unfold u ord
    rw [Scheme.ord_div _ C.nz (pow_ne_zero _ hi),Scheme.ord_pow]
    push_cast
    rw [show H P = - (Scheme.ord (s i) P.val : ℝ) from eq_neg_of_add_eq_zero_right h]
    ring
  have h₁ := hf.ne_zero hω
  have h₂ : a ≠ 0 := fun h => hω (by rw [ha,h,zero_smul])
  obtain ⟨_,w,_,_,_,hw⟩ := hf
  obtain ⟨c,hc⟩ := C.wedge hp hx he ⟨hi,U,hU,hg⟩ w
  have hz : wedgeDeriv k C.z ≠ 0 := fun h => hω (by rw [ha,h,smul_zero])
  have hc' : (τ.symm u)^d * a = f * germ τ P.val c := by
    apply smul_left_injective F hz
    dsimp only [u]
    rw [mul_smul,← ha,hw,smul_comm,mul_smul,hc]
  have h₃ : c ≠ 0 := by
    intro h
    rw [h,map_zero,mul_zero] at hc'
    exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero_iff _ τ.symm.injective).mpr hn)) h₂ hc'
  have ho := congrArg τ hc'
  let ι := algebraMap (W.S.presheaf.stalk P.val) W.S.functionField
  have ho' : u^d * τ a = τ f * ι c := by
    rw [map_mul,map_mul,map_pow,AlgEquiv.apply_symm_apply] at ho
    change u^d * τ a = τ f * τ (τ.symm (ι c)) at ho
    rwa [AlgEquiv.apply_symm_apply] at ho

  have := primeStalkDVR hx P
  have h := congrArg (fun t => (ord P t : ℝ)) ho'
  dsimp only [ord] at h
  rw [Scheme.ord_mul (pow_ne_zero _ hn) ((map_ne_zero_iff _ τ.injective).mpr h₂),
    Scheme.ord_mul ((map_ne_zero_iff _ τ.injective).mpr h₁)
      (Scheme.algebraMap_functionField_ne_zero h₃),Scheme.ord_pow] at h
  rw [← heq]
  have hh : 0 ≤ (ord P (ι c) : ℝ) := by exact_mod_cast (Scheme.ord_algebraMap_nonneg h₃)
  push_cast at h
  unfold ord at hh ⊢
  linarith

theorem finite_poles (τ : F ≃ₐ[L] W.F) (hx : IsNormal W.S) (x : F) :
    {P : Prime W | x ∉ (germ τ P.val).range}.Finite := by
  refine (finiteOrderSupport (X := W) (τ x)).subset ?_
  intro P hp
  have := primeStalkDVR hx P
  change ord P (τ x) ≠ 0
  intro he
  obtain ⟨a,ha⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (X := W.S) (x := P.val) (τ x)).mpr he.ge
  apply hp
  refine ⟨a,?_⟩
  change τ.symm (algebraMap _ W.S.functionField a) = x
  rw [ha,AlgEquiv.symm_apply_apply]











theorem Bounds.divisor [Algebra k L] [IsScalarTower k L F] [Algebra.EssFiniteType k L]
    [IsAlgClosed k] [CharP k p] (C : Bounds k p b d m H s τ)
    (hp : p.Prime) (hx : IsNormal W.S) (he : Embedding H s)
    (hd : (Cardinal.toENat (Algebra.trdeg k F) : WithBot ℕ∞) = d)
    (hw : ∀ x : W.S, IsRegularLocalRing (W.S.presheaf.stalk x)) (hω : ω ≠ 0) :
    ∃ K : Divisor W, AbsoluteFrame τ ω K ∧ Cartier K ∧
      ∃ G U : Divisor W, (∃ a, Principal G a) ∧ Principal U C.u ∧
        K ≤ G + d • (U + m • H) := by
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap k F) p hp.ne_zero
  have hz : PowerCoordinates C.z p := fun x => (C.power x).exists
  obtain ⟨a,ha⟩ := hz.frame k (CharP.cast_eq_zero F p) ω
  have h₀ : a ≠ 0 := fun h => hω (by rw [ha,h,zero_smul])
  obtain ⟨G,hG,_⟩ := principalExists (τ a) ((map_ne_zero_iff _ τ.injective).mpr h₀)
  obtain ⟨U,hU,_⟩ := principalExists C.u C.nz
  have h (P : Prime W) : ∃ f, FrameAt τ ω P.val f := by
    have := hw P.val
    obtain ⟨a,_,_,_,ha⟩ := powers_on_model τ hp (Nat.succ_pos 0) hd P.val ω
    exact ⟨a,ha⟩
  choose f hf using h
  let g (P : Prime W) := (ord P (τ (f P)) : ℝ)
  let M := G + d • (U + m • H)
  have hle (P : Prime W) : g P ≤ M P := by
    unfold M
    rw [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.add_apply,Finsupp.smul_apply,
      nsmul_eq_mul,nsmul_eq_mul,hG.2,hU.2]
    exact C.upper hp hx he hω ha P (hf P)
  have fin : (Function.support g).Finite := by
    refine ((M.support.finite_toSet.union G.support.finite_toSet).union
      (Set.finite_iUnion (fun i => finite_poles τ hx (C.z i)))).subset ?_
    intro P hP
    by_contra hn
    have hM : M P = 0 := not_ne_iff.mp (fun h => hn (Or.inl (Or.inl (Finsupp.mem_support_iff.mpr h))))
    have hG₀ : G P = 0 := not_ne_iff.mp (fun h => hn (Or.inl (Or.inr (Finsupp.mem_support_iff.mpr h))))
    rw [hG.2] at hG₀
    have hge : (ord P (τ a) : ℝ) ≤ g P :=
      Int.cast_le.mpr ((hf P).le hω P C.z (fun i => by
        by_contra h
        exact hn (Or.inr (Set.mem_iUnion.mpr ⟨i,h⟩))) ha)
    exact hP (le_antisymm ((hle P).trans hM.le) (hG₀.ge.trans hge))
  let K := Finsupp.ofSupportFinite g fin
  have hk : AbsoluteFrame τ ω K := fun P => ⟨f P,hf P,rfl⟩
  exact ⟨K,hk,hk.cartier hp hω hd hw,G,U,⟨_,hG⟩,hU,hle⟩

end BCHM.Bounded.Assembly
end

/-! # Perfect transport of the absolute trace to the model -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory KaehlerDifferential TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000
open BB BCHM.Comparison
attribute [local instance] Variety.scalars
variable {k L : Type u} [Field k] [Field L] {X : Variety k}
  [Algebra L X.F] {W : Variety L} {p e n d b q : ℕ} {τ : X.F ≃ₐ[L] W.F}

theorem integral_trace {R : Type u} [CommRing R] (ι : R →+* X.F)
    (K : Frame X d) {T : X.F →+ X.F} (hT : BB.Extracts K q T)
    (hq : 0 < q) (w : Fin d → R) (hw : PowerCoordinates w q)
    (a : X.F) (ha : K.ω = a • wedge X (ι ∘ w)) (r : R) :
    T (a^(q-1)*ι r) ∈ Set.range ι := by
  obtain ⟨b,hb⟩ := hw r
  let j : Fin q := ⟨q-1,by omega⟩
  refine ⟨b (fun _ => j),Eq.symm ?_⟩
  apply mul_left_cancel₀ (show a ≠ 0 from fun h => K.nz (by rw [ha,h,zero_smul]))
  apply hT.2 _ a ha _ (fun i => a * ι (b i)) j (Nat.sub_add_cancel hq)
  rw [← mul_assoc,← pow_succ', Nat.sub_add_cancel hq,hb,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply,map_mul,map_prod,map_pow,mul_pow,mul_assoc]

def transport (τ : X.F ≃ₐ[L] W.F) (T : X.F →+ X.F) : W.F →+ W.F :=
  τ.toRingEquiv.toAddEquiv.toAddMonoidHom.comp
    (T.comp τ.symm.toRingEquiv.toAddEquiv.toAddMonoidHom)

theorem transport_tau (τ : X.F ≃ₐ[L] W.F) (T : X.F →+ X.F) (x : X.F) :
    transport τ T (τ x) = τ (T x) := by
  change τ (T (τ.symm (τ x))) = _
  rw [τ.symm_apply_apply]

variable [IsAlgClosed k] [Algebra k L] [IsScalarTower k L X.F] [Algebra.EssFiniteType k L]
  [CharP k p]

theorem AbsoluteFrame.pairing (hp : p.Prime) (he : 0 < e)
    (K : Frame X d) {M : Divisor W} (hM : AbsoluteFrame τ K.ω M)
    (hw : ∀ x : W.S, IsRegularLocalRing (W.S.presheaf.stalk x))
    {T : X.F →+ X.F} (hT : BB.Extracts K (p^e) T) :
    PerfectTrace M (p^e) (transport τ T) := by
  let q := p^e
  have hq : 0 < q := pow_pos hp.pos _
  constructor
  · intro s t
    obtain ⟨s,rfl⟩ := τ.surjective s
    obtain ⟨t,rfl⟩ := τ.surjective t
    rw [← map_pow,← map_mul,transport_tau,transport_tau,hT.1,map_mul]
  intro y f hf
  have hx := Pairing.normal hw
  have := hw y
  have := X.genericDimension.1
  have hd : (Cardinal.toENat (Algebra.trdeg k X.F) : WithBot ℕ∞) = d := by
    rw [← K.dim,X.genericDimension.2,Cardinal.toENat_eq_natCast.mpr
      (Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k X.F)).symm]
    rfl
  obtain ⟨a,v,hv,ha,hf'⟩ := powers_on_model τ hp he hd y K.ω
  have ha' := hM.equation K.nz hf'
  have ha₀ : τ a ≠ 0 := (map_ne_zero_iff _ τ.injective).mpr (hf'.ne_zero K.nz)
  have hf₀ : f ≠ 0 := by obtain ⟨_,_,h,_⟩ := hf; exact h
  let R := W.S.presheaf.stalk y
  let ι := algebraMap R W.S.functionField
  have ht (z : R) : transport τ T ((τ a)^(q-1)*ι z) =
      τ (T (a^(q-1)*germ τ y z)) := by
    change τ (T (τ.symm _)) = _
    rw [map_mul,map_pow,τ.symm_apply_apply]
    rfl
  constructor
  · intro r
    obtain ⟨u,_,hu⟩ := Session1.ratio_unit hx hf ha'
    obtain ⟨z,hz⟩ := integral_trace (germ τ y) K hT hq v hv a ha (u^(q-1)*r)
    have h := ht (u^(q-1)*r)
    change ι u = _ at hu
    rw [map_mul ι,map_pow ι,hu,← mul_assoc,← mul_pow,mul_div_cancel₀ _ ha₀,← hz] at h
    exact ⟨z,h.trans (τ.apply_symm_apply _) |>.symm⟩
  · intro r hr
    obtain ⟨u,_,hu⟩ := Session1.ratio_unit hx ha' hf
    obtain ⟨b,hb⟩ := Powers.dual (germ τ y) v (Operator.extraction K T hT hq _ a ha) hq hv r hr
    refine ⟨u^(q-1)*b,?_⟩
    change transport τ T (f^(q-1)*ι ((u^(q-1)*b)*r)) = _
    change ι u = _ at hu
    rw [mul_assoc,map_mul ι,map_pow ι,hu,← mul_assoc,← mul_pow,mul_div_cancel₀ _ hf₀,ht]
    change T (a^(q-1)*germ τ y (b*r)) = 1 at hb
    rw [hb,map_one]

theorem AbsoluteFrame.traces (hp : p.Prime) (hx : IsNormal X.S)
    (K : Frame X d) {M : Divisor W} (hM : AbsoluteFrame τ K.ω M)
    (hw : ∀ x : W.S, IsRegularLocalRing (W.S.presheaf.stalk x)) (e : ℕ) :
    ∃ (T : X.F →+ X.F) (U : W.F →+ W.F),
      (∀ s t, T (s^(p^e)*t) = s*T t) ∧
      (∀ j, T '' complete (-K.K) (p^e*(j+1)-1) ⊆ complete (-K.K) j) ∧
      PerfectTrace M (p^e) U ∧ (∀ s, U (τ s) = τ (T s)) := by
  have := X.locallyFiniteType
  by_cases he : e = 0
  · rw [he,pow_zero]
    refine ⟨AddMonoidHom.id _,AddMonoidHom.id _,by simp,by simp,⟨by simp,?_⟩,by simp⟩
    intro x f _
    refine ⟨fun r => ⟨r,by simp⟩,fun r hr => ?_⟩
    have hu : IsUnit r := IsLocalRing.notMem_maximalIdeal.mp
      (fun h => hr (Ideal.subset_span ⟨r,h,(pow_one _).symm⟩))
    obtain ⟨v,hv⟩ := hu.exists_left_inv
    exact ⟨v,by simp [hv]⟩
  have hpos := Nat.pos_of_ne_zero he
  obtain ⟨x,_,hs,hc⟩ := Operator.closed_regular (X := X) (genericPoint X.S)
    (inferInstanceAs (IsRegularLocalRing X.F))
  obtain ⟨T,hT⟩ := BB.rationalOperator hp K e hpos x hs hc
  have hr := Operator.pairing hx hp K e hpos T hT
  have hK' : IntegralDiv K.K := by
    intro P
    obtain ⟨m,hm,_⟩ := K.coeff P
    exact ⟨m,hm⟩
  refine ⟨T,transport τ T,hT.1,?_,hM.pairing hp hpos K hw hT,transport_tau τ T⟩
  exact absoluteTraceAtPrimes K.K hK' _ (pow_pos hp.pos e) hx T hT.1 (fun P f hf => by
    have := primeStalkDVR hx P
    exact (hr P.val inferInstance f hf).1)

end BCHM.Bounded.Assembly
end

/-! # Frobenius supply for a bounded-rank graph witness -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000
attribute [local instance] Variety.scalars Witness.comm
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {p r d f D g : ℕ}
  [CharP k p] {η : ℝ}

theorem Witness.supply (K : BCHM.Comparison.Frame X d) (P : Witness K.K r d p g D η)
    (hp : p.Prime) (hr : 0 < r) (hx : IsNormal X.S)
    {W : Variety P.base} (F : DescentFrame W p f)
    (τ : X.F ≃ₐ[P.base] W.F) (h : AbsoluteFrame τ K.ω F.K) :
    TraceSupply F (RestrictedSeries K.K τ.toRingEquiv) r η := by
  have : Algebra.EssFiniteType k P.base := IntermediateField.essFiniteType_iff.mpr P.field.1
  have : CharP X.F p := CharP.of_ringHom_of_ne_zero (algebraMap k X.F) p hp.ne_zero
  have : Nontrivial P.ring := P.graph.ρ.domain_nontrivial
  have : CharP P.ring p := CharP.of_ringHom_of_ne_zero P.graph.left p hp.ne_zero
  choose T U hf hs hu hu' using h.traces hp hx K (fun x => (F.snc x).1)
  refine restrictedTraceSupply hp hr P.graph P.parameters P.cost η P.pos P.error P.data
    T (fun e => ?_) W F τ.toRingEquiv (fun x => τ.commutes x) U (fun e => ⟨hu e,hu' e⟩)
  obtain ⟨H,hH,hH₀,hH₁⟩ := graphHasse hp K.K P.graph P.field P.parameters P.power e
  obtain ⟨S,hS,hS₀,hS₁⟩ :=
    graphProductTrace hp K.K P.graph P.field P.parameters P.power e _ (hf e) (hs e)
  exact ⟨H,S,hH,hS,fun z hz => ⟨hH₀ z hz,hS₀ z hz⟩,fun z => ⟨hH₁ z,hS₁ z⟩⟩

end BCHM.Bounded.Assembly
end
