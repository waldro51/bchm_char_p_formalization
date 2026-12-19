module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniPrimeThroughPoints
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.Bertini Stacks.Bertini.AffineFamily

universe u

namespace BCHM.Session4

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]

abbrev affineFunctionSystem (S : Set R) : Submodule k (sections k R) :=
  Submodule.span k (sectionsImage (k := k) S)

abbrev affineFunctionFamily (S : Set R) (hS : S.Finite) : FamilyDivisors.{u,u} :=
  have : FiniteDimensional k (affineFunctionSystem (k := k) S) :=
    FiniteDimensional.span_of_finite k (hS.image _)
  family (affineFunctionSystem (k := k) S)

def affineFunctionVector (S : Set R) (hS : S.Finite) (x : R) (hx : x ∈ S) :
    (affineFunctionFamily (k := k) S hS).V :=
  ⟨toSections R x, Submodule.subset_span ⟨x,hx,rfl⟩⟩

theorem affineFunctionVector_mem_divisorSet (S : Set R) (hS : S.Finite)
    (x : R) (hx : x ∈ S) (y : PrimeSpectrum R) :
    y ∈ (affineFunctionFamily (k := k) S hS).divisorSet (affineFunctionVector (k := k) S hS x hx) ↔
      x ∈ y.asIdeal := by
  letI : FiniteDimensional k (affineFunctionSystem (k := k) S) :=
    FiniteDimensional.span_of_finite k (hS.image _)
  refine (mem_divisorSet_family (affineFunctionSystem (k := k) S) _ _).trans ?_
  change (toSections R).symm (toSections R x) ∈ y.asIdeal ↔ _
  rw [RingEquiv.symm_apply_apply]

/-- The affine Bertini hypotheses for finitely many functions whose common
zero locus has codimension at least two. A height-two intersection of
two selected functions is kept outside a third selected function. -/
def affineFunctionBertiniHypotheses [IsDomain R] [IsAlgClosed k] [Algebra.FiniteType k R]
    (S : Set R) (hS : S.Finite) {e a b : R}
    (heS : e ∈ S) (haeS : a * e ∈ S) (hbeS : b * e ∈ S)
    (r : Ideal R) (hr : r ∈ (Ideal.span {a,b}).minimalPrimes)
    (her : e ∉ r) (hr2 : r.height = 2)
    (hcodim : ∀ Q : Ideal R, Q.IsPrime → Ideal.span S ≤ Q → 2 ≤ Q.height) :
    (affineFunctionFamily (k := k) S hS).Hypotheses := by
  classical
  let D := affineFunctionFamily (k := k) S hS
  let vec : ∀ x ∈ S, D.V := affineFunctionVector (k := k) S hS
  have hvec : ∀ x (hx : x ∈ S) (y : PrimeSpectrum R),
      y ∈ D.divisorSet (vec x hx) ↔ x ∈ y.asIdeal :=
    affineFunctionVector_mem_divisorSet (k := k) S hS
  have har : a ∈ r := hr.1.2 (Ideal.subset_span (by simp))
  have hbr : b ∈ r := hr.1.2 (Ideal.subset_span (by simp))
  let Z : TopologicalSpace.IrreducibleCloseds D.X :=
    PrimeSpectrum.irreducibleClosedsOfPrime ⟨r, hr.isPrime⟩
  have hrZ : (⟨r, hr.isPrime⟩ : PrimeSpectrum R) ∈ (Z : Set D.X) := fun _ h => h
  -- hypothesis (3)
  have hZcomp : Maximal (fun W : TopologicalSpace.IrreducibleCloseds D.X =>
      (W : Set D.X) ⊆ D.divisorSet (vec (a * e) haeS) ∩ D.divisorSet (vec (b * e) hbeS)) Z := by
    refine ⟨fun x hx => ?_, fun W hW hZW => ?_⟩
    · have hrx : (r : Set R) ⊆ x.asIdeal := hx
      exact ⟨(hvec _ haeS x).mpr (x.asIdeal.mul_mem_right e (hrx har)),
        (hvec _ hbeS x).mpr (x.asIdeal.mul_mem_right e (hrx hbr))⟩
    · let W' : TopologicalSpace.IrreducibleCloseds (PrimeSpectrum R) := W
      have hqprime : (PrimeSpectrum.vanishingIdeal (W' : Set (PrimeSpectrum R))).IsPrime :=
        PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp W'.isIrreducible
      have hgen := genericPoint_mem_irreducibleCloseds W'
      have hrW : (⟨r, hr.isPrime⟩ : PrimeSpectrum R) ∈ (W' : Set (PrimeSpectrum R)) := hZW hrZ
      have hqr : PrimeSpectrum.vanishingIdeal (W' : Set (PrimeSpectrum R)) ≤ r :=
        fun f hf => (PrimeSpectrum.mem_vanishingIdeal _ _).mp hf _ hrW
      have hae := (hvec _ haeS _).mp (hW hgen).1
      have hbe := (hvec _ hbeS _).mp (hW hgen).2
      have key : ∀ x, x * e ∈ PrimeSpectrum.vanishingIdeal (W' : Set (PrimeSpectrum R)) →
          x ∈ PrimeSpectrum.vanishingIdeal (W' : Set (PrimeSpectrum R)) := fun x hx =>
        (hqprime.mem_or_mem hx).resolve_right fun h => her (hqr h)
      have hrq : r ≤ PrimeSpectrum.vanishingIdeal (W' : Set (PrimeSpectrum R)) :=
        hr.2 ⟨hqprime, Ideal.span_le.mpr (Set.insert_subset (key a hae)
          (Set.singleton_subset_iff.mpr (key b hbe)))⟩ hqr
      intro x hx
      change (r : Set R) ⊆ (x : PrimeSpectrum R).asIdeal
      intro f hf
      exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp (hrq hf) x hx
  have hZnot : ¬ (Z : Set D.X) ⊆ D.divisorSet (vec e heS) :=
    fun h => her ((hvec _ heS _).mp (h hrZ))
  have hZcodim : codimension Z = 2 :=
    (PrimeSpectrum.codimension_irreducibleClosedsOfPrime _).trans hr2
  -- hypothesis (4)
  have hcommon : ∀ Y : TopologicalSpace.IrreducibleCloseds D.X,
      (Y : Set D.X) ⊆ D.commonZeroSet → 2 ≤ codimension Y := by
    intro Y hY
    let Y' : TopologicalSpace.IrreducibleCloseds (PrimeSpectrum R) := Y
    rw [show codimension Y = codimension Y' from rfl,
      PrimeSpectrum.codimension_eq_height_vanishingIdeal]
    have hq : (PrimeSpectrum.vanishingIdeal (Y' : Set (PrimeSpectrum R))).IsPrime :=
      PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp Y'.isIrreducible
    have hgen := genericPoint_mem_irreducibleCloseds Y'
    have hSq : Ideal.span S ≤ PrimeSpectrum.vanishingIdeal (Y' : Set (PrimeSpectrum R)) := by
      rw [Ideal.span_le]
      intro g hg
      exact (hvec g hg _).mp
        ((D.commonZeroSet_subset_divisorSet (vec g hg)) (hY hgen))
    exact hcodim _ hq hSq
  exact
    { locallyOfFiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
        (RingHom.finiteType_algebraMap.mpr inferInstance)
      quasiCompact := inferInstance
      geometricallyIrreducible :=
        (Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum k R).mpr
          inferInstance
      v₁ := vec e heS
      v₂ := vec (a * e) haeS
      v₃ := vec (b * e) hbeS
      Z := Z
      Z_component := hZcomp
      Z_not_subset := hZnot
      Z_codimension := hZcodim
      commonZeroSet_codimension := hcommon }

/-- A nonempty open of the Bertini parameter space contains a rational
point at which each of finitely many nonzero linear forms is nonzero. -/
theorem affineBertiniParameterAvoids (D : FamilyDivisors.{u,u}) [Infinite D.k]
    (U : D.parameterBase.Opens) (hU : (U : Set D.parameterBase).Nonempty)
    {ι : Type*} [Fintype ι] (χ : ι → D.V →ₗ[D.k] D.k) (hχ : ∀ j, χ j ≠ 0) :
    ∃ c : Fin (Module.finrank D.k D.V) → D.k,
      (∀ p : Spec (.of D.k), D.parameterPoint c p ∈ U) ∧
      ∀ j, χ j (∑ i, c i • D.basis i) ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := hU
  obtain ⟨f, hfU, hxf⟩ :=
    (isAffineOpen_top D.parameterBase).exists_basicOpen_le (V := U) ⟨x,hx⟩ trivial
  let F := D.parameterBaseΓEquiv.symm f
  have hfF : f = D.parameterBaseΓEquiv F := by simp [F]
  have hF : F ≠ 0 := by
    intro hF₀
    rw [hfF,hF₀,map_zero,Scheme.basicOpen_zero] at hxf
    exact hxf
  let G (j : ι) : MvPolynomial D.basisIndex D.k :=
    ∑ i, MvPolynomial.C (χ j (D.basis i)) * MvPolynomial.X (ULift.up i)
  have hG (j : ι) : G j ≠ 0 := by
    obtain ⟨i₀,hi₀⟩ : ∃ i, χ j (D.basis i) ≠ 0 := by
      by_contra! hc
      have hzero : χ j = 0 := D.basis.ext fun i => by simpa using hc i
      exact hχ j hzero
    intro hzero
    refine hi₀ ?_
    have hev := congrArg
      (MvPolynomial.eval (fun i => if i = ULift.up i₀ then (1 : D.k) else 0)) hzero
    rw [map_zero,show G j = ∑ i, MvPolynomial.C (χ j (D.basis i)) *
      MvPolynomial.X (ULift.up i) from rfl,map_sum] at hev
    rw [← hev,Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi; simp [MvPolynomial.eval_X,ULift.up_injective.ne hi]
    · simp
  have hProd : F * (∏ j, G j) ≠ 0 :=
    mul_ne_zero hF (Finset.prod_ne_zero_iff.mpr fun j _ => hG j)
  obtain ⟨a,ha⟩ : ∃ a : D.basisIndex → D.k, MvPolynomial.eval a (F * (∏ j, G j)) ≠ 0 := by
    by_contra! h
    exact hProd (MvPolynomial.funext fun a => by simp only [h a,map_zero])
  rw [map_mul,map_prod] at ha
  let c : Fin (Module.finrank D.k D.V) → D.k := fun i => a ⟨i⟩
  have ha' : (fun i : D.basisIndex => c i.down) = a := by funext i; cases i; rfl
  refine ⟨c,?_,?_⟩
  · intro p
    apply hfU
    change p ∈ (D.parameterPoint c) ⁻¹ᵁ D.parameterBase.basicOpen f
    rw [Scheme.preimage_basicOpen_top,hfF,D.parameterPoint_appTop_parameterBaseΓEquiv c F,
      ha',Scheme.basicOpen_of_isUnit]
    · trivial
    · exact ((isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul ha)).map
        (Scheme.ΓSpecIso (.of D.k)).inv.hom)
  · intro j
    have hEval : MvPolynomial.eval a (G j) = χ j (∑ i, c i • D.basis i) := by
      unfold G
      rw [map_sum,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [c,mul_comm]
    have hnz := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha) j (Finset.mem_univ j)
    rwa [← hEval]



/-- Finite generators for a marked maximal ideal, including three
functions giving an affine Bertini codimension-two witness. -/
theorem affineBertiniSystemAtMaximal [IsDomain R] [IsAlgClosed k] [Algebra.FiniteType k R]
    (hdim₃ : 3 ≤ ringKrullDim R) (m : Ideal R) (hm : m.IsMaximal) :
    ∃ (S : Set R) (e a b : R) (r : Ideal R), S.Finite ∧ Ideal.span S = m ∧
      e ∈ S ∧ a * e ∈ S ∧ b * e ∈ S ∧
      r ∈ (Ideal.span {a,b}).minimalPrimes ∧ e ∉ r ∧ r.height = 2 ∧ 2 ≤ m.height := by
  classical
  have hdim : 2 ≤ ringKrullDim R := (by norm_num : (2 : WithBot ℕ∞) ≤ 3).trans hdim₃
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have hmax : ∀ m : Ideal R, m.IsMaximal → 2 ≤ m.height := by
    intro m hm
    have := (Algebra.FiniteType.ringKrullDim_eq_height_of_isMaximal_and_length_eq_ringKrullDim
      k R).1 m
    rw [this] at hdim
    have h2 : ((2 : ℕ∞) : WithBot ℕ∞) ≤ (m.height : WithBot ℕ∞) := hdim
    exact WithBot.coe_le_coe.mp h2
  have hne_bot : ∀ m : Ideal R, m.IsMaximal → m ≠ ⊥ := by
    rintro m hm rfl
    have := hmax ⊥ hm
    rw [Ideal.height_bot] at this
    exact absurd this (by decide)
  obtain ⟨e, hem, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hne_bot m hm)
  -- a closed point outside `V(e)`
  obtain ⟨m₀, hm₀, hem₀⟩ : ∃ m₀ : Ideal R, m₀.IsMaximal ∧ e ∉ m₀ := by
    have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
    by_contra! h
    have hjac : e ∈ (⊥ : Ideal R).jacobson :=
      Submodule.mem_sInf.mpr fun J hJ => h J hJ.2
    rw [IsJacobsonRing.out' (⊥ : Ideal R) Ideal.isPrime_bot.isRadical] at hjac
    exact he0 hjac
  obtain ⟨a, ham₀, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hne_bot m₀ hm₀)
  -- `b ∈ m₀` outside every minimal prime of `(a)`
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {a})
  obtain ⟨b, hbm₀, hb⟩ : ∃ b ∈ m₀, ∀ p ∈ (Ideal.span {a}).minimalPrimes, b ∉ p := by
    by_contra! h
    have hsub : (m₀ : Set R) ⊆ ⋃ p ∈ (↑hfin.toFinset : Set (Ideal R)), (p : Set R) := by
      intro x hx
      obtain ⟨p, hp, hxp⟩ := h x hx
      exact Set.mem_biUnion (by simpa using hp) hxp
    obtain ⟨p, hp, hm₀p⟩ := (Ideal.subset_union_prime (f := id) ⊥ ⊥
      (fun p hp _ _ => ((Set.Finite.mem_toFinset hfin).mp hp).isPrime)).mp hsub
    have hp' := (Set.Finite.mem_toFinset hfin).mp hp
    have hpm₀ : p = m₀ := (hm₀.eq_of_le hp'.isPrime.ne_top hm₀p).symm
    have : (Ideal.span {a}).IsPrincipal := ⟨⟨a, rfl⟩⟩
    have h1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp'
    rw [hpm₀] at h1
    exact absurd ((hmax m₀ hm₀).trans h1) (by norm_num)
  -- a minimal prime `𝔯` of `(a, b)` inside `m₀`
  obtain ⟨r, hr, hrm₀⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {a, b})
    (J := m₀) (Ideal.span_le.mpr (Set.insert_subset ham₀ (Set.singleton_subset_iff.mpr hbm₀)))
  have har : a ∈ r := hr.1.2 (Ideal.subset_span (by simp))
  have hbr : b ∈ r := hr.1.2 (Ideal.subset_span (by simp))
  have hrprime : r.IsPrime := hr.isPrime
  have her : e ∉ r := fun h => hem₀ (hrm₀ h)
  have hr2 : r.height = 2 := by
    refine le_antisymm ?_ ?_
    · have := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := {a, b})
        (p := r) (by simpa using hr)
      exact this.trans (by exact_mod_cast Finset.card_le_two)
    · obtain ⟨p, hp, hpr⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {a}) (J := r)
        (Ideal.span_le.mpr (by simpa using har))
      have := hp.isPrime
      have hap : a ∈ p := hp.1.2 (Ideal.subset_span rfl)
      have hp1 : 1 ≤ p.height := by
        rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
        rintro rfl
        exact ha0 hap
      have hlt : p.height < r.height :=
        Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hpr (fun h => hb p hp (h ▸ hbr)))
      have := Order.add_one_le_of_lt (hp1.trans_lt hlt)
      exact this
  -- the linear system: generators of `I`, together with `e`, `a e` and `b e`
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian m : m.FG)
  let S : Set R := ↑G ∪ {e, a * e, b * e}
  have hSI : S ⊆ m := by
    rintro x (hx | rfl | rfl | rfl)
    · rw [← hG]
      exact Ideal.subset_span hx
    · exact hem
    · exact m.mul_mem_left a hem
    · exact m.mul_mem_left b hem
  have hSfin : S.Finite := G.finite_toSet.union (by simp)
  have hspan : Ideal.span S = m := by
    refine le_antisymm (Ideal.span_le.mpr hSI) ?_
    rw [← hG]
    exact Ideal.span_mono Set.subset_union_left
  exact ⟨S,e,a,b,r,hSfin,hspan,Or.inr (Set.mem_insert _ _),
    Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
    Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)),
    hr,her,hr2,hmax m hm⟩

private def affineSectionsLinearEquiv : R ≃ₗ[k] sections k R where
  toFun := toSections R
  invFun := (toSections R).symm
  left_inv := (toSections R).symm_apply_apply
  right_inv := (toSections R).apply_symm_apply
  map_add' := (toSections R).map_add
  map_smul' c x := by
    apply (toSections R).symm.injective
    exact ((toSections R).symm_apply_apply (c • x)).trans (by
      change c • x = (toSections R).symm (c • (show sections k R from toSections R x))
      rw [toSections_symm_smul (k:=k) (R:=R) c (toSections R x),
        (toSections R).symm_apply_apply,Algebra.smul_def])

private def affineFunctionSystemEquiv (S : Set R) :
    Submodule.span k S ≃ₗ[k] affineFunctionSystem (k := k) S := by
  let e : R ≃ₗ[k] sections k R := affineSectionsLinearEquiv
  apply e.ofSubmodules
  rw [Submodule.map_span]
  rfl

/-- An irreducible affine Bertini member can be chosen outside finitely
many proper linear subspaces of the space spanned by the functions. -/
theorem affineBertiniMemberAvoids [IsDomain R] [IsAlgClosed k] [Algebra.FiniteType k R]
    (S : Set R) (hS : S.Finite) {e a b : R}
    (heS : e ∈ S) (haeS : a * e ∈ S) (hbeS : b * e ∈ S)
    (r : Ideal R) (hr : r ∈ (Ideal.span {a,b}).minimalPrimes)
    (her : e ∉ r) (hr2 : r.height = 2)
    (hcodim : ∀ Q : Ideal R, Q.IsPrime → Ideal.span S ≤ Q → 2 ≤ Q.height)
    {ι : Type*} [Fintype ι] (P : ι → Submodule k (Submodule.span k S))
    (hP : ∀ i, P i ≠ ⊤) :
    ∃ f : Submodule.span k S, (∀ i, f ∉ P i) ∧
      IsIrreducible (PrimeSpectrum.zeroLocus {f.val}) := by
  classical
  let D := affineFunctionFamily (k := k) S hS
  let E : Submodule.span k S ≃ₗ[k] D.V := affineFunctionSystemEquiv S
  have hyp : D.Hypotheses :=
    affineFunctionBertiniHypotheses S hS heS haeS hbeS r hr her hr2 hcodim
  obtain ⟨U,hUne,hU⟩ := hyp.forGeneral_geometricallyIrreducible
  have hsep (j : ι) : ∃ χ : (Submodule.span k S) →ₗ[k] k, χ ≠ 0 ∧ (P j).map χ = ⊥ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr (hP j)) inferInstance
  choose χ hχ hχmap using hsep
  let ψ (j : ι) : D.V →ₗ[D.k] D.k := (χ j).comp E.symm.toLinearMap
  have hψ (j : ι) : ψ j ≠ 0 := by
    intro hz
    apply hχ j
    ext x
    have h := congrArg (fun g : D.V →ₗ[D.k] D.k => g (E x)) hz
    simpa [ψ] using h
  obtain ⟨c,hc,hcψ⟩ := affineBertiniParameterAvoids D U hUne ψ hψ
  let w : D.V := ∑ i, c i • D.basis i
  let f : Submodule.span k S := E.symm w
  refine ⟨f,?_,?_⟩
  · intro j hj
    have hm : χ j f ∈ (P j).map (χ j) := Submodule.mem_map_of_mem hj
    rw [hχmap j,Submodule.mem_bot] at hm
    exact hcψ j hm
  · have hirr : IsIrreducible (D.divisorSet w) :=
      D.isIrreducible_divisorSet_of_geometricallyIrreducible c (hU k c hc c rfl)
    have hFunc : (f : R) = (toSections R).symm (w : sections k R) := by
      apply (toSections R).injective
      rw [(toSections R).apply_symm_apply (w : sections k R)]
      have h := congrArg (fun z : D.V => (z : sections k R)) (E.apply_symm_apply w)
      exact h
    rw [hFunc]
    letI : FiniteDimensional k (affineFunctionSystem (k := k) S) :=
      FiniteDimensional.span_of_finite k (hS.image _)
    change IsIrreducible ((family (affineFunctionSystem (k := k) S)).divisorSet w) at hirr
    rwa [divisorSet_family] at hirr

end BCHM.Session4
end
