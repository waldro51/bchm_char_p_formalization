module

public import BCHM.Divisors
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import StacksFrontier.RingTheory.Ideal.FinitePrimeAvoidance
import StacksFrontier.AlgebraicGeometry.Variety.Automorphisms.IntegralCurveReduction
import StacksFrontier.AlgebraicGeometry.Variety.OneDimensional.NormalizationOverField
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
import StacksFrontier.AlgebraicGeometry.AmplePullback.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
import StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.Ample
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical

namespace BCHM.BPF

/-- A maximal ideal containing a nonzero element of a Noetherian domain covers a
prime that avoids that element in the prime spectrum. -/
theorem exists_covBy_prime_avoiding {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (m : PrimeSpectrum R) [m.asIdeal.IsMaximal] {a : R} (ha : a ≠ 0) (ham : a ∈ m.asIdeal) :
    ∃ p : PrimeSpectrum R, p ⋖ m ∧ a ∉ p.asIdeal := by
  let S : Set (Ideal R) := {p | p.IsPrime ∧ p ≤ m.asIdeal ∧ a ∉ p}
  have hS : S.Nonempty := ⟨⊥, inferInstance, bot_le, by simpa using ha⟩
  obtain ⟨p, hpS, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) S hS
  have hp := hpS.1
  let P : PrimeSpectrum R := ⟨p, hp⟩
  have hpa : a ∉ p := hpS.2.2
  have hpm : P < m := lt_of_le_of_ne hpS.2.1 fun h => hpa
    ((show p = m.asIdeal from congrArg PrimeSpectrum.asIdeal h).symm ▸ ham)
  refine ⟨P, ⟨hpm, ?_⟩, hpa⟩
  intro Q hpQ hQm
  let J : Ideal R := p ⊔ Ideal.span {a}
  have hQa : a ∈ Q.asIdeal := by
    by_contra hn
    exact hmax _ ⟨Q.isPrime, hQm.le, hn⟩ hpQ
  have hJQ : J ≤ Q.asIdeal := sup_le hpQ.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hQa))
  have hnq (q : Ideal R) (hq : q ∈ J.minimalPrimes) : ¬m.asIdeal ≤ q := by
    intro hle
    have hEq : q = m.asIdeal := (Ideal.IsMaximal.eq_of_le inferInstance hq.isPrime.ne_top' hle).symm
    have h := hq.2 (show Q.asIdeal.IsPrime ∧ J ≤ Q.asIdeal from ⟨Q.isPrime, hJQ⟩) (by rw [hEq]; exact hQm.le)
    rw [hEq] at h
    exact hQm.not_ge h
  obtain ⟨b, hbm, hb⟩ := exists_mem_forall_notMem_of_forall_not_le
    J.finite_minimalPrimes_of_isNoetherianRing (fun q hq => hq.isPrime) hnq
  obtain ⟨q, hq, hqm⟩ := Ideal.exists_minimalPrimes_le (show p ⊔ Ideal.span {b} ≤ m.asIdeal from
    sup_le hpm.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbm)))
  have hqp : p ≤ q := le_sup_left.trans hq.le
  have hqb : b ∈ q := (le_sup_right.trans hq.le) (Ideal.subset_span (Set.mem_singleton _))
  have hqprime := hq.isPrime
  have hqne : p ≠ q := by
    intro e
    obtain ⟨w, hw, hwm⟩ := Ideal.exists_minimalPrimes_le (hJQ.trans hQm.le)
    exact hb w hw ((le_sup_left.trans hw.le) (e ▸ hqb))
  have hqa : a ∈ q := by
    by_contra hn
    exact hmax q ⟨hqprime, hqm, hn⟩ (lt_of_le_of_ne hqp hqne)
  obtain ⟨v, hv, hvq⟩ := Ideal.exists_minimalPrimes_le
    (show J ≤ q from sup_le hqp (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hqa)))
  have hvp : p ≤ v := le_sup_left.trans hv.le
  have hva : a ∈ v := (le_sup_right.trans hv.le) (Ideal.subset_span (Set.mem_singleton _))
  have hvprime := hv.isPrime
  let f := Ideal.Quotient.mk p
  have hker : RingHom.ker f = p := Ideal.mk_ker
  have hqf : (q.map f).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (hker.trans_le hqp)
  have hvf : (v.map f).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (hker.trans_le hvp)
  have hvc : (v.map f).comap f = v := by
    rw [Ideal.comap_map_of_surjective' f Ideal.Quotient.mk_surjective, sup_eq_left.mpr (hker.trans_le hvp)]
  have hqc : (q.map f).comap f = q := by
    rw [Ideal.comap_map_of_surjective' f Ideal.Quotient.mk_surjective, sup_eq_left.mpr (hker.trans_le hqp)]
  have hlt : v.map f < q.map f := by
    refine lt_of_le_of_ne (Ideal.map_mono hvq) fun heq => ?_
    exact hb v hv (((hvc.symm.trans (congrArg (Ideal.comap f) heq)).trans hqc).symm ▸ hqb)
  have hno : v.map f ≠ ⊥ := by
    intro heq
    exact hpa (show a ∈ p from (hvc.symm.trans ((congrArg (Ideal.comap f) heq).trans hker)).symm ▸ hva)
  have hpos : 1 ≤ (v.map f).height :=
    Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hno)
  have hqheight : (q.map f).height ≤ 1 := Ideal.map_height_le_one_of_mem_minimalPrimes hq
  exact (by decide : ¬ (1 + 1 : ℕ∞) ≤ 1) ((add_le_add_left hpos 1).trans
    ((Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans hqheight))

universe u

/-- A closed point on an integral variety lies on an integral closed curve that meets
any prescribed nonempty open set. -/
theorem exists_integral_closed_curve_meets {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] [IsNoetherian X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (x : X) (hx : IsClosed ({x} : Set X)) (hdim : 0 < topologicalKrullDim X)
    (O : X.Opens) (hO : (O : Set X).Nonempty) :
    ∃ Z : Closeds X,
      IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z).subscheme ∧
      topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal Z).subscheme = 1 ∧
      x ∈ Z ∧ ((Z : Set X) ∩ O).Nonempty := by
  by_cases hxO : x ∈ O
  · obtain ⟨Z, hZ, hZdim, hxZ⟩ := exists_integral_closed_curve f x hx hdim
    exact ⟨Z, hZ, hZdim, hxZ, x, hxZ, hxO⟩
  obtain ⟨V, hV, hxV, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have hηV := (genericPoint_specializes x).mem_open V.isOpen hxV
  have hηO := (genericPoint_specializes hO.some).mem_open O.isOpen hO.some_mem
  obtain ⟨a, haO, haη⟩ := hV.exists_basicOpen_le ⟨genericPoint X, hηO⟩ hηV
  have ha : a ≠ 0 := by intro heq; rw [heq, Scheme.basicOpen_zero] at haη; exact haη
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have : IsDomain Γ(X, V) := IsIntegral.component_integral V
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let m := hV.primeIdealOf ⟨x, hxV⟩
  have hm : hV.fromSpec m = x := hV.fromSpec_primeIdealOf ⟨x, hxV⟩
  have hmc : IsClosed ({m} : Set (Spec Γ(X, V))) := by
    convert hx.preimage hV.fromSpec.continuous using 1
    ext p
    change p = m ↔ hV.fromSpec p = x
    rw [← hm]
    exact hV.fromSpec.isOpenEmbedding.injective.eq_iff.symm
  have : m.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal m).mp hmc
  have hma : a ∈ m.asIdeal := by
    by_contra h
    exact hxO (haO ((hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxV⟩ a).mpr h))
  obtain ⟨p, hp, hpa⟩ := exists_covBy_prime_avoiding m ha hma
  let y := hV.fromSpec p
  have hyO : y ∈ O := by
    apply haO
    have heq := hV.basicOpen_fromSpec_app a
    rw [← Scheme.preimage_basicOpen] at heq
    change p ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen a
    rw [heq]
    exact (PrimeSpectrum.mem_basicOpen a p).mpr hpa
  have hxy : IsImmediateSpecialization y x := by
    refine ⟨hm ▸ ((PrimeSpectrum.le_iff_specializes p m).mp hp.le).map hV.fromSpec.continuous,
      fun heq => hp.ne (hV.fromSpec.isOpenEmbedding.injective (heq.trans hm.symm)), ?_⟩
    intro z hyz hzx
    have hrange : Set.range (⇑hV.fromSpec) = V := congrArg SetLike.coe hV.opensRange_fromSpec
    obtain ⟨q, rfl⟩ := hrange.symm ▸ hzx.mem_open V.isOpen hxV
    have hpq := (PrimeSpectrum.le_iff_specializes _ _).mpr
      (hV.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp hyz)
    have hqm := (PrimeSpectrum.le_iff_specializes _ _).mpr
      (hV.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp (hm.symm ▸ hzx))
    exact (hp.eq_or_eq hpq hqm).imp (congrArg hV.fromSpec) (fun h => (congrArg hV.fromSpec h).trans hm)
  let Z : Closeds X := ⟨closure {y}, isClosed_closure⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  let j := I.subschemeι
  have hrange : Set.range j = Z := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal Z
  have hIrr : IsIrreducible (Z : Set X) := isIrreducible_singleton.closure
  have : IrreducibleSpace I.subscheme := Scheme.IdealSheafData.irreducibleSpace_subscheme X I
    (hrange.symm ▸ hIrr)
  have : IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have hxZ : x ∈ Z := hxy.1.mem_closure
  obtain ⟨z, hz⟩ : x ∈ Set.range j := hrange.symm ▸ (show x ∈ (Z : Set X) from hxZ)
  have hyZ : y ∈ Z := subset_closure (Set.mem_singleton _)
  refine ⟨Z, inferInstance, ?_, hxZ, y, hyZ, hyO⟩
  have hzClosed : IsClosed ({z} : Set I.subscheme) := by
    convert hx.preimage j.continuous using 1
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ← hz, j.isClosedEmbedding.injective.eq_iff]
  have hgen : j (genericPoint I.subscheme) = y := by
    have h := (genericPoint_spec I.subscheme).image j.continuous
    rw [Set.image_univ, hrange, Z.isClosed.closure_eq] at h
    exact h.eq isGenericPoint_closure
  have hsp : IsImmediateSpecialization (genericPoint I.subscheme) z := by
    let hj := j.isClosedEmbedding.isInducing
    refine ⟨hj.specializes_iff.mp (by rw [hgen, hz]; exact hxy.1), ?_, fun w h₁ h₂ => ?_⟩
    · intro heq
      apply hxy.2.1
      rw [← hgen, ← hz, heq]
    · have h₁' := (hj.specializes_iff.mpr h₁)
      have h₂' := (hj.specializes_iff.mpr h₂)
      rw [hgen] at h₁'
      rw [hz] at h₂'
      exact (hxy.2.2 (j w) h₁' h₂').imp
        (fun h => j.isClosedEmbedding.injective (h.trans hgen.symm))
        (fun h => j.isClosedEmbedding.injective (h.trans hz.symm))
  rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k I.subscheme (j ≫ f) z,
    topologicalKrullDimAt_eq_krullDimOfRing_stalk k I.subscheme (j ≫ f) z hzClosed,
    krullDimOfRing_stalk_eq_add_one_of_isImmediateSpecialization k I.subscheme (j ≫ f) _ z hsp
      (Or.inl inferInstance)]
  change ringKrullDim I.subscheme.functionField + 1 = 1
  rw [ringKrullDim_eq_zero_of_isField (Field.toIsField _), zero_add]

/-- Normalize the closed curve through the chosen point while retaining its intersection
with the prescribed open set. -/
theorem exists_normal_projective_curve_meets {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] [IsNoetherian X] (f : X ⟶ Spec (.of k)) (hf : IsHProjective f)
    (x : X) (hx : IsClosed ({x} : Set X)) (hdim : 0 < topologicalKrullDim X)
    (O : X.Opens) (hO : (O : Set X).Nonempty) :
    ∃ (C : Variety k) (i : C.S ⟶ X),
      IsNormal C.S ∧ topologicalKrullDim C.S = 1 ∧ IsHProjective C.toSpec ∧
      i ≫ f = C.toSpec ∧ IsFinite i ∧ x ∈ Set.range i ∧ (Set.range i ∩ (O : Set X)).Nonempty := by
  have : IsProper f := isProper_of_isProjectiveMorphism f hf
  obtain ⟨Z, hZ, hdZ, hxZ, hZO⟩ := exists_integral_closed_curve_meets f x hx hdim O hO
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  let p := I.subschemeι ≫ f
  have hp : IsHProjective p := hf.comp_isClosedImmersion I.subschemeι
  have : IsProper p := isProper_of_isProjectiveMorphism p hp
  let q := normalizationOverField k p
  have : IsFinite q := isFinite_normalizationOverField k p
  have : Surjective q := inferInstance
  have hproj : IsHProjective (q ≫ p) := by
    obtain ⟨n, e, he, -⟩ := hp
    have : IsClosedImmersion e := he
    let L := Stacks.AmpleLocallyClosed.pullbackModule (q ≫ e)
      (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n (Spec (.of k)))
    have : Stacks.Ample.IsInvertibleModule _ L := inferInstance
    have hample : Stacks.Ample.IsAmple _ L :=
      Stacks.AmplePullback.isAmple_modulePullback_of_isAffineHom _ _
        (Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf n (Spec (.of k)))
    obtain ⟨d₀, -, hd⟩ :=
      Stacks.StalkwiseGeneration.exists_immersion_projectiveSpaceOver_of_isAmple (q ≫ p) L hample
    obtain ⟨a, j, hj, hjp, -⟩ := hd d₀ le_rfl
    rw [← Stacks.HProjective.over_projectiveSpaceOver] at hjp
    have hqp : AlgebraicGeometry.IsHQuasiProjective (q ≫ p) := Stacks.HProjective.isHQuasiProjective_of_hasHProjectiveImmersion
      inferInstance ⟨projectiveSpaceOver a _, projectiveSpaceOver a _ ↘ _, j, hj, hjp,
        Stacks.HProjective.isHProjective_over a _⟩
    exact isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.mpr ⟨hqp, inferInstance⟩
  have : IsLocallyNoetherian (normalizationSchemeOverField k p) :=
    LocallyOfFiniteType.isLocallyNoetherian (q ≫ p)
  let C : BCHM.Variety k := {
    S := normalizationSchemeOverField k p
    toSpec := q ≫ p
    integral := inferInstance
    noetherian := inferInstance
    quasiProjective := hproj.isHQuasiProjective }
  let i : C.S ⟶ X := q ≫ I.subschemeι
  have hrange : Set.range i = (Z : Set X) := by
    change Set.range (q ≫ I.subschemeι) = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.mpr q.surjective,
      Set.image_univ, Scheme.IdealSheafData.range_subschemeι_vanishingIdeal]
  refine ⟨C, i, Scheme.isNormal_normalizationScheme I.subscheme
    (finite_irreducibleComponents_of_locallyOfFiniteType k p), ?_, hproj, Category.assoc _ _ _,
    inferInstance, ?_, ?_⟩
  · exact (topologicalKrullDim_eq_of_isIntegralHom_of_surjective q).trans hdZ
  · rw [hrange]; exact hxZ
  · rw [hrange]; exact hZO

/-- A proper closed subset of a connected Noetherian space meets an irreducible component
which also has points outside it. -/
theorem exists_component_crossing {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    [PreconnectedSpace X] (F : Set X) (hF : IsClosed F) (hne : F.Nonempty)
    (hpr : F ≠ Set.univ) :
    ∃ Z ∈ irreducibleComponents X, (Z ∩ F).Nonempty ∧ (Z \ F).Nonempty := by
  by_contra! h
  let J := {Z ∈ irreducibleComponents X | ¬ Z ⊆ F}
  have heq : Fᶜ = ⋃₀ J := by
    ext x
    constructor
    · intro hx
      exact Set.mem_sUnion.mpr ⟨irreducibleComponent x,
        ⟨irreducibleComponent_mem_irreducibleComponents x, fun hsub => hx (hsub mem_irreducibleComponent)⟩,
        mem_irreducibleComponent⟩
    · rintro ⟨Z, ⟨hZ, hnZ⟩, hxZ⟩ hx
      apply hnZ
      exact fun y hy => by_contra fun hyn => by
        have hy' : y ∈ Z \ F := ⟨hy, hyn⟩
        rw [h Z hZ ⟨x, hxZ, hx⟩] at hy'
        exact hy'
  have hcl : IsClosed (Fᶜ) := by
    rw [heq]
    have hfin : J.Finite := NoetherianSpace.finite_irreducibleComponents.subset
      (show J ⊆ irreducibleComponents X from fun _ hZ => hZ.1)
    exact hfin.isClosed_sUnion fun _ hZ => isClosed_of_mem_irreducibleComponents _ hZ.1
  exact hpr (IsClopen.eq_univ ⟨hF, by simpa using hcl.isOpen_compl⟩ hne)

end BCHM.BPF
end
end
