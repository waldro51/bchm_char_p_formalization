module

public import BCHM.Divisors
public import BCHM.Session2.ResolutionStalk
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.UFD
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
import StacksFrontier.AlgebraicGeometry.Divisors.PuncturedSpectrumAffineCriterion
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionFormulaGeneral
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-!
# The isomorphism locus of a small birational morphism

In codimension two, the dimension formula rules out strict specializations
inside a fibre. At a factorial point every prime through the point pulls
back to a divisor through every point above it. Applying this to a boundary
component of an affine neighbourhood separates any two distinct points of
the fibre, contradicting smallness.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
variable {k : Type u} [Field k] {X W : Variety k}

/-- The generalizations of a point have the same codimension in its local spectrum. -/
private theorem localHeight {T : Scheme.{u}} (x : T) (p : Spec (T.presheaf.stalk x)) :
    Order.coheight (T.fromSpecStalk x p) = p.asIdeal.height := by
  let f := T.fromSpecStalk x
  have hiff {p q : Spec (T.presheaf.stalk x)} : f p ≤ f q ↔ p ≤ q := by
    rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
    exact f.isEmbedding.isInducing.specializes_iff
  have hm : StrictMono f := fun _ _ hpq =>
    lt_iff_le_not_ge.mpr ⟨hiff.mpr hpq.le, fun hqp => hpq.not_ge (hiff.mp hqp)⟩
  have hc := Order.coheight_eq_of_strictMono f hm (fun p y hpy => by
    have hpx : f p ⤳ x := T.range_fromSpecStalk.subset ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ := T.range_fromSpecStalk.symm.subset
      ((Scheme.le_iff_specializes.mp hpy.le).trans hpx : y ⤳ x)
    exact ⟨q, lt_iff_le_not_ge.mpr ⟨hiff.mp hpy.le,
      fun hqp => hpy.not_ge (hiff.mpr hqp)⟩, rfl⟩) p
  rw [← hc, ← Order.coheight_orderIso (specOrderIsoPrimeSpectrum (T.presheaf.stalk x))]
  exact (PrimeSpectrum.height_eq_orderHeight p).symm

private theorem localLift {R S : Type u} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [IsLocalRing R] [IsLocalRing S] [UniqueFactorizationMonoid R] [IsNoetherianRing S]
    (f : R →+* S) [IsLocalHom f] (hf : Function.Injective f)
    (p : Ideal R) [p.IsPrime] (hp : p.height = 1) :
    ∃ q : Ideal S, q.IsPrime ∧ q.height = 1 ∧ p ≤ q.comap f := by
  have hgen := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hp
  let t := hgen.generator
  have he : Ideal.span {t} = p := hgen.span_singleton_generator
  have ht : t ≠ 0 := fun h => Ideal.ne_bot_of_height_eq_one hp
    (by rw [← he, h, Ideal.span_singleton_eq_bot])
  have hu : ¬ IsUnit (f t) := by
    rw [isUnit_map_iff f, ← Ideal.span_singleton_eq_top, he]
    exact Ideal.IsPrime.ne_top'
  obtain ⟨q, hq⟩ := Ideal.nonempty_minimalPrimes
    (show Ideal.span {f t} ≠ ⊤ from mt Ideal.span_singleton_eq_top.mp hu)
  have hne : f t ≠ 0 := (map_ne_zero_iff f hf).mpr ht
  refine ⟨q, hq.isPrime, le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hq) ?_, ?_⟩
  · exact (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hne)).trans (Ideal.height_mono hq.le)
  · rw [← he, Ideal.span_singleton_le_iff_mem]
    exact hq.le (Ideal.mem_span_singleton_self _)

/-- Every divisor through a regular point lifts to one through any specified point above it. -/
private theorem liftPrime (a : Modification W X) (h : Small a) (y : W.S)
    (hy : IsRegularLocalRing (X.S.presheaf.stalk (a.f y)))
    (P : Prime X) (hp : P.val ⤳ a.f y) :
    ∃ E : Prime W, E.val ⤳ y ∧ a.f E.val = P.val := by
  have := IsRegularLocalRing.uniqueFactorizationMonoid (X.S.presheaf.stalk (a.f y))
  let f := (a.f.stalkMap y).hom
  have hf : Function.Injective f := by
    intro u v he
    apply IsFractionRing.injective (X.S.presheaf.stalk (a.f y)) X.S.functionField
    apply a.pull.injective
    rw [Resolution.stalk_comm, Resolution.stalk_comm, show a.f.stalkMap y u =
      a.f.stalkMap y v from he]
  obtain ⟨p, hp'⟩ := X.S.range_fromSpecStalk.symm.subset hp
  have hp1 : p.asIdeal.height = 1 := by rw [← localHeight, hp', P.property]
  have : p.asIdeal.IsPrime := p.isPrime
  obtain ⟨q, hq, hq1, hle⟩ := localLift f hf p.asIdeal hp1
  let Q : Spec (W.S.presheaf.stalk y) := ⟨q, hq⟩
  let E : Prime W := ⟨W.S.fromSpecStalk y Q, (localHeight y Q).trans hq1⟩
  refine ⟨E, W.S.range_fromSpecStalk.subset ⟨Q, rfl⟩, ?_⟩
  have he : a.f E.val =
      X.S.fromSpecStalk (a.f y) (Spec.map (a.f.stalkMap y) Q) := by
    exact congrArg (fun g : Spec (W.S.presheaf.stalk y) ⟶ X.S => g Q)
      (Scheme.SpecMap_stalkMap_fromSpecStalk a.f (x := y)).symm
  have hq' := h E
  rw [he, localHeight] at hq'
  have heq : p.asIdeal = q.comap f := by
    refine eq_of_le_of_not_lt hle ?_
    intro hlt
    have hbad := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    change (q.comap f).height = 1 at hq'
    rw [hp1, hq'] at hbad
    norm_num at hbad
  have hpq : p = Spec.map (a.f.stalkMap y) Q := PrimeSpectrum.ext heq
  rw [he, ← hpq, hp']

/-- Every point of the complement of a nonempty affine open lies on a
codimension one component of that complement. -/
private theorem complementPrime (U : W.S.Opens) (hU : IsAffineOpen U)
    (hn : (U : Set W.S).Nonempty) (z : W.S) (hz : z ∉ U) :
    ∃ E : Prime W, E.val ∉ U ∧ E.val ⤳ z := by
  have := W.quasiProjective.isSeparated
  have : IsAffineHom U.ι := by
    refine isAffineHom_of_forall_exists_isAffineOpen U.ι fun x => ?_
    obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    refine ⟨V, hxV, hV, U.ι.isAffineOpen_iff_of_isOpenImmersion.mp ?_⟩
    rw [U.ι.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact (isAffineHom_diagonal_iff (f := W.toSpec)).mp inferInstance ⊤
      (isAffineOpen_top _) U (by simp) V (by simp) hU hV
  let B := (U : Set W.S)ᶜ
  have : QuasiSober B := U.isOpen.isClosed_compl.isClosedEmbedding_subtypeVal.quasiSober
  let w : B := ⟨z, hz⟩
  let C : irreducibleComponents B :=
    ⟨irreducibleComponent w, irreducibleComponent_mem_irreducibleComponents w⟩
  let t : B := (genericPoints.ofComponent C).val
  have ht : t ⤳ w := (genericPoints.isGenericPoint_ofComponent C).specializes
    mem_irreducibleComponent
  have hco : Order.coheight t.val = 1 := by
    have hd := Stacks.Divisors.ringKrullDim_stalk_at_genericPoint_compl_affineOpenImmersion_eq_one
      W.S U C.property (genericPoints.isGenericPoint_ofComponent C) (.inl (U.isOpen.dense hn))
    rw [ringKrullDim_stalk_eq_coheight] at hd
    exact_mod_cast hd
  exact ⟨⟨t.val, hco⟩, t.property, ht.map continuous_subtypeVal⟩

private theorem finiteRegularFiber (a : Modification W X) (hx : IsNormal X.S) (h : Small a)
    (x : X.S) (hr : IsRegularLocalRing (X.S.presheaf.stalk x)) :
    (a.f ⁻¹' {x}).Finite := by
  have hs (y z : W.S) (hy : a.f y = x) (hz : a.f z = x) : z ⤳ y := by
    rw [specializes_iff_mem_closure, mem_closure_iff]
    intro V hV hyV
    obtain ⟨U, hU, hyU, hUV⟩ := exists_isAffineOpen_mem_and_subset
      (show y ∈ (⟨V, hV⟩ : W.S.Opens) from hyV)
    refine ⟨z, hUV ?_, rfl⟩
    by_contra hzU
    obtain ⟨E, he, hEz⟩ := complementPrime (W := W) U hU ⟨y, hyU⟩ z hzU
    let P : Prime X := ⟨a.f E.val, h E⟩
    have hp : P.val ⤳ a.f y := (hEz.map a.f.continuous).trans
      (specializes_of_eq (hz.trans hy.symm))
    obtain ⟨F, hF, hf⟩ := liftPrime a h y (by rwa [hy]) P hp
    rw [(a.primeOver hx P).unique rfl hf] at he
    exact he (hF.mem_open U.isOpen hyU)
  exact Set.Subsingleton.finite (fun y hy z hz => ((hs z y hz hy).antisymm (hs y z hy hz)).eq)

theorem coheight_le (a : Modification W X) (y : W.S) :
    Order.coheight y ≤ Order.coheight (a.f y) := by
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have hd := ringKrullDim_stalk_add_trdeg_le_of_forall_genericPoints a.f y 0 (by
    intro η hη _
    let := (a.f.residueFieldMap η).hom.toAlgebra
    have := residueField_isAlgebraic_of_isBirational a.f a.birational η hη
    simp [trdeg_eq_zero])
  dsimp only at hd
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, WithBot.coe_zero,
    add_zero] at hd
  exact WithBot.coe_le_coe.mp ((le_add_of_nonneg_right
    (WithBot.coe_le_coe.mpr zero_le)).trans hd)

private theorem noSpecialization (a : Modification W X) (h : Small a)
    (x : X.S) (hc : Order.coheight x ≤ 2) (y z : W.S)
    (hy : a.f y = x) (hz : a.f z = x) (hzy : z ⤳ y) : z = y := by
  by_contra hne
  have hlt : y < z := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hzy) fun hle =>
    hne (hzy.antisymm (Scheme.le_iff_specializes.mp hle)).eq
  have hdim := coheight_le a y
  rw [hy] at hdim
  have hle := (Order.coheight_add_one_le hlt).trans hdim
  have h1 : Order.coheight z ≤ 1 := by
    have hzle : Order.coheight z ≤ 2 := le_trans le_self_add (hle.trans hc)
    obtain ⟨n, hn, -⟩ := (ENat.le_natCast_iff (k := 2) (n := Order.coheight z)).mp (by exact_mod_cast hzle)
    rw [hn]
    have h' := hle.trans hc
    rw [hn] at h'
    have h2 : n + 1 ≤ 2 := by exact_mod_cast h'
    exact_mod_cast (show n ≤ 1 from by omega)
  have he : Order.coheight z = Order.coheight x := by
    by_cases h0 : Order.coheight z = 0
    · have hg : z = genericPoint W.S := ((Scheme.le_iff_specializes.mp
        ((Order.coheight_eq_zero.mp h0) (Scheme.le_iff_specializes.mpr
          (genericPoint_specializes _)))).antisymm (genericPoint_specializes _)).eq
      have ha := a.birational
      rw [isBirational_iff] at ha
      have hbir := ha.1
      rw [genericPoints_eq_singleton, genericPoints_eq_singleton, Set.bijOn_singleton] at hbir
      rw [h0, ← hz, hg, hbir]
      exact (Order.coheight_eq_zero.mpr fun _ _ =>
        Scheme.le_iff_specializes.mpr (genericPoint_specializes _)).symm
    · have hz1 := le_antisymm h1 (Order.one_le_iff_ne_zero.mpr h0)
      exact hz1.trans (by rw [← hz]; exact (h ⟨z, hz1⟩).symm)
  exact (Order.coheight_strictAnti hlt (h1.trans_lt ENat.one_lt_top)).not_ge (hdim.trans_eq he.symm)

private theorem finiteLowFiber (a : Modification W X) (h : Small a)
    (x : X.S) (hc : Order.coheight x ≤ 2) :
    (a.f ⁻¹' {x}).Finite := by
  have := W.compact
  have : AlgebraicGeometry.IsNoetherian W.S := ⟨⟩
  let B := a.f ⁻¹' closure ({x} : Set X.S)
  have hB : IsClosed B := isClosed_closure.preimage a.f.continuous
  have : QuasiSober B := hB.isClosedEmbedding_subtypeVal.quasiSober
  have : Finite (irreducibleComponents B) := NoetherianSpace.finite_irreducibleComponents.to_subtype
  refine (Set.finite_range (fun C : irreducibleComponents B =>
    (genericPoints.ofComponent C).val.val)).subset ?_
  rintro y (hy : a.f y = x)
  let w : B := ⟨y, subset_closure hy⟩
  let C : irreducibleComponents B :=
    ⟨irreducibleComponent w, irreducibleComponent_mem_irreducibleComponents w⟩
  let t : B := (genericPoints.ofComponent C).val
  have ht : t ⤳ w := (genericPoints.isGenericPoint_ofComponent C).specializes
    mem_irreducibleComponent
  have hty : t.val ⤳ y := ht.map continuous_subtypeVal
  have he : a.f t.val = x :=
    (((hty.map a.f.continuous).trans (specializes_of_eq hy)).antisymm
      (specializes_iff_mem_closure.mpr t.property)).eq
  exact ⟨C, noSpecialization a h x hc y t.val hy he hty⟩

theorem isoSmall (a : Modification W X) (hx : IsNormal X.S)
    (h : Small a) (x : X.S)
    (hc : Order.coheight x ≤ 2 ∨ IsRegularLocalRing (X.S.presheaf.stalk x)) :
    ∃ V : X.S.Opens, x ∈ V ∧ IsIso (a.f ∣_ V) := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have := IsNormal.stalk_normal x
  exact exists_isIso_restrict_of_finite_fiber_of_normal a.f a.birational x
    (hc.elim (finiteLowFiber a h x) (finiteRegularFiber a hx h x))

end BCHM.Adjunction
end
end
