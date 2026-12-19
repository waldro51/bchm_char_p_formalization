module

public import BCHM.Session4.FibreDimensions
import all BCHM.Session2.FoundationsCompact
import BCHM.Session5.Avoid
import StacksFrontier.AlgebraicGeometry.Algebraization.CurveThroughPoints
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ImmediateSpecialization
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import StacksFrontier.RingTheory.Ideal.FinitePrimeAvoidance

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
namespace BCHM.Session4.Slice

private theorem adjacentPrime {R : Type*} [CommRing R] [IsNoetherianRing R]
    (t m : PrimeSpectrum R) (htm : t ≤ m) {a : R} (ha : a ∉ t.asIdeal) (ham : a ∈ m.asIdeal) :
    ∃ p : PrimeSpectrum R, t ≤ p ∧ p ⋖ m ∧ a ∉ p.asIdeal := by
  let S : Set (Ideal R) := {p | p.IsPrime ∧ p ≤ m.asIdeal ∧ a ∉ p ∧ t.asIdeal ≤ p}
  have hS : S.Nonempty := ⟨t.asIdeal,t.isPrime,htm,ha,le_rfl⟩
  obtain ⟨p, hpS, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) S hS
  have hp := hpS.1
  let P : PrimeSpectrum R := ⟨p, hp⟩
  have hpa : a ∉ p := hpS.2.2.1
  have htp := hpS.2.2.2
  have hpm : P < m := lt_of_le_of_ne hpS.2.1 fun h => hpa
    ((show p = m.asIdeal from congrArg PrimeSpectrum.asIdeal h).symm ▸ ham)
  refine ⟨P, htp, ⟨hpm, ?_⟩, hpa⟩
  intro Q hpQ hQm
  let J : Ideal R := p ⊔ Ideal.span {a}
  have hQa : a ∈ Q.asIdeal := by
    by_contra hn
    exact hmax _ ⟨Q.isPrime, hQm.le, hn, htp.trans hpQ.le⟩ hpQ
  have hJQ : J ≤ Q.asIdeal := sup_le hpQ.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hQa))
  have hnq (q : Ideal R) (hq : q ∈ J.minimalPrimes) : ¬m.asIdeal ≤ q := by
    intro hle
    have h := hq.2 (show Q.asIdeal.IsPrime ∧ J ≤ Q.asIdeal from ⟨Q.isPrime, hJQ⟩)
      ((show Q.asIdeal ≤ m.asIdeal from hQm.le).trans hle)
    exact hQm.not_ge (hle.trans h)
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
    exact hmax q ⟨hqprime, hqm, hn, htp.trans hqp⟩ (lt_of_le_of_ne hqp hqne)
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
variable {k : Type u} [Field k] {X U : Variety k}

theorem adjacent {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    {w x : X} (hs : w ⤳ x) (O : X.Opens) (hw : w ∈ O) (hxO : x ∉ O) :
    ∃ y : X, w ⤳ y ∧ IsImmediateSpecialization y x ∧ y ∈ O := by
  obtain ⟨V, hV, hxV, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have hηV := hs.mem_open V.isOpen hxV
  obtain ⟨a, haO, haη⟩ := hV.exists_basicOpen_le ⟨w, hw⟩ hηV
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have : IsDomain Γ(X, V) := IsIntegral.component_integral V
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let m := hV.primeIdealOf ⟨x, hxV⟩
  have hm : hV.fromSpec m = x := hV.fromSpec_primeIdealOf ⟨x, hxV⟩
  let t := hV.primeIdealOf ⟨w,hηV⟩
  have ht : hV.fromSpec t = w := hV.fromSpec_primeIdealOf ⟨w,hηV⟩
  have ha : a ∉ t.asIdeal := (hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨w,hηV⟩ a).mp haη
  have htm : t ≤ m := (PrimeSpectrum.le_iff_specializes t m).mpr
    (hV.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp (by rw [ht,hm]; exact hs))
  have hma : a ∈ m.asIdeal := by
    by_contra h
    exact hxO (haO ((hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxV⟩ a).mpr h))
  obtain ⟨p, htp, hp, hpa⟩ := adjacentPrime t m htm ha hma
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
  exact ⟨y,ht ▸ ((PrimeSpectrum.le_iff_specializes t p).mp htp).map hV.fromSpec.continuous,hxy,hyO⟩

theorem dimStep {x y : X.S} (h : IsImmediateSpecialization y x) :
    topologicalKrullDim (closure ({y} : Set X.S)) =
    topologicalKrullDim (closure ({x} : Set X.S)) + 1 := by
  have := finiteTypeStructure X
  rw [topologicalKrullDim_closure_singleton_eq_trdeg k X.S X.toSpec y,
    topologicalKrullDim_closure_singleton_eq_trdeg k X.S X.toSpec x,
    trdeg_residueField_eq_add_one_of_isImmediateSpecialization k X.S X.toSpec h,
    map_add,map_one,WithBot.coe_add,WithBot.coe_one]

theorem noThree {D : Type*} [TopologicalSpace D] [T0Space D] {l m r : D}
    (hd : topologicalKrullDim D ≤ 1) (hl : l ⤳ m) (hr : m ⤳ r)
    (hne : l ≠ m) (hne' : m ≠ r) : False := by
  let c (t : D) : IrreducibleCloseds D :=
    ⟨closure {t},isIrreducible_singleton.closure,isClosed_closure⟩
  have hl' : c m ≤ c l := specializes_iff_closure_subset.mp hl
  have hr' : c r ≤ c m := specializes_iff_closure_subset.mp hr
  rcases Order.krullDim_le_one_iff.mp hd (c m) with h | h
  · exact hne' (hr.antisymm (specializes_iff_closure_subset.mpr (h hr'))).eq
  · exact hne (hl.antisymm (specializes_iff_closure_subset.mpr (h hl'))).eq

/-- A horizontal generization immediately above a prescribed point of a closed
fibre, on a curve in the base containing a second given closed point. -/
theorem horizontalStep {π : X.S ⟶ U.S} [Flat π] {x : X.S} {z : U.S}
    (hx : IsClosed ({π x} : Set U.S)) (hz : IsClosed ({z} : Set U.S)) (hne : π x ≠ z) :
    ∃ y : X.S, IsImmediateSpecialization y x ∧ π y ⤳ z ∧
      topologicalKrullDim (closure ({π y} : Set U.S)) ≤ 1 := by
  obtain ⟨T,j,hp,hj,hk⟩ := Foundations.compact U
  have := isProper_of_isProjectiveMorphism _ hp
  let V : IrreducibleCloseds T.S := ⟨Set.univ,IrreducibleSpace.isIrreducible_univ _,isClosed_univ⟩
  obtain ⟨A,hd,h₁,h₂⟩ := Stacks.Algebraization.CurveThroughPoints.exists_dim_one_of_mem
    T.toSpec V (Set.mem_univ _) (Set.mem_univ _) (NR.closedImage j hk _ hx)
    (NR.closedImage j hk _ hz) (j.isOpenEmbedding.injective.ne hne)
  obtain ⟨b,hb⟩ := QuasiSober.sober A.isIrreducible' A.isClosed'
  have hbx : b ⤳ j (π x) := specializes_iff_mem_closure.mpr (hb.def.symm ▸ h₁)
  have hbz : b ⤳ j z := specializes_iff_mem_closure.mpr (hb.def.symm ▸ h₂)
  obtain ⟨v,rfl⟩ := hbx.mem_open j.isOpenEmbedding.isOpen_range (Set.mem_range_self _)
  have hvx := j.isOpenEmbedding.isInducing.specializes_iff.mp hbx
  have hvz := j.isOpenEmbedding.isInducing.specializes_iff.mp hbz
  obtain ⟨w,hs,hw⟩ := Flat.generalizingMap π hvx
  let O : U.S.Opens := ⟨_,hx.isOpen_compl⟩
  have hwo : w ∈ π ⁻¹ᵁ O := by
    change π w ≠ π x
    rw [hw]
    intro he
    exact hne (show z = π x from hvz.mem_closed hx he).symm
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  obtain ⟨y,hwy,hy,hyo⟩ := adjacent hs (π ⁻¹ᵁ O) hwo (fun h => h rfl)
  have hv : v ⤳ π y := hw ▸ hwy.map π.continuous
  have hdim : topologicalKrullDim (closure ({v} : Set U.S)) ≤ 1 := by
    let g : closure ({v} : Set U.S) → (A : Set T.S) := fun t =>
      ⟨j t,hb.def.le (specializes_iff_mem_closure.mp
        ((specializes_iff_mem_closure.mpr t.property).map j.continuous))⟩
    have hg : Topology.IsInducing g :=
      .of_comp (j.continuous.comp continuous_subtypeVal |>.subtype_mk _)
        continuous_subtypeVal (j.isOpenEmbedding.isInducing.comp .subtypeVal)
    exact hg.topologicalKrullDim_le.trans hd.le
  have he : v = π y := by
    by_contra hn
    let D := closure ({v} : Set U.S)
    let l : D := ⟨v,subset_closure (Set.mem_singleton _)⟩
    let m : D := ⟨π y,specializes_iff_mem_closure.mp hv⟩
    let r : D := ⟨π x,specializes_iff_mem_closure.mp hvx⟩
    have h₁ : l ⤳ m := Topology.IsInducing.subtypeVal.specializes_iff.mp hv
    have h₂ : m ⤳ r := Topology.IsInducing.subtypeVal.specializes_iff.mp (hy.1.map π.continuous)
    exact noThree hdim h₁ h₂ (fun e => hn (congrArg Subtype.val e))
      (fun e => hyo (congrArg Subtype.val e))
  exact ⟨y,hy,he ▸ hvz,he ▸ hdim⟩

end BCHM.Session4.Slice
end
end
