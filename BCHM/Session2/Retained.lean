module
public import BCHM.Session2.RestrictedOrders
import BCHM.Session2.AdjunctionPerturb
import BCHM.Session2.TraceParameters
import BCHM.Session2.AdjunctionBranches
import BCHM.Session2.ResolutionProduct
import BCHM.Session4.ExDimension
import BCHM.Session4.FibreDimensions
import BCHM.Session1.BBRestriction
import BCHM.Session1.CurveBounds
import BCHM.Session4.Stein
import BCHM.Session5.Ample
import BCHM.Session5.Principal
import BCHM.Numerical
public import BCHM.Adjunction
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Retention of an irreducible cut. The restriction of the other floor
is effective and nef. Negativity on the Stein factor forces some component
to map to a prime, hence to codimension two on the original base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.Retention
open Resolution Session1 Session4
variable {k : Type u} [Field k] {X W S Y : Variety k} {D : TwoFloors X W}

theorem finiteImage {v : Y.S ⟶ W.S} (hv : ProjectiveOver v) (hf : AlgebraicGeometry.IsFinite v)
    (hd : topologicalKrullDim W.S = topologicalKrullDim Y.S + 1) (P : Prime Y) :
    Order.coheight (v P.val) ≤ 2 := by
  have h := dimClosure hv 0
    (fun y => by simpa using topologicalKrullDim_zero_of_discreteTopology (v.fiber y)) P.val
  rw [Nat.cast_zero,zero_add] at h
  let y := v P.val
  let c := topologicalKrullDim (closure ({y} : Set W.S))
  obtain ⟨n,hn⟩ := dimensionNatural W
  have ht : c ≠ ⊤ := ne_of_lt (Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans_lt
    (hn.trans_lt (lt_top_iff_ne_top.mpr (natCast_ne_top_withBot _))))
  have hb : c ≠ ⊥ := fun he => ((topologicalKrullDim_eq_bot_iff_isEmpty _).mp he).false
    ⟨y,subset_closure (Set.mem_singleton _)⟩
  let m := (c.unbotD 0).toNat
  have he : c = (m : WithBot ℕ∞) := eq_natCast_unbotD_toNat hb ht
  have hh : (m : WithBot ℕ∞) + (Order.coheight y : WithBot ℕ∞) ≤ m + 2 := by
    rw [← he]
    unfold c
    rw [← dimensionAt W y,hd,dimensionAt Y P.val,P.property,WithBot.coe_one,
      add_assoc,one_add_one_eq_two]
    exact add_le_add_left h _
  exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top m)).mp
    (show (m : ℕ∞) + Order.coheight y ≤ m + 2 by
      apply WithBot.coe_le_coe.mp
      simpa only [WithBot.coe_add,WithBot.coe_natCast,WithBot.coe_ofNat] using hh)

theorem normalizedDimension {P : Prime X} (N : PrimeNormalization P) :
    topologicalKrullDim X.S = topologicalKrullDim N.T.S + 1 := by
  have := N.closed
  have h : topologicalKrullDim N.S.S = topologicalKrullDim (P.locus : Set X.S) :=
    (N.i.isClosedEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr N.image)).isHomeomorph.topologicalKrullDim_eq
  rw [dimensionAt X P.val,dimensionOfModification N.n,h,P.property,WithBot.coe_one]
  rfl

theorem factor (D : TwoFloors X W) {L : Prime X} (ν : Normalization L S) :
    ∃ (Y : Variety k) (a : Modification S Y) (v : Y.S ⟶ W.S),
      IsNormal Y.S ∧ ProjectiveOver v ∧ AlgebraicGeometry.IsFinite v ∧ a.f ≫ v = ν.ι ≫ D.f.f := by
  have := ν.finite
  have hpr : ProjectiveOver (ν.ι ≫ D.f.f) :=
    ⟨IsProjectiveMorphism.comp (finiteProjective (X := X) ν.ι) D.f.projective.1,
      by rw [Category.assoc,D.f.projective.2,ν.overK]⟩
  obtain ⟨Y,g,v,hg,hv,hfin,he⟩ := stein _ hpr ν.normal
  let η := genericPoint S.S
  have hη : g η = genericPoint Y.S := by
    obtain ⟨x,hx⟩ := hg.2.2.1 (genericPoint Y.S)
    exact (Specializes.antisymm (hx ▸ (genericPoint_specializes x).map g.continuous :
      g η ⤳ genericPoint Y.S) (genericPoint_specializes _)).eq
  have his : IsIso (g.stalkMap η) := by
    have hin : Function.Injective (g.stalkMap η).hom := by
      have hi : IsField (Y.S.presheaf.stalk (g η)) := by
        rw [hη]
        exact Field.toIsField Y.S.functionField
      let _ := hi.toField
      exact RingHom.injective _
    have surj : Function.Surjective ((g ≫ v).stalkMap η) := by
      rw [he,Scheme.Hom.stalkMap_comp]
      have hν : Function.Surjective (ν.ι.stalkMap η) := by
        intro t
        obtain ⟨_,u,_,hu⟩ := ν.birational t
        exact ⟨u,hu⟩
      have hc : Order.coheight (D.f.f (ν.ι η)) = 1 := by
        rw [show ν.ι η = _ from ν.generic]
        exact D.small L
      exact hν.comp (bijective_stalkMap D.f D.contr.2.1 _ hc).2
    rw [Scheme.Hom.stalkMap_comp] at surj
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hin,fun t => ?_⟩
    obtain ⟨u,hu⟩ := surj t
    exact ⟨v.stalkMap (g η) u,hu⟩
  obtain ⟨a,ha⟩ := modification_of_birational g hg.1 (generic_birational g hη his)
  exact ⟨Y,a,v,hg.2.1,hv,hfin,by rw [ha,he]⟩

theorem secondNef [IsAlgClosed k] (D : TwoFloors X W) (hs : 0 ≤ D.ρ) :
    Nef D.f.f D.A.divisor := by
  have hx := D.dlt.1.2.1.1
  obtain ⟨m,f,hm,hf⟩ := D.relation
  have he : RelLinEq D.f.f D.A.divisor ((D.ρ : ℝ) • (-D.S.divisor)) := by
    refine ⟨1,fun _ => (m : ℝ)⁻¹,fun _ => m • (D.A.divisor + (D.ρ : ℝ) • D.S.divisor),
      fun _ => Session5.principalTwist hf D.f.f,?_⟩
    rw [smul_neg,sub_neg_eq_add,Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ (Nat.cast_pos.mpr hm).ne']
  have hn := numericalOfLinear D.f.f D.f.projective hx _ _ he
  have hd := realCartierOfFactorial D.factorial D.A.divisor
  have hA := Session5.nefOfAmple D.negative
  apply (nefCurveCriterion D.f.f D.f.projective hx _ hd).mpr
  intro C hC
  rw [degree_eq hx hd (realSmul hA.1 _) hn hC,degree_smul hx C hA.1]
  exact mul_nonneg (Rat.cast_nonneg.mpr hs)
    ((nefCurveCriterion _ D.f.projective hx _ hA.1).mp hA C hC)

theorem onBranch [IsAlgClosed k] (D : TwoFloors X W) (hs : 0 ≤ D.ρ)
    (ν : Normalization D.S S) (a : Modification S Y) (v : Y.S ⟶ W.S)
    (he : a.f ≫ v = ν.ι ≫ D.f.f) {G : Divisor S} (hG : Restriction ν.ι D.A.divisor G) :
    Nef a.f G := by
  have hx := D.dlt.1.2.1.1
  obtain ⟨m,hm,hc,hc',h⟩ := hG
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hr : RestrictsCartier ν.ι (m • D.A.divisor) (m • G) := by
    refine ⟨hc,hc',1,1,?_,one_ne_zero,fun Q => ?_⟩
    · refine ⟨⟨D.A.locusᶜ,isClosed_closure.isOpen_compl⟩,?_,one_ne_zero,fun P hp => ?_⟩
      · rw [ν.generic]
        intro hh
        have hle := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hh)
        have hlt := lt_of_le_not_ge hle (fun hge => D.distinct (Subtype.ext
          ((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hle)).eq))
        have := Order.coheight_add_one_le hlt
        rw [D.S.property,D.A.property] at this
        norm_num at this
      · have hne : D.A ≠ P := by
          intro e
          exact hp (e ▸ subset_closure (Set.mem_singleton _))
        simp [Prime.divisor,hne,ord]
    · obtain ⟨t,s,ht,hu,hu',hord⟩ := h Q
      exact ⟨t,s,ht,by simpa using hu,hu',by simpa [nsmul_eq_mul] using hord⟩
  have hreal := realSmul (realCartier hc') (m:ℝ)⁻¹
  rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hm'] at hreal
  apply (nefCurveCriterion _ a.projective ν.normal _ hreal).mpr
  intro C hC
  have hvert : C.Vertical (ν.ι ≫ D.f.f) := by rw [← he]; exact fun x y => congrArg v (hC x y)
  apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos.mpr hm : 0 < (m:ℝ))
  rw [← degree_smul ν.normal C hreal, Nat.cast_smul_eq_nsmul]
  by_cases hh : ∃ x y, (C.f ≫ ν.ι) x ≠ (C.f ≫ ν.ι) y
  · let B : Curve X := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ ν.ι,
      by rw [Category.assoc,ν.overK,C.overK],hh⟩
    obtain ⟨H,hH⟩ := restrictCartier_exists hx (C.f ≫ ν.ι) hc
    have hn := secondNef D hs
    rw [degree_cartier ν.normal C (restrictCartierThrough hx hr hH),
      ← degree_cartier hx B hH,← Nat.cast_smul_eq_nsmul ℝ,degree_smul hx B hn.1]
    exact mul_nonneg (Nat.cast_nonneg _) ((nefCurveCriterion _ D.f.projective hx _ hn.1).mp
      hn B hvert)
  · push Not at hh
    have hf : RestrictsCartier (C.f ≫ ν.ι) (m • D.A.divisor) 0 := by
      obtain ⟨O,t,ho,ht,hu⟩ := hc ((C.f ≫ ν.ι) (genericPoint C.T.S))
      refine ⟨hc,cartierZero,t,1,⟨O,ho,ht,hu⟩,one_ne_zero,fun E => ?_⟩
      refine ⟨t,1,⟨O,?_,ht,hu⟩,⟨1,by rw [map_one,div_self ht],map_one _⟩,
        one_ne_zero,by simp [ord]⟩
      rw [hh _ (genericPoint C.T.S)]
      exact ho
    rw [degree_cartier ν.normal C (restrictCartierThrough hx hr hf)]
    simp [total]

theorem lower (C : Crossing D) : 2 ≤ Order.coheight (D.f.f C.x) := by
  have hm : C.x ∈ D.S.locus ∩ D.A.locus := by
    rw [C.cut]
    exact subset_closure (Set.mem_singleton _)
  have hs : D.f.f D.S.val ⤳ D.f.f C.x :=
    (specializes_iff_mem_closure.mpr hm.1).map D.f.f.continuous
  have ha : D.f.f D.A.val ⤳ D.f.f C.x :=
    (specializes_iff_mem_closure.mpr hm.2).map D.f.f.continuous
  have he : D.f.f C.x ≠ D.f.f D.S.val := by
    intro e
    rw [e] at ha
    have h : (⟨_,D.small D.A⟩ : Prime W) = ⟨_,D.small D.S⟩ := samePrime ha
    apply D.distinct
    exact (D.f.primeOver D.contr.2.1 ⟨_,D.small D.S⟩).unique rfl (congrArg Subtype.val h)
  have hlt := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hs)
    (fun h => he ((Scheme.le_iff_specializes.mp h).antisymm hs).eq)
  simpa only [D.small D.S,one_add_one_eq_two] using Order.coheight_add_one_le hlt

theorem retained [IsAlgClosed k] (C : Crossing D) (hs : 0 ≤ D.ρ)
    (ν : Normalization D.S S) (hr : Set.range ν.ι = D.S.locus)
    (hd : topologicalKrullDim X.S = topologicalKrullDim S.S + 1) : Retained C := by
  obtain ⟨Y,a,v,hy,hv,hf,he⟩ := factor D ν
  have hdim : topologicalKrullDim W.S = topologicalKrullDim Y.S + 1 := by
    rw [← dimensionOfModification D.f,hd,dimensionOfModification a]
  have hx := D.dlt.1.2.1.1
  have hA := D.factorial _ (primeIntegral D.A)
  obtain ⟨G,hG,_⟩ := restrictionExists hx ν hA (by simp [Prime.divisor,D.distinct.symm])
  have hpos := Adjunction.meetsRestriction ν hx hG (primeEffective D.A)
  have heq : support D.A.divisor = D.A.locus := by
    ext x
    simp [support,Prime.divisor,Finsupp.mem_support_iff]
  simp only [heq] at hpos
  have hm : C.x ∈ D.S.locus ∩ D.A.locus := by
    rw [C.cut]
    exact subset_closure (Set.mem_singleton _)
  obtain ⟨Q₀,hq₀⟩ := Adjunction.branchMeetsPrime hx ν.normal D.S D.A D.distinct hA
    ν.ι hr.ge ⟨C.x,hm⟩
  refine le_antisymm ?_ (lower C)
  by_contra hn
  have hpush : PushesTo a (-G) 0 := by
    intro P Q hQ
    suffices G Q = 0 by simp [this]
    by_contra hne
    have hms : ν.ι Q.val ∈ D.S.locus := hr ▸ Set.mem_range_self Q.val
    have hma := (hpos Q).2.mp (lt_of_le_of_ne (hpos Q).1 (Ne.symm hne))
    have hh : C.x ⤳ ν.ι Q.val := specializes_iff_mem_closure.mpr (by
      rw [← C.cut]
      exact ⟨hms,hma⟩)
    have hh' : D.f.f C.x ⤳ v P.val := by
      rw [← hQ,← Scheme.Hom.comp_apply,he]
      exact hh.map D.f.f.continuous
    exact hn ((Order.coheight_anti (Scheme.le_iff_specializes.mpr hh')).trans
      (finiteImage hv hf hdim P))
  have hneg := negativity a hy ν.normal (-G) 0
    (by rw [neg_neg]; exact onBranch D hs ν a v he hG) hpush le_rfl
  exact (not_le_of_gt ((hpos Q₀).2.mpr hq₀)) (by simpa using hneg Q₀)

end BCHM.Comparison.Retention
end
