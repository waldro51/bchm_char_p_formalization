module

public import BCHM.Session5.DesRestriction
public import BCHM.Session1.RealDegree
public import BCHM.Session1.BBDegree
public import BCHM.Session5.DesModels
public import BCHM.Session4.StageCurve
public import BCHM.Session5.DesFreePull
public import BCHM.Session5.MovLifts
public import BCHM.Session1.ProjectiveAmple
public import BCHM.Session5.DesMargin
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.NormalCurveDegree
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.LinearAlgebra.Dual.Lemmas
import BCHM.Session3.Rational
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.Linarith
import Mathlib.AlgebraicGeometry.Artinian
import StacksFrontier.AlgebraicGeometry.Variety.Geometric.BirationalIsomorphismLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.Criteria
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import BCHM.Session1.ChartClearing
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import BCHM.Session2.DilutionRegular
import BCHM.Session1.BBRestriction
import Mathlib.Tactic.Abel

/-! Degree on a parametrized curve over an arbitrary field. We use the
residue-weighted product formula, including all inseparable degrees. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X : Variety k}

def weighted (X : Variety k) : Divisor X →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ fun P => (fieldDegree X P : ℝ) • LinearMap.id

lemma weighted_eq (D : Divisor X) :
    weighted X D = D.sum (fun P t => fieldDegree X P * t) := rfl

lemma fieldDegreePos (C : Curve X) (P : Prime C.T) : 0 < fieldDegree C.T P := by
  have := isProper_of_isProjectiveMorphism C.T.toSpec C.proper
  let := Algebra.compHom (C.T.S.residueField P.val)
    ((C.T.S.Γevaluation P.val).hom.comp
      ((Scheme.ΓSpecIso (.of k)).inv ≫ C.T.toSpec.appTop).hom)
  have : Module.Finite k (C.T.S.residueField P.val) := residueFinite C.T P.val (curve_prime_closed C P)
  exact Module.finrank_pos (R := k) (M := C.T.S.residueField P.val)

lemma weightedPrincipal (C : Curve X) {G : Divisor C.T} {f : C.T.F}
    (h : Principal G f) : weighted C.T G = 0 := by
  let : C.T.S.Over (Spec (.of k)) := ⟨C.T.toSpec⟩
  have := isProper_of_isProjectiveMorphism C.T.toSpec C.proper
  have : IsVariety k C.T.toSpec := IsVariety.mk
  have : IsCurve k (C.T.S ↘ Spec (.of k)) := (isCurve_iff k C.T.toSpec).mpr ⟨inferInstance,C.dim⟩
  have : IsProper (C.T.S ↘ Spec (.of k)) := isProper_of_isProjectiveMorphism C.T.toSpec C.proper
  have := C.normal
  have hp : Stacks.Chow.principalDivisorDegree C.T.toSpec f = 0 :=
    Stacks.Chow.principalDivisorDegree_eq_zero_of_isNormal k C.T.S f h.1
  unfold Stacks.Chow.principalDivisorDegree at hp
  have hs : Function.support (fun x : C.T.S =>
      C.T.S.ord f x * (C.T.toSpec.residueDegree x : ℤ)) ⊆
      ↑(G.support.image Subtype.val) := by
    intro x hx
    have hn : C.T.S.ord f x ≠ 0 := fun he => hx (by simp [he])
    have hc : Order.coheight x = 1 := by
      by_contra hh
      exact hn (Scheme.ord_eq_zero_of_coheight_neq_one hh f)
    refine Finset.mem_image.mpr ⟨⟨x,hc⟩, Finsupp.mem_support_iff.mpr ?_,rfl⟩
    rw [h.2]
    exact_mod_cast hn
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_image Subtype.val_injective.injOn] at hp
  have hres (P : Prime C.T) : C.T.toSpec.residueDegree P.val = fieldDegree C.T P := by
    rw [Scheme.Hom.residueDegree_eq_finrank]
    rfl
  simp_rw [hres] at hp
  rw [weighted_eq,Finsupp.sum]
  simp_rw [h.2,ord,mul_comm (_ : ℝ)]
  exact_mod_cast hp

lemma weightedIntegral {D : Divisor X} (hd : Cartier D) :
    ∃ z : ℤ, weighted X D = z := by
  choose z hz using coeff_integer hd
  exact ⟨∑ P ∈ D.support, (fieldDegree X P : ℤ) * z P,by simp [weighted_eq,Finsupp.sum,hz]⟩

private lemma weightedZero (hx : IsNormal X.S) (C : Curve X)
    {G : Divisor C.T} (h : Restricts C.f 0 G) : weighted C.T G = 0 := by
  obtain ⟨n,c,A,B,hres,ha,rfl⟩ := h
  by_contra hne
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℚ hne
  obtain ⟨m,z,hm,hz⟩ := clear_values c l
  have he : ∑ i, z i • A i = 0 := by
    ext P
    have h0 : ∑ i, c i * A i P = 0 := by
      simpa only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
        Finsupp.zero_apply] using congrArg (fun D : Divisor X => D P) ha.symm
    have ht := clear_eval hz (fun i => A i P) (fun i => coeff_integer (hres i).1 P)
    rw [h0,map_zero,mul_zero,Rat.cast_zero] at ht
    simpa only [Finsupp.finsetSum_apply,Finsupp.smul_apply,Finsupp.zero_apply] using ht.symm
  have hr := restrict_sum Finset.univ (fun i => z i • A i) (fun i => z i • B i)
    (fun i => restrict_int (hres i) (z i))
  rw [he] at hr
  obtain ⟨t,ht⟩ := restrict_principal hx hr
  have hdeg := weightedPrincipal C ht
  simp only [map_sum,map_zsmul] at hdeg
  simp only [map_sum,map_smul,smul_eq_mul] at hl
  have ht' := clear_eval hz (fun i => weighted C.T (B i))
    (fun i => weightedIntegral (hres i).2.1)
  rw [map_sum,hl,mul_one,hdeg] at ht'
  exact hm (by exact_mod_cast ht')

lemma weightedUnique (hx : IsNormal X.S) (C : Curve X)
    {D : Divisor X} {G H : Divisor C.T} (hg : Restricts C.f D G) (hh : Restricts C.f D H) :
    weighted C.T G = weighted C.T H := by
  have h := restrictLinear hg hh (-1)
  rw [neg_one_smul,add_neg_cancel,neg_one_smul,← sub_eq_add_neg] at h
  exact sub_eq_zero.mp ((map_sub (weighted C.T) G H).symm.trans (weightedZero hx C h))

lemma existsRestriction (hx : IsNormal X.S) (C : Curve X)
    {D : Divisor X} (hd : RCartier D) : ∃ G, Restricts C.f D G := by
  obtain ⟨n,c,A,ha,rfl⟩ := hd
  choose B hb using fun i => restrictCartier_exists hx C.f (ha i)
  exact ⟨_,n,c,A,B,hb,rfl,rfl⟩

end BCHM.NV
end

/-! Positivity and vanishing for the residue-weighted degree, without any
assumption that a closed point is rational over the ground field. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

private lemma outsideChart (C : Curve X) (U : X.S.Opens) (hu : IsAffineOpen U)
    (hg : C.f (genericPoint C.T.S) ∈ U) : ∃ P : Prime C.T, C.f P.val ∉ U := by
  suffices h : ∃ y : C.T.S, C.f y ∉ U by
    obtain ⟨y,hy⟩ := h
    have hlt : y < genericPoint C.T.S := by
      refine ⟨Scheme.le_iff_specializes.mpr (genericPoint_specializes _),fun h => ?_⟩
      exact hy ((Scheme.le_iff_specializes.mp h).mem_open (C.f ⁻¹ᵁ U).isOpen hg)
    have hle : (Order.coheight y : WithBot ℕ∞) ≤ 1 := by
      rw [← C.dim,topologicalKrullDim,Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
      exact Order.coheight_le_krullDim _
    exact ⟨⟨y,le_antisymm (by exact_mod_cast hle)
      (le_trans le_add_self (Order.coheight_add_one_le hlt))⟩,hy⟩
  by_contra! hm
  have hf : Set.range C.f ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact hm x
  let g := IsOpenImmersion.lift U.ι C.f hf
  have hg' : g ≫ U.ι = C.f := IsOpenImmersion.lift_fac _ _ _
  have := isProper_of_isProjectiveMorphism C.T.toSpec C.proper
  let f := (Scheme.ΓSpecIso (.of k)).inv ≫ C.T.toSpec.appTop
  have hi : f.hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed C.T.toSpec
  let := f.hom.toAlgebra
  have : Algebra.IsIntegral k Γ(C.T.S,⊤) := ⟨hi⟩
  have hf' : IsField Γ(C.T.S,⊤) := isField_of_isIntegral_of_isField' (Field.toIsField k)
  let := hf'.toField
  obtain ⟨x,y,he⟩ := C.nonconstant
  apply he
  rw [← hg',Scheme.Hom.comp_apply,Scheme.Hom.comp_apply]
  apply congrArg U.ι
  have hh : C.T.S.toSpecΓ x = C.T.S.toSpecΓ y :=
    Subsingleton.elim (α := PrimeSpectrum Γ(C.T.S,⊤)) _ _
  have : IsAffine U.toScheme := hu
  apply U.toScheme.toSpecΓ.homeomorph.injective
  change U.toScheme.toSpecΓ (g x) = U.toScheme.toSpecΓ (g y)
  rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,Scheme.toSpecΓ_naturality,
    Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hh]

lemma weightedAmple (hx : IsNormal X.S) {C : Curve X} {D : Divisor X}
    (h : AmpleCartier π D) (hv : C.Vertical π)
    {E : Divisor C.T} (hE : RestrictsCartier C.f D E) : 0 < weighted C.T E := by
  let η := genericPoint C.T.S
  obtain ⟨V,ha,hxV,_⟩ := exists_isAffineOpen_mem_and_subset
    (show π (C.f η) ∈ (⊤ : U.S.Opens) from trivial)
  obtain ⟨m,s,W,_,hs,hW,hw,he⟩ := h.2 ⟨V,ha⟩ (C.f η) hxV
  have hc (x) : C.f x ∈ π ⁻¹ᵁ V := by
    change π (C.f x) ∈ V
    rwa [hv x η]
  have hg (x) : C.f x ∈ W ↔ GeneratesAt (m • D) 1 s (C.f x) := by
    rw [he]
    change C.f x ∈ π ⁻¹ᵁ V ∧ _ ↔ _
    rw [and_iff_right (hc x)]
    simp [GeneratesAt,Finsupp.smul_apply,nsmul_eq_mul]
  have hn := ((he _).mp hW).2.1
  have hs' : IsSection (m • D) (π ⁻¹ᵁ V) 1 s := by
    simpa [unroundedSectionTest _ _ _ _ hn,Finsupp.smul_apply,nsmul_eq_mul] using hs
  obtain ⟨w,G,hG,hp⟩ := pulledSection hx (restrict_nat hE m) hc hn hs' ((hg η).mp hW)
  obtain ⟨P,hP⟩ := outsideChart C W hw hW
  have hpos := (hp P).2 (mt (hg _).mpr hP)
  have htot : 0 < weighted C.T (G + m • E) := by
    rw [weighted_eq]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hp i).1)
      ⟨P,Finsupp.mem_support_iff.mpr hpos.ne',mul_pos (by exact_mod_cast fieldDegreePos C P) hpos⟩
  rw [map_add,map_nsmul,weightedPrincipal C hG,zero_add,nsmul_eq_mul] at htot
  exact pos_of_mul_pos_right htot (Nat.cast_nonneg _)

lemma weightedSection (hx : IsNormal X.S) {C : Curve X} {D : Divisor X}
    {E : Divisor C.T} (hE : RestrictsCartier C.f D E)
    {s : X.F} (hs : IsSection D ⊤ 1 s)
    (hg : GeneratesAt D 1 s (C.f (genericPoint C.T.S))) : 0 ≤ weighted C.T E := by
  obtain ⟨w,G,hG,hp⟩ := pulledSection hx hE (fun _ => trivial) hg.1 hs hg
  have htot : 0 ≤ weighted C.T (G + E) := by
    rw [weighted_eq]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hp i).1
  rwa [map_add,weightedPrincipal C hG,zero_add] at htot

lemma weightedAway (hx : IsNormal X.S) (C : Curve X) {D : Divisor X} (he : 0 ≤ D)
    {E : Divisor C.T} (hr : Restricts C.f D E)
    (V : X.S.Opens) (hv : C.f (genericPoint C.T.S) ∈ V)
    (hz : ∀ P : Prime X, P.val ∈ V → D P = 0) : 0 ≤ weighted C.T E := by
  obtain ⟨r,c,A,B,h,hD,hE⟩ := hr
  by_contra! hneg
  let S := insert (-weighted C.T E) (D.support.image D)
  obtain ⟨φ,n,hφ,hn⟩ := integerFunctional c S (by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact neg_pos.mpr hneg
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp ht
    exact lt_of_le_of_ne (he P) (Finsupp.mem_support_iff.mp hP).symm)
  have hf (w : Fin r → ℝ) (hw : ∀ i, ∃ z : ℤ, w i = z) :
      (φ (∑ i, c i*w i) : ℝ) = ∑ i, n i • w i := by
    simpa only [Nat.cast_one,one_mul] using
      clear_eval (c := c) (l := φ) (m := 1) (z := n) (by simpa using hn) w hw
  let M := ∑ i, n i • A i
  have hM (P : Prime X) : M P = (φ (D P) : ℝ) := by
    simp only [M,hD,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    exact (hf _ (fun i => coeff_integer (h i).1 P)).symm
  have hs : IsSection M ⊤ 1 1 := by
    refine (unroundedSectionTest _ _ _ _ one_ne_zero).mpr fun P _ => ?_
    have hpos : 0 ≤ φ (D P) := by
      by_cases hp : D P = 0
      · simp [hp]
      exact (hφ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem D
        (Finsupp.mem_support_iff.mpr hp)))).le
    simp [ord,hM,hpos]
  have hg : GeneratesAt M 1 1 (C.f (genericPoint C.T.S)) :=
    ⟨one_ne_zero,V,hv,fun P hp => by simp [ord,hM,hz P hp]⟩
  have hres := restrict_sum Finset.univ (fun i => n i • A i) (fun i => n i • B i)
    (fun i => restrict_int (h i) _)
  have hb := weightedSection hx hres hs hg
  simp only [map_sum,map_zsmul] at hb
  have hgt := hφ _ (Finset.mem_insert_self (-weighted C.T E) _)
  rw [map_neg,neg_pos,hE,map_sum] at hgt
  simp only [map_smul,smul_eq_mul] at hgt
  rw [← hf _ (fun i => weightedIntegral (h i).2.1)] at hb
  exact hgt.not_ge (by exact_mod_cast hb)

end BCHM.NV
end

/-! Through a closed point on an exceptional prime there is a contracted
curve. We work with the closure of a strict generization in the fibre,
so we need no rationality hypothesis on the chosen closed point. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X W : Variety k}

lemma greatestIsoOpen {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ∃ U : Y.Opens, IsGreatest {V : Y.Opens | IsIso (f ∣_ V)} U := by
  let S := {V : Y.Opens | IsIso (f ∣_ V)}
  let U := ⨆ V : S, V.val
  refine ⟨U,?_,fun V hV => le_iSup (fun V : S => V.val) ⟨V,hV⟩⟩
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms _) (f := f ∣_ U)
  intro y
  obtain ⟨V,hV⟩ := Opens.mem_iSup.mp y.property
  refine ⟨U.ι ⁻¹ᵁ V.val,hV,?_⟩
  rw [(MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (morphismRestrictRestrict _ _ _),Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι,inf_eq_right.mpr (le_iSup (fun V : S => V.val) V)]
  exact V.property

private lemma aboveException (a : Modification W X) (hx : IsNormal X.S)
    (F : Prime W) (he : Exceptional a F) (x : W.S)
    (hs : F.val ⤳ x) (hc : IsClosed ({x} : Set W.S)) :
    ∃ z : W.S, z ⤳ x ∧ z ≠ x ∧ a.f z = a.f x := by
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  by_contra hn
  have hq : quasiFiniteAt a.f x := by
    apply ((quasiFiniteAt_tfae a.f x).out 1 3).mpr
    have hη : a.f.fiberι (a.f x) (a.f.asFiber x) = x := by
      exact congrArg Subtype.val ((a.f.fiberHomeo (a.f x)).apply_symm_apply ⟨x,rfl⟩)
    refine ⟨?_,?_⟩
    · have h := hc.preimage (a.f.fiberι (a.f x)).continuous
      convert h using 1
      ext z
      change z = a.f.asFiber x ↔ a.f.fiberι (a.f x) z = x
      exact ⟨fun h => by rw [h,hη],fun h =>
        (a.f.fiberι _).isEmbedding.injective (h.trans hη.symm)⟩
    · rintro ⟨z,hez,hz⟩
      refine hn ⟨a.f.fiberι (a.f x) z,?_,?_,(a.f.fiberHomeo (a.f x) z).property⟩
      · have hh := hz.map (a.f.fiberι _).continuous
        rwa [hη] at hh
      · exact fun h => hez ((a.f.fiberι _).isEmbedding.injective (h.trans hη.symm))
  obtain ⟨U,hU⟩ := greatestIsoOpen a.f
  have : IsIso (a.f ∣_ U) := hU.1
  have := hx.stalk_normal (a.f x)
  have hn' : IsNormalRing (X.S.presheaf.stalk (a.f x)) :=
    fun p _ => ⟨inferInstance,isIntegrallyClosed_of_isLocalization
      (S := Localization.AtPrime p) (M := p.primeCompl) p.primeCompl_le_nonZeroDivisors⟩
  have hm := mem_maximal_isomorphism_open_of_quasiFiniteAt_of_isNormal
    a.f a.birational U hU (a.f x) hn' x rfl hq
  let w : (a.f ⁻¹ᵁ U).toScheme := ⟨F.val,hs.mem_open (a.f ⁻¹ᵁ U).isOpen hm⟩
  have ho : Order.coheight F.val = Order.coheight (a.f F.val) := by
    calc
      _ = Order.coheight w := coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ U).ι
      _ = Order.coheight ((a.f ∣_ U) w) := (coheight_eq_of_isOpenImmersion (a.f ∣_ U)).symm
      _ = Order.coheight (a.f w.val) := by
        rw [← morphismRestrict_base_coe a.f U w]
        exact (coheight_eq_of_isOpenImmersion U.ι).symm
  exact he (ho.symm.trans F.property)

lemma contractedCurve (a : Modification W X) (hx : IsNormal X.S) (hw : IsHProjective W.toSpec)
    (F : Prime W) (he : Exceptional a F) (O : W.S.Opens) (ho : F.val ∈ O) :
    ∃ C : Curve W, C.Vertical a.f ∧ C.f (genericPoint C.T.S) ∈ O := by
  have := isProper_of_isProjectiveMorphism W.toSpec hw
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have := W.compact
  have := LocallyOfFiniteType.jacobsonSpace W.toSpec
  obtain ⟨x,⟨hxf,hxo⟩,hc⟩ := nonempty_inter_closedPoints
    (show (closure ({F.val} : Set W.S) ∩ O).Nonempty from
      ⟨F.val,subset_closure (Set.mem_singleton _),ho⟩)
    (isClosed_closure.isLocallyClosed.inter O.isOpen.isLocallyClosed)
  have hcx := mem_closedPoints_iff.mp hc
  obtain ⟨z,hz,hne,he⟩ := aboveException a hx F he x (specializes_iff_mem_closure.mpr hxf) hcx
  let Z := Closeds.closure ({z} : Set W.S)
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  let j := I.subschemeι
  have hj : Set.range j = closure {z} := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal Z
  have : IrreducibleSpace I.subscheme := Scheme.IdealSheafData.irreducibleSpace_subscheme _ _
    (hj.symm ▸ isIrreducible_singleton.closure)
  have : AlgebraicGeometry.IsIntegral I.subscheme :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian j
  have : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace j
  have : AlgebraicGeometry.IsNoetherian I.subscheme := {}
  obtain ⟨u,hu⟩ := show x ∈ Set.range j from hj.symm ▸ hz.mem_closure
  obtain ⟨v,hv⟩ := show z ∈ Set.range j from hj.symm ▸ subset_closure (Set.mem_singleton _)
  have hu' : IsClosed ({u} : Set I.subscheme) := by
    convert hcx.preimage j.continuous using 1
    ext a
    change a = u ↔ j a = x
    rw [← hu,j.isClosedEmbedding.injective.eq_iff]
  let V : I.subscheme.Opens := ⟨({u} : Set I.subscheme)ᶜ,hu'.isOpen_compl⟩
  have hv' : v ∈ V := fun h => hne (hv.symm.trans ((congrArg j h).trans hu))
  have hd : 0 < topologicalKrullDim I.subscheme := by
    by_contra! hd
    have : IsLocallyArtinian I.subscheme := IsLocallyArtinian.of_topologicalKrullDim_le_zero hd
    have : DiscreteTopology I.subscheme := inferInstance
    have h := j.isClosedEmbedding.isEmbedding.isInducing.specializes_iff.mp
      (show j v ⤳ j u from by rwa [hv,hu])
    exact hv' (show v = u from (h.mem_closed (isClosed_discrete _) (Set.mem_singleton _)).symm)
  obtain ⟨T,g,hn,ht,hp,hk,_,⟨s,hs⟩,_,⟨t,rfl⟩,hm⟩ :=
    BPF.exists_normal_projective_curve_meets (j ≫ W.toSpec)
      (hw.comp_isClosedImmersion j) u hu' hd V ⟨v,hv'⟩
  have eq : (g ≫ j) s = x := (congrArg j hs).trans hu
  have hc (w : T.S) : a.f ((g ≫ j) w) = a.f x := by
    have hcy : IsClosed ({a.f x} : Set X.S) := by
      simpa only [Set.image_singleton] using a.f.isClosedMap _ hcx
    have hsub : closure {z} ⊆ a.f ⁻¹' {a.f x} :=
      closure_minimal (Set.singleton_subset_iff.mpr he) (hcy.preimage a.f.continuous)
    exact hsub (hj ▸ Set.mem_range_self (g w))
  refine ⟨⟨T,hn,ht,hp,g ≫ j,(Category.assoc _ _ _).trans hk,s,t,?_⟩,
    fun b c => (hc b).trans (hc c).symm,?_⟩
  · exact fun h => hm ((j.isClosedEmbedding.injective h).symm.trans hs)
  · exact (genericPoint_specializes s).mem_open ((g ≫ j) ⁻¹ᵁ O).isOpen
      (show (g ≫ j) s ∈ O from eq.symm ▸ hxo)

end BCHM.NV
end

/-! A pullback on a projective modification that contains any prescribed
finite collection of primes. Subtracting an ample divisor then gives a
relative negative direction. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X W : Variety k}

def specBase (k : Type u) [Field k] : Variety k where
  S := Spec (.of k)
  toSpec := 𝟙 _
  quasiProjective := IsHProjective.isHQuasiProjective
    ⟨0,(projectiveSpaceOver.zeroIsoBase _).inv,inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩

lemma overSpec (X : Variety k) (hp : IsHProjective X.toSpec) :
    ProjectiveOver (X := X) (U := specBase k) X.toSpec := ⟨hp,Category.comp_id _⟩

private lemma projectiveTarget (a : Modification W X) (hw : IsHProjective W.toSpec) :
    IsHProjective X.toSpec := by
  have : Surjective a.f := ⟨Resolution.surjective a⟩
  have := isProper_of_isProjectiveMorphism W.toSpec hw
  have : UniversallyClosed (a.f ≫ X.toSpec) := by rw [a.projective.2]; infer_instance
  have := UniversallyClosed.of_comp_surjective a.f X.toSpec
  have := X.quasiProjective.isSeparated
  have : LocallyOfFiniteType X.toSpec := by
    obtain ⟨n,i,_,_,e⟩ := X.quasiProjective
    have := isProper_projectiveSpaceOver n (Spec (.of k))
    rw [← e]
    infer_instance
  have := X.compact
  have : QuasiCompact X.toSpec := quasiCompact_of_compactSpace _
  exact isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.mpr
    ⟨X.quasiProjective,{}⟩

private lemma nongenericImage (a : Modification W X) (F : Prime W) :
    a.f F.val ≠ genericPoint X.S := by
  intro h
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  obtain ⟨O,⟨x,hx⟩,ho⟩ := isoOpenOfBirational a.f a.birational
  have hv : a.f F.val ∈ O := by rw [h]; exact (genericPoint_specializes _).mem_open O.isOpen hx
  let w : (a.f ⁻¹ᵁ O).toScheme := ⟨F.val,hv⟩
  have he : Order.coheight F.val = Order.coheight (a.f F.val) := by
    calc
      _ = Order.coheight w := coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ O).ι
      _ = Order.coheight ((a.f ∣_ O) w) := (coheight_eq_of_isOpenImmersion (a.f ∣_ O)).symm
      _ = Order.coheight (a.f w.val) := by
        rw [← morphismRestrict_base_coe a.f O w]
        exact (coheight_eq_of_isOpenImmersion O.ι).symm
  have hm : IsMax (genericPoint X.S) := fun z _ => Scheme.le_iff_specializes.mpr
    (genericPoint_specializes z)
  rw [F.property,h,Order.coheight_eq_zero.mpr hm] at he
  exact one_ne_zero he

private lemma coversPrime (a : Modification W X) (hx : IsNormal X.S) (hw : IsNormal W.S)
    (hp : IsHProjective W.toSpec) (F : Prime W) :
    ∃ G : Divisor W, 0 ≤ G ∧ 0 < G F ∧ ∀ C : Curve W, C.Vertical a.f → Restricts C.f G 0 := by
  obtain ⟨A,ha,_⟩ := effectiveAmple hx (overSpec X (projectiveTarget a hp))
  let V : (specBase k).S.affineOpens :=
    ⟨⊤,isAffineOpen_top (Spec (.of k))⟩
  let y := a.f F.val
  obtain ⟨m,s,U,_,hs,hy,hu,hU⟩ := ha.2 V y trivial
  have hs₀ := ((hU _).mp hy).2.1
  let O : X.S.Opens := ⟨(closure ({y} : Set X.S))ᶜ,isClosed_closure.isOpen_compl⟩
  have hη : genericPoint X.S ∈ O := fun h => nongenericImage a F
    ((specializes_iff_mem_closure.mpr h).antisymm (genericPoint_specializes y)).eq
  obtain ⟨q,hq,hq'⟩ := hu.exists_basicOpen_le (V := O) ⟨_,hη⟩
    ((genericPoint_specializes y).mem_open U.isOpen hy)
  have : Nonempty U := ⟨⟨y,hy⟩⟩
  let t := X.S.germToFunctionField U q
  have ht : t ≠ 0 := by
    unfold t
    rw [← X.S.algebraMap_germ_eq_germToFunctionField
      (X.S.basicOpen_le q hq')]
    exact Scheme.algebraMap_functionField_ne_zero
      ((X.S.mem_basicOpen q _ (X.S.basicOpen_le q hq')).mp hq').ne_zero
  have ht' (P : Prime X) (hP : P.val ∈ U) : 0 ≤ (ord P t : ℝ) + (0 : Divisor X) P := by
    rw [Finsupp.zero_apply,add_zero]
    exact_mod_cast Scheme.ord_algebraMap_section_nonneg (U := U) ⟨P.val,hP⟩
      (show q ≠ 0 from fun h => ht (by simp [t,h]))
  have hz (P : Prime X) (hP : P.val ∈ U) : (ord P s : ℝ) + (m • A) P = 0 := by
    obtain ⟨_,B,hb,hB⟩ := ((hU _).mp hP).2
    simpa only [Finsupp.smul_apply,nsmul_eq_mul] using hB P hb
  obtain ⟨n,hn⟩ := clear_poles (V := U) (W := ⊤) 0 (m • A) t s ht hs₀ ht' hz
    (fun P _ hP => by
      rw [Finsupp.smul_apply,nsmul_eq_mul]
      exact generator_boundary hs₀ hs P trivial (fun h => hP ((hU _).mpr ⟨trivial,h⟩)))
  obtain ⟨E,hE,_⟩ := principalExists (t*s^n) (mul_ne_zero ht (pow_ne_zero _ hs₀))
  let H := E + n • m • A
  have hc : Cartier H := cartier_add
    (fun _ => ⟨⊤,_,trivial,hE.1,fun P _ => hE.2 P⟩) (cartierNat (cartierNat ha.1 m) n)
  have he : 0 ≤ H := by
    intro P
    simpa only [H,Finsupp.add_apply,hE.2,zero_add,Finsupp.zero_apply] using hn P trivial
  have hframe : LocalEquation H y t := by
    refine ⟨U,hy,ht,fun P hP => ?_⟩
    have h := hz P hP
    unfold ord at *
    unfold H
    rw [Finsupp.add_apply,hE.2,ord,Finsupp.smul_apply,nsmul_eq_mul,
      Scheme.ord_mul ht (pow_ne_zero _ hs₀),Scheme.ord_pow,Int.cast_add,Int.cast_mul,
      Int.cast_natCast]
    linarith only [congrArg (fun r : ℝ => (n : ℝ) * r) h]
  obtain ⟨G,hG,_,_⟩ := pullbackExists hx hw a H (realCartier hc)
  refine ⟨G,fun P => (hG P).nonneg hx he,?_,fun C hv =>
    pullRestricts hx hw hG C.f (restrictsConstant (g := C.f ≫ a.f) hv (realCartier hc))⟩
  obtain ⟨B,hb,ht₀,hB⟩ := pullEquation hx hw hc hG (y := F.val) hframe
  let r := X.S.presheaf.germ U y hy q
  have hr : ¬ IsUnit r := fun h => hq ((X.S.mem_basicOpen q y hy).mpr h)
    (subset_closure (Set.mem_singleton _))
  have heq := a.pull_stalk F.val r
  rw [X.S.algebraMap_germ_eq_germToFunctionField hy] at heq
  have hr' : a.f.stalkMap F.val r ≠ 0 := fun e => ht₀ (by rw [← heq,e,map_zero])
  have := primeStalkDVR hw F
  have hpos := (Scheme.mem_maximalIdeal_iff_one_le_ord hr').mp
    (fun h => hr ((isUnit_map_iff (a.f.stalkMap F.val).hom r).mp h))
  rw [heq] at hpos
  rw [hB F hb]
  exact_mod_cast zero_lt_one.trans_le hpos

lemma coversPrimes (a : Modification W X) (hx : IsNormal X.S) (hw : IsNormal W.S)
    (hp : IsHProjective W.toSpec) (S : Finset (Prime W)) :
    ∃ G : Divisor W, 0 ≤ G ∧ (∀ F ∈ S, 0 < G F) ∧
      ∀ C : Curve W, C.Vertical a.f → Restricts C.f G 0 := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0,le_rfl,by simp,fun C _ => ⟨0,0,0,0,fun i => Fin.elim0 i,by simp,by simp⟩⟩
  | @insert F S _ ih =>
    obtain ⟨A,ha,hA,hra⟩ := ih
    obtain ⟨B,hb,hB,hrb⟩ := coversPrime a hx hw hp F
    refine ⟨A+B,add_nonneg ha hb,fun E he => ?_,fun C hv => ?_⟩
    · rw [Finsupp.add_apply]
      rcases Finset.mem_insert.mp he with rfl | he
      · exact add_pos_of_nonneg_of_pos (ha _) hB
      · exact add_pos_of_pos_of_nonneg (hA E he) (hb _)
    simpa using restrictLinear (hra C hv) (hrb C hv) 1

end BCHM.NV
end

/-! Exceptional negativity for a class which is movable up to arbitrarily
small ample perturbations. The curve is chosen after the perturbation, so
there is no requirement on the cardinality of the field. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X W V : Variety k}

lemma liftConstant (hv : IsNormal V.S) {g : W.S ⟶ V.S}
    {B : Divisor V} {L : Divisor W} (hl : Restricts g B L)
    (C : Curve W) (hc : C.Vertical g) : Restricts C.f L 0 := by
  obtain ⟨n,c,D,G,h,_,rfl⟩ := hl
  refine ⟨n,c,G,fun _ => 0,fun i => restrictCartierThrough hv (h i) ?_,rfl,by simp⟩
  obtain ⟨t,ht⟩ := frames_of_cartier (h i).1 ((C.f ≫ g) (genericPoint C.T.S))
  have h' (x : C.T.S) : LocalEquation (D i) ((C.f ≫ g) x) t := by
    change LocalEquation _ (g (C.f x)) _
    rw [hc x (genericPoint C.T.S)]
    exact ht
  have ht0 : t ≠ 0 := by obtain ⟨_,_,ht,_⟩ := ht; exact ht
  exact ⟨(h i).1,(restrict_zero C.f).2.1,t,1,ht,one_ne_zero,fun P =>
    ⟨t,1,h' _,⟨1,by rw [map_one,div_self ht0],map_one _⟩,one_ne_zero,by simp [ord]⟩⟩

private lemma positiveTest (a : Modification W X) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (hp : IsHProjective W.toSpec) (F : Prime W) (he : Exceptional a F)
    {P A E : Divisor W} (hm : ClosedMovable P) (ha : AbsAmple A)
    (hE : 0 ≤ E) (hF : E F = 0) :
    ∃ C : Curve W, C.Vertical a.f ∧
      (∀ D, Restricts C.f (P+A) D → 0 ≤ weighted C.T D) ∧
      (∀ D, Restricts C.f E D → 0 ≤ weighted C.T D) := by
  obtain ⟨n,z,M,h,htr⟩ := hm.2 A ha
  choose s hs hs' using fun i => (h i).2.2 F
  choose U hu hg using fun i => (hs' i).2
  obtain ⟨V,hv,_,hv'⟩ := eqn_at_prime (P := F) (D := E) (f := 1) one_ne_zero
    (by simp [ord,hF])
  let O : W.S.Opens := ⟨⋂ i, (U i : Set W.S), isOpen_iInter_of_finite fun i => (U i).isOpen⟩
  obtain ⟨C,hc,hO⟩ := contractedCurve a hx hp F he (V ⊓ O) ⟨hv,Set.mem_iInter.mpr hu⟩
  refine ⟨C,hc,fun D hd => ?_,fun D hd =>
    weightedAway hw C hE hd V hO.1 (fun Q hQ => by simp [hv' Q hQ,ord])⟩
  choose B hb using fun i => restrictCartier_exists hw C.f (h i).2.1
  have hnn (i) : 0 ≤ weighted C.T (B i) :=
    weightedSection hw (hb i) (hs i)
      ⟨(hs' i).1,U i,Set.mem_iInter.mp hO.2 i,hg i⟩
  obtain ⟨T,ht,ht'⟩ := htr.2 C
  have hM : Restricts C.f (∑ i, z i • M i) (∑ i, z i • B i) := ⟨n,z,M,B,hb,rfl,rfl⟩
  have hD := restrictLinear ht hM 1
  rw [one_smul,one_smul,sub_add_cancel] at hD
  rw [weightedUnique hw C hd hD,map_add,show weighted C.T T = 0 from ht',zero_add,map_sum]
  exact Finset.sum_nonneg fun i _ => by
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg (h i).1 (hnn i)

private lemma scaledCover {G A R : Divisor W} (hg : 0 ≤ G)
    (h : ∀ F ∈ A.support ∪ R.support, 0 < G F) :
    ∃ t : ℝ, 0 ≤ t • G - A ∧ ∀ F ∈ R.support, 0 < (t • G - A) F := by
  let S := A.support ∪ R.support
  obtain ⟨b,hb⟩ := ((S.finite_toSet.image fun F => A F / G F).bddAbove)
  let t := max 0 b + 1
  have ht : 0 ≤ t := add_nonneg (le_max_left _ _) zero_le_one
  have hpos (F : Prime W) (hf : F ∈ S) : 0 < (t • G - A) F := by
    have hle : A F / G F ≤ max 0 b := (hb (Set.mem_image_of_mem _ hf)).trans (le_max_right _ _)
    rw [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,sub_pos]
    exact (div_lt_iff₀ (h F hf)).mp (lt_of_le_of_lt hle (lt_add_one _))
  refine ⟨t,fun F => ?_,fun F hf => hpos _ (Finset.mem_union_right _ hf)⟩
  by_cases hf : F ∈ A.support
  · exact (hpos _ (Finset.mem_union_left _ hf)).le
  rw [Finsupp.zero_apply,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,
    Finsupp.notMem_support_iff.mp hf,sub_zero]
  exact mul_nonneg ht (hg _)

private lemma maximumPositive {G R : Divisor W} (hg : 0 ≤ G)
    (h : ∀ F ∈ R.support, 0 < G F) (hn : ¬ R ≤ 0) :
    ∃ (F : Prime W) (d : ℝ), F ∈ R.support ∧ 0 < d ∧
      0 ≤ d • G - R ∧ (d • G - R) F = 0 := by
  obtain ⟨Q,hQ⟩ : ∃ Q, 0 < R Q := by
    by_contra! hq
    exact hn (fun P => hq P)
  have hq := Finsupp.mem_support_iff.mpr hQ.ne'
  obtain ⟨F,hF,hmax⟩ := Finset.exists_max_image R.support (fun P => R P / G P) ⟨Q,hq⟩
  have hd := lt_of_lt_of_le (div_pos hQ (h Q hq)) (hmax Q hq)
  refine ⟨F,R F / G F,hF,hd,fun P => ?_,?_⟩
  · rw [Finsupp.zero_apply,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,sub_nonneg]
    by_cases hp : P ∈ R.support
    · exact (div_le_iff₀ (h P hp)).mp (hmax P hp)
    rw [Finsupp.notMem_support_iff.mp hp]
    exact mul_nonneg hd.le (hg _)
  rw [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,div_mul_cancel₀ _ (h F hF).ne',sub_self]

lemma exceptionalMovable (a : Modification W X) (hx : IsNormal X.S)
    (hw : Regular W) (hp : IsHProjective W.toSpec)
    {P L R : Divisor W} (hm : ClosedMovable P) (he : FieldTrivial (P-(L+R)))
    (hs : ∀ F ∈ R.support, Exceptional a F)
    {g : W.S ⟶ V.S} (hv : IsNormal V.S) {B : Divisor V} (hl : Restricts g B L)
    (hcomp : ∀ C : Curve W, C.Vertical a.f → C.Vertical g) : R ≤ 0 := by
  by_contra hn
  have hw' := normalOfRegular hw
  obtain ⟨A,ha,_⟩ := effectiveAmple hw' (overSpec W hp)
  obtain ⟨G,hg,hg',hres⟩ := coversPrimes a hx hw' hp (A.support ∪ R.support)
  obtain ⟨t,ht,ht'⟩ := scaledCover hg hg'
  obtain ⟨F,d,hF,hd,hE,heq⟩ := maximumPositive ht ht' hn
  have hpos : AbsAmple ((d/2) • A) :=
    ⟨specBase k,W.toSpec,inferInstanceAs (IsIso (𝟙 (Spec (.of k)))),overSpec W hp,
      scalePositive (ampleOfCartier ha) (half_pos hd)⟩
  obtain ⟨C,hc,h₁,h₂⟩ := positiveTest a hx hw' hp F (hs F hF) hm hpos hE heq
  obtain ⟨M,hM⟩ := restrictCartier_exists hw' C.f ha.1
  have hA : Restricts C.f A M := ⟨1,fun _ => 1,fun _ => A,fun _ => M,
    fun _ => hM,by simp,by simp⟩
  have hdeg := weightedAmple hw' ha (C := C)
    (fun _ _ => Subsingleton.elim (α := PrimeSpectrum k) _ _) hM
  obtain ⟨Z,hZ,hz⟩ := he.2 C
  obtain ⟨T,hT⟩ := existsRestriction hw' C (Dilution.realCartierOnRegular hw' hw R)
  have hL := liftConstant hv hl C (hcomp C hc)
  have hP := restrictLinear hZ (restrictLinear hL hT 1) 1
  simp only [one_smul,sub_add_cancel,zero_add] at hP
  have hgC := hres C hc
  have hzero : Restricts C.f 0 0 := ⟨0,0,0,0,fun i => Fin.elim0 i,by simp,by simp⟩
  have hdiff := restrictLinear (restrictLinear hzero hgC t) hA (-1)
  have he' := restrictLinear (restrictLinear hzero hdiff d) hT (-1)
  simp only [zero_add,smul_zero,neg_one_smul,← sub_eq_add_neg,zero_sub] at he'
  specialize h₁ _ (restrictLinear hP hA (d/2))
  specialize h₂ _ he'
  simp only [map_add,map_sub,map_smul,smul_eq_mul,show weighted C.T Z = 0 from hz,map_neg] at h₁ h₂
  linarith only [h₁,h₂,mul_pos hd hdeg]

end BCHM.NV
end
