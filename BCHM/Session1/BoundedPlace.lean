module

public import BCHM.Session1.BoundedAbsolute
public import BCHM.Session1.BoundedGeneration
public import BCHM.Session1.BoundedResolveCharts
public import BCHM.Session1.BoundedSelection
public import BCHM.Session1.BoundedTower
public import BCHM.Session2.ResolutionProduct
import BCHM.Session1.BoundedDegree
import BCHM.Session1.BoundedDescent
import BCHM.Session1.BoundedOperator
import BCHM.Session1.BoundedPairing
import BCHM.Session1.BoundedSeparation
import BCHM.Session1.JetLength
import BCHM.Session1.SystemsMissing
import BCHM.Session1.SystemsOrders
import BCHM.Session1.Volume
import BCHM.Session2.DilutionRegular
import BCHM.Session3.Frames
import BCHM.Session3.Lattices
import BCHM.Session3.ParameterForms
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

/-! # Regular projective models dominating an affine list of ratios -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Stacks.HProjective
open Stacks.AlgebraicGeometry.ProjPolyChart MvPolynomial HomogeneousLocalization
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
set_option maxHeartbeats 900000
open Resolve Resolve.Projective
attribute [local instance] MvPolynomial.gradedAlgebra Variety.scalars
variable {k : Type u} [Field k] {X Y : Variety k} {n p : ℕ}

private theorem chart_ratio (a : Modification Y X) (s : Fin (n+1) → X.F) (hs : ∀ i, s i ≠ 0)
    (g : Y.S ⟶ projectiveSpaceAtUniverse.{u} n)
    (h : Spec.map (CommRingCat.ofHom a.pull.symm.toRingHom) ≫
      Y.S.fromSpecStalk (genericPoint Y.S) ≫ g = point s hs) (y : Y.S) :
    ∃ j, ∀ i, a.pull (s i / s j) ∈ Set.range (algebraMap (Y.S.presheaf.stalk y) Y.S.functionField) := by
  obtain ⟨j,hj⟩ := cover (g y)
  let φ := Y.S.fromSpecStalk y ≫ g
  have hr : Set.range φ ⊆ Set.range (affine n j) := by
    have ht : φ ⁻¹ᵁ (affine n j).opensRange = ⊤ :=
      Scheme.preimage_eq_top_of_closedPoint_mem φ (by
        change g (Y.S.fromSpecStalk y (closedPoint _)) ∈ _
        rw [Scheme.fromSpecStalk_closedPoint]
        exact hj)
    rintro _ ⟨z,rfl⟩
    change z ∈ φ ⁻¹ᵁ (affine n j).opensRange
    rw [ht]
    trivial
  obtain ⟨u,hu⟩ := Spec.map_surjective (IsOpenImmersion.lift (affine n j) φ hr)
  let R := Y.S.presheaf.stalk y
  let ι := CommRingCat.ofHom (algebraMap R Y.S.functionField)
  have he : (u ≫ ι) ≫ CommRingCat.ofHom a.pull.symm.toRingHom =
      CommRingCat.ofHom (evCoord s j (hs j)) := by
    apply Spec.map_injective
    apply (cancel_mono (affine n j)).mp
    rw [Spec.map_comp,Spec.map_comp,Category.assoc,Category.assoc,hu,IsOpenImmersion.lift_fac,
      ← point_chart s hs j,← h]
    unfold φ ι
    rw [← Category.assoc _ (Y.S.fromSpecStalk y)]
    erw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes _)]
  refine ⟨j,fun i => ?_⟩
  let z := Away.isLocalizationElem (X_mem_one (ULift.{u} ℤ) n j) (X_mem_one (ULift.{u} ℤ) n i)
  refine ⟨u z,a.pull.symm.injective ?_⟩
  rw [a.pull.symm_apply_apply]
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) z).trans (ev_ratio s j (hs j) i)

theorem graph_place [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hX : IsHProjective X.toSpec)
    (s : Fin (n+1) → X.F) (hs : ∀ i, s i ≠ 0) :
    ∃ (Y : Variety k) (a : Modification Y X), IsNormal Y.S ∧ IsHProjective Y.toSpec ∧
      ∀ y : Y.S, ∃ j, ∀ i,
        a.pull (s i/s j) ∈ Set.range (algebraMap (Y.S.presheaf.stalk y) Y.S.functionField) := by
  obtain ⟨Y,a,ι,g,_,hY,_,_,he,_,hg⟩ := graph hX s hs
  let t := ι ≫ projectiveSpaceOver.toIntegralAtUniverse n X.S
  have hs' := chart_ratio a s hs t (by
    rw [← Category.assoc,hg]
    exact (Category.assoc g ι _).symm.trans he)

  have hR : pRankBound k p 0 := by
    rw [pRankBound,pow_zero]
    refine ⟨fun _ => 1,fun x => ?_⟩
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq x hp.pos
    exact ⟨fun _ => c,by simp [hc]⟩
  obtain ⟨B,_,hη,hreg⟩ := boundary Y (fun _ : Fin 0 => ∅) (fun i => nomatch i) (fun i => nomatch i)
  obtain ⟨U,b,hU,_,hb⟩ := regular_model hp hR hY B hη hreg
  refine ⟨U,Resolution.compose a b,Pairing.normal (fun x => (hb x).1),hU,fun x => ?_⟩
  obtain ⟨j,hj⟩ := hs' (b.f x)
  refine ⟨j,fun i => ?_⟩
  obtain ⟨z,hz⟩ := hj i
  exact ⟨_,(b.pull_stalk x z).trans (congrArg b.pull hz)⟩

end BCHM.Bounded.Assembly
end

/-! # Realizing a divisorial valuation by a projective modification -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
set_option maxHeartbeats 900000
open Resolve
attribute [local instance] Variety.scalars
variable {k R F : Type u} [Field k] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field F] [Algebra k R] [Algebra k F] [Algebra R F] [IsScalarTower k R F]
  [IsFractionRing R F] {X Y : Variety k} {p : ℕ}

theorem proper_center (hy : IsHProjective Y.toSpec) (e : Y.F ≃ₐ[k] F) :
    ∃ (y : Y.S) (i : Y.S.presheaf.stalk y →+* R), IsLocalHom i ∧
      ∀ t, algebraMap R F (i t) = e (algebraMap (Y.S.presheaf.stalk y) Y.S.functionField t) := by
  have hp := isProper_of_isProjectiveMorphism Y.toSpec hy
  rw [IsProper.eq_valuativeCriterion] at hp
  have hex := ValuativeCriterion.existence hp.1.1.1
  let g : Y.S.presheaf.stalk (genericPoint Y.S) ⟶ CommRingCat.of F :=
    CommRingCat.ofHom e.toRingEquiv.toRingHom
  let a := CommRingCat.ofHom (algebraMap R F)
  let b := CommRingCat.ofHom (algebraMap k R)
  have he : (Spec.map g ≫ Y.S.fromSpecStalk (genericPoint Y.S)) ≫ Y.toSpec =
      Spec.map a ≫ Spec.map b := by
    rw [Category.assoc,GraphChange.scalar_map,← Spec.map_comp,← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun c => (e.commutes c).trans (IsScalarTower.algebraMap_apply k R F c)
  obtain ⟨φ,hφ,_⟩ := (hex { R := R, K := F,commSq := ⟨he⟩,.. }).exists_lift
  let y := φ (closedPoint R)
  have h := genericPoint_specializes y
  let i : Y.S.presheaf.stalk y ⟶ CommRingCat.of R := Scheme.stalkClosedPointTo φ
  have hi : i ≫ a = Y.S.presheaf.stalkSpecializes h ≫ g := by
    apply Spec.map_injective
    rw [← cancel_mono (Y.S.fromSpecStalk y),Spec.map_comp_assoc,Spec.map_comp_assoc]
    exact ((congrArg (Spec.map a ≫ ·)
      (Scheme.Spec_stalkClosedPointTo_fromSpecStalk φ)).trans hφ).trans
      (congrArg (Spec.map g ≫ ·)
        (Scheme.SpecMap_stalkSpecializes_fromSpecStalk h)).symm
  exact ⟨y,i.hom,inferInstanceAs (IsLocalHom (Scheme.stalkClosedPointTo φ).hom),
    fun t => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hi) t⟩

theorem realize [IsAlgClosed k] [CharP k p] [Algebra.EssFiniteType k R]
    (hp : p.Prime) (hx : IsHProjective X.toSpec) (τ : X.F ≃ₐ[k] F) :
    ∃ (Y : Variety k) (a : Modification Y X) (y : Prime Y), IsNormal Y.S ∧
      ∃ i : Y.S.presheaf.stalk y.val ≃+* R,
        ∀ t, algebraMap R F (i t) =
          τ (a.pull.symm (algebraMap (Y.S.presheaf.stalk y.val) Y.S.functionField t)) := by
  obtain ⟨S,hS⟩ := (Algebra.essFiniteType_iff k R).mp inferInstance
  let n := S.card
  let r := fun i : Fin n => (S.equivFin.symm i).val
  let w : Fin (n+1) → R := Fin.cons 1 fun i => if r i = 0 then 1 else r i
  have hn (j : Fin (n+1)) : w j ≠ 0 := by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [w]
    simp [w]
    split <;> simp_all
  let s := fun i => τ.symm (algebraMap R F (w i))
  have hs (i) : s i ≠ 0 :=
    (map_ne_zero_iff _ τ.symm.injective).mpr ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (hn i))
  obtain ⟨Y,a,hy,hY,hg⟩ := graph_place hp hx s hs
  let σ := AlgEquiv.ofCommutes a.pull (pull_scalar a)
  let e := σ.symm.trans τ
  obtain ⟨y,i,hi,hei⟩ := proper_center (R := R) hY e
  let A := Y.S.presheaf.stalk y
  let ι := algebraMap A Y.S.functionField
  have hinj : Function.Injective i := by
    intro x x' h
    exact IsFractionRing.injective A Y.F (e.injective ((hei x).symm.trans
      ((congrArg (algebraMap R F) h).trans (hei x'))))
  obtain ⟨j,hj⟩ := hg y
  choose u hu using hj
  have h (l) : i (u l) * w j = w l := by
    apply IsFractionRing.injective R F
    rw [map_mul,hei,hu]
    change τ (a.pull.symm (a.pull (s l/s j))) * _ = _
    rw [a.pull.symm_apply_apply,map_div₀]
    unfold s
    rw [τ.apply_symm_apply,τ.apply_symm_apply,div_mul_cancel₀ _
      ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (hn j))]
  have hinv : IsUnit (u 0) :=
    (isUnit_map_iff i _).mp (isUnit_iff_exists_inv.mpr ⟨w j,(h 0).trans rfl⟩)
  obtain ⟨z,hz⟩ := hinv.exists_left_inv
  have he' : i z = w j := by
    have h' := congrArg i hz
    rw [map_mul,map_one] at h'
    exact left_inv_eq_right_inv h' ((h 0).trans rfl)
  have hall (x : R) (hx : x ∈ Algebra.adjoin k (S : Set R)) : x ∈ i.range := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      by_cases h₀ : x = 0
      · rw [h₀];exact i.range.zero_mem
      let l := S.equivFin ⟨x,hx⟩
      refine ⟨u l.succ*z,?_⟩
      rw [map_mul,he',h]
      have : r l = x := congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨x,hx⟩)
      simp [w,this,h₀]
    | algebraMap c =>
      let t := Y.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c)
      refine ⟨Y.S.presheaf.germ ⊤ y trivial t,IsFractionRing.injective R F ?_⟩
      rw [hei,Y.S.algebraMap_germ_eq_germToFunctionField trivial,← IsScalarTower.algebraMap_apply]
      exact e.commutes c
    | add x y _ _ ha hb => exact i.range.add_mem ha hb
    | mul x y _ _ ha hb => exact i.range.mul_mem ha hb
  have hsur : Function.Surjective i := by
    intro x
    obtain ⟨b,hb,hu,hc⟩ := hS x
    obtain ⟨u,rfl⟩ := hall b hb
    obtain ⟨v,hv⟩ := hall _ hc
    obtain ⟨w,hw⟩ := ((isUnit_map_iff i u).mp hu).exists_right_inv
    exact ⟨v*w,by rw [map_mul,hv,mul_assoc,← map_mul,hw,map_one,mul_one]⟩
  let f := RingEquiv.ofBijective i ⟨hinj,hsur⟩
  have hy' : Order.coheight y = 1 := by
    apply WithBot.coe_injective
    rw [← ringKrullDim_stalk_eq_coheight,ringKrullDim_eq_of_ringEquiv f]
    exact IsDiscreteValuationRing.ringKrullDim_eq_one R
  exact ⟨Y,a,⟨y,hy'⟩,hy,f,hei⟩

end BCHM.Bounded.Assembly
end

/-! # Absolute canonical orders on the projective modification of a model prime -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory KaehlerDifferential TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
set_option maxHeartbeats 900000
open BB BCHM.Comparison
attribute [local instance] Variety.scalars
variable {k L : Type u} [Field k] [Field L] {X Y : Variety k} {W : Variety L}
  {p d : ℕ} [Algebra L X.F] {τ : X.F ≃ₐ[L] W.F} {P : Prime W} {E : Prime Y}
  {a : Modification Y X}

structure SamePlace (a : Modification Y X) (E : Prime Y) (τ : X.F ≃ₐ[L] W.F) (P : Prime W) where
  i : Y.S.presheaf.stalk E.val ≃+* W.S.presheaf.stalk P.val
  eq : ∀ t, algebraMap _ W.S.functionField (i t) =
    τ (a.pull.symm (algebraMap _ Y.S.functionField t))

theorem SamePlace.order (A : SamePlace a E τ P) (hy : IsNormal Y.S) (hw : IsNormal W.S)
    (x : X.F) : ord P (τ x) = ord E (a.pull x) := by
  have := primeStalkDVR hy E
  have := primeStalkDVR hw P
  let σ := a.pull.symm.trans τ.toRingEquiv
  suffices h : ∀ t : Y.F, ord P (σ t) = ord E t by
    simpa only [σ,RingEquiv.trans_apply,RingEquiv.symm_apply_apply,AlgEquiv.coe_toRingEquiv]
      using h (a.pull x)
  intro t
  by_cases ht : t = 0
  · simp [ht,ord,Scheme.ord_zero]
  obtain ⟨z,hz⟩ := IsDiscreteValuationRing.exists_irreducible (Y.S.presheaf.stalk E.val)
  obtain ⟨m,u,rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hz ht
  have hz' := hz.map A.i
  have hu' := u.isUnit.map A.i
  have he (t : Y.S.presheaf.stalk E.val) :
      σ (algebraMap _ Y.S.functionField t) = algebraMap _ W.S.functionField (A.i t) := (A.eq t).symm
  unfold ord
  rw [Units.smul_def,Algebra.smul_def,map_mul,map_zpow₀,he,he,
    Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero hu'.ne_zero)
      (zpow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero hz'.ne_zero)),
    Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero u.isUnit.ne_zero)
      (zpow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero hz.ne_zero)),
    Scheme.ord_algebraMap_eq_zero_of_isUnit hu',Scheme.ord_algebraMap_eq_zero_of_isUnit u.isUnit,
    Scheme.ord_zpow_algebraMap_irreducible hz',Scheme.ord_zpow_algebraMap_irreducible hz]

lemma SamePlace.regular (A : SamePlace a E τ P) (x : X.F) :
    a.pull x ∈ Set.range (algebraMap (Y.S.presheaf.stalk E.val) Y.S.functionField) ↔
    x ∈ (germ τ P.val).range := by
  have he (t : Y.S.presheaf.stalk E.val) :
      germ τ P.val (A.i t) = a.pull.symm (algebraMap _ Y.S.functionField t) :=
    (congrArg τ.symm (A.eq t)).trans (τ.symm_apply_apply _)
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨A.i t,by rw [he,ht,a.pull.symm_apply_apply]⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨t,rfl⟩ := A.i.surjective w
    exact ⟨t,by rw [he,a.pull.apply_symm_apply]⟩

set_option maxHeartbeats 1300000 in
lemma SamePlace.frame [IsAlgClosed k] (A : SamePlace a E τ P)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hw : IsNormal W.S)
    (D : Frame X d) (N : Divisor Y) (hn : IsCanonical N) (hpu : PushesTo a N D.K)
    {M : Divisor W} (hm : AbsoluteFrame τ D.ω M) : N E = M P := by
  obtain ⟨hd,ν,hν,hf,hcomp⟩ := a.liftFrame hx hy D.dim D.ω D.nz
  obtain ⟨N',hc⟩ := canonicalFromFrame hy hd ν hν
  have hpush : PushesTo a N' D.K := by
    intro Q E' he
    obtain ⟨m,hm₀,hs⟩ := hc E'
    obtain ⟨r,hr,ht⟩ := D.coeff Q
    rw [hcomp E' Q he] at hs
    rw [hm₀,hr,neg_inj.mp (hs.unique ht)]
  have hD : IsCanonical D.K := ⟨d,D.dim,D.ω,D.nz,D.coeff⟩
  have he := (canonicalLift a hx hy D.K hD).unique ⟨hn,hpu⟩
    (show IsCanonical N' ∧ _ from ⟨⟨d,hd,ν,hν,hc⟩,hpush⟩)
  obtain ⟨m,hm₀,hs⟩ := hc E
  obtain ⟨x,hx',he'⟩ := hm P
  have hnx := hx'.ne_zero D.nz
  have hxord (x : X.F) (hx : x ≠ 0) : ord E (a.pull x⁻¹) = -ord P (τ x) := by
    rw [← A.order hy hw,map_inv₀,ord,Scheme.ord_inv,ord]
  have hleast : IsLeast (frameOrders E ν) (-ord P (τ x)) := by
    constructor
    · obtain ⟨_,w,_,_,_,hx'⟩ := hx'
      let s := germ τ P.val ∘ w
      refine ⟨a.pull ∘ s,a.pull x⁻¹,fun i => (A.regular _).mpr ⟨w i,rfl⟩,
        (map_ne_zero_iff _ a.pull.injective).mpr (inv_ne_zero hnx),
        hf s _ ?_,(hxord x hnx).symm⟩
      rw [hx',inv_smul_smul₀ hnx]
      rfl
    · rintro _ ⟨s,b,hreg,hb,hν',rfl⟩
      let z := a.pull.symm ∘ s
      obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine d D.dim) D.nz (wedge X z)
      have heq : a.pull c = b := by
        apply smul_left_injective Y.F hν
        dsimp only
        rw [← hf z _ hc.symm,← hν']
        simp only [z,Function.comp_apply,RingEquiv.apply_symm_apply]
      have hnz : c ≠ 0 := (map_ne_zero_iff _ a.pull.injective).mp (heq ▸ hb)
      have hzc : D.ω = c⁻¹ • wedge X z := by rw [← hc,inv_smul_smul₀ hnz]
      have hle := hx'.le D.nz P z (fun i => (A.regular _).mp (by simpa [z] using hreg i)) hzc
      rw [map_inv₀,ord,Scheme.ord_inv,← ord] at hle
      rw [← heq,← A.order hy hw]
      exact neg_le.mp hle
  rw [he,hm₀,he',neg_inj.mp (hs.unique hleast)]

theorem place [Algebra k L] [IsScalarTower k L X.F] [Algebra.EssFiniteType k L]
    [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hx : IsHProjective X.toSpec)
    (hw : IsNormal W.S) (τ : X.F ≃ₐ[L] W.F) (P : Prime W) :
    ∃ (Y : Variety k) (a : Modification Y X) (E : Prime Y), IsNormal Y.S ∧
      Nonempty (SamePlace a E τ P) := by
  letI := W.stalkScalars P.val
  have := W.stalk_essFinite P.val
  have := primeStalkDVR hw P
  let R := W.S.presheaf.stalk P.val
  letI : Algebra k R := ((algebraMap L R).comp (algebraMap k L)).toAlgebra
  letI : Algebra k W.F := (τ.toRingEquiv.toRingHom.comp (algebraMap k X.F)).toAlgebra
  have : IsScalarTower k L R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType k R := Algebra.EssFiniteType.comp k L R
  have : IsScalarTower k R W.F := IsScalarTower.of_algebraMap_eq fun c => by
    change τ (algebraMap k X.F c) = _
    rw [IsScalarTower.algebraMap_apply k L X.F,τ.commutes]
    exact (W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top P.val) _).symm
  let ρ : X.F ≃ₐ[k] W.F := AlgEquiv.ofCommutes τ.toRingEquiv fun _ => rfl
  obtain ⟨Y,a,E,hy,i,he⟩ := realize (R := R) hp hx ρ
  exact ⟨Y,a,E,hy,⟨i,he⟩⟩

end BCHM.Bounded.Assembly
end

/-! # Restriction of an ample divisor and bare discrepancy to model primes -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory KaehlerDifferential TopologicalSpace Stacks.HProjective Filter
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
set_option maxHeartbeats 900000
open BB BCHM.Comparison Session1
attribute [local instance] Variety.scalars
variable {k L : Type u} [Field k] [Field L] {X Y : Variety k} {W : Variety L}
  {p d r m : ℕ} [Algebra L X.F] {τ : X.F ≃ₐ[L] W.F} {P : Prime W} {E : Prime Y}
  {a : Modification Y X} {K : Divisor X} {U M : Divisor W} {ε : ℝ}

/-- A separate projective model may be used for each prime. -/
def Displays (τ : X.F ≃ₐ[L] W.F) (K : Divisor X) (P : Prime W) (v : ℝ) : Prop :=
  ∃ (Y : Variety k) (a : Modification Y X) (E : Prime Y), IsNormal Y.S ∧
    Nonempty (SamePlace a E τ P) ∧ PullbackCoeff a K E v

lemma free_Fano (h : Fano K d ε) :
    ∃ m : ℕ, 0 < m ∧ Generation.Free (m • (-K)) := by
  obtain ⟨n,hn,hc⟩ := h.2.2.2.2.1
  obtain ⟨U,π,hu,hπ,ha⟩ := h.2.2.2.2.2.1
  have ha' : AbsoluteAmple (n • (-K)) :=
    ⟨U,π,hu,hπ,by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact pos_ample ha (Nat.cast_pos.mpr hn)⟩
  have hc' : Cartier (n • (-K)) := by rw [smul_neg]; exact cartier_neg hc
  obtain ⟨j,hj,hf⟩ := ((eventually_gt_atTop 0).and (Generation.ample_shift h.1 ha'
    (fun i => i • (n • (-K))) (Generation.cartier_nat hc') 0
    (by simp [nsmul_eq_mul]))).exists
  exact ⟨j*n,Nat.mul_pos hj hn,by rw [mul_smul]; exact hf⟩

lemma pull_test (hx : IsNormal X.S) (hy : IsNormal Y.S) (hk : QCartier K)
    (hw : IsNormal W.S) (A : SamePlace a E τ P)
    {v : ℝ} (hv : PullbackCoeff a K E v) {x : X.F}
    {V : X.S.Opens} (hV : a.f E.val ∈ V) (hx' : x ≠ 0)
    (hu : ∀ Q : Prime X, Q.val ∈ V → (ord Q x : ℝ) + (1:ℕ) * (m • -K) Q = 0) :
    (ord P (τ x) : ℝ) = (m:ℝ)*v := by
  have hc := realSmul (qCartierReal hk) (m:ℝ)
  have he : EquationOn ((m:ℝ) • K) V x := by
    refine ⟨hx',fun Q hQ => ?_⟩
    have h := hu Q hQ
    rw [Finsupp.smul_apply,nsmul_eq_mul,Finsupp.neg_apply] at h
    rw [Finsupp.smul_apply,smul_eq_mul]
    norm_num at h
    linarith
  rw [A.order hy hw]
  exact (pullbackCoeffUnique hx hy _ _ _ hc).unique (he.pullCoeff a E hV) (coeffSmul hv _)

lemma Displays.attained (hx : IsNormal X.S) (hk : QCartier K) (hw : IsNormal W.S)
    {v : ℝ} (h : Displays τ K P v) (hf : Generation.Free (m • -K)) :
    ∃ x ∈ complete (-K) m, x ≠ 0 ∧ (ord P (τ x) : ℝ) = (m:ℝ)*v := by
  obtain ⟨_,a,E,hy,⟨A⟩,hv⟩ := h
  obtain ⟨x,hs,hx',V,hV,hg⟩ := hf (a.f E.val)
  rw [GrowthBound.nsmul_complete] at hs
  exact ⟨x,hs,hx',pull_test hx hy hk hw A hv hV hx' hg⟩

lemma Displays.section (hx : IsNormal X.S) (hk : QCartier K) (hw : IsNormal W.S)
    {v : ℝ} (h : Displays τ K P v) (j : ℕ) (x : X.F) (hs : x ∈ complete (-K) j)
    (hx' : x ≠ 0) : (j:ℝ)*v ≤ (ord P (τ x):ℝ) := by
  obtain ⟨_,a,E,hy,⟨A⟩,hv⟩ := h
  obtain ⟨Z,hZ,_⟩ := principalExists x hx'
  have hz : RCartier Z := realCartier (fun _ => ⟨⊤,x,trivial,hZ.1,fun Q _ => hZ.2 Q⟩)
  have he : 0 ≤ Z + (-(j:ℝ)) • K := by
    intro Q
    have hi := (unroundedSectionTest _ _ _ _ hx').mp hs Q trivial
    simp only [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.neg_apply,Finsupp.zero_apply,
      smul_eq_mul,hZ.2,neg_mul,mul_neg] at hi ⊢
    exact hi
  have hc := realAdd hz (realSmul (qCartierReal hk) (-(j:ℝ)))
  have hn := coeffNonneg hx hy hc he (coeffLinear (coeffPrincipal hZ) hv (-(j:ℝ)))
  rw [A.order hy hw]
  linarith

theorem display [Algebra k L] [IsScalarTower k L X.F] [Algebra.EssFiniteType k L]
    [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (D : Frame X d) (h : Fano D.K d ε)
    (hw : IsNormal W.S) (hm : AbsoluteFrame τ D.ω M) :
    ∃ U : Divisor W, ∀ P : Prime W, Displays τ D.K P (U P) ∧ ε ≤ 1 + M P - U P := by
  have hk := h.2.2.2.2.1
  have H (P : Prime W) : ∃ v, Displays τ D.K P v ∧ ε ≤ 1 + M P - v := by
    obtain ⟨Y,a,E,hy,⟨A⟩⟩ := place hp h.2.1 hw τ P
    obtain ⟨N,hn,hpu,hd⟩ := h.2.2.2.2.2.2 Y hy a
    obtain ⟨v,hv,hv'⟩ := hd E
    rw [A.frame h.1 hy hw D N hn hpu hm] at hv'
    exact ⟨v,⟨Y,a,E,hy,⟨A⟩,hv⟩,hv'⟩
  choose v hv he using H
  obtain ⟨m,hpos,hf⟩ := free_Fano h
  choose s _ hs V hV hgen using hf
  have := X.compact
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (V x : Set X.S)) (fun x => (V x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hV x⟩)
  have hfin : (Function.support v).Finite := by
    refine (S.finite_toSet.biUnion fun x _ => finiteOrderSupport (τ (s x))).subset ?_
    intro P hn
    obtain ⟨_,a,E,hy,⟨A⟩,hc⟩ := hv P
    obtain ⟨x,hx,hx'⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ (a.f E.val)))
    refine Set.mem_iUnion₂.mpr ⟨x,hx,?_⟩
    have hh := pull_test h.1 hy hk hw A hc hx' (hs x) (hgen x)
    intro hz
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') hn) (hh.symm.trans (Int.cast_eq_zero.mpr hz))
  exact ⟨Finsupp.ofSupportFinite v hfin,fun P => ⟨hv P,he P⟩⟩

end BCHM.Bounded.Assembly
end

/-! # Simultaneous minimal orders in a multiple of the restricted series -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
set_option maxHeartbeats 900000
open Session1
attribute [local instance] Variety.scalars
variable {k L : Type u} [Field k] [Field L] {X : Variety k} {W : Variety L}
  {d r m : ℕ} [Algebra L X.F] {τ : X.F ≃ₐ[L] W.F} {K : Divisor X} {U : Divisor W} {ε : ℝ}

theorem section_bound (hx : IsNormal X.S) (hk : QCartier K) (hw : IsNormal W.S)
    (h : ∀ P : Prime W, Displays τ K P (U P)) (j : ℕ)
    (z : W.F) (hz : z ∈ RestrictedSeries K τ.toRingEquiv j) (hz' : z ≠ 0)
    (P : Prime W) : (j:ℝ) * U P ≤ (ord P z : ℝ) := by
  have hsub : τ '' complete (-K) j ⊆ complete (j • (-U)) 1 := by
    rintro _ ⟨x,hs,rfl⟩
    by_cases h₀ : x = 0
    · exact Or.inl (by rw [h₀,map_zero])
    refine (unroundedSectionTest _ _ _ _ ((map_ne_zero_iff _ τ.injective).mpr h₀)).mpr fun Q _ => ?_
    rw [Finsupp.smul_apply,nsmul_eq_mul,Finsupp.neg_apply,Nat.cast_one,one_mul,mul_neg]
    exact sub_nonneg.mpr ((h Q).section hx hk hw _ _ hs h₀)
  have he := section_span_mem hw (j • (-U)) z (Submodule.span_mono hsub hz)
  have ht := (unroundedSectionTest _ _ _ _ hz').mp he P trivial
  rw [Finsupp.smul_apply,nsmul_eq_mul,Finsupp.neg_apply,Nat.cast_one,one_mul,mul_neg] at ht
  exact sub_nonneg.mp ht

theorem attain [Infinite L] (hx : IsNormal X.S) (hk : QCartier K) (hw : IsNormal W.S)
    (h : ∀ P : Prime W, Displays τ K P (U P)) (hf : Generation.Free (m • -K))
    (S : Finset (Prime W)) :
    (∀ P : Prime W, ∃ b : ℤ, (m:ℝ) * U P = b) ∧
    ∃ z ∈ RestrictedSeries K τ.toRingEquiv m, z ≠ 0 ∧
      ∀ P ∈ S, (m:ℝ) * U P = (ord P z : ℝ) := by
  have hint (P : Prime W) : ∃ b : ℤ, (m:ℝ) * U P = b := by
    obtain ⟨x,_,_,he⟩ := (h P).attained hx hk hw hf
    exact ⟨_,he.symm⟩
  let M := Submodule.span L (τ '' complete (-K) m)
  let H := m • (-U)
  let T : Option S → Submodule L M
    | none => ⊥
    | some Q => (sections (H-Q.val.divisor) 1).comap M.subtype
  have ht : ∀ i, T i ≠ ⊤ := by
    intro i hi
    have hall (s : X.F) (hs : s ∈ complete (-K) m) :
        (⟨τ s,restricted_member _ τ.toRingEquiv _ _ hs⟩ : M) ∈ T i :=
      hi.symm ▸ Submodule.mem_top
    cases i with
    | none =>
      obtain ⟨s,hs,hs',_⟩ := hf (genericPoint X.S)
      rw [GrowthBound.nsmul_complete] at hs
      exact ((map_ne_zero_iff _ τ.injective).mpr hs')
        (congrArg Subtype.val ((Submodule.mem_bot L).mp (hall s hs)))
    | some Q =>
      obtain ⟨s,hs,hs',he⟩ := (h Q).attained hx hk hw hf
      have hmem := section_span_mem hw (H-Q.val.divisor) (τ s) (hall s hs)
      have hl := (unroundedSectionTest _ _ _ _ ((map_ne_zero_iff _ τ.injective).mpr hs')).mp
        hmem Q.val trivial
      simp only [H,Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,Finsupp.neg_apply,
        Prime.divisor,Finsupp.single_eq_same,Nat.cast_one,one_mul] at hl
      linarith
  obtain ⟨z,hz⟩ := Submodule.exists_forall_notMem_of_forall_ne_top T ht
  have hn : z.val ≠ 0 := fun he => hz none ((Submodule.mem_bot L).mpr (Subtype.ext he))
  have he := section_bound hx hk hw h m z z.property hn
  refine ⟨hint,z,z.property,hn,fun P hP => le_antisymm (he P) ?_⟩
  by_contra! hp
  apply hz (some ⟨P,hP⟩)
  change z.val ∈ sections (H-P.divisor) 1
  apply Submodule.subset_span
  refine (unroundedSectionTest _ _ _ _ hn).mpr fun Q _ => ?_
  simp only [H,Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,Finsupp.neg_apply,
    Prime.divisor,Nat.cast_one,one_mul]
  by_cases hq : Q = P
  · subst Q
    rw [Finsupp.single_eq_same]
    obtain ⟨b,hb⟩ := hint P
    rw [hb] at hp
    have hi : b+1 ≤ ord P z := Int.add_one_le_of_lt (by exact_mod_cast hp)
    have hi' : (b:ℝ)+1 ≤ (ord P z:ℝ) := by exact_mod_cast hi
    linarith
  rw [Finsupp.single_eq_of_ne hq]
  linarith [he Q]

end BCHM.Bounded.Assembly
end

/-! # Transport of a graded linear series and its growth bound -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Submodule Module
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
set_option maxHeartbeats 900000
open Invariant
variable {k L F E : Type u} [Field k] [Field L] [Field F] [Field E]
  [Algebra L F] [Algebra L E] {X : Variety k} {W : Variety L}
  {d D n : ℕ}
attribute [local instance] Variety.scalars

def transportSeries (S : Series L F) (τ : F ≃ₐ[L] E) : Series L E where
  V i := (S.V i).map τ.toLinearEquiv.toLinearMap
  one := ⟨1,S.one,map_one τ⟩
  mul := by
    rintro i j _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨_,S.mul i j x hx y hy,map_mul τ _ _⟩
  mono := fun _ _ h => map_mono (S.mono h)
  top := by
    let V := (S.V 1).map τ.toLinearEquiv.toLinearMap
    let K := IntermediateField.adjoin L (V : Set E)
    have h : IntermediateField.adjoin L (S.V 1 : Set F) ≤ K.comap τ.toAlgHom := by
      refine IntermediateField.adjoin_le_iff.mpr fun x hx => ?_
      exact IntermediateField.subset_adjoin L _ (show τ x ∈ V from ⟨_,hx,rfl⟩)
    apply top_unique
    rintro z _
    obtain ⟨x,rfl⟩ := τ.surjective z
    exact h (show x ∈ IntermediateField.adjoin L (S.V 1 : Set F) by rw [S.top]; trivial)

theorem transport_bound (S : Series L F) (τ : F ≃ₐ[L] E) (h : GradedBound S.V d D) :
    GradedBound (transportSeries S τ).V d D := by
  obtain ⟨l,v,g,hl,hv,hg,ht⟩ := h
  refine ⟨l,v,g,hl,hv,hg,fun i => ?_⟩
  let e := Submodule.equivMapOfInjective τ.toLinearEquiv.toLinearMap τ.injective (S.V (i*l))
  have := (ht i).1
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,e.finrank_eq.symm.le.trans (ht i).2⟩

lemma transport_section {K : Divisor X} {r : ℕ} {a : X.F}
    (L : IntermediateField k X.F) {W : Variety L} (τ : X.F ≃ₐ[L] W.F)
    (hr : FirstDegree K r) (ha : a ∈ complete (-K) r) (ha' : a ≠ 0)
    {z : W.F} (hz : z ∈ RestrictedSeries K τ.toRingEquiv (n*r)) :
    z/(τ a)^n ∈ (transportSeries (restricted_system L hr ha ha') τ).V n := by
  let V := (transportSeries (restricted_system L hr ha ha') τ).V n
  change z/(τ a)^n ∈ V
  change z ∈ span L (τ '' complete (-K) (n*r)) at hz
  induction hz using span_induction with
  | mem x hx =>
    obtain ⟨y,hy,rfl⟩ := hx
    have hx : y/a^n ∈ Separation.scaled (-K) r a n := by
      change y/a^n*a^n ∈ complete (-K) (n*r)
      rwa [div_mul_cancel₀ _ (pow_ne_zero _ ha')]
    exact ⟨_,subset_span hx,by change τ (y/a^n) = _; rw [map_div₀,map_pow]⟩
  | zero => rw [zero_div]; exact V.zero_mem
  | add x y _ _ hx hy => rw [add_div]; exact V.add_mem hx hy
  | smul a x _ hx => rw [smul_div_assoc];exact V.smul_mem _ hx

end BCHM.Bounded.Assembly
end

/-! # Mixed degree of each restricted anticanonical section -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
set_option maxHeartbeats 900000
open Invariant Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {d r f D m n j c : ℕ} {ε : ℝ}

lemma effective_cartier (hx : IsNormal X.S)
    (hr : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x))
    {Z : Divisor X} (hn : 0 ≤ Z) (hi : IntegralDiv Z) : Cartier Z := by
  choose b hb using hi
  have he : Z = ∑ P ∈ Z.support, (b P).toNat • P.divisor := by
    conv_lhs => rw [← Z.sum_single]
    apply Finset.sum_congr rfl
    intro P _
    have h : 0 ≤ b P := by exact_mod_cast (hb P ▸ (show 0 ≤ Z P from hn P))
    ext Q
    by_cases he : P = Q
    · subst Q
      simp [Prime.divisor,hb,nsmul_eq_mul]
      exact_mod_cast (Int.toNat_of_nonneg h).symm
    simp [Prime.divisor,he]
  rw [he]
  generalize Z.support = S
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact fun _ => ⟨⊤,1,trivial,one_ne_zero,fun P _ => by simp [ord]⟩
  | @insert P S hp ih =>
    rw [Finset.sum_insert hp]
    exact cartier_add (Generation.cartier_nat (Dilution.primeCartierOnRegular hx hr P) _) ih

set_option maxHeartbeats 1600000 in
theorem control {K : Divisor X} {a : X.F}
    (L : IntermediateField k X.F) [Infinite L] {W : Variety L}
    (τ : X.F ≃ₐ[L] W.F) (h : Fano K d ε)
    (hr : FirstDegree K r) (ha : a ∈ complete (-K) r) (ha' : a ≠ 0)
    (hw : IsNormal W.S) (hp : IsHProjective W.toSpec)
    (hreg : ∀ x : W.S, IsRegularLocalRing (W.S.presheaf.stalk x))
    {H U : Divisor W} {s : Fin n → W.F}
    (I : IntersectionForm W (f+1)) (hh : Embedding H s)
    (hs : ∀ i, τ.symm (s i) ∈ (restricted_system L hr ha ha').V c)
    (hb : GradedBound (restricted_system L hr ha ha').V (f+1) D)
    (hu : ∀ P : Prime W, Displays τ K P (U P))
    (z : W.F) (hz : z ∈ RestrictedSeries K τ.toRingEquiv j) (hz' : z ≠ 0) :
    ∃ R : Divisor W, Principal (R + j • U) z ∧ 0 ≤ R ∧
      I.value (Fin.cons R (fun _ => H)) ≤ (((c:ℝ)+2)^(f+1)*D) * j / r := by
  have hr' := hr.1.1
  have hk := h.2.2.2.2.1
  obtain ⟨Z,hZ,_⟩ := principalExists z hz'
  let R := Z - j • U
  have hR (P : Prime W) : R P = (ord P z:ℝ) - j * U P := by
    rw [show R = _ from rfl,Finsupp.sub_apply,hZ.2,Finsupp.smul_apply,nsmul_eq_mul]
  have hn : 0 ≤ R := by
    intro P
    rw [Finsupp.zero_apply,hR]
    exact sub_nonneg.mpr (section_bound h.1 hk hw hu _ z hz hz' P)
  refine ⟨R,by rw [show R = _ from rfl,sub_add_cancel];exact hZ,hn,?_⟩
  obtain ⟨m,hm,hf⟩ := free_Fano h
  have hi : IntegralDiv ((m*r) • R) := by
    intro P
    obtain ⟨x,_,_,he⟩ := (hu P).attained h.1 hk hw hf
    refine ⟨(m:ℤ)*r*ord P z-r*j*ord P (τ x),?_⟩
    rw [Finsupp.smul_apply,nsmul_eq_mul,hR]
    push_cast
    rw [he];ring
  let E := (m*r) • R
  have hE : 0 ≤ E := nsmul_nonneg hn _
  have hf' := hf.nsmul (j*r)
  rw [← mul_smul,show j*r*m = m*j*r by ring] at hf'
  obtain ⟨_,w,hw₁,hw₂,hw₃⟩ := attain h.1 hk hw hu hf' E.support
  have hwm := transport_section L τ hr ha ha' hw₁
  have hzpow (i : ℕ) : z^i ∈ RestrictedSeries K τ.toRingEquiv (j*i) := by
    have h := restricted_multiplicative K τ.toRingEquiv
    induction i with
    | zero => rw [pow_zero,mul_zero];exact h.1
    | succ i hi => rw [pow_succ,Nat.mul_succ];exact h.2 _ _ _ hi _ hz
  have hzm := hzpow (m*r)
  rw [show j*(m*r) = m*j*r by ring] at hzm
  have hzt := transport_section L τ hr ha ha' hzm
  have hs' (i) : s i ∈ (transportSeries (restricted_system L hr ha ha') τ).V c :=
    ⟨_,hs i,τ.apply_symm_apply _⟩
  have hz₀ := pow_ne_zero (m*r) hz'
  have ha₀ := pow_ne_zero (m*j) ((map_ne_zero_iff _ τ.injective).mpr ha')
  have hd := tower_degree hw hp hreg I hh _ hs' (transport_bound _ τ hb)
    hE (effective_cartier hw hreg hE hi) hzt (div_ne_zero hz₀ ha₀) hwm
    (div_ne_zero hw₂ ha₀) (fun P hP => by
      have he := hw₃ P (Finsupp.mem_support_iff.mpr hP)
      rw [div_div_div_cancel_right₀ ha₀,ord,Scheme.ord_div _ hz₀ hw₂,Scheme.ord_pow,
        Int.cast_sub,Int.cast_mul,Int.cast_natCast]
      change ((m*r) • R) P ≤ _
      rw [Finsupp.smul_apply,nsmul_eq_mul,hR]
      unfold ord at *
      push_cast at *
      linarith only [he])
  obtain ⟨g,_,hg⟩ := Cost.monotone_degree hw hp hreg I H
    ⟨_,_,hh,by rintro _ ⟨i,rfl⟩;exact (hh.2.1 i).2⟩
  rw [← hg,show E = _ from rfl,map_nsmul,nsmul_eq_mul,hg,Nat.cast_mul,Nat.cast_mul] at hd
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ))
  linarith only [hd]

end BCHM.Bounded.Assembly
end

/-! # A vanishing pullback coefficient misses the centre -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
set_option maxHeartbeats 900000
open Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y : Variety k} {a : Modification Y X}
  {E : Prime Y} {P : Divisor X}

theorem zero_place (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (h : PullbackCoeff a P E 0) (hn : 0 ≤ P) (hc : QCartier P) :
    LocalEquation P (a.f E.val) 1 := by
  obtain ⟨m,hm,hc⟩ := hc
  obtain ⟨V,f,hV,he⟩ := hc (a.f E.val)
  have : Nonempty V := ⟨⟨_,hV⟩⟩
  have hz (Q : Prime X) (hQ : Q.val ∈ V) : 0 ≤ ord Q f := by
    have hq := nsmul_nonneg hn m Q
    rw [Finsupp.zero_apply,he.2 _ hQ] at hq
    exact_mod_cast hq
  obtain ⟨s,hs,_⟩ := regularInCodimensionOne hx V f hz
  have h₀ : ord E (a.pull f) = 0 := by
    have hd := coeffSmul h (m:ℝ)
    rw [Nat.cast_smul_eq_nsmul,mul_zero] at hd
    exact Int.cast_eq_zero.mp ((pullbackCoeffUnique hx hy a E _ (realCartier hc)).unique (EquationOn.pullCoeff he a E hV) hd)
  have := primeStalkDVR hy E
  let r := X.S.presheaf.germ V (a.f E.val) hV s
  let z := a.f.stalkMap E.val r
  have hze : algebraMap _ Y.S.functionField z = a.pull f :=
    (a.pull_stalk E.val r).trans (congrArg a.pull
      ((X.S.algebraMap_germ_eq_germToFunctionField hV s).trans hs))
  have hnz : z ≠ 0 := fun h =>
    ((map_ne_zero_iff _ a.pull.injective).mpr he.1) (hze.symm.trans (by rw [h,map_zero]))
  have hu : IsUnit z := by
    by_contra h
    have h' := (Scheme.mem_maximalIdeal_iff_one_le_ord hnz).mp
      (show z ∈ maximalIdeal _ from h)
    rw [hze] at h'
    exact (show ¬ (1:ℤ) ≤ 0 by decide) (h₀ ▸ h')
  have hu' : IsUnit r := (isUnit_map_iff (a.f.stalkMap E.val).hom _).mp hu
  refine ⟨V ⊓ X.S.basicOpen s,⟨hV,(X.S.mem_basicOpen _ _ hV).mpr hu'⟩,one_ne_zero,
    fun Q hQ => ?_⟩
  have ht := he.2 _ hQ.1
  have hr := (X.S.mem_basicOpen _ _ hQ.1).mp hQ.2
  rw [← hs,ord,← X.S.algebraMap_germ_eq_germToFunctionField hQ.1,
    Scheme.ord_algebraMap_eq_zero_of_isUnit hr,Int.cast_zero,Finsupp.smul_apply,nsmul_eq_mul] at ht
  simp only [ord,Scheme.ord_one,Pi.zero_apply,Int.cast_zero]
  exact (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

theorem zero_place_regular (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (h : PullbackCoeff a P E 0) (hn : 0 ≤ P) (hc : QCartier P)
    {x : X.F} (hs : x ∈ complete P 1) :
    x ∈ Set.range (algebraMap (X.S.presheaf.stalk (a.f E.val)) X.S.functionField) := by
  obtain ⟨u,hu⟩ := Pairing.section_germ hx (zero_place hx hy h hn hc) hs
  exact ⟨u,hu.trans (one_mul _)⟩

end BCHM.Bounded.Assembly
end

/-! # Vanishing of regular absolute determinants on exceptional primes

Differentials at the centre are generated by lifts of residue differentials
and differentials of elements in the maximal ideal. At least two entries of
each nonzero maximal minor come from the latter whenever the centre has
codimension at least two. The logarithmic determinant estimate then suffices.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing KaehlerDifferential TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
set_option maxHeartbeats 900000
open BCHM.Comparison
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k} {d r : ℕ}
  {E : Prime Y} {m : ℤ} {ν : Forms Y d}

lemma two_left {α : Type u} (s : Fin d → α ⊕ Fin r) (hi : Function.Injective s)
    (h : r+1 < d) :
    ∃ i j : Fin d, i ≠ j ∧ (∃ x, s i = .inl x) ∧ ∃ x, s j = .inl x := by
  by_contra hn
  let g : Fin d → Option (Fin r) := Sum.elim (fun _ => none) some ∘ s
  have hg : Function.Injective g := by
    intro i j he
    by_contra hij
    unfold g at he
    rw [Function.comp_apply,Function.comp_apply] at he
    cases hi' : s i with
    | inl a =>
      cases hj' : s j with
      | inl b => exact hn ⟨i,j,hij,⟨a,hi'⟩,⟨b,hj'⟩⟩
      | inr b => simp [hi',hj'] at he
    | inr a =>
      cases hj' : s j with
      | inl b => simp [hi',hj'] at he
      | inr b =>
        have hab : a = b := by simpa [hi',hj'] using he
        exact hij (hi (by rw [hi',hj',hab]))
  exact h.not_ge (by simpa using Fintype.card_le_of_injective g hg)

lemma vanishing_generators [IsDiscreteValuationRing (Y.S.presheaf.stalk E.val)]
    (hd : topologicalKrullDim Y.S = d) (hν : ν ≠ 0) (hm : IsLeast (frameOrders E ν) m)
    {α : Type u} (w : α ⊕ Fin r → Y.S.presheaf.stalk E.val)
    (hw : ∀ x : α, w (.inl x) ∈ maximalIdeal _)
    (hr : r+1 < d) (s : Fin d → α ⊕ Fin r)
    {f : Y.F} (hf : f ≠ 0)
    (he : wedge Y (fun i => algebraMap _ Y.S.functionField (w (s i))) = f • ν) :
    m+1 ≤ ord E f := by
  let t := fun i => algebraMap _ Y.S.functionField (w (s i))
  let z := fun i => D k Y.F (t i)
  let η := exteriorPower.ιMulti Y.F d (M := Ω[Y.F⁄k])
  have hne : η z ≠ 0 := by
    have he' : η z = f • ν := he
    rw [he']
    exact smul_ne_zero hf hν
  have hi : Function.Injective s := by
    intro i j heq
    by_contra hij
    exact hne (η.map_eq_zero_of_eq z (by simp [z,t,heq]) hij)
  have hn (i) : w (s i) ≠ 0 := fun h =>
    hne (η.map_coord_zero i (by simp [z,t,h]))
  have hp (i : Fin d) (h : ∃ x, s i = .inl x) : 1 ≤ ord E (t i) := by
    obtain ⟨x,hx⟩ := h
    exact (Scheme.mem_maximalIdeal_iff_one_le_ord (hn i)).mp (by rw [hx]; exact hw _)
  obtain ⟨i,j,hij,hi',hj'⟩ := two_left s hi hr
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i,j} : Finset (Fin d))) (f := fun i => ord E (t i))
    (fun i _ _ => Scheme.ord_algebraMap_nonneg (hn i))
  rw [Finset.sum_pair hij] at hle
  have h₁ := hp i hi'
  have h₂ := hp j hj'
  have h₃ := determinant_order_bound hd E ν hν m hm t f hf he
  omega

lemma exceptional_span [IsDiscreteValuationRing (Y.S.presheaf.stalk E.val)]
    (hd : topologicalKrullDim Y.S = d) (hν : ν ≠ 0) (hm : IsLeast (frameOrders E ν) m)
    {α : Type u} (w : α ⊕ Fin r → Y.S.presheaf.stalk E.val)
    (hw : ∀ x : α, w (.inl x) ∈ maximalIdeal _) (hr : r+1 < d)
    {s : Fin d → Y.F} {f : Y.F} (hf : f ≠ 0) (he : wedge Y s = f • ν)
    (hs : ∀ i, D k Y.F (s i) ∈ Submodule.span (Y.S.presheaf.stalk E.val)
      (Set.range fun j => D k Y.F (algebraMap _ Y.S.functionField (w j)))) :
    m+1 ≤ ord E f := by
  let A := Y.S.presheaf.stalk E.val
  let ι := algebraMap A Y.S.functionField
  let v := fun j => D k Y.F (ι (w j))
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  let b := ι π ^ (m+1)
  have hb : b ≠ 0 := zpow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero hπ.ne_zero)
  have hb' : ord E b = m+1 := Scheme.ord_zpow_algebraMap_irreducible hπ _
  have hv (a : Fin d → α ⊕ Fin r) : ∃ z : A, (1:Y.F) • exteriorPower.ιMulti Y.F d (v ∘ a) =
      ι z • (b • ν) := by
    let t := fun i => ι (w (a i))
    obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one (Y.topLine d hd) hν (wedge Y t)
    change _root_.Exists fun z : A => (1:Y.F) • wedge Y t = _
    by_cases hc₀ : c = 0
    · exact ⟨0,by rw [← hc,hc₀,zero_smul,smul_zero,map_zero,zero_smul]⟩
    have hle := vanishing_generators hd hν hm w hw hr a hc₀ hc.symm
    have hnn : 0 ≤ ord E (c/b) := by
      rw [ord,Scheme.ord_div _ hc₀ hb]
      exact sub_nonneg.mpr (hb'.le.trans hle)
    obtain ⟨z,hz⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr hnn
    exact ⟨z,by rw [one_smul,← hc,smul_smul,show ι z = _ from hz,div_mul_cancel₀ _ hb]⟩
  obtain ⟨z,hz⟩ := integral_determinants v 1 (b • ν) hv _ hs
  change (1:Y.F) • wedge Y s = ι z • (b • ν) at hz
  rw [one_smul,he,smul_smul] at hz
  have heq := smul_left_injective Y.F hν hz
  have h₀ : z ≠ 0 := fun h => hf (heq.trans (by rw [h,map_zero,zero_mul]))
  rw [heq,ord,Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero h₀) hb]
  exact hb'.ge.trans (le_add_of_nonneg_left (Scheme.ord_algebraMap_nonneg h₀))

end BCHM.Bounded.Assembly
end

/-! # Applying the determinant estimate at the possibly singular centre -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing KaehlerDifferential TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
set_option maxHeartbeats 900000
open BCHM.Comparison
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y : Variety k} {d r : ℕ} {m : ℤ}

lemma span_map_generators {R S F : Type u} [CommRing R] [CommRing S] [Field F]
    [Algebra k F] [Algebra k R] [Algebra R S] [Algebra R F] [Algebra S F]
    [IsScalarTower R S F] [IsScalarTower k R F] {α : Type u}
    (t : α → R) (ht : Submodule.span R (Set.range fun i => D k R (t i)) = ⊤) (x : R) :
    D k F (algebraMap R F x) ∈ Submodule.span S (Set.range fun i =>
      D k F (algebraMap S F (algebraMap R S (t i)))) := by
  simp only [← IsScalarTower.algebraMap_apply R S F]
  rw [← KaehlerDifferential.map_D k k R F]
  have hm : D k R x ∈ Submodule.span R (Set.range fun i => D k R (t i)) := by rw [ht]; trivial
  generalize D k R x = y at hm ⊢
  induction hm using Submodule.span_induction with
  | mem _ hi =>
    obtain ⟨i,rfl⟩ := hi
    rw [KaehlerDifferential.map_D]
    exact Submodule.subset_span ⟨i,rfl⟩
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
  | smul c _ _ h =>
    rw [map_smul,← IsScalarTower.algebraMap_smul F,IsScalarTower.algebraMap_apply R S F,
      IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ _ h

set_option maxHeartbeats 1400000 in
theorem exceptional_order [IsAlgClosed k] (a : Modification Y X) (E : Prime Y)
    (hy : IsNormal Y.S) (hd : topologicalKrullDim X.S = d)
    (hd' : topologicalKrullDim Y.S = d) {ν : Forms Y d}
    (hν : ν ≠ 0) (hm : IsLeast (frameOrders E ν) m)
    (hcod : 2 ≤ Order.coheight (a.f E.val))
    (s : Fin d → X.F)
    (hs : ∀ i, s i ∈ Set.range (algebraMap (X.S.presheaf.stalk (a.f E.val)) X.S.functionField))
    {f : Y.F} (hf : f ≠ 0) (he : wedge Y (a.pull ∘ s) = f • ν) :
    m+1 ≤ ord E f := by
  let x := a.f E.val
  letI := X.stalkScalars x
  have := X.stalk_essFinite x
  have := X.locallyFiniteType
  have := primeStalkDVR hy E
  let R := X.S.presheaf.stalk x
  let S := Y.S.presheaf.stalk E.val
  let κ := ResidueField R
  letI : Algebra k κ :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra
  have : IsScalarTower k R κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType k κ := residueField_essFiniteType k X.toSpec x
  obtain ⟨b,u,hb,hu⟩ := differential_coordinates (k := k) (K := κ)
  have hdim := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X.S X.toSpec x
  rw [← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X.S X.toSpec,
    hd,ringKrullDim_stalk_eq_coheight] at hdim
  change (d : WithBot ℕ∞) = (Cardinal.toENat (Algebra.trdeg k κ) : WithBot ℕ∞) +
    (Order.coheight x : WithBot ℕ∞) at hdim
  rw [hb] at hdim
  have hbd : b+1 < d := by
    have hle : (b:WithBot ℕ∞) + 2 ≤ d := by
      rw [hdim]
      have hx : ((2:ℕ∞) : WithBot ℕ∞) ≤ (Order.coheight x : WithBot ℕ∞) := WithBot.coe_le_coe.mpr hcod
      exact add_le_add le_rfl (by simpa using hx)
    exact Nat.lt_of_succ_le (by exact_mod_cast hle)
  choose v hv using fun i => (show Function.Surjective (algebraMap R κ) from
    Ideal.Quotient.mk_surjective) (u i)
  have hv' : (fun i => algebraMap R κ (v i)) = u := funext hv
  rw [← hv'] at hu
  let t := fun i : maximalIdeal R => i.val
  have ht : Ideal.span (Set.range t) = maximalIdeal R := by
    rw [show Set.range t = (maximalIdeal R : Set R) from Subtype.range_val,Ideal.span_eq]
  have hV := local_spanning_differentials (k := k) t ht v hu
  letI : Algebra R S := (a.f.stalkMap E.val).hom.toAlgebra
  letI : Algebra R Y.F :=
    (a.pull.toRingHom.comp (algebraMap R X.S.functionField)).toAlgebra
  have : IsScalarTower R S Y.F := IsScalarTower.of_algebraMap_eq fun z =>
    (a.pull_stalk E.val z).symm
  have : IsScalarTower k R Y.F := IsScalarTower.of_algebraMap_eq fun c => by
    change _ = a.pull (algebraMap R X.S.functionField (algebraMap k R c))
    rw [← Resolve.pull_scalar a c]
    exact congrArg a.pull (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _).symm
  let w := fun i => algebraMap R S (Sum.elim t v i)
  have hw (j : maximalIdeal R) : w (.inl j) ∈ maximalIdeal S := by
    exact fun h => j.property ((isUnit_map_iff (a.f.stalkMap E.val).hom _).mp h)
  apply exceptional_span hd' hν hm w hw hbd hf he
  intro i
  obtain ⟨z,hz⟩ := hs i
  rw [Function.comp_apply,← hz]
  exact span_map_generators (k := k) (S := S) (F := Y.F) _ hV z

end BCHM.Bounded.Assembly
end

/-! # Fixed divisors detected by a pole of the trace

If all separating ratios are regular at a valuation, a function with a
pole must have a pole in at least one of its Frobenius coefficients.
This argument works without constructing the normalized image of the
absolute anticanonical series.
-/
@[expose] public noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory Filter Stacks.HProjective
universe u
namespace BCHM.Bounded.Assembly
set_option maxHeartbeats 900000
open Invariant
attribute [local instance] Variety.scalars
variable {k F : Type u} [Field k] [Field F] {X : Variety k}
    {p d q m r : ℕ} {K P : Divisor X}

open Powers in
private theorem complement {w : Fin d → F} {T : F →+ F} (hT : Coordinate w q T)
    (hq : 0 < q) (i j : Fin d → Fin q) :
    T (monomial w (fun l => q-1-(i l).val) * monomial w (fun l => (j l).val)) =
      if i = j then 1 else 0 := by
  let a := fun l => q-1-(i l).val + (j l).val
  have he : monomial w (fun l => q-1-(i l).val) * monomial w (fun l => (j l).val) =
      monomial w a := by simp only [a,monomial,pow_add,Finset.prod_mul_distrib]
  rw [he]
  split
  · rename_i h
    have ha (l) : a l = q-1 := by unfold a; rw [h]; omega
    rw [hT.2 a (fun l => by rw [ha]; omega),if_pos ha]
  · rename_i h
    let m := fun l => a l / q
    let n := fun l => a l % q
    have hn (l) : n l < q := Nat.mod_lt _ hq
    have hmn : a = fun l => m l * q + n l := funext fun l => (Nat.div_add_mod' _ _).symm
    have hne : ¬∀ l, n l = q-1 := by
      intro ht
      apply h
      funext l
      apply Fin.ext
      have hm : m l = 0 := by
        by_contra! hm
        have hle : q ≤ m l * q := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hm)
        have h' := congrFun hmn l
        rw [ht] at h'
        unfold a at h'
        omega
      have h' := congrFun hmn l
      rw [ht,hm,zero_mul,zero_add] at h'
      unfold a at h'
      omega
    rw [congrArg (monomial w) hmn,monomial_split,hT.1,hT.2 n hn,if_neg hne,mul_zero]

theorem pole {t : Fin d → F} {T : F →+ F} (hT : Powers.Coordinate t q T)
    (hq : 0 < q) (hb : ∀ x : F, ∃ r : (Fin d → Fin q) → F,
      x = ∑ i, r i ^ q * ∏ l, t l ^ (i l).val)
    (A : Subring F) (ht : ∀ i, t i ∈ A) {g : F} (hg : g ∉ A) :
    ∃ a : Fin d → ℕ, (∀ i, a i < q) ∧ T (g*monomial t a) ∉ A := by
  obtain ⟨r,hr⟩ := hb g
  obtain ⟨i,hi⟩ : ∃ i, r i ∉ A := by
    by_contra! h
    exact hg (hr.symm ▸ A.sum_mem (fun i _ => A.mul_mem (A.pow_mem (h i) _)
      (A.prod_mem fun j _ => A.pow_mem (ht j) _)))
  let a := fun l => q-1-(i l).val
  refine ⟨a,fun l => by unfold a;omega,?_⟩
  have h : T (g*monomial t a) = r i := by
    rw [mul_comm,hr,Finset.mul_sum,map_sum,Finset.sum_eq_single i]
    · rw [mul_left_comm,hT.1]
      change r i * T (monomial t a * monomial t (fun l => (i l).val)) = _
      unfold a
      rw [complement hT hq i i,if_pos rfl,mul_one]
    · intro j _ hji
      rw [mul_left_comm,hT.1]
      change r j * T (monomial t a * monomial t (fun l => (j l).val)) = _
      unfold a
      rw [complement hT hq i j,if_neg (Ne.symm hji),mul_zero]
    · simp
  rwa [h]

theorem monomial_sections {t : Fin d → X.F} (hs : ∀ i, t i ∈ complete P 1)
    (hp : 0 ≤ P) {a : Fin d → ℕ} (ha : ∀ i, a i < q) :
    monomial t a ∈ complete P (d*(q-1)) := by
  have hm (s : Finset (Fin d)) : ∏ i ∈ s, t i ^ a i ∈ complete P (s.card*(q-1)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty,Finset.card_empty,zero_mul]
      exact (unroundedSectionTest _ _ _ _ one_ne_zero).mpr (fun Q _ => by simp [ord])
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul,add_comm]
      apply Separation.cmul _ ih
      have ht : t i ^ a i ∈ complete P (a i) := by
        rw [← GrowthBound.nsmul_complete]
        exact GrowthBound.power (hs i) _
      by_cases hn : t i ^ a i = 0
      · exact Or.inl hn
      apply (unroundedSectionTest _ _ _ _ hn).mpr
      intro Q _
      exact ((unroundedSectionTest _ _ _ _ hn).mp ht Q trivial).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (by have := ha i;omega)) (hp Q)))
  simpa only [monomial,Finset.card_univ,Fintype.card_fin] using hm Finset.univ

lemma absorb_pole (hP : 0 ≤ P) {x c g : X.F} (hr : 0 < r) (hq : 0 < q)
    (hx : Principal (P + r • K) x) (hc : c ≠ 0)
    (he : ∀ Q : Prime X, 0 ≤ (ord Q c : ℝ) + K Q + ((d+1:ℕ):ℝ) * P Q)
    (hg : g ∈ complete P m) (hm : m + (d+1) ≤ q*(d+1)) :
    c * (x^((d+1)*q) * g) ∈ complete (-K) (q*(((d+1)*r-1)+1)-1) := by
  by_cases hn : g = 0
  · exact Or.inl (by simp [hn])
  have hp := pow_ne_zero ((d+1)*q) hx.1
  apply (unroundedSectionTest _ _ _ _ (mul_ne_zero hc (mul_ne_zero hp hn))).mpr
  intro Q _
  have h := (unroundedSectionTest _ _ _ _ hn).mp hg Q trivial
  have hx' := hx.2 Q
  rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,ord] at hx'
  rw [Finsupp.neg_apply,ord,Scheme.ord_mul hc (mul_ne_zero hp hn),Scheme.ord_mul hp hn,
    Scheme.ord_pow,Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_natCast,← hx',
    Nat.sub_add_cancel (show 1 ≤ (d+1)*r from Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) hr)),
    Nat.cast_sub (show 1 ≤ q*((d+1)*r) from Nat.succ_le_of_lt (Nat.mul_pos hq (Nat.mul_pos (Nat.succ_pos _) hr))),Nat.cast_one,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_mul]
  have h' := mul_le_mul_of_nonneg_right
    (show (m:ℝ)+(d+1:ℕ) ≤ (q:ℝ)*(d+1:ℕ) by exact_mod_cast hm) (hP Q)
  unfold ord at *
  linarith only [h,h',he Q]

open BCHM.Comparison
variable [IsAlgClosed k] [CharP k p] {L : Type u} [Field L] {W : Variety L}
attribute [local instance] Variety.scalars

set_option maxHeartbeats 1200000 in
lemma pole_bound (hp : p.Prime) (hx : IsNormal X.S) (hw : IsNormal W.S)
    (τ : X.F ≃+* W.F) (E : Prime W) (U : ℝ)
    (D : Frame X d)
    (hsec : ∀ j, ∀ z ∈ complete (-D.K) j, z ≠ 0 → (j:ℝ)*U ≤ ord E (τ z))
    (hr : 0 < r) {x c g : X.F} (hP : 0 ≤ P) (hX : Principal (P + r • D.K) x)
    (hc : c ≠ 0) {t : Fin d → X.F} (hf : wedge X t = c • D.ω)
    (he : ∀ Q : Prime X, 0 ≤ (ord Q c : ℝ) + D.K Q + ((d+1:ℕ):ℝ) * P Q)
    (hs : ∀ i, t i ∈ complete P 1)
    (ht : ∀ i, 0 ≤ ord E (τ (t i))) (hb : PowerBasis t p)
    (hg : g ∈ complete P m) (hn : ord E (τ g) < 0) :
    1 ≤ U + ord E (τ c) + ((d+1:ℕ):ℝ)*((ord E (τ x):ℝ) - r*U) := by
  have := X.locallyFiniteType
  have : CharP X.F p := CharP.of_ringHom_of_ne_zero (algebraMap k X.F) p hp.ne_zero
  have := primeStalkDVR hw E
  obtain ⟨e,he',hm⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).eventually (eventually_gt_atTop m))).exists
  let q := p^e
  have hq : 0 < q := pow_pos hp.pos _
  obtain ⟨ξ,_,hξ,hξ'⟩ := Operator.closed_regular (X := X) (genericPoint X.S)
    (inferInstanceAs (IsRegularLocalRing X.F))
  obtain ⟨T,hT⟩ := BB.rationalOperator hp D e he' ξ hξ hξ'
  have ht' := Operator.extraction D T hT hq t c⁻¹ (by rw [hf,inv_smul_smul₀ hc])
  let R := W.S.presheaf.stalk E.val
  let A : Subring X.F := (algebraMap R W.S.functionField).range.comap τ.toRingHom
  have hA (z) : z ∈ A ↔ 0 ≤ ord E (τ z) := Scheme.exists_algebraMap_eq_iff_ord_nonneg _
  have hα' : ∀ y : X.F, ∃ b : (Fin d → Fin q) → X.F,
      y = ∑ i, b i ^ q * ∏ j, t j ^ (i j).val := by
    let w := fun i : Fin d → Fin q => monomial t (fun j => (i j).val)
    haveI : Fact p.Prime := ⟨hp⟩
    refine Powers.span hp t hb e _ ⟨0,by simp [zero_pow hq.ne']⟩ ?_ ?_
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨a+b,by simp [q,add_pow_char_pow,add_mul,Finset.sum_add_distrib]⟩
    intro y a ha
    let i := fun j => (⟨a j,ha j⟩ : Fin q)
    refine ⟨fun x => if x = i then y else 0,?_⟩
    simp [q,ite_pow,ite_mul,zero_pow hq.ne',monomial,i]
  obtain ⟨a,ha,hneg⟩ := pole ht' hq hα' A (fun i => (hA _).mpr (ht _))
    (fun h => hn.not_ge ((hA g).mp h))
  let z := T ((c⁻¹)^(q-1)*(g*monomial t a))
  have hneg' : ord E (τ z) < 0 := lt_of_not_ge (fun he => hneg ((hA z).mpr he))
  have hz : z ≠ 0 := fun h => hneg'.ne (by simp [h,ord])
  let l := d+1
  have hn' : m + d*(q-1) + l ≤ q*l := by
    have h' : m < q := hm
    have h : d*(q-1)+d = q*d := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hq,mul_comm]
    unfold l
    rw [Nat.mul_succ q d]
    omega
  have hin := absorb_pole hP hr hq hX hc he (Separation.cmul hg (monomial_sections hs hP ha)) hn'
  have hK : IntegralDiv D.K := by
    intro Q
    obtain ⟨n,hn,_⟩ := D.coeff Q
    exact ⟨n,hn⟩
  have hout := absoluteTraceAtPrimes D.K hK q hq hx T hT.1 (fun Q f h => by
    have := primeStalkDVR hx Q
    exact (Operator.pairing hx hp D e he' T hT Q.val inferInstance f h).1)
    (l*r-1) (Set.mem_image_of_mem T hin)
  have heq : T (c*(x^(l*q)*(g*monomial t a))) = c*x^l*z := by
    unfold z
    rw [← hT.1,mul_pow,← pow_mul]
    have h' : c^q * (c⁻¹)^(q-1) = c := by
      rw [inv_pow]
      nth_rw 1 [← Nat.sub_add_cancel hq]
      rw [pow_succ',mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hc),mul_one]
    change T _ = T ((c ^ q * x ^ (l * q)) * ((c⁻¹) ^ (q-1) * (g*monomial t a)))
    congr 1
    conv_lhs => lhs; rw [← h']
    ring
  change T (c*(x^(l*q)*(g*monomial t a))) ∈ complete (-D.K) (l*r-1) at hout
  rw [heq] at hout
  have hxc := mul_ne_zero hc (pow_ne_zero l hX.1)
  have hle := hsec _ _ hout (mul_ne_zero hxc hz)
  rw [Nat.cast_sub (show 1 ≤ l*r from Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) hr)),Nat.cast_one,Nat.cast_mul,ord,
    map_mul, Scheme.ord_mul ((map_ne_zero_iff _ τ.injective).mpr hxc)
      ((map_ne_zero_iff _ τ.injective).mpr hz),map_mul,map_pow,
    Scheme.ord_mul ((map_ne_zero_iff _ τ.injective).mpr hc)
      (pow_ne_zero _ ((map_ne_zero_iff _ τ.injective).mpr hX.1)),Scheme.ord_pow,
    Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_natCast] at hle
  have hh : (Scheme.ord (τ z) E.val:ℝ) ≤ -1 := by
    exact_mod_cast (show ord E (τ z) ≤ -1 by omega)
  unfold l at hle
  unfold ord
  linarith only [hh,hle]

end BCHM.Bounded.Assembly
end

/-! # Uniform lower bounds from a determinant of separating ratios -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
set_option maxHeartbeats 900000
open BCHM.Comparison Session1
attribute [local instance] Variety.scalars
variable {k L : Type u} [Field k] [Field L] {X Y : Variety k} {W : Variety L}
  [IsAlgClosed k] {p d r : ℕ} {ε u : ℝ} {t : Fin d → X.F} {c : X.F}
  {E : Prime Y} {P : Prime W} {a : Modification Y X}
  {V : Divisor X} {M : Divisor W}

lemma det_order (D : Frame X d) {Q : Prime X} (hx : IsNormal X.S)
    (hc : c ≠ 0) (he : wedge X t = c • D.ω)
    (ht : ∀ i, 0 ≤ (ord Q (t i):ℝ) + u) :
    -1 ≤ (ord Q c:ℝ) + D.K Q + d*u ∧
    (u < 1 → 0 ≤ (ord Q c:ℝ) + D.K Q) := by
  have := primeStalkDVR hx Q
  obtain ⟨m,hm,hl⟩ := D.coeff Q
  have h₁ := determinant_order_bound D.dim Q D.ω D.nz (-m) hl t _ hc he
  have h₂ : (∑ i, (ord Q (t i):ℝ)) ≤ 1 + (ord Q c:ℝ) + D.K Q := by
    rw [hm,← Int.cast_sum]
    rw [sub_neg_eq_add] at h₁
    exact_mod_cast h₁
  have h₃ := Finset.sum_nonneg (s := Finset.univ) (fun i _ => ht i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at h₃
  refine ⟨by linarith,fun hu => ?_⟩
  have hreg (i) : t i ∈ Set.range (algebraMap (X.S.presheaf.stalk Q.val) X.S.functionField) := by
    apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg (X := X.S) (x := Q.val) (t i)).mpr
    have h : (-1:ℤ) < ord Q (t i) := by
      exact_mod_cast (show (-1:ℝ) < ord Q (t i) by linarith [ht i])
    exact Int.add_one_le_iff.mpr h
  have hl' : -m ≤ ord Q c := hl.2 ⟨_,_,hreg,hc,he,rfl⟩
  rw [hm]
  exact_mod_cast (show 0 ≤ ord Q c + m by omega)

lemma det_effective (D : Frame X d) (hx : IsNormal X.S)
    (hc : c ≠ 0) (he : wedge X t = c • D.ω)
    (hv : IntegralDiv V) (hn : 0 ≤ V) (hs : ∀ i, t i ∈ complete V 1) :
    ∀ Q : Prime X, 0 ≤ (ord Q c:ℝ) + D.K Q + ((d+1:ℕ):ℝ) * V Q := by
  intro Q
  have ht (i) : 0 ≤ (ord Q (t i):ℝ) + V Q := by
    by_cases hi : t i = 0
    · simpa [hi,ord] using hn Q
    simpa using (unroundedSectionTest _ _ _ _ hi).mp (hs i) Q trivial
  obtain ⟨h₁,h₂⟩ := det_order D hx hc he ht
  rcases lt_or_ge (V Q) 1 with h|h
  · exact add_nonneg (h₂ h) (mul_nonneg (Nat.cast_nonneg _) (hn Q))
  push_cast
  linarith

lemma det_exceptional (D : Frame X d) (A : Frame Y d)
    (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hpu : PushesTo a A.K D.K)
    (hc : c ≠ 0) (ht : wedge Y (a.pull ∘ t) = a.pull c • A.ω)
    (hv : QCartier V) (hn : 0 ≤ V) (hs : ∀ i, t i ∈ complete V 1)
    (hz : PullbackCoeff a V E 0)
    (hk : QCartier D.K) (hd : PullbackCoeff a D.K E u)
    (hne : u ≠ A.K E) :
    1 ≤ (ord E (a.pull c):ℝ) + A.K E := by
  have hne' : Order.coheight (a.f E.val) ≠ 1 := by
    intro h
    let Q : Prime X := ⟨_,h⟩
    exact hne ((coeffSource hx hy (qCartierReal hk) hd Q rfl).trans (hpu Q E rfl).symm)
  have hh : 2 ≤ Order.coheight (a.f E.val) := by
    have hlt : a.f E.val < genericPoint X.S := by
      refine ⟨Scheme.le_iff_specializes.mpr (genericPoint_specializes _),fun h => ?_⟩
      exact notGeneric a hy E ((Scheme.le_iff_specializes.mp h).antisymm
        (genericPoint_specializes _)).eq
    have h₀ : 1 ≤ Order.coheight (a.f E.val) :=
      le_trans le_add_self (Order.coheight_add_one_le hlt)
    exact (ENat.add_one_le_iff (by decide : (1:ℕ∞) ≠ ⊤)).mpr (lt_of_le_of_ne h₀ hne'.symm)
  obtain ⟨m,hm,hl⟩ := A.coeff E
  have h := exceptional_order a E hy D.dim A.dim A.nz hl hh t
    (fun i => zero_place_regular hx hy hz hn hv (hs i))
    ((map_ne_zero_iff _ a.pull.injective).mpr hc) ht
  rw [hm]
  exact_mod_cast (show (1:ℤ) ≤ ord E (a.pull c) + m by omega)

lemma SamePlace.lift [Algebra L X.F] {τ : X.F ≃ₐ[L] W.F}
    (H : SamePlace a E τ P) (hx : IsNormal X.S) (hy : IsNormal Y.S) (hw : IsNormal W.S)
    (D : Frame X d) (hm : AbsoluteFrame τ D.ω M) (he : wedge X t = c • D.ω) :
    ∃ A : Frame Y d, PushesTo a A.K D.K ∧ A.K E = M P ∧
      wedge Y (a.pull ∘ t) = a.pull c • A.ω := by
  obtain ⟨hd,ν,hν,hf,hcomp⟩ := a.liftFrame hx hy D.dim D.ω D.nz
  obtain ⟨N,hn⟩ := canonicalFromFrame hy hd ν hν
  have hpu : PushesTo a N D.K := by
    intro Q E' he
    obtain ⟨m,hm₀,hs⟩ := hn E'
    obtain ⟨r,hr,ht⟩ := D.coeff Q
    rw [hcomp E' Q he] at hs
    rw [hm₀,hr,neg_inj.mp (hs.unique ht)]
  exact ⟨⟨hd,ν,hν,N,hn⟩,hpu,H.frame hx hy hw D N ⟨d,hd,ν,hν,hn⟩ hpu hm,hf _ _ he⟩

end BCHM.Bounded.Assembly
end

/-! # Cost of a restricted fixed component and of a discrepancy prime -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
set_option maxHeartbeats 900000
open BCHM.Comparison Session1
attribute [local instance] Variety.scalars
variable {k L : Type u} [Field k] [Field L] {X Y : Variety k} {W : Variety L}
  [IsAlgClosed k] {p d r : ℕ} {ε u : ℝ} {t : Fin d → X.F} {c x : X.F}
  {E : Prime Y} {P : Prime W} {a : Modification Y X}
  {K V : Divisor X} {M : Divisor W}

lemma qcartier_member (hk : QCartier K) (hx : Principal (V + r • K) x) : QCartier V := by
  obtain ⟨m,hm,hmc⟩ := hk
  have hc : Cartier (V + r • K) := fun _ => ⟨⊤,x,trivial,hx.1,fun Q _ => hx.2 Q⟩
  refine ⟨m,hm,?_⟩
  have h := Generation.cartier_sub (Generation.cartier_nat hc m) (Generation.cartier_nat hmc r)
  rwa [smul_add,smul_comm r m,add_sub_cancel_right] at h

lemma fixed_negative [Algebra L X.F] {τ : X.F ≃ₐ[L] W.F}
    (h : Fano K d ε) (hw : IsNormal W.S) (hu : Displays τ K P u)
    (hx : Principal (V + r • K) x)
    (hpos : 0 < (ord P (τ x):ℝ) - r*u) :
    ∃ (m : ℕ) (g : X.F), g ∈ complete V m ∧ ord P (τ g) < 0 := by
  obtain ⟨m,hm,hf⟩ := free_Fano h
  have hf' := hf.nsmul r
  rw [← mul_smul,Nat.mul_comm] at hf'
  obtain ⟨y,hy,hy₀,hy'⟩ := hu.attained h.1 h.2.2.2.2.1 hw hf'
  refine ⟨m,y/x^m,?_,?_⟩
  · refine (unroundedSectionTest _ _ _ _ (div_ne_zero hy₀ (pow_ne_zero _ hx.1))).mpr fun Q _ => ?_
    have h₁ := (unroundedSectionTest _ _ _ _ hy₀).mp hy Q trivial
    have h₂ := hx.2 Q
    rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul] at h₂
    rw [Finsupp.neg_apply,Nat.cast_mul] at h₁
    rw [ord,Scheme.ord_div _ hy₀ (pow_ne_zero _ hx.1),Scheme.ord_pow,
      Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    unfold ord at *
    linarith only [h₁,congrArg ((m:ℝ)*·) h₂]
  rw [map_div₀,map_pow,ord,Scheme.ord_div _ ((map_ne_zero_iff _ τ.injective).mpr hy₀)
    (pow_ne_zero _ ((map_ne_zero_iff _ τ.injective).mpr hx.1)),Scheme.ord_pow]
  apply Int.cast_lt (R := ℝ) |>.mp
  push_cast
  rw [Nat.cast_mul] at hy'
  unfold ord at *
  linarith only [hy',mul_pos (Nat.cast_pos.mpr hm) hpos]

lemma pull_member {v : ℝ} (hv : PullbackCoeff a K E v)
    (hx : Principal (V + r • K) x) :
    PullbackCoeff a V E ((ord E (a.pull x):ℝ)-r*v) := by
  have h := coeffLinear (coeffPrincipal (a := a) (E := E) hx) hv (-(r:ℝ))
  rwa [neg_smul,Nat.cast_smul_eq_nsmul,← sub_eq_add_neg,add_sub_cancel_right,
    neg_mul,← sub_eq_add_neg] at h

variable [CharP k p] [Algebra L X.F] {τ : X.F ≃ₐ[L] W.F}

set_option maxHeartbeats 1600000 in
theorem lower (hp : p.Prime) (D : Frame X d) (h : Fano D.K d ε) (hr : 0 < r)
    (hw : IsNormal W.S) (hm : AbsoluteFrame τ D.ω M)
    (hc : c ≠ 0) (he : wedge X t = c • D.ω)
    (hb : PowerBasis t p) (hx : Principal (V + r • D.K) x)
    (hn : 0 ≤ V) (hs : ∀ i, t i ∈ complete V 1)
    (hu : Displays τ D.K P u) (hd : ε ≤ 1 + M P - u)
    (v : ℝ) (hv : v = (ord P (τ x):ℝ)-r*u) (hv₀ : 0 ≤ v) :
    0 ≤ (ord P (τ c):ℝ) + M P + ((d+2:ℕ):ℝ)*v ∧ (u ≠ M P ∨ v ≠ 0 →
    min ε 1 ≤ (ord P (τ c):ℝ) + M P + ((d+2:ℕ):ℝ)*v) := by
  have hk := h.2.2.2.2.1
  have ht (i) : 0 ≤ (ord P (τ (t i)):ℝ) + v := by
    by_cases h₀ : t i = 0
    · simpa [h₀,ord] using hv₀
    have h₁ : t i*x ∈ complete (-D.K) r := by
      refine (unroundedSectionTest _ _ _ _ (mul_ne_zero h₀ hx.1)).mpr fun Q _ => ?_
      have h₂ := (unroundedSectionTest _ _ _ _ h₀).mp (hs i) Q trivial
      have h₃ := hx.2 Q
      rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul] at h₃
      rw [Finsupp.neg_apply,ord,Scheme.ord_mul h₀ hx.1,Int.cast_add]
      unfold ord at *
      rw [Nat.cast_one,one_mul] at h₂
      linarith only [h₂,h₃]
    have h₂ := hu.section h.1 hk hw _ _ h₁ (mul_ne_zero h₀ hx.1)
    rw [ord,map_mul,Scheme.ord_mul ((map_ne_zero_iff _ τ.injective).mpr h₀)
      ((map_ne_zero_iff _ τ.injective).mpr hx.1),Int.cast_add] at h₂
    unfold ord at *
    linarith
  obtain ⟨Y,a,E,hy,⟨B⟩,hu'⟩ := hu
  obtain ⟨A,hpu,ha,ha'⟩ := B.lift h.1 hy hw D hm he
  obtain ⟨h₁,h₂⟩ := det_order (Q := E) (u := v) A hy ((map_ne_zero_iff _ a.pull.injective).mpr hc)
    ha' (fun i => by rw [Function.comp_apply,← B.order hy hw];exact ht i)
  rw [ha,← B.order hy hw] at h₁ h₂
  push_cast
  by_cases hv' : v < 1
  case neg =>
    have h₃ := le_of_not_gt hv'
    exact ⟨by linarith,fun _ => (min_le_right _ _).trans (by linarith)⟩
  refine ⟨add_nonneg (h₂ hv') (mul_nonneg (by positivity) hv₀),fun hne => ?_⟩
  by_cases h₀ : v = 0
  · have h' := pull_member hu' hx
    rw [← B.order hy hw,← hv,h₀] at h'
    have h₃ := det_exceptional D A h.1 hy hpu hc ha' (qcartier_member hk hx) hn hs h' hk hu'
      (by rw [ha];exact hne.resolve_right (not_not.mpr h₀))
    rw [← B.order hy hw,ha] at h₃
    exact (min_le_right _ _).trans (by simpa [h₀] using h₃)
  have hu : Displays τ D.K P u := ⟨Y,a,E,hy,⟨B⟩,hu'⟩
  obtain ⟨m,g,hg,hg'⟩ := fixed_negative h hw hu hx (by rw [← hv]; exact lt_of_le_of_ne hv₀ (Ne.symm h₀))
  have hi : IntegralDiv V := by
    intro Q
    obtain ⟨b,hb',_⟩ := D.coeff Q
    have h' := hx.2 Q
    rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,hb'] at h'
    exact ⟨ord Q x - (r:ℤ)*b,by push_cast;linarith⟩
  have ht' (i) : 0 ≤ ord P (τ (t i)) := by
    have h' : (-1:ℤ) < ord P (τ (t i)) := by
      exact_mod_cast (show (-1:ℝ) < ord P (τ (t i)) by linarith [ht i])
    omega
  have h₃ := pole_bound hp h.1 hw τ.toRingEquiv P u D (hu.section h.1 hk hw) hr hn hx hc he
    (det_effective D h.1 hc he hi hn hs) hs ht' hb hg hg'
  change 1 ≤ u + (ord P (τ c):ℝ) + ((d+1:ℕ):ℝ)*((ord P (τ x):ℝ)-r*u) at h₃
  rw [← hv] at h₃
  push_cast at h₃
  exact (min_le_left _ _).trans (by linarith only [h₃,hd,hv₀])

end BCHM.Bounded.Assembly
end
