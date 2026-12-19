module

public import BCHM.Session2.FoundationsLift
public import BCHM.Session1.Cover
public import BCHM.Session1.EffectiveDegree
public import BCHM.Session1.DominateRestriction
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.GenericFibrePoint
import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree
import Mathlib.Tactic.Linarith

/-! Uniform lifts of curves over a dense open of each irreducible subset.
Use the closed point construction of FoundationsLift and MovMulti, taking
the normalization so that orders of rational sections control degrees. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session1
variable {k : Type u} [Field k] {X Y W Z U : Variety k} {g : Y.S ⟶ X.S}
  {π : X.S ⟶ U.S}
/-- The closure of a point of a variety, with its reduced structure. -/
private theorem point_closure (x : W.S) : ∃ (R : Variety k) (j : R.S ⟶ W.S),
    ProjectiveOver j ∧ IsClosedImmersion j ∧ Set.range j = closure {x} := by
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set W.S))
  let i := I.subschemeι
  have e : Set.range i = closure {x} := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have : IrreducibleSpace I.subscheme := Scheme.IdealSheafData.irreducibleSpace_subscheme _ _
    (e.symm ▸ isIrreducible_singleton.closure)
  have : AlgebraicGeometry.IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian i
  have hi := Resolution.finiteProjective (X := W) i
  let R : Variety k := ⟨I.subscheme, i ≫ W.toSpec, Resolution.quasiProjective_comp i hi⟩
  exact ⟨R,i,⟨hi,rfl⟩,inferInstance,e⟩


open Scheme.IdealSheafData in
private theorem closed_factor (j : Z.S ⟶ X.S) [IsClosedImmersion j]
    (hs : Set.range g ⊆ Set.range j) : ∃ q : Y.S ⟶ Z.S, q ≫ j = g := by
  have he : j.ker ≤ g.ker := by
    rw [← map_bot g,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,map_vanishingIdeal,
      ← le_support_iff_le_vanishingIdeal,Closeds.closure_le,Closeds.coe_top,Set.image_univ]
    exact hs.trans j.range_subset_ker_support
  exact ⟨_,IsClosedImmersion.lift_fac j g he⟩

private theorem comp_projective {f : W.S ⟶ Y.S} (hf : ProjectiveOver f)
    (hg : ProjectiveOver g) : ProjectiveOver (f ≫ g) :=
  ⟨IsProjectiveMorphism.comp hf.1 hg.1,by rw [Category.assoc,hg.2,hf.2]⟩

private theorem cover_image (hp : ProjectiveOver g) (C : Curve X)
    (hc : Set.range C.f ⊆ Set.range g) :
    ∃ (A : Curve Y) (b : A.T.S ⟶ C.T.S),
      Function.Surjective b ∧ b ≫ C.f = A.f ≫ g := by
  have := isProper_of_isProjectiveMorphism g hp.1
  obtain ⟨Z,j,hj,hj',he⟩ := point_closure (g (genericPoint Y.S))
  have hZ : Set.range j = Set.range g := by
    rw [he]
    exact Set.Subset.antisymm (closure_minimal (Set.singleton_subset_iff.mpr
      (Set.mem_range_self _)) g.isClosedMap.isClosed_range) (by
      rintro _ ⟨y,rfl⟩
      exact specializes_iff_mem_closure.mp ((genericPoint_specializes y).map g.continuous))
  obtain ⟨q,hq⟩ := closed_factor j hZ.ge
  have hqp : ProjectiveOver q := ⟨IsProjectiveMorphism.of_comp q j
    (by rw [hq]; exact hp.1),by rw [← hj.2,← Category.assoc,hq,hp.2]⟩
  have hqs : Function.Surjective q := by
    intro z
    obtain ⟨y,hy⟩ := hZ.le (Set.mem_range_self z)
    rw [← hq,Scheme.Hom.comp_apply] at hy
    exact ⟨y,j.isClosedEmbedding.injective hy⟩
  obtain ⟨r,hr⟩ := closed_factor (Y := C.T) j (hc.trans hZ.ge)
  let B : Curve Z := ⟨C.T,C.normal,C.dim,C.proper,r,by
    rw [← hj.2,← Category.assoc,hr,C.overK],by
      obtain ⟨x,y,h⟩ := C.nonconstant
      exact ⟨x,y,fun e => h (by rw [← hr,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,e])⟩⟩
  obtain ⟨A,b,_,hs,hb⟩ := BCHM.Foundations.coverLift q hqp hqs B
  change b ≫ r = A.f ≫ q at hb
  exact ⟨A,b,hs,by rw [← hr,← hq,← Category.assoc,← Category.assoc,hb]⟩

/-- The normalization of the closure of a closed point in the fibre over x
has exactly one point over x. -/
private theorem multisection (hp : ProjectiveOver g) (x : X.S) (hx : x ∈ Set.range g) :
    ∃ (W : Variety k) (j : W.S ⟶ Y.S), ProjectiveOver j ∧ IsNormal W.S ∧
      (j ≫ g) (genericPoint W.S) = x ∧
      ∀ z : W.S, (j ≫ g) z = x → z = genericPoint W.S := by
  have := isProper_of_isProjectiveMorphism g hp.1
  have hne : Nonempty (g.fiber x) := by
    obtain ⟨y,hy⟩ := hx
    obtain ⟨z,_⟩ := show y ∈ Set.range (g.fiberι x) from
      (g.range_fiberι x).symm ▸ (show y ∈ g ⁻¹' {x} from hy)
    exact ⟨z⟩
  obtain ⟨a,_,hc⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty (α := g.fiber x)) isClosed_univ.isLocallyClosed
  let w := g.fiberι x a
  have hw : g w = x := (g.fiberHomeo x a).property
  obtain ⟨R,i,hi,hi',he⟩ := point_closure w
  obtain ⟨W,ν,hn,hν⟩ := Resolution.normalization R
  let j := ν.f ≫ i
  have hj : j (genericPoint W.S) = w := by
    obtain ⟨r,hr⟩ := show w ∈ Set.range i from he.ge (subset_closure (Set.mem_singleton w))
    obtain ⟨z,hz⟩ := Resolution.surjective ν r
    have h₁ : j (genericPoint W.S) ⤳ w := by
      rw [← hr,← hz]
      exact (genericPoint_specializes z).map j.continuous
    have h₂ : w ⤳ j (genericPoint W.S) :=
      specializes_iff_mem_closure.mpr (he.le (Set.mem_range_self _))
    exact (h₁.antisymm h₂).eq
  refine ⟨W,j,comp_projective ν.projective hi,hn,by rw [Scheme.Hom.comp_apply,hj,hw],?_⟩
  intro z hz
  obtain ⟨b,hb⟩ := show j z ∈ Set.range (g.fiberι x) from
    (g.range_fiberι x).symm ▸ (show j z ∈ g ⁻¹' {x} from hz)
  have hs : a ⤳ b := by
    rw [← (g.fiberι x).isEmbedding.isInducing.specializes_iff,hb]
    exact specializes_iff_mem_closure.mpr (he.le (Set.mem_range_self _))
  have hba : b = a := hs.mem_closed (mem_closedPoints_iff.mp hc) (Set.mem_singleton _)
  rw [hba] at hb
  exact (eq_of_specializes_of_base_eq_of_isIntegralHom ν.f (genericPoint_specializes z)
    (i.isClosedEmbedding.injective (hj.trans hb))).symm

variable [alg : IsAlgClosed k]
include alg

omit alg in
theorem cover_field_hom (C E : Curve X) (g : C.T.S ⟶ E.T.S)
    (hg : g ≫ E.f = C.f) :
    ∃ e : E.T.F →+* C.T.F, C.T.S.fromSpecStalk (genericPoint C.T.S) ≫ g =
      Spec.map (CommRingCat.ofHom e) ≫ E.T.S.fromSpecStalk (genericPoint E.T.S) := by
  have := isProper_of_isProjectiveMorphism C.T.toSpec C.proper
  have := isProper_of_isProjectiveMorphism E.T.toSpec E.proper
  have : IsCurve k C.T.toSpec := (isCurve_iff _ _).mpr ⟨IsVariety.mk, C.dim⟩
  have : IsCurve k E.T.toSpec := (isCurve_iff _ _).mpr ⟨IsVariety.mk, E.dim⟩
  have hnc : ¬∃ y, ∀ x, g.base x = y := by
    rintro ⟨y,hy⟩
    obtain ⟨x,z,h⟩ := C.nonconstant
    rw [← hg, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
    exact h (congrArg E.f ((hy x).trans (hy z).symm))
  have aux (x : C.T.S) (y : E.T.S) (eq : g x = y) :
      ∃ e : E.T.S.presheaf.stalk y →+* C.T.S.presheaf.stalk x,
      C.T.S.fromSpecStalk x ≫ g =
        Spec.map (CommRingCat.ofHom e) ≫ E.T.S.fromSpecStalk y := by
    subst y
    exact ⟨(g.stalkMap x).hom,(Scheme.SpecMap_stalkMap_fromSpecStalk g).symm⟩
  exact aux _ _ (map_genericPoint_of_not_constant k C.T.toSpec E.T.toSpec g hnc)

theorem cover_degree (hn : IsNormal X.S) (C C' : Curve X) (g : C'.T.S ⟶ C.T.S)
    (hg : g ≫ C.f = C'.f) (d : ℕ) (e : C.T.F →+* C'.T.F)
    (he : C'.T.S.fromSpecStalk (genericPoint C'.T.S) ≫ g =
      Spec.map (CommRingCat.ofHom e) ≫ C.T.S.fromSpecStalk (genericPoint C.T.S))
    (hd : letI := e.toAlgebra; Module.finrank C.T.F C'.T.F = d)
    (D : Divisor X) (hD : RCartier D) : degree C' D = (d : ℝ) * degree C D := by
  obtain ⟨n,c,A,hA,hD'⟩ := hD
  choose B hB using fun i => restrictCartier_exists hn C.f (hA i)
  choose E hE using fun i => restrictCartier_exists hn C'.f (hA i)
  have h : RCartier D := ⟨n,c,A,hA,hD'⟩
  have hr : Restricts C.f D (∑ i, c i • B i) := ⟨n,c,A,B,hB,hD',rfl⟩
  have hr' : Restricts C'.f D (∑ i, c i • E i) := ⟨n,c,A,E,hE,hD',rfl⟩
  rw [degree_value hn C hr, degree_value hn C' hr', map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h' : RestrictsCartier (g ≫ C.f) (A i) (E i) := by rw [hg]; exact hE i
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    total_cover C C' g hg d e he hd (B i) (E i) (restrictCartierThrough hn (hB i) h'),
    mul_left_comm]


private def compose_curve (A : Curve Y) (hp : ProjectiveOver g)
    (hn : ∃ x y, g (A.f x) ≠ g (A.f y)) : Curve X :=
  ⟨A.T,A.normal,A.dim,A.proper,A.f ≫ g,by rw [Category.assoc,hp.2,A.overK],hn⟩

private theorem composed_degree (hx : IsNormal X.S) (hy : IsNormal Y.S) (A : Curve Y)
    (hp : ProjectiveOver g) (hn : ∃ x y, g (A.f x) ≠ g (A.f y))
    {D : Divisor X} {B : Divisor Y} (hr : Restricts g D B) :
    degree A B = degree (compose_curve A hp hn) D := by
  obtain ⟨n,c,L,M,hLM,rfl,rfl⟩ := hr
  choose R hR using fun i => restrictCartier_exists hx (A.f ≫ g) (hLM i).1
  have h1 : Restricts A.f (∑ i, c i • M i) (∑ i, c i • R i) :=
    ⟨n,c,M,R,fun i => restrictCartierThrough hx (hLM i) (hR i),rfl,rfl⟩
  have h2 : Restricts (compose_curve A hp hn).f (∑ i, c i • L i) (∑ i, c i • R i) :=
    ⟨n,c,L,R,hR,rfl,rfl⟩
  rw [degree_value hy _ h1, degree_value hx _ h2]
  rfl

private theorem curve_majorant (hw : IsNormal W.S) (A : Curve W) {D H : Divisor W}
    (hd : Cartier D) (hh : Cartier H) (hle : H ≤ D)
    (hA : A.f (genericPoint A.T.S) ∉ support (D-H)) :
    degree A H ≤ degree A D := by
  obtain ⟨J,hJ⟩ := restrictCartier_exists hw A.f hd
  obtain ⟨L,hL⟩ := restrictCartier_exists hw A.f hh
  have hr : Restricts A.f (D-H) (J-L) :=
    ⟨1,fun _ => 1,fun _ => D-H,fun _ => J-L,
      fun _ => by simpa only [sub_eq_add_neg] using restrict_add hJ (restrict_neg hL),
      by simp,by simp⟩
  have h := effective_degree hw A (realSub (realCartier hd) (realCartier hh))
    (sub_nonneg.mpr hle) hA
  rw [degree_value hw _ hr,map_sub,← degree_cartier hw A hJ,← degree_cartier hw A hL] at h
  exact sub_nonneg.mp h

private theorem cartier_as_restriction {D : Divisor X} {H : Divisor Y}
    (h : RestrictsCartier g D H) : Restricts g D H :=
  ⟨1,fun _ => 1,fun _ => D,fun _ => H,fun _ => h,by simp,by simp⟩

/-- A scalar multiple of the class of one parametrized curve lifts with a
specified bound on the upstairs degree. -/
def BoundedLift (π : X.S ⟶ U.S) (g : Y.S ⟶ X.S) (H : Divisor X) (L : Divisor Y)
    (C : Curve X) (M : ℝ) : Prop :=
  ∃ (B : Curve Y) (d : ℝ), B.Vertical (g ≫ π) ∧ 0 < d ∧
    degree B L ≤ M * (d * degree C H) ∧
    ∀ D G, Restricts g D G → degree B G = d * degree C D

private theorem onto_lift (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hw : IsNormal W.S) (hp : ProjectiveOver g) {j : W.S ⟶ Y.S} (hj : ProjectiveOver j)
    {H : Divisor X} {L : Divisor Y} (hH : AmpleCartier π H)
    {D : Divisor X} {K G : Divisor W} (hk : RestrictsCartier j L K)
    (hd : RestrictsCartier (j ≫ g) D G) (hle : K ≤ G)
    {M : ℝ} (hM : ∀ C : Curve X, C.Vertical π → |degree C D| ≤ M * degree C H)
    (C : Curve X) (hv : C.Vertical π) (hC : Set.range C.f ⊆ Set.range (j ≫ g))
    (ho : C.f (genericPoint C.T.S) ∉ (j ≫ g) '' support (G-K)) :
    BoundedLift π g H L C M := by
  obtain ⟨A,b,hb,he⟩ := cover_image (comp_projective hj hp) C hC
  obtain ⟨x,y,hxy⟩ := C.nonconstant
  obtain ⟨u,rfl⟩ := hb x
  obtain ⟨v,rfl⟩ := hb y
  change (b ≫ C.f) u ≠ (b ≫ C.f) v at hxy
  rw [he] at hxy
  have hne : j (A.f u) ≠ j (A.f v) := fun e => hxy (congrArg g e)
  let B := compose_curve A hj ⟨u,v,hne⟩
  let R := compose_curve B hp ⟨u,v,hxy⟩
  have he' : b ≫ C.f = R.f := by
    change b ≫ C.f = A.f ≫ j ≫ g at he
    change b ≫ C.f = (A.f ≫ j) ≫ g
    rwa [Category.assoc]
  have hv' : R.Vertical π := by
    intro x y
    rw [← he']
    exact hv (b x) (b y)
  have hgen : b (genericPoint A.T.S) = genericPoint C.T.S := by
    obtain ⟨z,hz⟩ := hb (genericPoint C.T.S)
    have hs := (genericPoint_specializes z).map b.continuous
    rw [hz] at hs
    exact (hs.antisymm (genericPoint_specializes _)).eq
  have hs : A.f (genericPoint A.T.S) ∉ support (G-K) := by
    intro h
    exact ho ⟨_,h,by rw [← Scheme.Hom.comp_apply,← he,Scheme.Hom.comp_apply,hgen]⟩
  obtain ⟨e,he₀⟩ := cover_field_hom R C b he'
  let := e.toAlgebra
  let d : ℕ := Module.finrank C.T.F R.T.F
  have hdeg := cover_degree hx C R b he' d e he₀ rfl
  have hdH := hdeg H (realCartier hH.1)
  have hpos : 0 < (d : ℝ) := by
    have hpos := ample_degree hx hH hv'
    rw [hdH] at hpos
    exact pos_of_mul_pos_left hpos (ample_degree hx hH hv).le
  refine ⟨B,d,hv',hpos,?_,fun D' G' h => ?_⟩
  · have heK : degree A K = degree B L := composed_degree hy hw A hj _ (cartier_as_restriction hk)
    have heG : degree A G = degree R D := by
      let R' := compose_curve A (comp_projective hj hp) ⟨u,v,hxy⟩
      have ee : R' = R := by
        unfold R' R B compose_curve
        simp only [Category.assoc]
      rw [← ee]
      exact composed_degree hx hw A _ _ (cartier_as_restriction hd)
    rw [← heK,← hdH]
    exact (curve_majorant hw A hd.2.1 hk.2.1 hle hs).trans
      (heG.le.trans ((le_abs_self _).trans (hM R hv')))
  · rw [composed_degree hx hy B hp (show ∃ x y, g (B.f x) ≠ g (B.f y) from ⟨u,v,hxy⟩) h]
    apply hdeg
    obtain ⟨n,c,F,J,hF,hD,_⟩ := h
    exact ⟨n,c,F,fun i => (hF i).1,hD⟩

private theorem lift_stratum (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hp : ProjectiveOver g) {H : Divisor X} (hH : AmpleCartier π H)
    {L : Divisor Y} (hl : Cartier L) (x : X.S) (hxg : x ∈ Set.range g) :
    ∃ (Z : Set X.S) (M : ℝ), IsClosed Z ∧ x ∉ Z ∧
      ∀ C : Curve X, C.Vertical π → C.f (genericPoint C.T.S) ∈ closure {x} →
        C.f (genericPoint C.T.S) ∉ Z → BoundedLift π g H L C M := by
  obtain ⟨W,j,hj,hw,hx',h⟩ := multisection hp x hxg
  let f := j ≫ g
  have hp' := comp_projective hj hp
  have : IsProper f := isProper_of_isProjectiveMorphism f hp'.1
  have hi (P : Prime W) : f P.val ≠ f (genericPoint W.S) := by
    intro e
    have he := h P.val (e.trans hx')
    have hm : IsMax (genericPoint W.S) := fun y _ =>
      Scheme.le_iff_specializes.mpr (genericPoint_specializes y)
    have h0 := P.property
    rw [he,Order.coheight_eq_zero.mpr hm] at h0
    exact zero_ne_one h0
  obtain ⟨K,hK⟩ := restrictCartier_exists hy j hl
  obtain ⟨D,G,hd,hle⟩ := dominate_restriction hx hw hi K
  obtain ⟨M,hM⟩ := bound_real hx hH (realCartier hd.1)
  have hZ : IsClosed (support (G-K)) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨f '' support (G-K),M,f.isClosedMap _ hZ,?_,fun C hv hc ho => ?_⟩
  · rintro ⟨z,hz,hfz⟩
    obtain ⟨P,_,he⟩ := Set.mem_iUnion₂.mp hz
    have hP : P.val ⤳ z := specializes_iff_mem_closure.mpr he
    have e : P.val = genericPoint W.S := by
      rw [h z hfz] at hP
      exact (hP.antisymm (genericPoint_specializes _)).eq
    exact hi P (congrArg f e)
  · apply onto_lift hx hy hw hp hj hH hK hd hle hM C hv _ ho
    have hx' : x ∈ Set.range f := ⟨_,hx'⟩
    have hs := closure_minimal (Set.singleton_subset_iff.mpr hx') f.isClosedMap.isClosed_range
    rintro _ ⟨z,rfl⟩
    exact ((genericPoint_specializes z).map C.f.continuous).mem_closed
      f.isClosedMap.isClosed_range (hs hc)

theorem bounded_lifts (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hp : ProjectiveOver g) {H : Divisor X} (hH : AmpleCartier π H)
    {L : Divisor Y} (hl : Cartier L) :
    ∃ M : ℝ, ∀ C : Curve X, C.Vertical π → Set.range C.f ⊆ Set.range g →
      BoundedLift π g H L C M := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  have : IsProper g := isProper_of_isProjectiveMorphism g hp.1
  have mono {C : Curve X} (hv : C.Vertical π) {M N : ℝ} (hle : M ≤ N)
      (h : BoundedLift π g H L C M) : BoundedLift π g H L C N := by
    obtain ⟨B,d,hB,hd,hb,hg⟩ := h
    exact ⟨B,d,hB,hd,hb.trans (mul_le_mul_of_nonneg_right hle
      (mul_pos hd (ample_degree hx hH hv)).le),hg⟩
  have aux (S : Closeds X.S) : (S : Set X.S) ⊆ Set.range g →
      ∃ M : ℝ, ∀ C : Curve X, C.Vertical π → C.f (genericPoint C.T.S) ∈ S →
        BoundedLift π g H L C M := by
    apply wellFounded_lt.induction S
    clear S
    intro S ih hsub
    rcases eq_or_ne S ⊥ with rfl | hne
    · exact ⟨0,fun C _ h => False.elim h⟩
    by_cases hv : IsPreirreducible (S : Set X.S)
    · have hr : IsIrreducible (S : Set X.S) := ⟨Closeds.coe_nonempty.mpr hne,hv⟩
      let x := hr.genericPoint
      have he : closure {x} = (S : Set X.S) := hr.closure_genericPoint S.isClosed
      have hxS : x ∈ (S : Set X.S) := by rw [← he]; exact subset_closure (Set.mem_singleton x)
      obtain ⟨Z,M,hZ,hxz,hm⟩ := lift_stratum hx hy hp hH hl x (hsub hxS)
      let T : Closeds X.S := ⟨Z,hZ⟩
      have ht : S ⊓ T < S := inf_lt_left.mpr (fun hs => hxz (hs hxS))
      obtain ⟨N,hn⟩ := ih _ ht (fun _ h => hsub h.1)
      refine ⟨max M N, fun C hv' hc => ?_⟩
      by_cases ho : C.f (genericPoint C.T.S) ∈ Z
      · exact mono hv' (le_max_right _ _) (hn _ hv' ⟨hc,ho⟩)
      exact mono hv' (le_max_left _ _) (hm _ hv' (by rw [he]; exact hc) ho)
    · simp only [isPreirreducible_iff_isClosed_union_isClosed,not_forall,not_or] at hv
      obtain ⟨U,V,hu,hv,hs,h₁,h₂⟩ := hv
      lift U to Closeds X.S using hu
      lift V to Closeds X.S using hv
      obtain ⟨M,hm⟩ := ih (S ⊓ U) (inf_lt_left.mpr h₁) (fun _ h => hsub h.1)
      obtain ⟨N,hn⟩ := ih (S ⊓ V) (inf_lt_left.mpr h₂) (fun _ h => hsub h.1)
      refine ⟨max M N,fun C hc hz => ?_⟩
      rcases hs hz with h | h
      · exact mono hc (le_max_left _ _) (hm _ hc ⟨hz,h⟩)
      exact mono hc (le_max_right _ _) (hn _ hc ⟨hz,h⟩)
  obtain ⟨M,hm⟩ := aux ⟨Set.range g,g.isClosedMap.isClosed_range⟩ Set.Subset.rfl
  exact ⟨M,fun C hc he => hm C hc (he (Set.mem_range_self _))⟩

end BCHM.Session1
end