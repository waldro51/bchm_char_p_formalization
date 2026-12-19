module

public import BCHM.Intersection
public import BCHM.Session5.Incidence
public import BCHM.Session5.Member
public import BCHM.Session5.MatrixFamily
public import BCHM.Session5.MatrixUniform
public import BCHM.Session5.PicardJacobian
public import BCHM.Session1.HilbertSections
public import BCHM.Session5.Constants
public import BCHM.Session5.Avoid
public import BCHM.Session5.MovDegrees
public import BCHM.Session5.MovStrict
public import BCHM.Session5.DimCurve
public import BCHM.Session5.Completion
public import BCHM.Session5.RationalRestrictions
public import BCHM.Session5.FamilyTrivial
public import BCHM.Session5.Surface
public import BCHM.Session5.Mixed
public import BCHM.Session5.GraphOpen
public import BCHM.Session5.Countable
public import BCHM.Session5.CutFibre
public import BCHM.Session5.ParameterLift
public import BCHM.Session5.GraphCurve
public import BCHM.Session5.SpreadOpen
public import BCHM.Session5.DesSlicing
public import BCHM.Session5.TrivialImage
public import BCHM.Session1.ProjectiveAmple
import BCHM.Session1.BBVeryAmple
import BCHM.Session1.Restriction
import BCHM.Session1.BBRestriction
import BCHM.Session1.FrameRelations
import BCHM.Session1.CurveBounds
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve
import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree
import StacksFrontier.AlgebraicGeometry.Algebraization.CurveThroughPoints
import StacksFrontier.AlgebraicGeometry.Curves.NormalRegular
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
public import BCHM.Quotient
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import BCHM.NefReductionSteps
public import BCHM.Types.NefReduction

/-!
# Nef reduction and numerical torsion

The audited route to CTX 2.9 uses the null quotient in §22. Its graph here
is the reduced graph in the product. We use normalization for intersection
calculations, keeping the actual graph when testing quasi-finiteness.
The torsion statement combines the two uses of Kleiman and CDL in §20.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective Filter
open scoped Topology Classical
universe u

namespace BCHM.NR

open BCHM.NV Session1

variable {k : Type u} [Field k] {X Y W U Z : Variety k}
variable [alg : IsAlgClosed k] [unc : Uncountable k]
attribute [local instance] Variety.scalars

/-! ### Very general points, families and the identity sequence -/

include alg unc in
-- @proof nr:veryGeneral | 11100 | hard
/-- Countably many very general conditions hold simultaneously at a
closed point of every nonempty open of a variety over an uncountable
algebraically closed field. -/
theorem simultaneousGeneral (P : ℕ → X.S → Prop) (h : ∀ i, VeryGeneral X (P i))
    (O : X.S.Opens) (ho : (O : Set X.S).Nonempty) :
    ∃ x ∈ O, IsClosed ({x} : Set X.S) ∧ ∀ i, P i x := by
  unfold VeryGeneral at h
  choose Z hZ hgood using h
  obtain ⟨x, hx, hcl, havoid⟩ := avoidClosed (fun ij : ℕ × ℕ => Z ij.1 ij.2)
    (fun ij => hZ ij.1 ij.2) O ho
  exact ⟨x, hx, hcl, fun i => hgood i x hcl (fun j => havoid (i, j))⟩

include alg unc in
-- @proof nr:dominant | 11141 | standard
/-- Pulling a very general condition back under a dominant morphism
of varieties again gives a very general condition. -/
theorem generalPullback (f : Y.S ⟶ X.S) (hk : f ≫ X.toSpec = Y.toSpec)
    (hd : DenseRange f) (P : X.S → Prop) (h : VeryGeneral X P) :
    VeryGeneral Y (fun y => P (f y)) := by
  obtain ⟨Z, hZ, he⟩ := h
  refine ⟨fun i => f ⁻¹' Z i, fun i => ⟨(hZ i).1.preimage f.continuous, ?_⟩,
    fun y hy havoid => he (f y) (closedImage f hk y hy) havoid⟩
  intro htop
  have hsub : Set.range f ⊆ Z i := by
    rintro _ ⟨y, rfl⟩
    exact (show y ∈ f ⁻¹' Z i from htop.ge trivial)
  exact (hZ i).2 (Set.eq_univ_of_forall fun x => closure_minimal hsub (hZ i).1 (hd x))

theorem overPoint_eq (hu : IsIso U.toSpec) (a b : U.S) : a = b :=
  U.toSpec.homeomorph.injective (Subsingleton.elim _ _)

theorem veryAmpleOverPoint (π : X.S ⟶ U.S) (hu : IsIso U.toSpec) (H : Divisor X)
    (hh : VeryAmple H) : AmpleCartier π H := by
  obtain ⟨hc, n, s, hsec, hgen, hopen⟩ := hh
  refine ⟨hc, fun V x hx => ?_⟩
  obtain ⟨i, hi⟩ := hgen x
  obtain ⟨O, _, ha, ho, _⟩ := hopen i
  refine ⟨1, s i, O, one_pos, ?_, (ho x).mpr hi, ha, fun y => ?_⟩
  · exact (hsec i).2.imp_right (fun h P _ => h P trivial)
  · rw [ho]
    exact ⟨fun h => ⟨(overPoint_eq hu (π x) (π y)) ▸ hx, h⟩, And.right⟩

theorem restrictIdentity (D : Divisor X) (hd : RCartier D) :
    Restricts (𝟙 X.S) D D := by
  obtain ⟨r, c, A, ha, he⟩ := hd
  refine ⟨r, c, A, A, fun i => ?_, he, he⟩
  obtain ⟨V, t, hη, ht, hv⟩ := ha i (genericPoint X.S)
  refine ⟨ha i, ha i, t, t, ⟨V, hη, ht, hv⟩, ht, fun P => ?_⟩
  obtain ⟨O, a, hP, ha0, hO⟩ := ha i P.val
  refine ⟨a, a/t, ⟨O, hP, ha0, hO⟩, ⟨a/t, ?_, ?_⟩, div_ne_zero ha0 ht, ?_⟩
  · change X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S)) (a/t) = a/t
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  · rw [Scheme.Hom.stalkMap_id]
    rfl
  · rw [mul_div_cancel₀ _ ht]
    exact hO P hP

include alg in
-- @proof nr:sequence | 11113 | standard
/-- For a nef real divisor its perturbations by a very ample divisor
divided by successive positive integers give an ample identity sequence.
Its curves of limiting degree zero are precisely the nef-null curves. -/
theorem identitySequence (hn : IsNormal X.S) (π : X.S ⟶ U.S)
    (hp : ProjectiveOver π) (hu : IsIso U.toSpec) (L H : Divisor X)
    (hl : AbsNef L) (hh : VeryAmple H) :
    ∃ G : ℕ → Polarized π, IdSequence G L H ∧
      ∀ C : Curve X, NullCurve G C ↔ degree C L = 0 := by
  have hnef := (nefCurveCriterion π hp hn L hl.1).mpr (fun C _ => hl.2 C)
  have ht := veryAmpleOverPoint π hu H hh
  let t (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have ha (i : ℕ) : Ample π (L + t i • H) :=
    hnef.2 H (ampleOfCartier ht) (t i) (by unfold t; positivity)
  let G (i : ℕ) : Polarized π := {
    W := X
    normal := hn
    a := Modification.identity X
    Y := X
    normalY := hn
    ρ := π
    projective := hp
    b := 𝟙 X.S
    compatible := rfl
    L := L + t i • H
    ample := ha i }
  refine ⟨G, fun i => ⟨Iso.refl _, Category.id_comp _, Category.id_comp _,
    restrictIdentity _ (ampleReal (ha i)), inferInstanceAs (IsIso (𝟙 X.S))⟩, ?_⟩
  intro C
  let d (i : ℕ) := degree C (L + t i • H)
  have hdeg (i : ℕ) : GraphDegree (G i) C (d i) := by
    have hd := degreeRestriction C _ (ampleReal (ha i)) hn
    obtain ⟨M, hm⟩ := hd.1
    refine ⟨C.f, ⟨Category.comp_id _, ⊤, trivial, inferInstanceAs (IsIso (𝟙 X.S ∣_ ⊤))⟩,
      M, ?_, (hd.2 M hm).symm⟩
    change Restricts (C.f ≫ 𝟙 X.S) _ M
    rwa [Category.comp_id]
  have hd : Tendsto d atTop (𝓝 (degree C L)) := by
    have hz : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hconst : Tendsto (fun _ : ℕ => degree C L) atTop (𝓝 (degree C L)) := tendsto_const_nhds
    simpa only [d, linearDegree hn C L H _ hl.1 (realCartier hh.1), zero_mul, add_zero]
      using hconst.add (hz.mul_const (degree C H))
  constructor
  · rintro ⟨_, e, he, he0⟩
    have : d = e := funext fun i => (hdeg i).unique hp hn (he i)
    exact tendsto_nhds_unique hd (this.symm ▸ he0)
  · intro hz
    rw [hz] at hd
    exact ⟨fun _ _ => overPoint_eq hu _ _, d, hdeg, hd⟩

include alg in
private theorem idNullIff (hn : IsNormal X.S) {π : X.S ⟶ U.S}
    (hp : ProjectiveOver π) (hu : IsIso U.toSpec) {L H : Divisor X}
    (hl : AbsNef L) {G : ℕ → Polarized π} (hg : IdSequence G L H)
    (C : Curve X) : NullCurve G C ↔ degree C L = 0 := by
  have hH : RCartier H := by
    obtain ⟨_,_,_,⟨r,c,A,B,hab,he,_⟩,_⟩ := hg 0
    have hs : RCartier (L+H) := ⟨r,c,A,fun i => (hab i).1,by simpa using he⟩
    simpa using realSub hs hl.1
  let t (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  let d (i : ℕ) := degree C (L + t i • H)
  have hv : C.Vertical π := fun _ _ => overPoint_eq hu _ _
  have hd (i : ℕ) : GraphDegree (G i) C (d i) := by
    obtain ⟨e,he,hπ,hr,hi⟩ := hg i
    obtain ⟨b,hb,_⟩ := graphHasDegree hp (G i) C hv ⊤ trivial
    suffices b = d i from this ▸ hb
    obtain ⟨l,⟨hl,_⟩,M,hM,rfl⟩ := hb
    have hf : e.hom ≫ X.toSpec = (G i).Y.toSpec := by
      rw [← hp.2, ← Category.assoc, hπ, (G i).projective.2]
    have hm : (l ≫ (G i).b) ≫ e.hom = C.f := by
      rw [Category.assoc,he,hl]
    have hk : (l ≫ (G i).b) ≫ (G i).Y.toSpec = C.T.toSpec := by
      rw [← hf, ← Category.assoc, hm, C.overK]
    rw [← mapDegEval hn (G i).normalY C hk hM,
      mapDegRestriction hn (G i).normalY hn C hk hf hr, hm]
    rfl
  have ht : Tendsto d atTop (𝓝 (degree C L)) := by
    have hz : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hc : Tendsto (fun _ : ℕ => degree C L) atTop (𝓝 (degree C L)) := tendsto_const_nhds
    simpa only [d, linearDegree hn C L H _ hl.1 hH, zero_mul, add_zero]
      using hc.add (hz.mul_const (degree C H))
  constructor
  · rintro ⟨_, b, hb, he⟩
    have eq : d = b := funext fun i => (hd i).unique hp hn (hb i)
    exact tendsto_nhds_unique ht (eq.symm ▸ he)
  · intro he
    exact ⟨hv, d, hd, he ▸ ht⟩

include alg unc in
-- @proof nr:family | 11141 | research
/-- If null curves meet the complement of every countable union of proper
closed subsets, one integral parameter family of such curves dominates X.
Only the identity sequence of the nef class is required here. -/
theorem familyFromPoints (hn : IsNormal X.S) (π : X.S ⟶ U.S)
    (hp : ProjectiveOver π) (hu : IsIso U.toSpec) (L H : Divisor X)
    (hl : AbsNef L) (hh : VeryAmple H) (hc : DominatedByNull L)
    (G : ℕ → Polarized π) (hg : IdSequence G L H) : NullFamily G := by
  apply familyOfNullCurves hp hn G
  rintro ⟨D, hD, hno⟩
  obtain ⟨x, C, hx, hout, hm, hC⟩ := hc D hD
  exact hno x hx hout ⟨C, hm, (idNullIff hn hp hu hl hg C).mpr hC⟩

/-! ### The reduced graph and its two projections -/

namespace Graph

end Graph

include alg unc in
-- @proof nr:mixedLimit | 9904 | hard
/-- For the identity sequence, vanishing limiting mixed degree on the
normalization of the reduced fibre implies numerical triviality on that
normalization. No geometric reducedness is assumed. -/
theorem mixedLimit (hn : IsNormal X.S) (π : X.S ⟶ U.S)
    (hp : ProjectiveOver π) (hu : IsIso U.toSpec) (L H : Divisor X)
    (hl : AbsNef L) (hh : VeryAmple H) (G : ℕ → Polarized π) (hid : IdSequence G L H)
    (f : W.S ⟶ X.S) (hk : f ≫ X.toSpec = W.toSpec)
    (hw : IsNormal W.S) (hpw : IsHProjective W.toSpec)
    (N : Divisor W) (hr : Restricts f L N) (A : Divisor W) (ha : AbsAmple A)
    (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0)) (hm : ∀ i, MixedDegree (G i) f A (d i)) :
    AbsTrivial N := by
  obtain ⟨B,e,hB,he,hm'⟩ := changeMixedPolarization hp hu hw hpw f hk G ha d hd hm
  have hnN : RCartier N := by
    obtain ⟨r,c,P,T,ht,_,h⟩ := hr
    exact ⟨r,c,T,fun i => (ht i).2.1,h⟩
  refine ⟨hnN,fun D => ?_⟩
  change mapDeg D D.f N = 0
  rw [mapDegRestriction hw hw hn D D.overK hk hr]
  by_cases h : ∃ x y, (D.f ≫ f) x ≠ (D.f ≫ f) y
  · let C : Curve X := ⟨D.T,D.normal,D.dim,D.proper,D.f ≫ f,
      by rw [Category.assoc,hk,D.overK],h⟩
    change degree C L = 0
    apply (idNullIff hn hp hu hl hid C).mp
    obtain ⟨T,hT⟩ := (degreeRestriction D B (realCartier hB.1) hw).1
    apply degreeSqueeze G C (fun _ _ => overPoint_eq hu _ _) e he (T.sum fun _ t => t)
    intro i
    have hi : IsIso (G i).a.f := (hid i).choose_spec.2.2.2
    exact mixedBound hp (G i) f hk (fun _ _ => overPoint_eq hu _ _) hw hpw B hB (e i)
      (hm' i) C D.f rfl T hT ⟨⊤,trivial,inferInstance⟩
  push Not at h
  unfold mapDeg
  rw [mapDegConst hw D h hl.1,csInf_singleton]

include alg unc in
-- @proof nr:spreadFibre | 9904 | research
/-- A very general normalized irreducible fibre of the reduced graph on
which the pulled-back class is trivial yields a whole open of null fibres.
Flatness preserves the mixed degree with component multiplicities. -/
theorem spreadFibre (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (L : Divisor X) (hl : AbsNef L) (G : Graph X)
    (h : VeryGeneral G.Y (fun y => ∃ (F : NormalizedFibre G.q y) (N : Divisor F.F),
      Restricts (F.a.f ≫ F.i ≫ G.p.f) L N ∧ AbsTrivial N)) :
    ∃ V : G.Y.S.Opens, G.Good L V := by
  exact Spread.good hn L hl G h (fun _ hx hpr => Increment.pair_zero hx hpr)

private theorem restrictTo (hn : IsNormal X.S) (f : W.S ⟶ X.S)
    {L : Divisor X} (hl : RCartier L) : ∃ N, Restricts f L N := by
  obtain ⟨n,c,A,hA,rfl⟩ := hl
  choose B hB using fun i => restrictCartier_exists hn f (hA i)
  exact ⟨_,n,c,A,B,hB,rfl,rfl⟩

include alg unc in
-- @proof nr:graph | 9890 | research
/-- The null quotient of the identity sequence gives a reduced graph
with smaller projective target. Very general points detect null curves
and the normalized reduced fibres have trivial pullback on a very general set. -/
theorem graphFromQuotient (hn : IsNormal X.S) (π : X.S ⟶ U.S)
    (hp : ProjectiveOver π) (hu : IsIso U.toSpec) (L H : Divisor X)
    (hl : AbsNef L) (hh : VeryAmple H) (A : ℕ → Polarized π) (hid : IdSequence A L H)
    (Q : MapGraph π) (hq : NullQuotient A Q) :
    ∃ G : Graph X, topologicalKrullDim G.Y.S < topologicalKrullDim X.S ∧
      VeryGeneral X (G.Detects L) ∧
      VeryGeneral G.Y (fun y => ∃ (F : NormalizedFibre G.q y) (N : Divisor F.F),
        Restricts (F.a.f ≫ F.i ≫ G.p.f) L N ∧ AbsTrivial N) := by
  obtain ⟨G,⟨r⟩⟩ := graphClosure hp hu Q hq.1
  have dim : topologicalKrullDim G.Y.S = topologicalKrullDim Q.Y.S :=
    r.e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
  refine ⟨G, dim.trans_lt hq.2.1, graphDetection Q G r L A (idNullIff hn hp hu hl hid)
    hq.2.2.2, ?_⟩
  have hf := hq.2.2.1 Q.W Q.a Q.b Q.normal
    ⟨Q.W,Modification.identity _,Modification.identity _,rfl,rfl⟩
  obtain ⟨Z,hZ,h⟩ := generalPullback r.e.hom r.overK
    r.e.hom.homeomorph.surjective.denseRange _ hf
  refine ⟨Z,hZ,fun y hy hy' => ?_⟩
  obtain ⟨F,hF⟩ := h y hy hy'
  let f := F.a.f ≫ F.i ≫ Q.a.f
  have hk : f ≫ X.toSpec = F.F.toSpec := by
    unfold f
    rw [Category.assoc,Category.assoc,Q.a.projective.2,F.overK,F.a.projective.2]
  obtain ⟨M,hr⟩ := restrictTo hn f hl.1
  apply graphFibre hn Q G r L hl y hy F M hr
  have ht : ProjectiveOver (U := Dimension.CurveTheory.point k) F.F.toSpec :=
    ⟨F.proper,Category.comp_id _⟩
  obtain ⟨P,hP,_⟩ := effectiveAmple F.normal ht
  have ha : AbsAmple P := ⟨Dimension.CurveTheory.point k,F.F.toSpec,inferInstanceAs (IsIso (𝟙 _)),ht,ampleOfCartier hP⟩
  obtain ⟨d,hd,hm⟩ := hF P ha
  exact mixedLimit hn π hp hu L H hl hh A hid f hk F.normal F.proper M hr P ha d hd hm

include alg in
-- @proof nr:multisection | 9948 | hard
/-- Through a prescribed closed point of a flat surjective projective
map onto a curve one can cut an integral multisection. -/
theorem throughPoint (f : W.S ⟶ Y.S) (hp : ProjectiveOver f) (hs : Function.Surjective f)
    (hd : topologicalKrullDim Y.S = 1) (hf : Flat f) (x : W.S)
    (hx : IsClosed ({x} : Set W.S)) (hy : IsHProjective Y.toSpec) :
    ∃ C : Curve W, Meets C x ∧ Function.Surjective (C.f ≫ f) := by
  have hw : IsHProjective W.toSpec := by
    rw [← hp.2]
    exact IsProjectiveMorphism.comp hp.1 hy
  have := isProper_of_isProjectiveMorphism W.toSpec hw
  have := LocallyOfFiniteType.jacobsonSpace W.toSpec
  have hc := closedImage f hp.2 x hx
  have hne : ((f ⁻¹' ({f x} : Set Y.S))ᶜ).Nonempty := by
    by_contra he
    have ht (y : Y.S) : y = f x := by
      obtain ⟨a,rfl⟩ := hs y
      by_contra ha
      exact he ⟨a,ha⟩
    have : Subsingleton Y.S := ⟨fun a b => (ht a).trans (ht b).symm⟩
    obtain ⟨u,v,hne⟩ := Dimension.CurveTheory.nonconstantIdentity hd
    exact hne (Subsingleton.elim _ _)
  obtain ⟨y,hy',hyc⟩ := nonempty_inter_closedPoints hne
    (hc.preimage f.continuous).isOpen_compl.isLocallyClosed
  have hxy : f y ≠ f x := hy'
  obtain ⟨C,⟨a,ha⟩,⟨b,hb⟩⟩ :=
    throughPair W hw hx (mem_closedPoints_iff.mp hyc) (fun h => hxy (congrArg f h.symm))
  refine ⟨C,⟨a,ha⟩,?_⟩
  have := isProper_of_isProjectiveMorphism C.T.toSpec C.proper
  have := isProper_of_isProjectiveMorphism Y.toSpec hy
  have : IsVariety k C.T.toSpec := IsVariety.mk
  have : IsVariety k Y.toSpec := IsVariety.mk
  have : IsCurve k C.T.toSpec := (isCurve_iff k C.T.toSpec).mpr ⟨inferInstance,C.dim⟩
  have : IsCurve k Y.toSpec := (isCurve_iff k Y.toSpec).mpr ⟨inferInstance,hd⟩
  let g := C.f ≫ f
  have hnc : ¬ ∃ u : Y.S, ∀ x : C.T.S, g.base x = u := by
    rintro ⟨u,hu⟩
    apply hxy
    rw [← ha,← hb]
    exact (hu b).trans (hu a).symm
  have := isFinite_of_not_constant k C.T.toSpec Y.toSpec g
    (by unfold g; rw [Category.assoc,hp.2,C.overK]) hnc
  have he := map_genericPoint_of_not_constant k C.T.toSpec Y.toSpec g hnc
  exact fun z => (genericPoint_specializes z).mem_closed g.isClosedMap.isClosed_range ⟨_,he⟩

include alg in
-- @proof nr:oneCurve | 11379 | hard
/-- A nef class on a normal projective variety fibred over a projective
curve is numerically trivial if it vanishes on one whole fibre and on
a multisection. This is the index argument for curves of parameters. -/
theorem fibreTest (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (f : X.S ⟶ Y.S) (hf : ProjectiveOver f) (hs : Function.Surjective f)
    (hd : topologicalKrullDim Y.S = 1) (L : Divisor X) (hl : AbsNef L)
    (y : Y.S) (hy : IsClosed ({y} : Set Y.S))
    (hz : ∀ C : Curve X, Set.range C.f ⊆ f ⁻¹' {y} → degree C L = 0)
    (M : Curve X) (hm : Function.Surjective (M.f ≫ f)) (h0 : degree M L = 0) :
    AbsTrivial L := by
  exact (FibreIndex.test hn hp f hf hs hd L hl y hy hz M hm (Increment.pair_zero hn hp)).1 h0

include alg in
-- @proof nr:curveOfParameters | 9896 | research
/-- A positive-dimensional fibre of the first projection meeting a good
fibre of the second would produce a horizontal null curve through any
point of that fibre where the graph projects isomorphically to X. -/
theorem parameterCurve (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (L : Divisor X) (hl : AbsNef L) (G : Graph X) (V : G.Y.S.Opens) (hg : G.Good L V)
    (w z : G.Γ.S) (hw : IsClosed ({w} : Set G.Γ.S)) (hz : IsClosed ({z} : Set G.Γ.S))
    (hi : IsoAt G.p.f (G.p.f w)) (hv : G.q w ∈ V) (he : G.q w = G.q z)
    (hbad : ¬ G.p.f.QuasiFiniteAt z) :
    ∃ C : Curve X, Meets C (G.p.f w) ∧ degree C L = 0 ∧
      ¬ Set.range C.f ⊆ G.fibre (G.q w) := by
  obtain ⟨A,⟨a,ha⟩,hvA,hqA⟩ := Parameters.contracted G z hz hbad
  obtain ⟨T,B,b,f,j,ht,htp,hb,hf,hj,heq,hd,hw',hs,hq,_⟩ :=
    Parameters.family G hg (w := w) hv A ⟨a,(congrArg G.q ha).trans he.symm⟩ hqA
  obtain ⟨M,m,_,hm,em⟩ := coverInImage hb A hs
  have hk : (b ≫ G.p.f) ≫ X.toSpec = T.toSpec := by
    rw [Category.assoc,G.p.projective.2,hb.2]
  obtain ⟨N,hr,hN⟩ := Parameters.nefPull hn ht hk hl
  obtain ⟨hs',h0,y,hy,hz'⟩ := Parameters.testData hn G hl hg hw hv A hvA ht hb heq
    hw' hq M m hm em hr
  have hsurj : Function.Surjective f := fun u => by
    obtain ⟨v,hv'⟩ := hs' u
    exact ⟨M.f v,hv'⟩
  exact Parameters.cross hn G hw hi ht htp hb heq hd hw' hsurj hr
    (fibreTest ht htp f hf hsurj hd N hN y hy hz' M hs' h0)

include alg in
-- @proof nr:wholeFibre | 9896 | hard
/-- The graph projection is an isomorphism above the entire fibre
through a detecting point. The proper image of the bad locus can be
deleted to get a projective morphism on an open of X. -/
theorem wholeFibre (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (L : Divisor X) (hl : AbsNef L) (G : Graph X) (V : G.Y.S.Opens) (hg : G.Good L V)
    (w : G.Γ.S) (hw : IsClosed ({w} : Set G.Γ.S)) (hv : G.q w ∈ V)
    (hd : G.Detects L (G.p.f w)) :
    (∀ z : G.Γ.S, G.q z = G.q w → IsoAt G.p.f (G.p.f z)) ∧
      ∃ (O : X.S.Opens) (V' : G.Y.S.Opens), V' ≤ V ∧ G.q w ∈ V' ∧ G.ProperOpen O V' := by
  apply openAroundFibre hn G V w hw hv
  intro z he hz
  by_contra hbad
  obtain ⟨C,hm,h0,hne⟩ := parameterCurve hn hp L hl G V hg w z hw hz hd.1 hv he.symm hbad
  obtain ⟨y,hy⟩ := hd.2 C hm h0
  obtain ⟨v,hv',he'⟩ := hy hm
  have e : v = w := pointUnique (a := G.p.f) hd.1 he'
  subst v
  exact hne ((show G.q w = y from hv').symm ▸ hy)

include alg unc in
private theorem smallerGraph (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (L : Divisor X) (hl : AbsNef L) (hc : DominatedByNull L) :
    ∃ G : Graph X, G.Reduction L ∧ topologicalKrullDim G.Y.S < topologicalKrullDim X.S := by
  let S := Dimension.CurveTheory.point k
  let π : X.S ⟶ S.S := X.toSpec
  have hπ : ProjectiveOver π := ⟨hp, Category.comp_id _⟩
  have hs : IsIso S.toSpec := inferInstanceAs (IsIso (𝟙 _))
  obtain ⟨A,ha,_⟩ := effectiveAmple hn hπ
  obtain ⟨m,_,hm⟩ := BB.veryAmplePower hn hp (BB.affinePower hs ha)
  obtain ⟨P,hP,_⟩ := identitySequence hn π hπ hs L _ hl hm
  obtain ⟨Q,hQ⟩ := nullReduction hπ hn P (familyFromPoints hn π hπ hs L _ hl hm hc P hP)
  obtain ⟨G,hd,hg,hf⟩ := graphFromQuotient hn π hπ hs L _ hl hm P hP Q hQ
  obtain ⟨V,hV⟩ := spreadFibre hn hp L hl G hf
  obtain ⟨Z,hZ,hgood⟩ := generalPullback G.p.f G.p.projective.2
    (Resolution.surjective G.p).denseRange _ hg
  obtain ⟨y,hy⟩ := hV.1
  obtain ⟨u,rfl⟩ := G.surj y
  obtain ⟨w,hw,hcl,hout⟩ := avoidClosed Z hZ (G.q ⁻¹ᵁ V) ⟨u,hy⟩
  obtain ⟨_,O,B,hB,_,hop⟩ := wholeFibre hn hp L hl G V hV w hcl hw (hgood w hcl hout)
  have hflat : Flat (G.q ∣_ B) := by
    have := hV.2.1
    have ht : Flat ((G.q ∣_ V) ∣_ V.ι ⁻¹ᵁ B) := by infer_instance
    have : MorphismProperty.RespectsIso @Flat.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have hh := (MorphismProperty.arrow_mk_iso_iff (P := @Flat)
      (morphismRestrictRestrict G.q V (V.ι ⁻¹ᵁ B))).mp ht
    rwa [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hB] at hh
  exact ⟨G, assembleReduction G L hg O B hop
    ⟨hop.1,hflat,fun y hy => hV.2.2 y (hB hy)⟩, hd⟩

include alg unc in
-- @proof CTX2.9 | 9890 | research
/-- A nef real Cartier divisor has a projective reduction on an open of
X. The fibres there are numerically trivial, and at a very general point
the null curves are exactly the curves contained in its fibre. -/
theorem nefReduction (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (L : Divisor X) (hl : AbsNef L) : ∃ G : Graph X, G.Reduction L := by
  by_cases hc : DominatedByNull L
  · obtain ⟨G,hG,_⟩ := smallerGraph hn hp L hl hc
    exact ⟨G,hG⟩
  obtain ⟨G,_,_,hG⟩ := identityReduction hn hp L hc
  exact ⟨G,hG⟩

include alg unc in
-- @proof nr:cut | 8833 | hard
/-- For a reduction with smaller target one can cut the fibre through
a very general point to a curve avoiding the singular locus in its entirety. -/
theorem cutSmoothFibre (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (L : Divisor X) (hl : AbsNef L) (G : Graph X) (hg : G.Reduction L)
    (hd : topologicalKrullDim G.Y.S < topologicalKrullDim X.S) :
    VeryGeneral X (fun x => ∃ C : Curve X, Meets C x ∧ degree C L = 0 ∧
      ∀ y : C.T.S, IsRegularLocalRing (X.S.presheaf.stalk (C.f y))) := by
  exact Cut.throughPoint hn L G hg hd (Applications.regularLocus X)
    (normalizedFibreOfIrreducible G.q G.proj)
    (GeneralFibre.sliceLower G.q G.proj.2)
    (fun U => GeneralFibre.avoids G.q G.proj U 1)

include alg unc in
-- @proof nr:smoothNull | 8833 | hard
/-- The input to bend-and-break is one complete null curve mapping
entirely into the regular locus and not contained in the prescribed
proper closed set. -/
theorem smoothNullCurve (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (L : Divisor X) (hl : AbsNef L) (hc : DominatedByNull L) (Z : Set X.S)
    (hz : IsClosed Z) (hproper : Z ≠ Set.univ) :
    ∃ C : Curve X, degree C L = 0 ∧ ¬Set.range C.f ⊆ Z ∧
      ∀ y : C.T.S, IsRegularLocalRing (X.S.presheaf.stalk (C.f y)) := by
  obtain ⟨G,hG,hd⟩ := smallerGraph hn hp L hl hc
  obtain ⟨D,hD,h⟩ := cutSmoothFibre hn hp L hl G hG hd
  let O : X.S.Opens := ⟨Zᶜ,hz.isOpen_compl⟩
  obtain ⟨x,hx,hcl,hout⟩ := avoidClosed D hD O (Set.nonempty_compl.mpr hproper)
  obtain ⟨C,hm,hz,hr⟩ := h x hcl hout
  exact ⟨C,hz,fun hsub => hx (hsub hm),hr⟩

/-! ### The generic chains used to construct the quotient in §22

A generic point over the ground field is given by an embedding of
function fields into an algebraically closed extension Ω. Two lifts to the
incidence family form a generic pair over a common parameter when their
images are linearly disjoint over the common parameter field. -/

variable {π : X.S ⟶ U.S} {Ω : Type u} [Field Ω] [Algebra k Ω]

-- @proof nr:chainField | 11189 | standard
/-- Functions constant on all generic null members form a relatively
algebraically closed subfield of the function field. -/
theorem constantField (G : ℕ → Polarized π) :
    ∃ L : IntermediateField k X.F, ChainField G L ∧
      ∀ z : X.F, IsAlgebraic L z → z ∈ L := by
  exact ⟨constants G, constants_spec G, (constants_spec G).algebraic_mem⟩

-- @proof nr:chainConstancy | 11197 | standard
/-- Generic points joined by a finite chain agree on every function
in the common field of constants of the null families. -/
theorem chainConstancy (G : ℕ → Polarized π) (L : IntermediateField k X.F)
    (hl : ChainField G L) (x y : X.F →ₐ[k] Ω) (hc : Chain G x y) :
    ∀ t ∈ L, x t = y t := by
  intro t ht
  induction hc with
  | rel x y h =>
    obtain ⟨F, a, b, rfl, rfl, hab, _⟩ := h
    obtain ⟨s, hs⟩ := AlgHom.mem_fieldRange.mp ((hl t).mp ht F)
    change a (F.pt t) = b (F.pt t)
    rw [← hs]
    exact DFunLike.congr_fun hab s
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

-- @proof nr:invariants | 11216 | hard
/-- A coordinate in an algebraically closed extension fixed by every
automorphism over a subfield lies in its purely inseparable closure. -/
theorem fixedCoordinate {p : ℕ} [CharP Ω p] [IsAlgClosed Ω] (hp : p.Prime)
    (K : Subfield Ω) (z : Ω) (h : ∀ σ : Ω ≃ₐ[K] Ω, σ z = z) :
    ∃ n : ℕ, z^(p^n) ∈ K := by
  have : ExpChar Ω p := .prime hp
  have : ExpChar K p := (algebraMap K Ω).expChar (algebraMap K Ω).injective p
  obtain ⟨n, a, ha⟩ := fixedPower K p z h
  exact ⟨n, ha ▸ a.property⟩

include alg unc in
-- @proof nr:maximalLocus | 11199 | frontier
/-- In a sufficiently large universal field a connected endpoint of
maximal transcendence degree fills the geometric generic fibre of the
constant-field quotient. In particular its dimension is positive. -/
theorem maximalEndpoint [IsAlgClosed Ω]
    (hΩ : ∀ n : ℕ, ∃ t : Fin n → Ω, AlgebraicIndependent k t)
    (hπ : ProjectiveOver π) (hx : IsNormal X.S) (G : ℕ → Polarized π)
    (h : NullFamily G) (L : IntermediateField k X.F) (hl : ChainField G L)
    (x : X.F →ₐ[k] Ω) :
    ∃ y, Chain G x y ∧ 0 < EndpointDimension x y ∧
      EndpointDimension x y = Algebra.trdeg L X.F ∧
      ∀ z, Chain G x z → EndpointDimension x z ≤ EndpointDimension x y := by
  obtain ⟨y, hm, hp⟩ := chooseMaximum G x (positiveEdge hΩ hπ G h x)
  refine ⟨y, hm.1, hp, rowDimension hΩ L x y (chainConstancy G L hl x y hm.1) ?_, hm.2⟩
  intro n f g c hr
  exact maximalRows hΩ (separatingMembers G hΩ) L hl x y hm f g c hr

include alg in
-- @proof nr:curveTest | 11164 | research
/-- Vanishing limiting mixed degree on a fixed normal projective source
forces vanishing limiting degree on every test curve meeting all the
domains of definition generically. -/
theorem mixedCurveTest (hπ : ProjectiveOver π) (G : ℕ → Polarized π)
    (f : W.S ⟶ X.S) (hk : f ≫ X.toSpec = W.toSpec)
    (hvertical : ∀ x y : W.S, π (f x) = π (f y))
    (hw : IsNormal W.S) (hp : IsHProjective W.toSpec) (H : Divisor W)
    (hh : VeryAmple H) (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0))
    (hm : ∀ i, MixedDegree (G i) f H (d i))
    (C : Curve X) (h : ∃ c : C.T.S ⟶ W.S, c ≫ f = C.f)
    (hv : C.Vertical π) (hr : ∀ i, IsoAt (G i).a.f (C.f (genericPoint C.T.S))) :
    NullCurve G C := by
  obtain ⟨c, hc⟩ := h
  have hnc : ∃ x y, c x ≠ c y := by
    obtain ⟨x, y, hxy⟩ := C.nonconstant
    exact ⟨x, y, fun he => hxy (by rw [← hc]; exact congrArg f he)⟩
  have hck : c ≫ W.toSpec = C.T.toSpec := by
    rw [← hk, ← Category.assoc, hc, C.overK]
  let D : Curve W := { C with f := c, overK := hck, nonconstant := hnc }
  obtain ⟨A, ha⟩ := (degreeRestriction D H (realCartier hh.1) hw).1
  exact degreeSqueeze G C hv d hd (A.sum fun _ t => t) fun i =>
    mixedBound hπ (G i) f hk hvertical hw hp H hh (d i) (hm i) C c hc A ha (hr i)

include alg in
-- @proof nr:edgeSurface | 11286 | research
/-- On the resolved incidence surface, nef classes with limiting degree
zero on an isotropic fibre divisor and on a multisection have limiting
degree zero on every fixed curve. -/
theorem surfacePropagation (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hs : Regular X) (I : IntersectionForm X 2) (F : Divisor X) (hf : AbsNef F)
    (hff : I.pair F F F = 0) (C : Curve X) (hc : 0 < degree C F)
    (L : ℕ → Divisor X) (hl : ∀ i, AbsNef (L i))
    (hd : Tendsto (fun i => I.pair F (L i) F) atTop (𝓝 0))
    (hm : Tendsto (fun i => degree C (L i)) atTop (𝓝 0)) :
    ∀ D : Curve X, Tendsto (fun i => degree D (L i)) atTop (𝓝 0) := by
  let S := Dimension.CurveTheory.point k
  let π : X.S ⟶ S.S := X.toSpec
  have hπ : ProjectiveOver π := ⟨hp, Category.comp_id _⟩
  have hs' : IsIso S.toSpec := inferInstanceAs (IsIso (𝟙 _))
  obtain ⟨b⟩ := numericalLattice π hπ hn
  obtain ⟨H,hH,_⟩ := effectiveAmple hn hπ
  have ha : AbsAmple H := ⟨S,π,hs',hπ,ampleOfCartier hH⟩
  have hnH : AbsNef H := ⟨realCartier hH.1,
    fun R => (ample_degree hn hH (C := R) (fun _ _ => overPoint_eq hs' _ _)).le⟩
  intro D
  obtain ⟨K,hK⟩ := surfaceBound hn hp hs' b I ha hH.1 hnH hf hff C hc D
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun i => K * (I.pair F (L i) F + degree C (L i))) ?_
    (fun i => (hl i).2 D) (fun i => hK _ (hl i))
  simpa using (hd.add hm).const_mul K

/-! ### Numerical torsion, the joint input from Kleiman and CDL

Use a bounded family of matrices and the Jacobian of a smooth projective
curve, as in MINIMAL_DEPENDENCIES.md. Products below are over the original
field. Both fibre restrictions retain the line bundle up to equivalence. -/

namespace Product
variable (P : Product X Y)

end Product

include alg in
-- @proof nr:matrices | 9884 | hard
/-- After one common ample twist, every power of a numerically trivial
line bundle and its inverse give a rank-one matrix of fixed size. Both
factors are generated by the chosen lists of sections. -/
theorem boundedMatrices (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (H L : Divisor X) (hh : VeryAmple H) (hc : Cartier L) (hz : AbsTrivial L) :
    ∃ m : ℕ, 0 < m ∧
      let D := m • H + m • H
      ∀ j : ℕ, ∃ M : Fin (hZero D) → Fin (hZero D) → X.F,
        RankOneMatrix D M ∧ Factors M (m • H + j • L) (m • H - j • L) := by
  exact Matrices.bounded hn hp hh hc hz

-- @proof nr:matrixPivot | 9884 | standard
/-- At a unit pivot a matrix with vanishing two-by-two minors has the
given column as a free generator of its image, by explicit elimination. -/
theorem pivotColumn {R : Type u} [CommRing R] {n : ℕ} (M : Fin n → Fin n → R)
    (hm : ∀ i j r s, M i j * M r s = M i s * M r j) (i j : Fin n) (h : IsUnit (M i j)) :
    ∀ b : Fin n → R, ∃! t : R, ∀ r, ∑ s, M r s * b s = t * M r j := by
  intro b
  obtain ⟨t, ht⟩ := (show M i j ∣ ∑ s, M i s * b s from h.dvd)
  refine ⟨t, fun r => ?_, fun u hu => h.mul_left_cancel ?_⟩
  · apply h.mul_right_cancel
    rw [Finset.sum_mul]
    calc
      _ = ∑ s, M i s * b s * M r j := by
        apply Finset.sum_congr rfl
        intro s _
        rw [mul_right_comm, hm r s i j, mul_comm (M r j), mul_right_comm]
      _ = _ := by rw [← Finset.sum_mul, ht]; ac_rfl
  · rw [← ht, hu, mul_comm]

include alg in
-- @proof nr:twoPoints | 11386 | research
/-- Two closed points of an integral quasi-projective variety can be
joined by a map from a smooth connected curve. -/
theorem joinPoints (x y : X.S) (hx : IsClosed ({x} : Set X.S)) (hy : IsClosed ({y} : Set X.S)) :
    ∃ (T : Variety k) (f : T.S ⟶ X.S), Regular T ∧ topologicalKrullDim T.S = 1 ∧
      f ≫ X.toSpec = T.toSpec ∧ x ∈ Set.range f ∧ y ∈ Set.range f := by
  have := varietyFiniteType X
  suffices h : ∃ (Y : Variety k) (j : Y.S ⟶ X.S), topologicalKrullDim Y.S = 1 ∧
      j ≫ X.toSpec = Y.toSpec ∧ x ∈ Set.range j ∧ y ∈ Set.range j by
    obtain ⟨Y,j,hd,hj,⟨u,hu⟩,⟨v,hv⟩⟩ := h
    obtain ⟨T,a,ht,_⟩ := Resolution.normalization Y
    have := isProper_of_isProjectiveMorphism a.f a.projective.1
    have hdim : topologicalKrullDim T.S = 1 :=
      (a.birational.topologicalKrullDim_eq_of_isClosedMap a.f.isClosedMap).trans hd
    obtain ⟨p,hp⟩ := Resolution.surjective a u
    obtain ⟨q,hq⟩ := Resolution.surjective a v
    exact ⟨T,a.f ≫ j,isRegularLocalRing_stalk_of_isNormal T.S hdim.le,hdim,
      by rw [Category.assoc,hj,a.projective.2],⟨p,(congrArg j hp).trans hu⟩,
      ⟨q,(congrArg j hq).trans hv⟩⟩
  by_cases he : x = y
  · subst y
    let e := X.S.fromSpecResidueField x ≫ X.toSpec
    have : IsIso e := by
      rw [show e = _ from (SpecMap_residueFieldIsoBase_inv X.toSpec x hx).symm]
      infer_instance
    let p := Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))
    have : LocallyOfFiniteType p :=
      HasRingHomProperty.Spec_iff.mpr
        (show RingHom.FiniteType (algebraMap k (Polynomial k)) from
          RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType k (Polynomial k)))
    let S := Dimension.CurveTheory.point k
    obtain ⟨_, M, hi, ha⟩ :=
      Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective S.toSpec S.quasiProjective
    have hM := Stacks.HProjective.isAmple_of_isRelativelyAmple_of_isAffine S.toSpec M ha
    have : Stacks.Ample.IsInvertibleModule (Spec (.of k)) M := hi
    have hP := Stacks.HProjective.isHQuasiProjective_of_isAmple_base_of_isAffineHom
      Stacks.VeryAmplePowersUniformDegree.immersionTwistGapUniform p M hM
    let Y : Variety k := ⟨Spec (.of (Polynomial k)),p,hP⟩
    let j : Y.S ⟶ X.S := (p ≫ inv e) ≫ X.S.fromSpecResidueField x
    have hj : x ∈ Set.range j :=
      ⟨genericPoint Y.S,Scheme.fromSpecResidueField_apply x _⟩
    refine ⟨Y,j,?_,?_,hj,hj⟩
    · change topologicalKrullDim (PrimeSpectrum (Polynomial k)) = 1
      rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
        Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,zero_add]
    · change ((p ≫ inv e) ≫ _) ≫ _ = p
      rw [Category.assoc,Category.assoc]
      change p ≫ inv e ≫ e = p
      rw [IsIso.inv_hom_id,Category.comp_id]
  have := X.compact
  have : QuasiCompact X.toSpec := quasiCompact_of_compactSpace _
  let V : IrreducibleCloseds X.S := ⟨Set.univ,IrreducibleSpace.isIrreducible_univ _,isClosed_univ⟩
  obtain ⟨C,hd,h₁,h₂⟩ := Stacks.Algebraization.CurveThroughPoints.exists_dim_one_of_mem X.toSpec V
    (Set.mem_univ x) (Set.mem_univ y) hx hy he
  obtain ⟨z,hz⟩ := QuasiSober.sober C.isIrreducible' C.isClosed'
  obtain ⟨Y,j,hj,hi,hr⟩ := pointClosure z
  have h : Set.range j = (C : Set X.S) := hr.trans hz.def
  exact ⟨Y,j,(j.isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr h)).isHomeomorph.topologicalKrullDim_eq.trans hd,
    hj.2,h.ge h₁,h.ge h₂⟩

include alg in
-- @proof nr:matrixFamily | 9885 | research
/-- In an infinite list of factorizations of fixed-size matrices with
fixed twist, two first factors are fibres of one line bundle over a smooth
connected parameter curve. The parameter curve need not be complete. -/
theorem matrixFamily (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (D : Divisor X) (n : ℕ) (A B : ℕ → Divisor X)
    (h : ∀ j, A j + B j = D ∧ ∃ M : Fin n → Fin n → X.F,
      RankOneMatrix D M ∧ Factors M (A j) (B j)) :
    ∃ i j : ℕ, i < j ∧ CurveEquiv (A i) (A j) := by
  have hi : IsIso (Dimension.CurveTheory.point k).toSpec :=
    inferInstanceAs (IsIso (𝟙 (Spec (.of k))))
  have hπ : ProjectiveOver (U := Dimension.CurveTheory.point k) X.toSpec :=
    ⟨hp,Category.comp_id _⟩
  have hj : Matrices.Joins k := by
    intro Y x y hx hy
    exact joinPoints x y hx hy
  exact Matrices.family hj hn hp D (Module.Finite.iff_fg.mpr (sections_finite hn hi hπ D 1))
    n A B h

include alg in
-- @proof Kle6.3 | 9884 | hard
/-- On a normal projective variety a numerically trivial line bundle has
a positive power connected to the trivial line bundle by a smooth curve
of line bundles. -/
theorem powerInFamily (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (L : Divisor X) (hc : Cartier L) (hz : AbsTrivial L) :
    ∃ m : ℕ, 0 < m ∧ CurveEquiv (m • L) 0 := by
  let S := Dimension.CurveTheory.point k
  have ht : ProjectiveOver (U := S) X.toSpec := ⟨hp,Category.comp_id _⟩
  obtain ⟨H,hH,_⟩ := effectiveAmple hn ht
  have hu : IsIso S.toSpec := inferInstanceAs (IsIso (𝟙 _))
  obtain ⟨d,_,ha⟩ := BB.veryAmplePower hn hp (BB.affinePower hu hH)
  obtain ⟨m,_,hm⟩ := boundedMatrices hn hp _ L ha hc hz
  let A := m • (d • H)
  let D := A + A
  obtain ⟨i,j,hij,T,P,E,s,t,hr,hd,hE,hs,ht',⟨u,hu',hus,he⟩,⟨v,hv,hvt,hf⟩⟩ :=
    matrixFamily hn hp D (hZero D) (fun i => A + i • L) (fun i => A - i • L)
      (fun j => ⟨by unfold D; abel,hm j⟩)
  obtain ⟨R,hR⟩ := restrictCartier_exists hn P.fst he.2.1
  have huR : RestrictsCartier u R (A + i • L) := by
    apply restrictCartierThrough hn hR
    rw [hu']
    exact Dimension.CurveTheory.identityRestriction _ he.2.1
  have hvR : RestrictsCartier v R (A + i • L) := by
    apply restrictCartierThrough hn hR
    rw [hv]
    exact Dimension.CurveTheory.identityRestriction _ he.2.1
  refine ⟨j-i,Nat.sub_pos_of_lt hij,T,P,E + -R,t,s,hr,hd,cartier_add hE
    (cartier_neg hR.2.1),ht',hs,⟨v,hv,hvt,?_⟩,⟨u,hu',hus,?_⟩⟩
  · have eq : (j-i) • L = (A + j • L) + -(A + i • L) := by
      have heq : (j-i) • L + i • L = j • L := by rw [← add_smul,Nat.sub_add_cancel hij.le]
      rw [← heq]
      abel
    rw [eq]
    exact restrict_add hf (restrict_neg hvR)
  · simpa using restrict_add he (restrict_neg huR)

include alg in
-- @proof nr:jacobian | 9881 | research
/-- The degree-zero Picard scheme of a smooth projective curve supplies
the projective classifying space with Poincaré bundle used in the argument. -/
theorem curveJacobian (C : Variety k) (hs : Regular C) (hd : topologicalKrullDim C.S = 1)
    (hp : IsHProjective C.toSpec) : Nonempty (Jacobian C) := by
  exact Line.jacobian C hs hd hp

include alg in
-- @proof nr:extendFamily | 9881 | hard
/-- After passing to a regular projective model a line bundle parametrized
by a smooth open curve extends to the completed product. Twisting from
the completion arranges degree zero in the curve direction. -/
theorem extendFamily (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (a : Modification W X) (hw : Regular W) (T : Variety k)
    (ht : Regular T) (hd : topologicalKrullDim T.S = 1)
    (P : Product X T) (D : Divisor P.W) (hc : Cartier D) :
    ∃ (C : Variety k) (i : T.S ⟶ C.S) (Q : Product W C) (B : Divisor Q.W)
      (A : Divisor C),
      Regular C ∧ topologicalKrullDim C.S = 1 ∧ IsHProjective C.toSpec ∧
      IsOpenImmersion i ∧ i ≫ C.toSpec = T.toSpec ∧ Cartier A ∧
      Cartier B ∧ Q.DegreeZero B ∧
      ∃ (R : Product W T) (u : R.W.S ⟶ P.W.S) (v : R.W.S ⟶ Q.W.S)
        (G H I : Divisor R.W),
        u ≫ P.fst = R.fst ≫ a.f ∧ u ≫ P.snd = R.snd ∧
        v ≫ Q.fst = R.fst ∧ v ≫ Q.snd = R.snd ≫ i ∧
        RestrictsCartier u D G ∧ RestrictsCartier v B H ∧
        RestrictsCartier (R.snd ≫ i) A I ∧ LinEq H (G+I) := by
  exact Completion.extendFamilyAlong a.f a.projective.2 hw T ht hd P D hc

include alg unc in
-- @proof nr:countableFibres | 9881 | hard
/-- A morphism from a projective birational model to a projective target
descends to the normal source if the image of the closed points in every
closed fibre is countable. -/
theorem descendCountable (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (a : Modification W X) (f : W.S ⟶ Y.S) (hf : f ≫ Y.toSpec = W.toSpec)
    (hy : IsHProjective Y.toSpec)
    (h : ∀ x : X.S, IsClosed ({x} : Set X.S) →
      (f '' {w : W.S | a.f w = x ∧ IsClosed ({w} : Set W.S)}).Countable) :
    ∃ g : X.S ⟶ Y.S, g ≫ Y.toSpec = X.toSpec ∧ a.f ≫ g = f := by
  exact descendFiniteImage hn a f hf hy fun x hx =>
    finiteImageOfCountable f hf _ (hx.preimage a.f.continuous) (h x hx)

include alg in
-- @proof nr:spanning | 9875 | hard
/-- A morphism to a projective variety containing no rational curves
is constant if rational curves span the numerical space of the source. -/
theorem constantMap (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hr : RationalSpanning X) (hy : IsNormal Y.S) (hq : IsHProjective Y.toSpec)
    (h0 : ∀ R : Curve Y, ¬ R.Rational) (f : X.S ⟶ Y.S)
    (hf : f ≫ Y.toSpec = X.toSpec) : ∀ x y : X.S, f x = f y := by
  let S := Dimension.CurveTheory.point k
  let π : Y.S ⟶ S.S := Y.toSpec
  have hπ : ProjectiveOver π := ⟨hq, Category.comp_id _⟩
  obtain ⟨A,hA,_⟩ := effectiveAmple hy hπ
  obtain ⟨H,hH⟩ := restrictTo hy f (realCartier hA.1)
  have hc : RCartier H := by
    obtain ⟨r,c,B,D,he,_,h⟩ := hH
    exact ⟨r,c,D,fun i => (he i).2.1,h⟩
  have hd (C : Curve X) : degree C H = mapDeg C (C.f ≫ f) A :=
    mapDegRestriction hn hn hy C C.overK hf hH
  have hz : AbsTrivial H := by
    apply hr H hc
    intro C rat
    have hconst : ∀ u v, (C.f ≫ f) u = (C.f ≫ f) v := by
      by_contra! h
      exact h0 { C with
        f := C.f ≫ f
        overK := by rw [Category.assoc,hf,C.overK]
        nonconstant := h } rat
    rw [hd, mapDeg, mapDegConst hn C hconst (realCartier hA.1), csInf_singleton]
  have := varietyFiniteType X
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  obtain ⟨p,_,hpc⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X.S))
    isClosed_univ.isLocallyClosed
  have hconst (x : X.S) : f x = f p := by
    by_contra h
    have hclosed := closedImage f hf p hpc
    obtain ⟨y,hy',hyc⟩ := nonempty_inter_closedPoints
      (Z := f ⁻¹' ({f p} : Set Y.S)ᶜ) ⟨x,h⟩
      (hclosed.isOpen_compl.preimage f.continuous).isLocallyClosed
    obtain ⟨C,⟨s,hs⟩,⟨t,ht⟩⟩ := throughPair X hp hyc hpc
      (fun e => hy' (congrArg f e))
    have he : (C.f ≫ f) s ≠ (C.f ≫ f) t := by
      rw [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hs,ht]
      exact hy'
    let R : Curve Y := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ f,
      by rw [Category.assoc,hf,C.overK],⟨s,t,he⟩⟩
    have hv : R.Vertical π := fun _ _ => overPoint_eq (U := S) (inferInstanceAs (IsIso (𝟙 _))) _ _
    exact (ample_degree hy hA hv).ne' ((hd C).symm.trans (hz.2 C))
  exact fun x y => (hconst x).trans (hconst y).symm

include alg in
-- @proof nr:seesaw | 9882 | hard
/-- A line bundle on the product with a complete smooth curve whose
curve fibres are trivial is pulled back from the parameter variety. -/
theorem seeSaw (hn : IsNormal X.S) (C : Variety k) (hs : Regular C)
    (hd : topologicalKrullDim C.S = 1) (hp : IsHProjective C.toSpec)
    (P : Product X C) (D : Divisor P.W) (hc : Cartier D)
    (hz : ∀ x : X.S, IsClosed ({x} : Set X.S) → P.atFirst D x 0) :
    ∃ A : Divisor X, RestrictsCartier P.fst A D := by
  exact Line.seeSaw hn C hs hd hp P D hc hz

include alg in
-- @proof nr:noLines | 9878 | hard
/-- The classifying space of degree-zero bundles on a smooth complete
curve contains no rational curve. -/
theorem noRationalCurve (C : Variety k) (hs : Regular C) (hd : topologicalKrullDim C.S = 1)
    (hp : IsHProjective C.toSpec) (J : Jacobian C) : ∀ R : Curve J.J, ¬ R.Rational := by
  intro R hr
  exact Completion.noRational hs hd hp J R hr
    (seeSaw (Completion.normalOfRegular hs) R.T (Completion.regularCurve R.normal R.dim)
      R.dim R.proper)

include alg unc in
-- @proof CDL0.9.17 | 9882 | research
/-- For rationally spanning X, the endpoint line bundles in a smooth
connected family are linearly equivalent. This replaces the use of
Albanese duality by the Jacobian of the parameter curve and see-saw. -/
theorem familyTrivial (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hr : RationalSpanning X) (A B : Divisor X) (h : CurveEquiv A B) :
    LinEq A B := by
  refine Family.trivial hn hp A B h curveJacobian ?_ (fun _ => seeSaw)
  intro C hs hd hpc J W a g hg hcount
  obtain ⟨f,hf,hg'⟩ := descendCountable hn hp a g hg J.projective hcount
  have hconst := constantMap hn hp hr J.normal J.projective
    (noRationalCurve C hs hd hpc J) f hf
  intro x y
  rw [← hg']
  exact hconst (a.f x) (a.f y)

include alg unc in
-- @proof nr:torsion | 9874 | hard
/-- A numerically trivial rational Cartier divisor on a normal projective
variety whose numerical curve space is spanned by rational curve classes
has a positive multiple linearly equivalent to zero. -/
theorem rationalTorsion (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (D : Divisor X) (h : QCartier D) (hz : AbsTrivial D) (hr : RationalSpanning X) :
    ∃ m : ℕ, 0 < m ∧ LinEq (m • D) 0 := by
  obtain ⟨r, hrpos, hc⟩ := h
  have ht : AbsTrivial (r • D) := by
    refine ⟨realCartier hc, fun C => ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, degree_smul hn C hz.1, hz.2, mul_zero]
  obtain ⟨m, hm, he⟩ := powerInFamily hn hp _ hc ht
  refine ⟨m*r, Nat.mul_pos hm hrpos, ?_⟩
  rw [← smul_smul]
  exact familyTrivial hn hp hr _ _ he

end BCHM.NR
end
end
