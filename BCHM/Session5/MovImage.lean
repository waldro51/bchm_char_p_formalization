module

public import BCHM.Numerical
public import BCHM.Session5.MovClosed
public import BCHM.Moving
import BCHM.Session1.ChartClearing
import BCHM.Session5.MovStrict
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension

/-! Replacing the target with the reduced image preserves the moving problem. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Z U V : Variety k}
variable {π : X.S ⟶ U.S}

section
variable {j : V.S ⟶ U.S} {q : X.S ⟶ V.S}
variable {D : Divisor X}

theorem verticalOnImage [IsClosedImmersion j] (hq : q ≫ j = π) (C : Curve X) :
    C.Vertical π ↔ C.Vertical q := by
  subst π
  exact ⟨fun h x y => j.isClosedEmbedding.injective (h x y),fun h x y => congrArg j (h x y)⟩

theorem ampleOnImage [IsAlgClosed k] [IsClosedImmersion j] (hj : ProjectiveOver j)
    (hq : q ≫ j = π) (hπ : ProjectiveOver π) (hx : IsNormal X.S) :
    Ample π D ↔ Ample q D := by
  have h : Cone π = Cone q := by simp only [Cone, ConeOn, verticalOnImage hq]
  constructor
  · intro hd
    rw [ampleConeCriterion _ (projectiveOnImage hj hq hπ) hx _ (Session1.ampleReal hd),← h]
    exact (ampleConeCriterion _ hπ hx _ (Session1.ampleReal hd)).mp hd
  · intro hd
    rw [ampleConeCriterion _ hπ hx _ (Session1.ampleReal hd),h]
    exact (ampleConeCriterion _ (projectiveOnImage hj hq hπ) hx _ (Session1.ampleReal hd)).mp hd

theorem bigOnImage [IsAlgClosed k] [IsClosedImmersion j] (hj : ProjectiveOver j)
    (hq : q ≫ j = π) (hπ : ProjectiveOver π) (hx : IsNormal X.S) :
    Big π D ↔ Big q D := by
  simp only [Big,ampleOnImage hj hq hπ hx]

theorem twistOnImage (hq : q ≫ j = π) (hd : BaseTwist π D) : BaseTwist q D := by
  subst π
  obtain ⟨hc,I,O,t,ho,he,g,hg,hr⟩ := hd
  refine ⟨hc,I,fun i => j ⁻¹ᵁ O i,t,?_,he,fun i l =>
    Units.map (j.app (O i ⊓ O l)).hom.toMonoidHom (g i l),?_,?_⟩
  · refine top_unique fun u _ => Opens.mem_iSup.mpr ?_
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show j u ∈ iSup O by rw [ho]; trivial)
    exact ⟨i,hi⟩
  · intro i l x h m hm
    have hh := congrArg (j.stalkMap x) (hg i l (j x) h m hm)
    rw [map_mul,j.germ_stalkMap_apply (O i ⊓ O l) x h,
      j.germ_stalkMap_apply (O l ⊓ O m) x ⟨h.2,hm⟩,
      j.germ_stalkMap_apply (O i ⊓ O m) x ⟨h.1,hm⟩] at hh
    exact hh
  · intro i l h
    exact @hr i l h

theorem linearOnImage {H : Divisor X} (hq : q ≫ j = π) (hd : RelLinEq π D H) :
    RelLinEq q D H := by
  obtain ⟨n,c,A,h,r⟩ := hd
  exact ⟨n,c,A,fun i => twistOnImage hq (h i),r⟩

theorem generatedOnImage (hq : q ≫ j = π) (hx : IsNormal X.S) (hd : Generated π D) :
    Generated q D := by
  subst π
  refine ⟨hd.1,fun W x hW => ?_⟩
  obtain ⟨O,ho,hm,-⟩ := exists_isAffineOpen_mem_and_subset (show j (q x) ∈ (⊤ : U.S.Opens) from trivial)
  obtain ⟨s,hs,hs',A,hxA,hA⟩ := hd.2 ⟨O,ho⟩ x hm
  obtain ⟨a,ha,ha'⟩ := W.property.exists_basicOpen_le (V := j ⁻¹ᵁ O) ⟨q x,hm⟩ hW
  let b := q.app W.val a
  have hb : X.S.basicOpen b = q ⁻¹ᵁ V.S.basicOpen a := (q.preimage_basicOpen a).symm
  have hxb : x ∈ X.S.basicOpen b := hb.symm ▸ (show x ∈ q ⁻¹ᵁ V.S.basicOpen a from ha')
  obtain ⟨g,hg,hz,hp⟩ := Session1.basic_boundary hx b x hxb
  have hc (P : Prime X) (hP : P.val ∈ X.S.basicOpen b) : 0 ≤ (ord P s : ℝ) + D P := by
    have hh : P.val ∈ (q ≫ j) ⁻¹ᵁ O :=
      ha (show P.val ∈ q ⁻¹ᵁ V.S.basicOpen a from hb ▸ hP)
    simpa using (unroundedSectionTest _ _ _ _ hs').mp hs P hh
  obtain ⟨n,hn⟩ := Session1.clear_poles (V := X.S.basicOpen b) (W := q ⁻¹ᵁ W.val)
    D 0 s g hs' hg hc (fun P h => by simp [hz P h]) (fun P h h' => by
      rw [Finsupp.zero_apply,add_zero]
      exact_mod_cast hp P h h')
  have ht := mul_ne_zero hs' (pow_ne_zero n hg)
  refine ⟨s * g ^ n,(unroundedSectionTest _ _ _ _ ht).mpr ?_,ht,A ⊓ X.S.basicOpen b,
    ⟨hxA,hxb⟩,fun P h => ?_⟩
  · simpa only [Nat.cast_one,one_mul,smul_zero,add_zero] using hn
  · have e : Scheme.ord g P.val = 0 := hz P h.2
    rw [ord,Scheme.ord_mul hs' (pow_ne_zero _ hg),Scheme.ord_pow,e,mul_zero,add_zero]
    exact hA P h.1

theorem semiampleOnImage (hq : q ≫ j = π) (hx : IsNormal X.S) (hd : Semiample π D) :
    Semiample q D := by
  obtain ⟨m,c,A,hc,he⟩ := hd
  refine ⟨m,c,A,fun i => ⟨(hc i).1,?_⟩,linearOnImage hq he⟩
  obtain ⟨d,hd,hg⟩ := (hc i).2
  exact ⟨d,hd,generatedOnImage hq hx hg⟩

end

end BCHM.NV
end

/-! Run the moving slope criterion over the reduced image. In relative
dimension zero the slope condition is vacuous on the quasi-finite locus. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] [IsAlgClosed k] {X Z U V : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

section
variable (P : LimitProblem π ζ)
variable {j : V.S ⟶ U.S} [IsClosedImmersion j] (hj : ProjectiveOver j)
variable {z : Z.S ⟶ V.S} (hz : z ≫ j = ζ)
variable {q : X.S ⟶ V.S} (hq : q ≫ j = π)

def LimitProblem.onImage : LimitProblem q z where
  f := P.f
  contraction := P.contraction
  comp := by apply (cancel_mono j).mp; rw [Category.assoc,hz,hq,P.comp]
  base := projectiveOnImage hj hz P.base
  normal := P.normal
  qfact := P.qfact
  K := P.K
  B := P.B
  klt := P.klt
  big := (bigOnImage hj hq P.projective P.normal).mp P.big
  M := P.M
  pseudo := by
    refine ⟨P.pseudo.1,fun A hA e he => ?_⟩
    exact (bigOnImage hj hz P.base P.contraction.2.1).mp
      (P.pseudo.2 _ ((ampleOnImage hj hz P.base P.contraction.2.1).mpr hA) _ he)
  D := P.D
  pull := P.pull
  adjoint := linearOnImage hq P.adjoint
  A := P.A
  ample := P.ample
  eff := P.eff
  H := P.H
  pullH := P.pullH
  effH := P.effH
  margin := by
    obtain ⟨a,ha,he,hb⟩ := P.margin
    exact ⟨a,ha,he,(bigOnImage hj hq P.projective P.normal).mp hb⟩

variable {P} {t : ℝ} (T : PositivePart P t)

omit [IsAlgClosed k] in
include hq in
theorem PositivePart.factorBase : ∃ b : T.C.S ⟶ V.S, b ≫ j = T.b := by
  apply closedFactor
  rintro _ ⟨y,rfl⟩
  obtain ⟨x,rfl⟩ := T.stein.2.2.1 y
  obtain ⟨w,rfl⟩ := Resolution.surjective T.φ.b x
  refine ⟨q (T.φ.a.f w),?_⟩
  change (T.φ.a.f ≫ q ≫ j) w = (T.φ.b.f ≫ T.g ≫ T.b) w
  rw [hq,T.comp,T.φ.overBase]

variable {b : T.C.S ⟶ V.S} (hb : b ≫ j = T.b)

def PositivePart.onImage : PositivePart (P.onImage hj hz hq) t :=
  let hρ : (T.g ≫ b) ≫ j = T.φ.ρ := by rw [Category.assoc,hb,T.comp]
  let φ : BirationalContraction q := {
    Y := T.φ.Y
    normal := T.φ.normal
    ρ := T.g ≫ b
    projective := projectiveOnImage hj hρ T.φ.projective
    W := T.φ.W
    normalW := T.φ.normalW
    a := T.φ.a
    b := T.φ.b
    overBase := by
      apply (cancel_mono j).mp
      rw [Category.assoc,Category.assoc,hq,hρ,T.φ.overBase]
    noExtraction := T.φ.noExtraction }
  { pos := T.pos
    klt := T.klt
    φ := φ
    model := by
      obtain ⟨hqf,K,B,hk,hK,hB,hB',hklt,hneg,hnef⟩ := T.model
      refine ⟨hqf,K,B,hk,hK,hB,hB',hklt,hneg,hnef.1,fun A ha e he => ?_⟩
      exact (ampleOnImage hj hρ T.φ.projective T.φ.normal).mp
        (hnef.2 _ ((ampleOnImage hj hρ T.φ.projective T.φ.normal).mpr ha) _ he)
    D := T.D
    H := T.H
    td := T.td
    th := T.th
    neg := T.neg
    free := semiampleOnImage hρ T.φ.normal T.free
    C := T.C
    g := T.g
    stein := T.stein
    b := b
    projective := projectiveOnImage hj hb T.projective
    comp := rfl
    L := T.L
    ample := (ampleOnImage hj hb T.projective T.stein.2.1).mp T.ample
    pull := T.pull }

theorem inducedOnImage (G : Polarized ζ) (h : Induced T G) :
    ∃ H : Polarized z, Induced (T.onImage hj hz hq hb) H ∧
      ∀ (C : Curve Z) (d : ℝ), GraphDegree H C d ↔ GraphDegree G C d := by
  obtain ⟨u,a,R,c,f,ha,hu,hr,he,hf⟩ := h
  have hρ : (u.hom ≫ b) ≫ j = G.ρ := by rw [Category.assoc,hb,hu]
  let H : Polarized z := {
    W := G.W
    normal := G.normal
    a := G.a
    Y := G.Y
    normalY := G.normalY
    ρ := u.hom ≫ b
    projective := projectiveOnImage hj hρ G.projective
    b := G.b
    compatible := by
      apply (cancel_mono j).mp
      rw [Category.assoc G.b,hρ,Category.assoc G.a.f,hz,G.compatible]
    L := G.L
    ample := (ampleOnImage hj hρ G.projective G.normalY).mp G.ample }
  exact ⟨H,⟨u,a,R,c,f,ha,rfl,hr,he,hf⟩,fun _ _ => Iff.rfl⟩

theorem sequenceOnImage (S : MovingSequence P) :
    ∃ R : MovingSequence (P.onImage hj hz hq), NullFamily R.G → NullFamily S.G := by
  choose b hb using fun i => (S.T i).factorBase hq
  choose H hH hdeg using fun i => inducedOnImage hj hz hq (S.T i) (hb i) _ (S.map i)
  let R : MovingSequence (P.onImage hj hz hq) := {
    t := S.t
    rational := S.rational
    decreasing := S.decreasing
    tends := S.tends
    T := fun i => (S.T i).onImage hj hz hq (hb i)
    G := H
    map := hH }
  refine ⟨R,?_⟩
  rintro ⟨B,T,g,h,β,hg,hf,hk,he,hd,hvg⟩
  refine ⟨B,T,g,h,β ≫ j,hg,hf,hk,?_,hd,hvg.imp ?_⟩
  · rw [← hz,← Category.assoc,he,Category.assoc]
  rintro y ⟨C,i,hi,hi',hv,d,hd,ht⟩
  exact ⟨C,i,hi,hi',(verticalOnImage hz C).mpr hv,d,fun i => (hdeg i C _).mp (hd i),ht⟩

end

set_option backward.isDefEq.respectTransparency.types false in
omit [IsAlgClosed k] in
theorem noVerticalCurve (hp : ProjectiveOver ζ) (hs : Function.Surjective ζ)
    (hd : topologicalKrullDim Z.S ≤ topologicalKrullDim U.S) :
    VeryGeneral Z fun z => ∀ C : Curve Z, C.Vertical ζ → Meets C z → False := by
  have := NR.varietyFiniteType Z
  have := NR.varietyFiniteType U
  have := isProper_of_isProjectiveMorphism ζ hp.1
  have hdim : ((topologicalKrullDim Z.S).unbotD 0).toNat ≤
      ((topologicalKrullDim U.S).unbotD 0).toNat := by
    rw [dimensionNat Z,dimensionNat U] at hd
    exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hd)
  obtain ⟨ho,hdense⟩ := isOpen_and_dense_setOf_topologicalKrullDimAt_fiber_eq k
    Z.toSpec U.toSpec ζ hp.2 0 (by rw [dimImage ζ hs,Nat.sub_eq_zero_of_le hdim])
  refine ⟨fun _ => _ᶜ,fun _ => ⟨ho.isClosed_compl,?_⟩,?_⟩
  · obtain ⟨z,hz⟩ := hdense.nonempty
    exact fun e => e.ge (Set.mem_univ z) hz
  rintro z hz h C hc ⟨x,rfl⟩
  let y := ζ (C.f x)
  have : LocallyOfFiniteType (ζ.fiberToSpecResidueField y) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  have : IsLocallyNoetherian (ζ.fiber y) :=
    LocallyOfFiniteType.isLocallyNoetherian (ζ.fiberToSpecResidueField y)
  have he : topologicalKrullDimAt (ζ.fiber y) (ζ.asFiber (C.f x)) = 0 := by
    simpa only [Nat.cast_zero] using (show topologicalKrullDimAt (ζ.fiber y)
      (ζ.asFiber (C.f x)) = ((0 : ℕ) : WithBot ℕ∞) from not_not.mp (h 0))
  have hsingle : IsOpen ({ζ.asFiber (C.f x)} : Set (ζ.fiber y)) :=
    (topologicalKrullDimAt_eq_zero_iff_isIsolatedPoint _ _).mp he
  let r (t : C.T.S) : ζ ⁻¹' {y} := ⟨C.f t,hc t x⟩
  have hcont : Continuous r := C.f.continuous.subtype_mk _
  have hpoint : IsOpen ({r x} : Set (ζ ⁻¹' {y})) := by
    rw [← (ζ.fiberHomeo y).symm.isOpen_image,Set.image_singleton]
    exact hsingle
  have hgen : r (genericPoint C.T.S) = r x :=
    ((genericPoint_specializes x).map hcont).mem_open hpoint (Set.mem_singleton _)
  have hall (t : C.T.S) : C.f t = C.f x :=
    ((genericPoint_specializes t).map C.f.continuous).mem_closed hz (congrArg Subtype.val hgen)
  obtain ⟨u,v,hu⟩ := C.nonconstant
  exact hu ((hall u).trans (hall v).symm)

end BCHM.NV
end
