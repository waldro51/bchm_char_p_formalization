module

public import BCHM.Session4.InductionBound
public import BCHM.Quotient
public import BCHM.DropBase
public import BCHM.Session5.FiniteBase
public import BCHM.Session5.DropNef
public import BCHM.Session5.MovConcavity
public import BCHM.Session5.Reserve
public import BCHM.Session5.Sequence
public import BCHM.Session5.SteinBase

/-! A nef upper bound at the general fibre forces the limiting null
quotient to be birational to the base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Y U Z : Variety k} {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

private theorem smallerIsoOpen (a : Modification Y X) (O : Y.S.Opens)
    (ho : (O : Set Y.S).Nonempty) :
    ∃ V : X.S.Opens, (V : Set X.S).Nonempty ∧ IsIso (a.f ∣_ V) ∧ a.f ⁻¹ᵁ V ≤ O := by
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  obtain ⟨W,hw,hi⟩ := isoOpenOfBirational a.f a.birational
  let V : X.S.Opens := W ⊓ ⟨_,(a.f.isClosedMap _ O.isOpen.isClosed_compl).isOpen_compl⟩
  have hn : ((a.f ⁻¹ᵁ W) : Set Y.S).Nonempty := by
    obtain ⟨x,hx⟩ := hw
    obtain ⟨y,rfl⟩ := Resolution.surjective a x
    exact ⟨y,hx⟩
  obtain ⟨y,hy,hyo⟩ := nonempty_preirreducible_inter (a.f ⁻¹ᵁ W).isOpen O.isOpen hn ho
  refine ⟨V,⟨a.f y,hy,?_⟩,Resolution.iso_of_local _ _ (fun x hx => ⟨W,hx.1,hi⟩),?_⟩
  · rintro ⟨z,hz,he⟩
    let u : a.f ⁻¹ᵁ W := ⟨y,hy⟩
    let v : a.f ⁻¹ᵁ W := ⟨z,show a.f z ∈ W from he.symm ▸ (show a.f y ∈ W from hy)⟩
    have e : v = u := (a.f ∣_ W).homeomorph.injective (Subtype.ext
      ((morphismRestrict_base_coe a.f W v).trans (he.trans (morphismRestrict_base_coe a.f W u).symm)))
    have he' : z = y := congrArg Subtype.val e
    exact hz (he'.symm ▸ hyo)
  · intro x hx
    exact by_contra fun he => hx.2 ⟨x,he,rfl⟩

variable [IsAlgClosed k]

theorem FibreBound.null {P : LimitProblem π ζ} (S : MovingSequence P) (B : FibreBound π P.D) :
    VeryGeneral X fun x => ∀ C : Curve X, Meets C x → C.Vertical π → NullCurve S.total C := by
  obtain ⟨M,hm,hM⟩ := pushBound B.a B.normal P.normal P.H
  have h (i : ℕ) : VeryGeneral X fun x => ∀ C : Curve X, Meets C x → C.Vertical π →
      ∃ d, GraphDegree (S.total i) C d ∧ 0 ≤ d ∧ d ≤ S.t i * mapDeg C (C.f ≫ B.a.f) M := by
    let T := S.T i
    obtain ⟨O,ho,hO⟩ := B.upper P.normal P.qfact hm hM T.pos.le T.φ T.neg.1 T.nef
    obtain ⟨V,hv,hi,hle⟩ := smallerIsoOpen T.φ.a O ho
    refine VeryGeneral.ofOpenCurve _ V hv (fun C hc hvert => ?_)
    have : IsIso ((S.total i).a.f ∣_ V) := hi
    obtain ⟨d,hd,hd'⟩ := graphHasDegree P.projective (S.total i) C hvert V hc
    refine ⟨d,hd,hd',?_⟩
    obtain ⟨m,hl,G,hg,rfl⟩ := hd
    let l : C.T.S ⟶ T.φ.W.S := m
    have he : l ≫ T.φ.a.f = C.f := hl.1
    change Restricts (l ≫ T.φ.b.f ≫ T.g) T.L G at hg
    have hk : l ≫ T.φ.W.toSpec = C.T.toSpec := by rw [← T.φ.a.projective.2,← Category.assoc,he,C.overK]
    have hn : ∃ x y, l x ≠ l y := by
      obtain ⟨x,y,hxy⟩ := C.nonconstant
      rw [← he] at hxy
      exact ⟨x,y,fun h => hxy (congrArg T.φ.a.f h)⟩
    let A : Curve T.φ.W := { C with f := l, overK := hk, nonconstant := hn }
    have hv' : A.Vertical (T.φ.a.f ≫ π) := by
      intro x y
      change (l ≫ T.φ.a.f ≫ π) x = (l ≫ T.φ.a.f ≫ π) y
      rw [← Category.assoc,he]
      exact hvert x y
    have ho' : A.f (genericPoint A.T.S) ∈ O := by
      apply hle
      change (l ≫ T.φ.a.f) (genericPoint C.T.S) ∈ V
      rwa [he]
    have h := hO A ho' hv'
    have hk' : (l ≫ T.φ.b.f) ≫ T.φ.Y.toSpec = C.T.toSpec := by
      rw [Category.assoc,T.φ.b.projective.2,hk]
    change mapDeg C (l ≫ T.φ.b.f) _ ≤ S.t i * mapDeg C (l ≫ T.φ.a.f ≫ B.a.f) M at h
    rw [← Category.assoc l T.φ.a.f,he,
      mapDegRestriction P.normal T.φ.normal T.stein.2.1 C hk' T.stein.1.2 T.pull,
      Category.assoc,mapDegEval P.normal T.stein.2.1 C (by
        rw [← Category.assoc,Category.assoc _ T.g,T.stein.1.2,hk']) hg] at h
    exact h
  obtain ⟨D,hd,he⟩ := VeryGeneral.forallNat _ h
  refine ⟨D,hd,fun x hx hu C hc hv => ⟨hv,?_⟩⟩
  choose d hg hn hle using fun i => he x hx hu i C hc hv
  exact ⟨d,hg,squeeze_zero hn hle (by simpa using S.tends.mul_const (mapDeg C (C.f ≫ B.a.f) M))⟩

variable [Uncountable k]

theorem allVerticalQuotient (hx : IsNormal X.S) (hc : Contraction π)
    (hd : topologicalKrullDim U.S < topologicalKrullDim X.S) (G : ℕ → Polarized π)
    (hz : VeryGeneral X fun x => ∀ C : Curve X, Meets C x → C.Vertical π → NullCurve G C) :
    ∃ Q : MapGraph π, NullQuotient G Q ∧ topologicalKrullDim Q.Y.S ≤ topologicalKrullDim U.S := by
  have hf : NullFamily G := by
    refine familyOfNullCurves hc.1 hx G ?_
    intro hn
    obtain ⟨D,hD,hu⟩ := (hn.inter hz).inter (genericFibreDimension π hc hx)
    obtain ⟨x,_,hcl,h⟩ := NR.avoidClosed D hD ⊤ Set.univ_nonempty
    obtain ⟨⟨hno,hzero⟩,hi,_⟩ := hu x hcl h
    have := NR.varietyFiniteType X
    have := LocallyOfFiniteType.jacobsonSpace X.toSpec
    have hsub : π ⁻¹' {π x} ⊆ ({x} : Set X.S) := by
      by_contra hs
      obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hs
      obtain ⟨u,⟨hu,hu'⟩,hc'⟩ := nonempty_inter_closedPoints
        (Z := (π ⁻¹' {π x}) ∩ ({x} : Set X.S)ᶜ) ⟨y,hy,hy'⟩
        (((NR.closedImage π hc.1.2 x hcl).preimage π.continuous).isLocallyClosed.inter
          hcl.isOpen_compl.isLocallyClosed)
      obtain ⟨C,hm,_,hv⟩ := verticalPair π hc.1 hcl hc' (fun he => hu' he.symm) hu hi
      exact hno ⟨C,hm,hzero C hm hv⟩
    obtain ⟨a,_⟩ := birationalOfFiniteFibre hc (𝟙 X.S)
      (contractionOfModification (Modification.identity X) hx) hc.1 (Category.id_comp _)
      (π x) ((Set.finite_singleton x).subset hsub)
    exact hd.ne (Session4.dimensionOfModification a).symm
  obtain ⟨Q,hq⟩ := nullReduction hc.1 hx G hf
  let d := Q.a.f ≫ π
  have hd' := contractionComp (contractionOfModification Q.a hx) hc
  have := isProper_of_isProjectiveMorphism Q.a.f Q.a.projective.1
  obtain ⟨O,ho,hi⟩ := isoOpenOfBirational Q.a.f Q.a.birational
  have h' := (hz.inter hq.2.2.2).pull Q.a.f Q.a.projective.2 (Resolution.surjective Q.a).denseRange
  obtain ⟨D,hD,hu⟩ := (genericFibreDimension d hd' Q.normal).inter h'
  have hne : ((Q.a.f ⁻¹ᵁ O) : Set Q.W.S).Nonempty := by
    obtain ⟨x,hx⟩ := ho
    obtain ⟨y,rfl⟩ := Resolution.surjective Q.a x
    exact ⟨y,hx⟩
  obtain ⟨w,hw,hcl,h⟩ := NR.avoidClosed D hD _ hne
  obtain ⟨⟨hir,_⟩,hz',hv⟩ := hu w hcl h
  have hsub := containsFibre π hc hx Q hq.1 O w hw hcl hir
    (fun C hm hver => hv C hm (hz' C hm hver))
  have hfin : (Q.ρ ⁻¹' {d w}).Finite := by
    apply (Set.finite_singleton (Q.b w)).subset
    intro y hy
    obtain ⟨u,rfl⟩ := hq.1.2.2.1 y
    change (Q.b ≫ Q.ρ) u = d w at hy
    rw [Q.compatible] at hy
    exact hsub hy
  obtain ⟨b,_⟩ := birationalOfFiniteFibre hd' Q.b hq.1 Q.projective Q.compatible (d w) hfin
  exact ⟨Q,hq,(Session4.dimensionOfModification b).le⟩

theorem effectiveOfFibreBound {p : ℕ} [CharP k p] [InductionBound.{u} p] (hp : p.Prime) (hr : InScope p X)
    (hc : Contraction π) (hf : QFactorial X) (hproj : IsHProjective X.toSpec)
    (hd : topologicalKrullDim U.S < topologicalKrullDim X.S)
    (K B : Divisor X) (hk : KltPair K B) (hb : Big π B)
    (hpe : PseudoEffective π (K+B)) (h : FibreBound π (K+B)) :
    EffectiveOver π (K+B) := by
  obtain ⟨P,_,he⟩ := identityProblem hp hr.inRange hc.1 hf K B hk hb hpe hproj
  obtain ⟨S⟩ := chooseSequence hp hr P
  obtain ⟨A⟩ := h.linear P.normal (P.adjoint.symm.trans he)
  obtain ⟨Q,hq,hq'⟩ := allVerticalQuotient P.normal hc hd _ (A.null S)
  obtain ⟨E,hE,he'⟩ := finiteQuotient hp hr hc.2.2.1 P S Q hq hq'
  exact ⟨E,hE,he.symm.trans he'⟩

end BCHM.NV
end
