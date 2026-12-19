module

public import BCHM.Session1.BBStage
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Tactic.Linarith
public import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Composite
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen

/-! Advancing the lists of marks and total exceptional transforms. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Products Bounded Line
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W : Variety k} {H : Divisor X}
  {N m : ℕ} {d : ℝ} {s : Fin N → X.F} {F : Pencil H m d}
  {I : IntersectionForm Y 2} {x : Y.S} {hc : IsClosed ({x} : Set Y.S)}

def composite (a : Modification Y X) (b : Modification W Y) : Modification W X where
  f := b.f ≫ a.f
  projective := ⟨IsProjectiveMorphism.comp b.projective.1 a.projective.1,
    by rw [Category.assoc,a.projective.2,b.projective.2]⟩
  pull := a.pull.trans b.pull
  generic := by
    rw [← Category.assoc,b.generic,Category.assoc,a.generic,← Category.assoc,← Spec.map_comp]
    rfl

theorem Step.system (P : Step I x hc) {V : Variety k}
    {j : V.S ⟶ Y.S} {g : V.S ⟶ X.S} {M : Divisor Y} {T : Divisor P.W}
    (h : Display H s g j M) (hT : Transform P.a M T)
    (hbad : ∀ l, ¬ GeneratesAt M 1 (h.w l) x) :
    ∃ (b : ℕ) (j' : V.S ⟶ P.W.S), 0 < b ∧ j' ≫ P.a.f = j ∧
      Nonempty (Display H s g j' (T-b • P.Q.divisor)) := by
  refine h.step P.normal P.a hT P.Q P.hcQ ?_ ?_ ?_ ?_ P.other
  · rw [P.center];exact hc
  · rw [P.center];exact P.frames
  · have hi (y : Y.S) (e : y = x) (hy : IsClosed ({y} : Set Y.S)) :
        IsIso (P.a.f ∣_ (⟨{y}ᶜ,hy.isOpen_compl⟩ : Y.S.Opens)) := by
      subst y
      exact P.off
    exact hi _ P.center (by rw [P.center]; exact hc)
  rw [P.center];exact hbad

namespace Stage
variable (A : Stage F s Y)
include A

theorem distinct (i j) (hij : i ≠ j) (hx : x ∈ Set.range (A.marks i).f) :
    x ∉ Set.range (A.marks j).f := by
  obtain ⟨u,hu⟩ := hx
  rintro ⟨v,hv⟩
  apply hij
  apply F.marks.injective
  apply Subtype.ext
  rw [← A.image i u,← A.image j v,hu,hv]

theorem advance (P : Step A.I x hc)
    (hbad : ∀ i, ¬ GeneratesAt A.L 1 (A.showMap.w i) x) :
    ∃ B : Stage F s P.W, B.I.pair B.D B.L B.L + 1 ≤ A.I.pair A.D A.L A.L := by
  let a := composite A.a P.a
  obtain ⟨D,hD,hsplit⟩ := A.transSplit P.a a rfl
  obtain ⟨T,hT⟩ := transform P.a A.normal A.cartierL
  obtain ⟨b,j,hb,hj,⟨hmap⟩⟩ := P.system A.showMap hT hbad
  choose E hE using fun i => transform P.a A.normal (A.cartier i)
  let Z (i : Fin A.r) := Classical.choice (P.lift (A.exc i) (A.closed i))
  have hi (i : Fin m) : IsClosedImmersion (A.marks i).f := by
    have := A.embed i
    have := isProper_of_isProjectiveMorphism _ A.a.projective.1
    exact IsClosedImmersion.of_comp _ A.a.f
  let U (i : Fin m) := Classical.choice (P.lift (A.marks i) (hi i))
  let p (i) := x ∈ Set.range (A.exc i).f
  let q (i) := x ∈ Set.range (A.marks i).f
  let E' := append E P.Q.divisor
  let b' := append A.b b
  let L := T-b • P.Q.divisor
  have hcorr : L = D - ∑ i, b' i • E' i :=
    trans_correction A.b A.positive hD hE (by rw [← A.correction];exact hT) b P.Q.divisor
  have hnew : P.J.pair D L L + 1 ≤ A.I.pair A.D A.L A.L := by
    rw [P.decreases hD hT b]
    have h : (1:ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  let Z' := append (fun i => (Z i).curve) P.C
  have huh (i) : (U i).curve.f ≫ a.f = (A.marks i).f ≫ A.a.f := by
    change (U i).f ≫ P.a.f ≫ _ = _
    rw [← Category.assoc,(U i).comp]
  refine ⟨{ reg := P.reg, normal := P.normal, proj := P.proj, I := P.J, a := a, j := j,
            base := by change j ≫ P.a.f ≫ _ = _;rw [← Category.assoc,hj,A.base]
            domain := preserveDomain A.showMap A.a A.domain P.a j hj hc hbad P.off
            L := L, showMap := hmap, D := D, split := hsplit, r := A.r+1,
            b := b', positive := ?_, E := E', cartier := ?_, correction := hcorr,
            orthogonal := ?_, diagonal := ?_, near := extendNear A.near p,
            later := next_later _ _ A.later, exc := Z', closed := ?_, rational := ?_,
            degreeOn := ?_, through := fun i => more (A.through i) (q i),
            disjoint := fun i l hil => more_disjoint _ _ _ _ (A.disjoint i l hil)
              (A.distinct _ _ hil)
            marks := fun i => (U i).curve, embed := ?_, image := ?_,
            initial := fun i => ((U i).old A.normal P.normal hD.restrict).trans (A.initial i)
            hits := ?_ },hnew⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa [b'] using hb
    | cast i => simpa [b'] using A.positive i
  · intro i
    induction i using Fin.lastCases with
    | last => simpa [E'] using P.hcQ
    | cast i => simpa [E'] using (hE i).target
  · intro i
    induction i using Fin.lastCases with
    | last => simpa [E'] using P.orthogonal hD hD
    | cast i => simpa [E'] using (P.pair hD hD (hE i)).trans (A.orthogonal i)
  · intro i l
    induction i using Fin.lastCases <;> induction l using Fin.lastCases with
    | last => simp [E',P.square,P.orthogonal hD (hE _)]
    | cast l =>
      simp [E']
      first
      | rw [P.J.pair_comm,P.orthogonal hD (hE l),if_neg (Fin.castSucc_ne_last l).symm]
      | rw [P.pair hD (hE _) (hE l),A.diagonal]
  · intro i
    induction i using Fin.lastCases with
    | last =>
      have hz : Z' (Fin.last A.r) = P.C := append_last _ _
      exact (congrArg (fun c : Curve P.W => IsClosedImmersion c.f) hz).mpr P.closed
    | cast i =>
      have hz : Z' i.castSucc = (Z i).curve := append_cast _ _ _
      exact (congrArg (fun c : Curve P.W => IsClosedImmersion c.f) hz).mpr (Z i).immersion
  · intro i
    induction i using Fin.lastCases with
    | last => simpa [Z'] using P.rational
    | cast i => simp only [Z',append_cast];exact A.rational i
  · intro i
    induction i using Fin.lastCases with
    | last => simpa [Z',b',extendNear,L] using P.degree_new hT b
    | cast i =>
      simp only [Z',b',extendNear,append_cast,more_sum,L]
      rw [P.degree_old hT b _ (A.closed i) (Z i),A.degreeOn,sub_add_eq_sub_sub]
  · intro i
    rw [huh]
    exact A.embed i
  · intro i y
    change F.a (((U i).curve.f ≫ a.f) y) = _
    rw [huh]
    exact A.image i y
  intro i l
  induction l using Fin.lastCases with
  | last =>
    simpa only [E',append_last,more_last,q] using (U i).hit (hi i) P.normal P.hcQ P.frames hc
  | cast l =>
    simp only [E',append_cast,more_cast]
    exact ((U i).old A.normal P.normal (hE l).restrict).trans (A.hits i l)

end Stage
end BCHM.BB.Centres
end

/-! The initial system and marks on a product of curves. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Products Bounded Line
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X S T P : Variety k} {H : Divisor X}
  {N m : ℕ} {d : ℝ} {s : Fin N → X.F} {F : Pencil H m d}

theorem fibreOverPoint (f : S.S ⟶ Spec (.of k)) (x : S.S) :
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = topologicalKrullDim S.S := by
  have hu : (f : S.S → Spec (.of k)) ⁻¹' {f x} = Set.univ :=
    Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
  let e := (f.fiberHomeo (f x)).trans ((Homeomorph.setCongr hu).trans
    (Homeomorph.Set.univ S.S))
  have := S.locallyFiniteType
  rw [topologicalKrullDimAt_eq_of_homeomorph e,
    ← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k S.S S.toSpec]

theorem dimensionProduct (C : Product T P S) : topologicalKrullDim S.S = 2 := by
  have := T.locallyFiniteType
  have := P.locallyFiniteType
  have : Flat C.b := MorphismProperty.of_isPullback C.prod inferInstance
  have : LocallyOfFiniteType C.b := MorphismProperty.of_isPullback C.prod inferInstance
  let z := genericPoint S.S
  have h := topologicalKrullDimAt_fiber_comp_eq_add_of_isFlatAt C.b P.toSpec z
    (Flat.stalkMap _ z)
  rw [topologicalKrullDimAt_fiber_eq_of_isPullback C.prod z,
    fibreOverPoint,fibreOverPoint,fibreOverPoint,C.dT,C.dP] at h
  norm_num at h
  exact h

theorem regularProduct (C : Product T P S) : IsRegular S.S := by
  have := T.locallyFiniteType
  have := P.locallyFiniteType
  have hr := isRegular_pullback_of_isRegular T.toSpec P.toSpec
    (regularCurve C.nT C.dT) (regularCurve C.nP C.dP)
  refine ((isRegular_tfae S.S).out 2 1 rfl rfl).mp ⟨inferInstance,fun z => ?_⟩
  let f := C.prod.isoPullback.hom
  have := (((isRegular_tfae _).out 1 2 rfl rfl).mp hr).2 (f z)
  exact IsRegularLocalRing.of_ringEquiv (asIso (f.stalkMap z)).commRingCatIsoToRingEquiv

theorem idRestriction {A : Divisor S} (hn : IsNormal S.S) (h : Cartier A) :
    RestrictsCartier (𝟙 S.S) A A := by
  have hp : Pull (𝟙 S.S) (AlgHom.id k S.F) A A := by
    refine ⟨?_,hn,h,h,fun x t ht => ht⟩
    unfold Degree.Compatible
    change _ = Spec.map (𝟙 _) ≫ _
    simp
  exact hp.restrict

theorem productMark (C : Product T P S) {A : Divisor T} {B : Divisor P} {M L : Divisor S}
    (h : Pull C.a C.i A M) (h' : Pull C.b C.flip.i B L) (Q : Prime T) :
    ∃ Z : Curve S, IsClosedImmersion Z.f ∧ (∀ y, C.a (Z.f y) = Q.val) ∧
      degree Z (M+L) = sumDegree B := by
  obtain ⟨q,hq,hq'⟩ := C.flip.fiber Q
  change q ≫ C.b = _ at hq
  have := isProper_of_isProjectiveMorphism _ C.pT
  have : IsSeparated C.b := MorphismProperty.of_isPullback C.prod inferInstance
  have hq'' : IsClosedImmersion (q ≫ C.b) := by rw [hq];infer_instance
  have hi := IsClosedImmersion.of_comp q C.b
  have he (y) : C.a (q y) = Q.val := by
    apply (hq' _).mpr
    change q (C.b (q y)) = _
    rw [← Scheme.Hom.comp_apply q C.b,hq]
    rfl
  let Z : Curve S := ⟨P,C.nP,C.dP,C.pP,q,by
    rw [← C.overK,C.prod.w,← Category.assoc,hq,Category.id_comp],by
      obtain ⟨u,v,huv⟩ := Dimension.CurveTheory.nonconstantIdentity C.dP
      exact ⟨u,v,fun e => huv (q.isClosedEmbedding.injective e)⟩⟩
  refine ⟨Z,hi,he,?_⟩
  have hz := Step.fixedDegree C.nT C.normal h.restrict Z
    (fun y z => (he y).trans (he z).symm)
  have hr : RestrictsCartier Z.f L B := restrictCartierThrough C.nP h'.restrict
    (by change RestrictsCartier (q ≫ C.b) B B;rw [hq];exact idRestriction C.nP h'.source)
  have hv := linearDegree C.normal Z _ _ 1 (realCartier h.target) (realCartier h'.target)
  rw [one_smul,hz,one_mul,zero_add] at hv
  rw [hv]
  exact (degreeRestriction Z _ (realCartier h'.target) C.normal).2 B
    ⟨1,fun _ => 1,fun _ => L,fun _ => B,fun _ => hr,by simp,by simp⟩

def identity (S : Variety k) : Modification S S where
  f := 𝟙 _
  projective := ⟨Resolution.finiteProjective (X := S) (𝟙 S.S),Category.id_comp _⟩
  pull := RingEquiv.refl _
  generic := by
    change _ = Spec.map (𝟙 _) ≫ _
    simp

theorem initialStage (F : Pencil H m d)
    (hcoords : ∀ G, RestrictsCartier F.g H G →
      ∃ w : Fin N → F.V.F, (∀ i, IsSection G ⊤ 1 (w i)) ∧
        (∀ y, ∃ i, GeneratesAt G 1 (w i) y) ∧
        ∃ i, GeneratesAt H 1 (s i) (F.g (genericPoint F.V.S)) ∧ w i ≠ 0 ∧
          ∀ l, RestrictsFunction F.g (s l / s i) (w l / w i)) :
    Nonempty (Stage F s F.S) := by
  let C : Product F.T F.P F.S :=
    ⟨F.a,F.b,F.prod,F.overK,F.projT,F.projP,F.normT,F.normP,F.dimT,F.dimP⟩
  obtain ⟨M,L,hM,hL,h⟩ := F.splits
  obtain ⟨A,hA⟩ := pull (i := C.i) C.compatible C.nT hM.1
  obtain ⟨B,hB⟩ := pull (i := C.flip.i) C.flip.compatible C.nP hL.1
  have he : RestrictsCartier F.j (A+B) (M+L) :=
    restrict_add (restrictCartierThrough C.nT hA.restrict hM)
      (restrictCartierThrough C.nP hB.restrict hL)
  obtain ⟨w,hw,hgen,i,hi,hwi,hr⟩ := hcoords _ h
  obtain ⟨D⟩ := Display.start C.normal (dimensionProduct C)
    F.openImm F.base F.finite he w hw hgen i hi hwi hr
  obtain ⟨I⟩ := intersectionExists C.normal C.projective 2 (by simpa using dimensionProduct C)
  choose Z hi hz hd using fun i => productMark C hA hB (F.marks i)
  refine ⟨{ reg := regularProduct C, normal := C.normal, proj := C.projective, I := I,
            a := identity _, j := F.j, base := Category.comp_id _, domain := fun _ h => h,
            L := A+B, showMap := D, D := A+B, split := ?_, r := 0, b := Fin.elim0,
            positive := fun i => Fin.elim0 i, E := Fin.elim0, cartier := fun i => Fin.elim0 i,
            correction := by simp
            orthogonal := fun i => Fin.elim0 i, diagonal := fun i => Fin.elim0 i, near := Fin.elim0,
            later := fun i => Fin.elim0 i, exc := Fin.elim0, closed := fun i => Fin.elim0 i,
            rational := fun i => Fin.elim0 i, degreeOn := fun i => Fin.elim0 i, through := fun _ => ∅,
            disjoint := by simp
            marks := Z, embed := ?_, image := hz, initial := hd, hits := fun _ j => Fin.elim0 j }⟩
  · change ∃ A' B' i j, Pull (𝟙 _ ≫ _) i _ A' ∧ Pull (𝟙 _ ≫ _) j _ B' ∧ _ = A' + B'
    rw [Category.id_comp,Category.id_comp]
    exact ⟨A,B,_,_,hA,hB,rfl⟩
  intro i
  change IsClosedImmersion ((Z i).f ≫ 𝟙 _)
  rw [Category.comp_id]
  exact hi i

end BCHM.BB.Centres
end

/-! Termination by the nonnegative moving square. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Products Bounded Line
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k} {H : Divisor X}
  {N m : ℕ} {d : ℝ} {s : Fin N → X.F} {F : Pencil H m d}

theorem eliminate (steps : ∀ (Y : Variety k), IsRegular Y.S → IsNormal Y.S →
    IsHProjective Y.toSpec → ∀ (I : IntersectionForm Y 2) (x : Y.S)
    (hc : IsClosed ({x} : Set Y.S)), Nonempty (Step I x hc))
    (A : Stage F s Y) : ∃ W, ∃ B : Stage F s W,
      ∀ y : W.S, ∃ i, GeneratesAt B.L 1 (B.showMap.w i) y := by
  obtain ⟨n,hn⟩ := exists_nat_gt (A.I.pair A.D A.L A.L)
  induction n generalizing Y with
  | zero =>
    have hh := A.nonneg
    simp only [Nat.cast_zero] at hn
    exact False.elim ((not_lt_of_ge hh) hn)
  | succ n ih =>
    by_cases hg : ∀ y : Y.S, ∃ i, GeneratesAt A.L 1 (A.showMap.w i) y
    · exact ⟨Y,A,hg⟩
    obtain ⟨x,hc,hbad⟩ := A.showMap.mob.centre hg
    obtain ⟨P⟩ := steps Y A.reg A.normal A.proj A.I x hc
    obtain ⟨B,hB⟩ := A.advance P hbad
    rw [Nat.cast_succ] at hn
    exact ih B (by linarith)
end BCHM.BB.Centres
end
