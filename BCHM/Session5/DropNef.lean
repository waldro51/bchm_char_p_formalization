module

public import BCHM.Session5.DropBound
public import BCHM.Session5.MovEffective
import Mathlib.Tactic.Linarith

/-! Comparing models over a fixed base. The positive part is nef over
every resolving graph, so an upper bound at strict transforms of primes
of the original graph extends to an upper bound everywhere. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U Z : Variety k} {π : X.S ⟶ U.S}

set_option maxHeartbeats 1500000 in
private theorem pushedUpper (hx : IsNormal X.S) (a : Modification X Y) (hy : IsNormal Y.S)
    (φ : BirationalContraction π) {D : Divisor X} {M : Divisor Y} {D' : Divisor φ.Y}
    (hd : RCartier D)
    (hle : ∀ P : Prime Y, ∀ E : Prime X, a.f E.val = P.val → D E ≤ M P)
    (hn : NonPositive φ D D') (hf : Nef φ.ρ D')
    {L G : Divisor φ.W} (hL : PullsTo φ.b D' L)
    (hpush : PushesTo (chainMod φ.a a) G M) :
    PushesTo (chainMod φ.a a) (L ⊔ G) M := by
  let b := chainMod φ.a a

  intro P E hE
  let Q : Prime X := ⟨φ.a.f E.val,Resolution.coheight_one a hy _ (by
    change Order.coheight (b.f E.val) = _
    rw [hE,P.property])⟩
  obtain ⟨d,e,hd',he',heq,_⟩ := hn.2 E
  have hdQ : d = D Q := by
    obtain ⟨F,hF,_,hf'⟩ := pullbackExists hx φ.normalW φ.a D hd
    exact ((pullbackCoeffUnique hx φ.normalW φ.a E D hd).unique hd' (hF E)).trans
      (hf' Q E rfl)
  have heL : e = L E := (pullbackCoeffUnique φ.normal φ.normalW φ.b E D' hf.1).unique he' (hL E)
  rw [Finsupp.sup_apply]
  rw [hpush P E hE]
  exact sup_eq_right.mpr (heL.symm.trans_le (heq.trans (hdQ.trans_le (hle P Q hE))))

private theorem compareMaps (hx : IsNormal X.S) (hy : IsNormal Y.S) (hz : IsNormal Z.S)
    (a : Modification X Y) (b : Modification X Z)
    {A G : Divisor X} {M : Divisor Y} {L : Divisor Z}
    (hm : RCartier M) (hl : RCartier L) (hA : PullsTo a M A) (hG : PullsTo b L G)
    (ha : RCartier A) (hg : RCartier G) (hle : G ≤ A) :
    ∃ O : X.S.Opens, (O : Set X.S).Nonempty ∧ ∀ C : Curve X, C.f (genericPoint C.T.S) ∈ O →
      mapDeg C (C.f ≫ b.f) L ≤ mapDeg C (C.f ≫ a.f) M := by
  obtain ⟨O,ho,hc⟩ := degreeComparisonOpen hx hg ha hle
  exact ⟨O,ho,fun C hC => (mapDegPull hx hx hz C C.overK hl hG).symm.trans_le
    ((hc C hC).trans_eq (mapDegPull hx hx hy C C.overK hm hA))⟩

set_option maxHeartbeats 3000000 in
theorem nefBound (hx : IsNormal X.S) (a : Modification X Y) (hy : IsNormal Y.S)
    (f : Y.S ⟶ U.S) (hc : a.f ≫ f = π)
    (φ : BirationalContraction π) {D : Divisor X} {M : Divisor Y} {D' : Divisor φ.Y}
    (hd : RCartier D) (hm : RCartier M)
    (hle : ∀ P : Prime Y, ∀ E : Prime X, a.f E.val = P.val → D E ≤ M P)
    (hn : NonPositive φ D D') (hf : Nef φ.ρ D') :
    ∃ O : φ.W.S.Opens, (O : Set φ.W.S).Nonempty ∧ ∀ C : Curve φ.W,
      C.f (genericPoint C.T.S) ∈ O →
      mapDeg C (C.f ≫ φ.b.f) D' ≤ mapDeg C (C.f ≫ φ.a.f ≫ a.f) M := by
  let b := chainMod φ.a a
  have he : b.f ≫ f = φ.b.f ≫ φ.ρ :=
    (Category.assoc _ _ _).trans ((congrArg (φ.a.f ≫ ·) hc).trans φ.overBase)
  obtain ⟨G,hG,hg,hpush⟩ := pullbackExists hy φ.normalW b M hm
  obtain ⟨L,hL,hl,_⟩ := pullbackExists φ.normal φ.normalW φ.b D' hf.1
  have hnef := nefAlong φ.b φ.normal φ.normalW b.f b.projective φ.ρ φ.projective f he hf hL
  have hp := pushedUpper hx a hy φ hd hle hn hf hL hpush
  have h : L ≤ G := boundByPullback b hy φ.normalW hm hG hnef (show L ≤ L ⊔ G from le_sup_left) hp
  exact compareMaps φ.normalW hy φ.normal b φ.b hm hf.1 hG hL hg hl h

variable {D H : Divisor X}

theorem FibreBound.upper (B : FibreBound π D) (hx : IsNormal X.S) (hf : QFactorial X)
    {M : Divisor B.Y} (hm : RCartier M)
    (hle : ∀ P : Prime B.Y, ∀ E : Prime X, B.a.f E.val = P.val → H E ≤ M P)
    {t : ℝ} (ht : 0 ≤ t) (φ : BirationalContraction π) {D' : Divisor φ.Y}
    (hn : NonPositive φ (D+t • H) D') (hnef : Nef φ.ρ D') :
    ∃ O : φ.W.S.Opens, (O : Set φ.W.S).Nonempty ∧ ∀ C : Curve φ.W,
      C.f (genericPoint C.T.S) ∈ O → C.Vertical (φ.a.f ≫ π) →
      mapDeg C (C.f ≫ φ.b.f) D' ≤ t * mapDeg C (C.f ≫ φ.a.f ≫ B.a.f) M := by
  have h (P : Prime B.Y) (E : Prime X) (he : B.a.f E.val = P.val) :
      (D + t • H) E ≤ (B.M + t • M) P := by
    rw [Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply]
    exact add_le_add (B.le P E he) (mul_le_mul_of_nonneg_left (hle P E he) ht)
  obtain ⟨O,ho,hC⟩ := nefBound hx B.a B.normal B.f B.comm φ (realCartierOfFactorial hf _)
    (realAdd B.cartier (realSmul hm t)) h hn hnef
  let V := (φ.a.f ≫ π) ⁻¹ᵁ B.O
  have hv : (V : Set φ.W.S).Nonempty := by
    have hs : Function.Surjective π := B.comm ▸
      (show Function.Surjective (B.a.f ≫ B.f) from B.contraction.2.2.1.comp (Resolution.surjective B.a))
    obtain ⟨x,hx⟩ := B.nonempty
    obtain ⟨y,rfl⟩ := hs x
    obtain ⟨w,rfl⟩ := Resolution.surjective φ.a y
    exact ⟨w,hx⟩
  refine ⟨O ⊓ V,nonempty_preirreducible_inter O.isOpen V.isOpen ho hv,fun C hc hvert => ?_⟩
  let j := C.f ≫ φ.a.f ≫ B.a.f
  have hj : j ≫ B.Y.toSpec = C.T.toSpec := by
    unfold j
    rw [Category.assoc,Category.assoc,B.a.projective.2,φ.a.projective.2,C.overK]
  have hh : j ≫ B.f = C.f ≫ φ.a.f ≫ π := by
    unfold j
    rw [Category.assoc,Category.assoc,B.comm]
  have hzero : mapDeg C j B.M = 0 := by
    by_cases h' : ∃ x y, j x ≠ j y
    · let A : Curve B.Y := { C with f := j, overK := hj, nonconstant := h' }
      apply B.zero A
      · intro x y
        change (j ≫ B.f) x = (j ≫ B.f) y
        rw [hh]
        exact hvert x y
      · change (j ≫ B.f) (genericPoint C.T.S) ∈ B.O
        rw [hh]
        exact hc.2
    push Not at h'
    exact mapDegVertical φ.normalW C h' B.cartier
  refine (hC C hc.1).trans_eq ?_
  change mapDeg C j _ = t * mapDeg C j _
  rw [mapDegLinear φ.normalW B.normal C hj B.cartier hm,hzero,zero_add]

theorem FibreBound.baseDimension (B : FibreBound π D) (hx : IsNormal X.S) (hf : QFactorial X)
    (φ : BirationalContraction π) {D' : Divisor φ.Y} (hn : NonPositive φ D D')
    (hnef : Nef φ.ρ D') (g : φ.Y.S ⟶ Z.S) (hg : Contraction g)
    (q : Z.S ⟶ U.S) (hq : ProjectiveOver q) (hcomp : g ≫ q = φ.ρ)
    {L : Divisor Z} (hl : Ample q L) (hr : Restricts g L D') :
    topologicalKrullDim Z.S = topologicalKrullDim U.S := by
  have hc : Contraction π := B.comm ▸
    contractionComp (contractionOfModification B.a B.normal) B.contraction
  have hd := contractionComp (contractionOfModification φ.a hx) hc
  have he := contractionComp (contractionOfModification φ.b φ.normal) hg
  have h : NonPositive φ (D + (0:ℝ) • (0 : Divisor X)) D' := by simpa using hn
  obtain ⟨O,ho,hO⟩ := B.upper hx hf (M := 0) realZero (fun _ _ _ => le_rfl)
    le_rfl φ h hnef
  have heq : (φ.a.f ≫ π) ≫ 𝟙 U.S = (φ.b.f ≫ g) ≫ q := by
    rw [Category.comp_id,Category.assoc,hcomp,φ.overBase]
  have hπ : ProjectiveOver (𝟙 U.S) :=
    (Modification.identity U).projective
  suffices hv : ∀ C : Curve φ.W, C.f (genericPoint C.T.S) ∈ O →
      (C.Vertical (φ.a.f ≫ π) ↔ C.Vertical (φ.b.f ≫ g)) by
    obtain ⟨R,a,b,_⟩ := commonContractions hπ hq _ _ hd he φ.normalW heq O ho hv
    exact (Session4.dimensionOfModification b).symm.trans (Session4.dimensionOfModification a)
  intro C hC
  have hc' : (φ.b.f ≫ g) ≫ q = φ.a.f ≫ π := by rw [Category.assoc,hcomp,φ.overBase]
  constructor
  · intro hv
    have hp : (C.f ≫ φ.b.f) ≫ φ.Y.toSpec = C.T.toSpec := by
      rw [Category.assoc,φ.b.projective.2,C.overK]
    have hv' (x y) : q ((C.f ≫ φ.b.f ≫ g) x) = q ((C.f ≫ φ.b.f ≫ g) y) := by
      change ((φ.b.f ≫ g) ≫ q) (C.f x) = ((φ.b.f ≫ g) ≫ q) (C.f y)
      rw [hc']
      exact hv x y
    have h := hO C hC hv
    rw [zero_mul,mapDegRestriction φ.normalW φ.normal hg.2.1 C hp hg.1.2 hr,
      Category.assoc] at h
    exact (mapDegAmple φ.normalW hg.2.1 C (by rw [Category.assoc,Category.assoc,
      hg.1.2,φ.b.projective.2,C.overK]) hl hv').2 h
  · intro hv x y
    rw [← hc']
    exact congrArg q (hv x y)

end BCHM.NV
end
