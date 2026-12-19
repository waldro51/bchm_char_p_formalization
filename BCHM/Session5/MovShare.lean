module

public import BCHM.Session5.MovCompareLate
public import BCHM.Session5.MovLateFibre
import BCHM.Session4.Places
import BCHM.Session5.DesNef
import BCHM.Session5.MovUniformPull

/-! The Cartier pullbacks of the two marked primes agree on a common
model. Each negative prime is nef over the other model since the
identified special fibre is its entire support. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U Z : Variety k}
    {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
    {t s m η s' : ℝ} {T : PositivePart P t} {S : PositivePart P s}
    {S' : PositivePart P s'} {G G' G'' : Polarized ζ} {z : Z.S}
    {y : S.C.S} {y' : S'.C.S}
    {J : Marked S m η y} {A : Extraction J.v} {R : Tilt J A}
    {J' : Marked S' m η y'} {A' : Extraction J'.v} {R' : Tilt J' A'}
namespace Diagram
variable {D : Chart T G z} {N : Chart S G' z} {N' : Chart S' G'' z} {v : Place T.φ.Y}
    {M : Late R} (B : Diagram D N v M) {M' : Late R'} (B' : Diagram D N' v M')

lemma commonBase (a : Modification W B.r.W) (b : Modification W B'.r.W)
    (h : a.f ≫ B.r.c.f = b.f ≫ B'.r.c.f) :
    a.f ≫ B.base = b.f ≫ B'.base := by
  have he : (chainMod a B.r.v).f = (chainMod b B'.r.v).f := by
    apply cancelMod T.φ.b
    change (a.f ≫ B.r.v.f) ≫ T.φ.b.f = (b.f ≫ B'.r.v.f) ≫ T.φ.b.f
    rw [Category.assoc,Category.assoc]
    exact h
  change a.f ≫ (B.r.v.f ≫ T.φ.a.f) ≫ P.f = b.f ≫ (B'.r.v.f ≫ T.φ.a.f) ≫ P.f
  change a.f ≫ B.r.v.f = b.f ≫ B'.r.v.f at he
  rw [← Category.assoc,← Category.assoc,← Category.assoc,← Category.assoc,he]

lemma commonPrime (a : Modification W B.r.W) (b : Modification W B'.r.W)
    (hw : IsNormal W.S) (h : a.f ≫ B.r.c.f = b.f ≫ B'.r.c.f) :
    ∃ F : Prime W, a.f F.val = B.E.val ∧ b.f F.val = B'.E.val := by
  obtain ⟨F,hF,_⟩ := a.primeOver B.r.normal B.E
  refine ⟨F,hF,Session4.centreOfEqualOrder B'.r.normal ⟨W,hw,b,F⟩ B'.E ?_⟩
  intro f
  obtain ⟨f,rfl⟩ := B'.r.c.pull.surjective f
  change ord F (b.pull (B'.r.c.pull f)) = _
  rw [B'.r.c.pull_comp b (chainMod a B.r.c) h.symm,
    ← B.r.c.pull_comp a (chainMod a B.r.c) rfl,a.ord_pull B.r.normal hw F B.E hF,
    B.value,B'.value]

lemma sameFibre (a : Modification W B.r.W) (b : Modification W B'.r.W)
    (h : a.f ≫ B.r.c.f = b.f ≫ B'.r.c.f) (x : W.S) :
    M.φ.ρ ((chainMod a B.target).f x) = y ↔ M'.φ.ρ ((chainMod b B'.target).f x) = y' := by
  have e : B.base (a.f x) = B'.base (b.f x) :=
    congrArg (fun f : W.S ⟶ Z.S => f x) (B.commonBase B' a b h)
  exact (B.link _).symm.trans ((show B.base (a.f x) = z ↔ B'.base (b.f x) = z by rw [e]).trans
    (B'.link _))

lemma sameMarked (a : Modification W B.r.W) (b : Modification W B'.r.W)
    (hw : IsNormal W.S) (h : a.f ≫ B.r.c.f = b.f ≫ B'.r.c.f)
    (hy : IsClosed ({y} : Set S.C.S)) (hy' : IsClosed ({y'} : Set S'.C.S)) :
    ∃ F, RCartier F ∧ PullsTo (chainMod a B.target) M.F.divisor F ∧
      PullsTo (chainMod b B'.target) M'.F.divisor F := by
  let c := chainMod a B.target
  let d := chainMod b B'.target
  obtain ⟨G,hG,hg,_⟩ := pullbackExists M.φ.normal hw c M.F.divisor
    (realCartierOfFactorial M.qfact _)
  obtain ⟨F,hF,hf,_⟩ := pullbackExists M'.φ.normal hw d M'.F.divisor
    (realCartierOfFactorial M'.qfact _)
  have hn := nefAcross c d M.φ.normal hw M.φ.ρ M'.φ.ρ y y'
    (B.sameFibre B' a b h) (primeQC M.qfact M.F) (realCartierOfFactorial M.qfact _)
    (M.lies hy) M.fibreAnti hG
  have hn' := nefAcross d c M'.φ.normal hw M'.φ.ρ M.φ.ρ y' y
    (fun x => (B.sameFibre B' a b h x).symm) (primeQC M'.qfact M'.F)
    (realCartierOfFactorial M'.qfact _) (M'.lies hy') M'.fibreAnti hF
  obtain ⟨E,hE,hE'⟩ := B.commonPrime B' a b hw h
  have hc : c.f E.val = M.F.val := by
    change B.target.f (a.f E.val) = _
    rw [hE];exact B.marked
  have hd : d.f E.val = M'.F.val := by
    change B'.target.f (b.f E.val) = _
    rw [hE'];exact B'.marked
  have e := samePull c d M.φ.normal M'.φ.normal hw M.F M'.F E hc hd
    (realCartierOfFactorial M.qfact _) (realCartierOfFactorial M'.qfact _) hG hF hn' hn
  exact ⟨G,hg,hG,e.symm ▸ hF⟩

end Diagram
end BCHM.NV.MovingPlace
end
