module

public import BCHM.LimitSteps
public import BCHM.Session5.MovLink
public import BCHM.Session5.MovMoveOnly
public import BCHM.Session5.MovThreshold
import BCHM.Session4.ExPullback
import BCHM.Session4.NonLocus
import BCHM.Session5.DesModels
import BCHM.Session5.MovNef
import BCHM.Session5.Twists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! Maps between positive parts. Strict negativity at a lost prime and the
secant inequalities ensure that no prime can be extracted in the passage
to a smaller parameter. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] {X U Z W : Variety k} {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}
    {P : LimitProblem π ζ} {s t : ℝ}

structure Transition (T : PositivePart P t) (S : PositivePart P s) where
  W : Variety k
  normal : IsNormal W.S
  v : Modification W T.φ.W
  u : Modification W S.φ.W
  comm : v.f ≫ T.φ.a.f = u.f ≫ S.φ.a.f
  nested : Lost T.φ ⊆ Lost S.φ

namespace Transition
variable {T : PositivePart P t} {S : PositivePart P s} (R : Transition T S)

def a := chainMod R.v T.φ.a
def b := chainMod R.u S.φ.b
def c := chainMod R.v T.φ.b

lemma noExtraction (E : Prime R.W) (he : Order.coheight (R.b.f E.val) = 1) :
    Order.coheight (R.c.f E.val) = 1 := by
  let L : Prime S.φ.W := ⟨R.u.f E.val,Resolution.coheight_one S.φ.b S.φ.normal _ he⟩
  let F : Prime X := ⟨_,S.φ.noExtraction L he⟩
  have hc : T.φ.a.f (R.v.f E.val) = F.val :=
    congrArg (fun m : R.W.S ⟶ X.S => m E.val) R.comm
  let G : Prime T.φ.W := ⟨R.v.f E.val,Resolution.coheight_one T.φ.a P.normal _
    (by rw [hc,F.property])⟩
  by_contra hn
  have hl : F ∈ Lost T.φ := ⟨G,hc,hn⟩
  obtain ⟨Q,hQ,h⟩ := R.nested hl
  have he' : Q = L := (S.φ.a.primeOver P.normal F).unique hQ rfl
  exact h (he'.symm ▸ (show Order.coheight (S.φ.b.f L.val) = 1 from he))

abbrev map : BirationalContraction T.φ.ρ :=
  ⟨S.φ.Y,S.φ.normal,S.φ.ρ,S.φ.projective,R.W,R.normal,R.c,R.b,
    by
      change (R.v.f ≫ T.φ.b.f) ≫ T.φ.ρ = (R.u.f ≫ S.φ.b.f) ≫ S.φ.ρ
      rw [Category.assoc,Category.assoc,← T.φ.overBase,← S.φ.overBase,
        ← Category.assoc,R.comm,Category.assoc],R.noExtraction⟩

lemma transitive {A : Divisor X} {B : Divisor T.φ.Y} {C : Divisor S.φ.Y}
    (ha : TransformsTo T.φ A B) (hb : TransformsTo S.φ A C) :
    TransformsTo R.map B C := by
  intro E F G hF hG
  let L : Prime T.φ.W := ⟨R.v.f E.val,Resolution.coheight_one T.φ.b T.φ.normal _
    (show Order.coheight (R.c.f E.val) = 1 by rw [show R.c.f E.val = F.val from hF,F.property])⟩
  let Q : Prime S.φ.W := ⟨R.u.f E.val,Resolution.coheight_one S.φ.b S.φ.normal _
    (show Order.coheight (R.b.f E.val) = 1 by rw [show R.b.f E.val = G.val from hG,G.property])⟩
  let O : Prime X := ⟨_,T.φ.noExtraction L (by rw [show T.φ.b.f L.val = F.val from hF,F.property])⟩
  have he : S.φ.a.f Q.val = O.val :=
    congrArg (fun m : R.W.S ⟶ X.S => m E.val) R.comm.symm
  exact (hb Q O G he hG).trans (ha L O F rfl hF).symm

lemma td : TransformsTo R.map T.D S.D := R.transitive T.td S.td
lemma th : TransformsTo R.map T.H S.H := R.transitive T.th S.th

lemma comparison [IsAlgClosed k] (hlt : s < t)
    {Dt Ds Ht Hs : Divisor R.W} (hdt : PullsTo R.c T.D Dt)
    (hds : PullsTo R.b S.D Ds) (hht : PullsTo R.c T.H Ht)
    (hhs : PullsTo R.b S.H Hs) :
    Ht ≤ Hs ∧ Ds + s • Hs ≤ Dt + s • Ht ∧ Dt + t • Ht ≤ Ds + t • Hs ∧ Ds ≤ Dt := by
  obtain ⟨H,hH,_⟩ := pullbackExists P.normal R.normal R.a P.H (realCartierOfFactorial P.qfact _)
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := movingInequalities P S T hlt R.a R.b R.c R.normal R.u R.v
    ⟨R.comm.symm,rfl⟩ ⟨rfl,rfl⟩ H Ds Dt Hs Ht hH ⟨hds,hhs⟩ ⟨hdt,hht⟩
  refine ⟨h₁,?_,?_,h₄⟩
  · exact (le_sub_iff_add_le.mpr h₂).trans_eq (by module)
  exact h₃.trans_eq (by module)

end Transition

lemma transition [IsAlgClosed k] (S : MovingSequence P) (i j : ℕ) (h : i ≤ j) :
    Nonempty (Transition (S.T i) (S.T j)) := by
  obtain ⟨c⟩ := numericalLattice π P.projective P.normal
  obtain ⟨W,u,v,hw,hcomm⟩ := commonModel P.normal (S.T i).φ.a (S.T j).φ.a
  exact ⟨⟨W,hw,u,v,hcomm,(nestedPrimes P S c).1 h⟩⟩

end BCHM.NV.MovingPlace
end

/-! Common models displaying a marked valuation over the positive parts. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] {X W U Z : Variety k} {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

lemma modEq {a b : Modification W X} (h : a.f = b.f) : a = b := by
  have hp : a.pull = b.pull := by
    ext t
    exact a.pull_comp (.identity W) b ((Category.id_comp _).trans h) t
  cases a
  cases b
  cases h
  cases hp
  rfl

lemma displayOnly [IsAlgClosed k] {K B : Divisor X} (v : Place X)
    (h : BPF.OnlyPlace K B v) (hw : IsNormal W.S) (a : Modification W X)
    (b : Modification W v.T) (e : b.f ≫ v.a.f = a.f)
    (E : Prime W) (he : b.f E.val = v.E.val) :
    BPF.OnlyPlace K B ⟨W,hw,a,E⟩ := by
  refine ⟨h.1,?_,fun w hd t => ?_⟩
  · have hc : a = chainMod b v.a := modEq e.symm
    change LogDiscrepancy a K B E 0
    rw [hc]
    exact Session4.discrepancyOver h.1.2.1 h.2.1 b hw E he
  · change ord E (a.pull t) = _
    rw [← v.a.pull_comp b a e,b.ord_pull v.normal hw E v.E he]
    exact h.2.2 w hd t

variable {P : LimitProblem π ζ} {s t : ℝ} {S : PositivePart P s} {T : PositivePart P t}

lemma Transition.display (R : Transition T S) (v : Place T.φ.Y) :
    ∃ (R' : Transition T S) (b : Modification R'.W v.T) (E : Prime R'.W),
      b.f ≫ v.a.f = R'.c.f ∧ b.f E.val = v.E.val := by
  obtain ⟨Y,r,q,hy,he⟩ := commonModel T.φ.normal R.c v.a
  let R' : Transition T S := ⟨Y,hy,chainMod r R.v,chainMod r R.u,
    by
      change (r.f ≫ R.v.f) ≫ T.φ.a.f = (r.f ≫ R.u.f) ≫ S.φ.a.f
      rw [Category.assoc,R.comm,Category.assoc],R.nested⟩
  obtain ⟨E,hE,_⟩ := q.primeOver v.normal v.E
  exact ⟨R',q,E,he.symm.trans (Category.assoc _ _ _).symm,hE⟩

lemma Transition.link (R : Transition T S) {z : Z.S} {x : T.C.S} {y : S.C.S}
    (ht : Corresponds T z x) (hs : Corresponds S z y) (w : R.W.S) :
    T.g (R.c.f w) = x ↔ S.g (R.b.f w) = y := by
  have he : T.φ.a.f (R.v.f w) = S.φ.a.f (R.u.f w) :=
    congrArg (fun f : R.W.S ⟶ X.S => f w) R.comm
  change T.g (T.φ.b.f (R.v.f w)) = x ↔ S.g (S.φ.b.f (R.u.f w)) = y
  rw [← ht,← hs,he]

end BCHM.NV.MovingPlace
end

/-! The single place and its ample reserve on every sufficiently late
positive part, both before and after restoring the shifted polarization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X U Z : Variety k}
    {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
    {s t : ℝ} {S : PositivePart P s} {T : PositivePart P t}

structure Marked (S : PositivePart P s) (m η : ℝ) (y : S.C.S) where
  K : Divisor S.φ.Y
  B : Divisor S.φ.Y
  v : Place S.φ.Y
  klt : Klt K 0
  marked : S.g v.center = y
  ample : (2*η) • S.H ≤ B
  big : Big S.φ.ρ (B - (2*η) • S.H)
  only : BPF.OnlyPlace K B v
  full : BPF.OnlyPlace K (B+(m*s) • S.H) v
  adjoint : RelLinEq S.φ.ρ (K+B) (m • S.D)

set_option maxHeartbeats 2500000 in
theorem carry (R : Transition T S) (hlt : s < t)
    {m η : ℝ} (hm : 0 < m) {z : Z.S} {x : T.C.S} {y : S.C.S}
    (ht : Corresponds T z x) (hs : Corresponds S z y)
    (ho : ∀ t, T.g t = x → t ∉ support T.H)
    (ho' : ∀ t, S.g t = y → t ∉ support S.H)
    {K B : Divisor T.φ.Y} (v : Place T.φ.Y) (hv : T.g v.center = x)
    (hframe : TransformsTo T.φ P.K K) (hr : (2*η) • T.H ≤ B) (hb : Big T.φ.ρ (B - (2*η) • T.H))
    (h : BPF.OnlyPlace K B v) (h' : BPF.OnlyPlace K (B+(m*s) • T.H) v)
    (ha : RelLinEq T.φ.ρ (K+B) (m • T.D)) :
    ∃ J : Marked S m η y, ∃ R' : Transition T S, ∃ E : Prime R'.W,
      J.v = ⟨R'.W,R'.normal,R'.b,E⟩ ∧
      ∀ u : T.φ.Y.F, ord E (R'.c.pull u) = v.value u := by
  obtain ⟨R',r,E,e,hE⟩ := R.display v
  have htv : R'.c.f E.val = v.center := by rw [← e,Scheme.Hom.comp_apply,hE];rfl
  have hsv := (R'.link ht hs E.val).mp (by rw [htv,hv])
  obtain ⟨Dt,htd,_⟩ := pullbackExists T.φ.normal R'.normal R'.c T.D
    (realCartierOfFactorial T.model.1 _)
  obtain ⟨Ds,hsd,_⟩ := pullbackExists S.φ.normal R'.normal R'.b S.D
    (realCartierOfFactorial S.model.1 _)
  obtain ⟨Ht,hth,_⟩ := pullbackExists T.φ.normal R'.normal R'.c T.H
    (realCartierOfFactorial T.model.1 _)
  obtain ⟨Hs,hsh,_⟩ := pullbackExists S.φ.normal R'.normal R'.b S.H
    (realCartierOfFactorial S.model.1 _)
  obtain ⟨_,h₁,h₂,h₃⟩ := R'.comparison hlt htd hsd hth hsh
  have h0 := (hth E).unique (pullAway R'.c E (ho _ (by rw [htv,hv]))) T.φ.normal
  have h0' := (hsh E).unique (pullAway R'.b E (ho' _ hsv)) S.φ.normal
  have heq : Ds E = Dt E := by
    have hle := h₂ E
    simp only [Finsupp.add_apply,Finsupp.smul_apply,h0,h0',smul_zero,add_zero] at hle
    exact le_antisymm (h₃ E) hle
  obtain ⟨_,K',C,hK',hk',_,hC,hkl,_⟩ := S.model
  have hk := R'.transitive hframe hk'
  have hk0 : Klt K' 0 :=
    kltLe ⟨S.φ.normal,hK',realCartierOfFactorial S.model.1 _⟩ hkl hC
  obtain ⟨B',hB',_⟩ := transformUnique T.φ.normal R'.map B
  have hrt : TransformsTo R'.map (B-(2*η) • T.H) (B'-(2*η) • S.H) := by
    intro F Q G hQ hG
    rw [Finsupp.sub_apply,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,
      hB' F Q G hQ hG,R'.th F Q G hQ hG]
  have hbig := bigTransform T.φ.projective T.φ.normal R'.map _ _ hb hrt
  have hres := transformsLe R'.map (show TransformsTo R'.map ((2*η) • T.H)
      ((2*η) • S.H) from fun F Q G hQ hG => by
        rw [Finsupp.smul_apply,Finsupp.smul_apply,R'.th F Q G hQ hG]) hB' hr
  have hd : TransformsTo R'.map (m • T.D) (m • S.D) := by
    intro F Q G hQ hG
    rw [Finsupp.smul_apply,Finsupp.smul_apply,R'.td F Q G hQ hG]
  obtain ⟨hone,had⟩ := moveAdjoint R'.map S.model.1 E
    (displayOnly v h R'.normal R'.c r e E hE) hK' hk hB' hd ha
    (Session4.pullsSmul _ htd m) (Session4.pullsSmul _ hsd m)
    (fun F => mul_le_mul_of_nonneg_left (h₃ F) hm.le)
    (by rw [Finsupp.smul_apply,Finsupp.smul_apply,heq])
  have hb' : TransformsTo R'.map (B+(m*s) • T.H) (B'+(m*s) • S.H) := by
    intro F Q G hQ hG
    rw [Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
      hB' F Q G hQ hG,R'.th F Q G hQ hG]
  have hd' : TransformsTo R'.map (m • (T.D+s • T.H)) (m • (S.D+s • S.H)) := by
    intro F Q G hQ hG
    simp only [Finsupp.smul_apply,Finsupp.add_apply,R'.td F Q G hQ hG,R'.th F Q G hQ hG]
  obtain ⟨hfull,_⟩ := moveAdjoint R'.map S.model.1 E
    (displayOnly v h' R'.normal R'.c r e E hE) hK' hk hb' hd' (ha.congrDiff (by module))
    (Session4.pullsSmul _ (pullbackLinear R'.c _ _ _ _ htd hth s) m)
    (Session4.pullsSmul _ (pullbackLinear R'.b _ _ _ _ hsd hsh s) m)
    (fun F => mul_le_mul_of_nonneg_left (h₁ F) hm.le)
    (by simp only [Finsupp.smul_apply,Finsupp.add_apply,h0,h0',heq])
  refine ⟨⟨K',B',⟨R'.W,R'.normal,R'.b,E⟩,hk0,hsv,hres,hbig,hone,hfull,had⟩,
    R',E,rfl,fun u => ?_⟩
  rw [← v.a.pull_comp r R'.c e,r.ord_pull v.normal R'.normal E v.E hE]
  rfl

end BCHM.NV.MovingPlace
end
