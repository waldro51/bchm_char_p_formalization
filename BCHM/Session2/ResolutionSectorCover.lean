module

public import BCHM.Session2.ResolutionSectorWall
import BCHM.Session2.WallAffine
import BCHM.Session1.CurveBounds
import BCHM.Session1.ProjectiveAmple
import BCHM.Session1.EffectiveDegree
import BCHM.Session4.ExPullback
import BCHM.Session5.Avoid
import BCHM.Session5.SteinBase

/-! The two chart complements contain every nontrivial central fibre.
On each chart the support of the wall excludes all labels except one
adjacent pair. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}

open WallChart Session1
variable [IsAlgClosed k] {m : ℕ} {F : Fan m} {T : FanModel F W} {o w : Fin m}

theorem pairChart (A : WallMap T o) (hy : IsNormal T.Y.S) (x : T.Y.S)
    (hx : A.g.f x ∈ chart A) (l : Fin (m+1)) (hl : x ∈ (T.E l).locus) :
    l = o.castSucc ∨ l = o.succ := by
  change x ∉ A.g.f ⁻¹' support A.M at hx
  rw [← supportPull A hy,support_iff] at hx
  have h : ¬(l < o.castSucc ∨ o.succ < l) := fun e => hx ⟨l,e,hl⟩
  have : o.castSucc.val = o.val := rfl
  have : o.succ.val = o.val+1 := rfl
  omega

private theorem meets (A : WallMap T o) (hy : IsNormal T.Y.S) (Q : Curve T.Y)
    (hq : Q.Vertical A.g.f) : Q.f (genericPoint Q.T.S) ∈ (T.E o.castSucc).locus := by
  obtain ⟨H,hh,_⟩ := effectiveAmple hy A.g.projective
  have hn : Q.cls ≠ 0 := by
    intro e
    have h := congrFun e H
    simp [Curve.cls,realCartier hh.1] at h
    exact (ample_degree hy hh hq).ne h.symm
  have hp : 0 < degree Q (-(T.E o.castSucc).divisor) := by
    simpa only [Curve.cls,ite_eq_left (realCartierOfFactorial T.fac _)] using
      ample_positive _ A.g.projective hy A.negative.2 _ (curve_mem hq) hn
  rw [Session4.degreeNeg hy Q (realCartierOfFactorial T.fac _),neg_pos] at hp
  by_contra h
  exact hp.not_ge (effective_degree hy Q (realCartierOfFactorial T.fac _)
    (primeEffective _) (by simpa [support,Prime.divisor,Finsupp.mem_support_iff] using h))

theorem cover (A : WallMap T o) (hy : IsNormal T.Y.S) (hw : w.succ = o.castSucc)
    (V : A.V.S.Opens) (hV : A.g.f ⁻¹' (V : Set A.V.S)ᶜ = support (wall F T.E w)) :
    ∀ y : A.V.S, ¬ IsoAt A.g.f y → y ∈ chart A ∨ y ∈ V := by
  let U : A.V.S.Opens := ⟨{y | IsoAt A.g.f y},isOpen_iff_forall_mem_open.mpr (by
    rintro z ⟨O,hz,hO⟩
    exact ⟨O,fun _ ht => ⟨O,ht,hO⟩,O.isOpen,hz⟩)⟩
  intro y hni
  by_contra hn
  have := NR.varietyFiniteType A.V
  have := LocallyOfFiniteType.jacobsonSpace A.V.toSpec
  obtain ⟨z,⟨hz,hz'⟩,hzc⟩ := nonempty_inter_closedPoints
    (Z := (U : Set A.V.S)ᶜ ∩ ((chart A ⊔ V : A.V.S.Opens) : Set A.V.S)ᶜ) ⟨y,hni,hn⟩
    ((U.isOpen.isClosed_compl.inter (chart A ⊔ V).isOpen.isClosed_compl).isLocallyClosed)
  apply hz
  apply isoAtOfFiniteFibre _ A.proper.2.1
  apply NV.finiteFibreNoCurve A.g.projective z hzc
  intro Q hc
  let x := Q.f (genericPoint Q.T.S)
  have h : x ∈ (T.E o.castSucc).locus := meets A hy Q (fun a b => (hc a).trans (hc b).symm)
  have h₁ : x ∈ support (wall F T.E o) := by
    rw [supportPull A hy]
    apply of_not_not
    change A.g.f x ∉ chart A
    rw [show A.g.f x = z from hc _]
    exact fun e => hz' (.inl e)
  have h₂ : x ∈ support (wall F T.E w) := by
    rw [← hV]
    change A.g.f x ∉ V
    rw [show A.g.f x = z from hc _]
    exact fun e => hz' (.inr e)
  obtain ⟨i,hi,hx⟩ := index x h₁
  obtain ⟨j,hj,hy'⟩ := index x h₂
  have ho : o.castSucc.val = o.val := rfl
  have ho' : o.succ.val = o.val + 1 := rfl
  have hw' : w.castSucc.val = w.val := rfl
  have hw'' : w.succ.val = w.val + 1 := rfl
  have hᵢ : ¬ o.castSucc.val+1 < i.val := fun e => Set.disjoint_left.mp (T.apart _ _ e) h hx
  have hⱼ : ¬ j.val+1 < o.castSucc.val := fun e => Set.disjoint_left.mp (T.apart _ _ e) hy' h
  exact Set.disjoint_left.mp (T.apart i j (by omega)) hx hy'

end BCHM.Comparison.Sector
end
