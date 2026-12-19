module

public import BCHM.Session2.ResolutionNormalLift
public import BCHM.Session2.ResolutionWallPair
import BCHM.Session5.MovContractions

/-! A sequence of wall passages need not explicitly supply normal
intermediate models. Normalize them in order. The source numerical
criteria and the target curve test are applied to normal pairs only. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.NormalFan
open Resolution
variable {k : Type u} [Field k] {X Y Z W : Variety k} {m : ℕ}
    {F : Fan m} {T U : FanModel F W} {i : Fin m}

variable {D : TwoFloors X W} {C : Crossing D}

/-- The numerical calculation on a reached stage applies to any
contraction of its wall divisor. -/
def Numerical (C : Crossing D) (F : Fan m) : Prop :=
  ∀ (i : Fin m) (L : FanModel F W), Reached C i.castSucc L →
    ∀ (V : Variety k) (g : Modification L.Y V) (v : Modification V W) (M : Divisor V),
    g.f ≫ v.f = L.f.f → Contraction g.f → Ample v.f M → PullsTo g M (wall F L.E i) →
      (IsIso g.f ∨ RankOne g.f) ∧ Ample g.f (-(L.E i.castSucc).divisor)

/-- Extend any lift of the source of a prescribed wall passage. -/
theorem pair (num : Numerical C F) {L : FanModel F W} (P : Lift T L)
    (ht : Reached C i.castSucc L) (had : Advances T U i) :
    ∃ (N : FanModel F W) (A : WallMap L i), Nonempty (Lift U N) ∧ Nonempty (WallPair A N) := by
  obtain ⟨V,g,h,v,M,eg,eh,sg,sh,cg,ch,_,amp,pull,old,new,same,_⟩ := had
  obtain ⟨N,hn,⟨Q⟩⟩ := Lift.exists_normal U h ch.2.1 sh
  have eg' : (compose g P.a).f ≫ v.f = L.f.f := by
    change (P.a.f ≫ g.f) ≫ v.f = L.f.f
    rw [Category.assoc,eg,P.base]
  have eh' : (compose h Q.a).f ≫ v.f = N.f.f := by
    change (Q.a.f ≫ h.f) ≫ v.f = N.f.f
    rw [Category.assoc,eh,Q.base]
  have cg' := NV.contractionOfModification (compose g P.a) cg.2.1
  have pull' := P.R.pulls g pull
  rw [P.wall_eq] at pull'
  obtain ⟨hr,he⟩ := num i L ht V _ v M eg' cg' amp pull'
  have old' := P.R.ample old
  have new' := Q.R.ample new
  rw [show P.R.lift (-T.total) = -L.total from by
    rw [← P.total]
    ext
    rfl] at old'
  rw [Q.total] at new'
  let A : WallMap L i := ⟨V,compose g P.a,v,M,eg',⟨P.R.small g sg,cg',hr⟩,
    ⟨amp,pull'⟩,old',he⟩
  refine ⟨N,A,⟨Q⟩,⟨⟨hn,compose h Q.a,eh',Q.R.small h sh,
    NV.contractionOfModification _ ch.2.1,new',fun j => ?_⟩⟩⟩
  change g.f (P.a.f (L.E j).val) = h.f (Q.a.f (N.E j).val)
  rw [P.R.place,Q.R.place,P.axes,Q.axes,same]

theorem reachedSucc {A : WallMap T i} (R : WallPair A U) (ht : Reached C i.castSucc T)
    (current : ∀ B : Curve U.Y, B.Vertical U.f.f →
      Set.range (⇑B.f) ⊆ (U.E i.castSucc).locus → 0 ≤ degree B U.total) :
    Reached C i.succ U := by
  have ht' := R.target
  have had := R.advance current
  obtain ⟨S,hs,rfl,hn,ha⟩ := ht
  let S' := Function.update S i.succ U
  have heq (j : Fin (m+1)) (hj : j ≤ i.castSucc) : S' j = S j :=
    Function.update_of_ne (ne_of_lt (hj.trans_lt (show i.castSucc < i.succ from Nat.lt_succ_self _))) _ _
  have hn' : S' i.succ = U := Function.update_self ..
  refine ⟨S',by rwa [heq _ (Fin.zero_le _)],hn',fun j hj => ?_,fun j hj => ?_⟩
  · by_cases hj' : j = i.succ
    · rwa [hj',hn']
    have hjle : j ≤ i.castSucc := Nat.le_of_lt_succ
      (show j.val < i.val+1 from lt_of_le_of_ne hj (fun e => hj' (Fin.ext e)))
    rw [heq _ hjle]
    exact hn _ hjle
  · have hjle : j.castSucc ≤ i.castSucc :=
      Nat.le_of_lt_succ (show j.val < i.val+1 from hj)
    rw [heq _ hjle]
    by_cases hj' : j = i
    · subst j
      rwa [hn']
    have hlt : j.val < i.val := lt_of_le_of_ne (show j.val ≤ i.val from hjle)
      (fun e => hj' (Fin.ext e))
    rw [heq _ (show j.succ ≤ i.castSucc from Nat.succ_le_of_lt hlt)]
    exact ha _ hlt

theorem reached (num : Numerical C F)
    (cur : ∀ (i : Fin m) (L : FanModel F W), Reached C i.castSucc L →
      ∀ (A : WallMap L i) (N : FanModel F W), WallPair A N →
      ∀ B : Curve N.Y, B.Vertical N.f.f →
        Set.range (⇑B.f) ⊆ (N.E i.castSucc).locus → 0 ≤ degree B N.total)
    (T : Fin (m+1) → FanModel F W) (h : Starts C (T 0))
    (ht : ∀ i : Fin m, Advances (T i.castSucc) (T i.succ) i) (l : Fin (m+1)) :
    ∃ L : FanModel F W, Nonempty (Lift (T l) L) ∧ Reached C l L := by
  induction l using Fin.induction with
  | zero =>
    have hn : IsNormal (T 0).Y.S := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hdlt,_⟩ := h
      exact hdlt.1.2.1.1
    exact ⟨T 0,⟨Lift.self _⟩,fun _ => T 0,h,rfl,fun _ _ => hn,
      fun _ hj => ((Fin.zero_le _).not_gt hj).elim⟩
  | succ i ih =>
    obtain ⟨L,⟨P⟩,hl⟩ := ih
    obtain ⟨N,A,hN,⟨R⟩⟩ := pair num P hl (ht i)
    exact ⟨N,hN,reachedSucc R hl (cur i L hl A N R)⟩


end BCHM.Comparison.NormalFan
end
