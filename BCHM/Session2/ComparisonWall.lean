module

public import BCHM.Types.Induction
public import BCHM.Session2.WallStages
import BCHM.Session2.WallCurrent
import BCHM.Session2.ResolutionWallExists
import BCHM.Session2.WallContraction
import BCHM.Session2.WallAdvance
import BCHM.Session2.FinalFan
import BCHM.Session2.ResolutionWall
import BCHM.Session2.ResolutionFanStarts
import BCHM.Session4.ExDimension
import BCHM.Session2.ResolutionFanJoint
import BCHM.Session4.ExRationalLC
import BCHM.Session5.MovContractions
import BCHM.GraphsSteps
import BCHM.Session3.GStepsFloor

/-! The wall contracts by generation on a negative floor. This module
follows the trace comparison used to generate sections on that floor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X W : Variety k} {m : ℕ}

theorem WallNumbers.contract [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (range : InRange p X) (F : Fan m) (i : Fin m) (A : WallNumbers.Test F i X W) (hr : RationalDiv A.H) :
    SemiampleQ A.π.f A.H ∧
    ∃ (U : Variety k) (g : Modification X U) (h : Modification U W) (M : Divisor U),
      g.f ≫ h.f = A.π.f ∧ Small g ∧ Contraction g.f ∧
      Ample h.f M ∧ PullsTo g M A.H ∧
      (IsIso g.f ∨ RankOne g.f) ∧ Ample g.f A.L ∧ Ample g.f (-(A.E i.castSucc).divisor) := by
  have hx := A.dlt.1.2.1.1
  have hs : SemiampleQ A.π.f A.H := by
    obtain ⟨n,hn,ha,hf⟩ := WallNumbers.margins A
    have hq : QCartier (n • A.H) := by
      obtain ⟨d,hd,hc⟩ := Session4.rationalCartierOfReal
        (realCartierOfFactorial A.factorial _) hr
      exact ⟨d,hd,by rw [smul_comm d n]; exact cartierNat hc _⟩
    obtain ⟨d,hd,hg⟩ := Graphs.generateFloorOfThrough hp range A.factorial dim prior A.π.f A.π.projective _ _ _
      A.dlt (A.E i.castSucc) (WallNumbers.floor A) hq (WallNumbers.scaleNef A n)
      ha 1 one_pos (by simpa using hf)
    exact ⟨d*n,Nat.mul_pos hd hn,by rwa [mul_smul]⟩
  obtain ⟨Y,g,v,hy,he,hh⟩ := FanBase.joint A.π hx (fun _ : Fin 1 => A.H)
    (fun _ => hs)
  obtain ⟨M,hm,hw⟩ := hh (fun _ => 1) (fun _ => one_pos)
  rw [Fin.sum_univ_one,one_smul] at hw
  have hg := NV.contractionOfModification g hy
  refine ⟨hs,Y,g,v,M,he,WallNumbers.small A g v hy he hm hw,hg,hm,hw,?_,
    WallNumbers.positive A g v hy he hm hw⟩
  by_cases hc : ∃ C : Curve X, C.Vertical g.f
  · obtain ⟨C,hC⟩ := hc
    exact Or.inr (WallNumbers.rank A g v hy he hm hw C hC)
  left
  obtain ⟨e,he',_⟩ := Graphs.commonStein g (.identity X) hg
    (NV.contractionOfModification _ hx) v.f A.π.f v.projective A.π.projective
    (by change g.f ≫ v.f = 𝟙 X.S ≫ A.π.f; rw [Category.id_comp,he])
    (fun C => ⟨fun h => (hc ⟨C,h⟩).elim,fun h x y => congrArg g.f (h x y)⟩)
  change g.f ≫ e.hom = 𝟙 X.S at he'
  have : g.f = e.inv := by rw [← cancel_mono e.hom,he',Iso.inv_hom_id]
  rw [this]
  infer_instance

-- @proof fan:wall | 4596 | research
/-- The wall divisor is semiample. Its contraction is small and is either the
identity up to isomorphism or has rank one, with the original class positive
and the current prime negative on the contracted curves. -/
theorem wallContraction [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (range : InRange p X) (F : Fan m) (i : Fin m) (A : Stage F i X W) :
    SemiampleQ A.π.f (wall F A.E i) ∧
    ∃ (U : Variety k) (g : Modification X U) (h : Modification U W) (M : Divisor U),
      g.f ≫ h.f = A.π.f ∧ Small g ∧ Contraction g.f ∧
      Ample h.f M ∧ PullsTo g M (wall F A.E i) ∧
      (IsIso g.f ∨ RankOne g.f) ∧ Ample g.f A.L ∧ Ample g.f (-(A.E i.castSucc).divisor) := by
  let T : FanModel F W := ⟨X,A.π,A.factorial,A.E,A.distinct,A.disjoint⟩
  exact WallNumbers.contract hp dim prior range F i (WallNumbers.standard A) (FinalFan.wallRational T i)

variable {D : TwoFloors X W} {C : Crossing D} {F : Fan m}

section FanSteps
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (hr : RankOne D.f.f) (pos : 0 ≤ D.ρ)
include alg ch hp dim prior hd hn hr pos

-- @supports fan:initial jet:interior fan:wall
-- @proof fan:currentWall | 4629 | hard
/-- At any reached stage the nef wall sum contracts only the prescribed
adjacent pair and the current negative prime is relatively anti-ample. -/
theorem currentWall (hc : Retained C) (i : Fin m) (T : FanModel F W)
    (ht : Reached C i.castSucc T) : Nonempty (WallMap T i) := by
  obtain ⟨s⟩ := stateOfReached hr pos hc ht
  have hdim : InRange p T.Y := by
    refine ⟨hd.1,?_⟩
    rw [Session4.dimensionOfModification T.f,← Session4.dimensionOfModification D.f]
    exact hd.2
  obtain ⟨_,V,g,v,M,hg,hs,hc',ha,hp',hr',hl,he⟩ := wallContraction hp ((Session4.dimensionOfModification T.f).trans
      ((Session4.dimensionOfModification D.f).symm.trans dim)) prior hdim F i (s.stage pos)
  exact ⟨⟨V,g,v,M,hg,⟨hs,hc',hr'⟩,⟨ha,hp'⟩,hl,he⟩⟩

-- @supports fan:initial jet:interior
-- @proof fan:pass | 4871 | research
/-- Once the current wall algebra is finitely generated, the ample model
passes that wall and the old total weight becomes nef on its passed prime. -/
theorem passWall (hc : Retained C) (i : Fin m) (T : FanModel F W)
    (ht : Reached C i.castSucc T) (A : WallMap T i)
    (h : FinitelyGeneratedOver A.g.f (T.E i.castSucc).divisor) :
    ∃ U : FanModel F W, IsNormal U.Y.S ∧ Advances T U i := by
  obtain ⟨U,⟨R⟩⟩ := WallPair.exists hp dim prior hd hn hr pos hc i T ht A h
  exact ⟨U,R.target,R.advance (WallPair.current hp dim prior hd hn hr pos hc i T ht A U R)⟩

end FanSteps

-- @proof fan:initial | 5003 | frontier
/-- The initial wall can be passed once its first neighbour is sufficiently
far out. The bound is independent of all subsequent subdivisions. In the
zero case finite generation away from the second prime supplies the generators. -/
theorem firstWall [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (pos : 0 ≤ D.ρ) (off : D.ρ = 0 → OffSecond D) (C : Crossing D) :
    ∃ N : ℕ, ∀ (m : ℕ) (F : Fan m) (i : Fin m), i.val = 0 →
      N ≤ (F.v i.succ).1 →
      ∃ T U : FanModel F W, Starts C T ∧ Advances T U i := by
  have hc := retainedCrossing hp range hd C pos
  obtain ⟨L,hL⟩ : ∃ L : ℕ, ∀ (m : ℕ) (F : Fan m) (i : Fin m), i.val = 0 →
      L ≤ (F.v i.succ).1 → ∀ T : FanModel F W, Starts C T → ∀ A : WallMap T i,
        FinitelyGeneratedOver A.g.f (T.E i.castSucc).divisor := by
    rcases pos.eq_or_lt with hz | hp'
    · exact zeroInitial hp dim prior range hd rank pos C hz.symm (off hz.symm)
    · exact oppositeInitial hp dim prior range hd rank pos C hp'
  refine ⟨L,fun m F i hi hbound => ?_⟩
  obtain ⟨Y,a,E,K,B,hfac,hinj,hsep,h0,hLast,hCent,hs,ha,hK,hB,hZ,hdlt,hpull⟩ :=
    realizeFan C F
  obtain ⟨T,ht⟩ := FanBase.starts hp C F a E K B hfac hinj hsep h0 hLast hCent
    hs ha hK hB hZ hdlt hpull
  have hreach : Reached C i.castSucc T := by
    have hn : IsNormal T.Y.S := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hD,_⟩ := ht
      exact hD.1.2.1.1
    rw [show i.castSucc = 0 from Fin.ext hi]
    exact ⟨fun _ => T,ht,rfl,fun _ _ => hn,fun j hj => ((Fin.zero_le _).not_gt hj).elim⟩
  obtain ⟨A⟩ := currentWall hp dim prior range hd rank pos hc i T hreach
  obtain ⟨U,_,had⟩ := passWall hp dim prior range hd rank pos hc i T hreach A
    (hL m F i hi hbound T ht A)
  exact ⟨T,U,ht,had⟩

theorem orderedReached [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (pos : 0 ≤ D.ρ) (off : D.ρ = 0 → OffSecond D) (C : Crossing D) :
    ∃ N b : ℕ, ∀ (m : ℕ) (F : Fan m), Suitable D.ρ F N b →
      ∃ T : FanModel F W, Reached C (Fin.last m) T := by
  have hc := retainedCrossing hp range hd C pos
  obtain ⟨G,hG⟩ := (twoFloorComparison hp dim prior range hd C).2.1 hc
  obtain ⟨R,U,hR,hU,hS,hA⟩ := hG.2.2.2.2.2.2
  obtain ⟨b,hb,hbS,hbA⟩ := sourceWeight G R U hG hR hU
  obtain ⟨N,hN⟩ := firstWall hp dim prior range hd rank pos off C
  obtain ⟨L,hL⟩ : ∃ L : ℕ, ∀ (m : ℕ) (F : Fan m) (i : Fin m), i.val = 0 →
      L ≤ (F.v i.succ).1 → ∀ T : FanModel F W, Starts C T → ∀ A : WallMap T i,
        FinitelyGeneratedOver A.g.f (T.E i.castSucc).divisor := by
    rcases pos.eq_or_lt with hz | hp'
    · exact zeroInitial hp dim prior range hd rank pos C hz.symm (off hz.symm)
    · exact oppositeInitial hp dim prior range hd rank pos C hp'
  refine ⟨max N L,b,fun m F hF => ?_⟩
  obtain ⟨⟨j,hj,hsize,_⟩,hbound⟩ := hF
  have hi (i : Fin m) (h : i.val = 0) : max N L ≤ (F.v i.succ).1 := by
    rw [show i.succ = j from Fin.ext (by simp [h,hj])]
    exact hsize
  have hm := F.size
  let z : Fin m := ⟨0,by omega⟩
  obtain ⟨T₀,_,h0,_⟩ := hN m F z rfl ((le_max_left _ _).trans (hi z rfl))
  have hreach (l : Fin (m+1)) : ∃ T : FanModel F W, Reached C l T := by
    induction l using Fin.induction with
    | zero =>
      have hn0 : IsNormal T₀.Y.S := by
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hdlt,_⟩ := h0
        exact hdlt.1.2.1.1
      exact ⟨T₀,fun _ => T₀,h0,rfl,fun _ _ => hn0,fun j hj => ((Fin.zero_le _).not_gt hj).elim⟩
    | succ i ih =>
      obtain ⟨T,hT⟩ := ih
      obtain ⟨A⟩ := currentWall hp dim prior range hd rank pos hc i T hT
      have hx : IsNormal T.Y.S := by
        obtain ⟨_,_,rfl,hn,_⟩ := hT
        exact hn _ le_rfl
      have hfg : FinitelyGeneratedOver A.g.f (T.E i.castSucc).divisor := by
        by_cases hz : i.val = 0
        · have hstart : Starts C T := by
            obtain ⟨S,hS',rfl,_⟩ := hT
            rwa [show i.castSucc = 0 from Fin.ext hz]
          exact hL m F i hz ((le_max_right _ _).trans (hi i hz)) T hstart A
        have hi' := Nat.pos_of_ne_zero hz
        have hq := T.fac _ (primeIntegral (T.E i.castSucc))
        rcases interiorJets hp dim prior range hd rank pos hc G hG R U hS hA hR hU b hb hbS hbA
            i hi' T hT A with e|⟨Y,f,B,hf,_,hy,he,hc',hjets⟩
        · exact WallGeneration.ofIso A.g hx e _ hq
        have hmul : b * B.e ≤ max (F.v i.castSucc).1 (F.v i.castSucc).2 * B.d := by
          have h := hbound i hi'
          rw [← hc'] at h
          have hpos : (0 : ℚ) < B.d := by exact_mod_cast B.pos.1
          have hpos' : (0 : ℚ) < B.e := by exact_mod_cast B.pos.2
          have hlen := jetLength _ _ b (div_pos hpos hpos') h
          rw [div_div_eq_mul_div] at hlen
          exact_mod_cast ((div_lt_iff₀ hpos).mp hlen).le
        obtain ⟨n,hn⟩ := actualFromJets hp B b _ hjets hmul
        exact WallGeneration.overExceptional A.g hx A.proper.2.1.2.1 A.proper.1 _ hq f
          B.normal hy B.E he (generatedWall B _ (hn n le_rfl))
      obtain ⟨T',ht',had⟩ := passWall hp dim prior range hd rank pos hc i T hT A hfg
      obtain ⟨S,hs,rfl,hn,ha⟩ := hT
      let S' := Function.update S i.succ T'
      have heq (j : Fin (m+1)) (hj : j ≤ i.castSucc) : S' j = S j :=
        Function.update_of_ne (ne_of_lt (hj.trans_lt (show i.castSucc < i.succ from Nat.lt_succ_self _))) _ _
      have hn' : S' i.succ = T' := Function.update_self ..
      refine ⟨T',S',by rwa [heq _ (Fin.zero_le _)],hn',fun j hj => ?_,fun j hj => ?_⟩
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
  exact hreach (Fin.last m)

-- @proof jet:interior | 5354 | frontier
/-- A fixed generating weight and a fixed bound for the first ray suffice for
the whole sequence. Ordered wall flips exist for every subdivision meeting the
jet bounds, and the transformed weight is nef on each newly passed prime. -/
theorem orderedWalls [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (pos : 0 ≤ D.ρ) (off : D.ρ = 0 → OffSecond D) (C : Crossing D) :
    ∃ N b : ℕ, ∀ (m : ℕ) (F : Fan m), Suitable D.ρ F N b →
      ∃ T : Fin (m+1) → FanModel F W,
        Starts C (T 0) ∧ ∀ i : Fin m, Advances (T i.castSucc) (T i.succ) i := by
  obtain ⟨N,b,h⟩ := orderedReached hp dim prior range hd rank pos off C
  refine ⟨N,b,fun m F hs => ?_⟩
  obtain ⟨_,S,h0,_,_,ha⟩ := h m F hs
  exact ⟨S,h0,fun i => ha i (Fin.castSucc_lt_last i)⟩

end BCHM.Comparison
end
