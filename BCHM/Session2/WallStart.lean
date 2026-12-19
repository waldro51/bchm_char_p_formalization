module

import BCHM.Session4.ExDimension

public import BCHM.Session2.WallNumbers
import BCHM.Session4.ExPullback
import BCHM.Session1.EffectiveDegree
import BCHM.Session1.CurveBounds
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Abel
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import BCHM.Session1.ProjectiveAmple
import BCHM.Session5.Ample
import BCHM.Session5.Principal
import BCHM.Session2.AdjunctionSmall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The initial wall. Push a test divisor to the rank-one contraction and
subtract its pullback. The difference is a combination of the specified
primes. On curves in the right support use the disjoint left support. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallStart
open Session1 Session4
variable {k : Type u} [Field k] {X Y W : Variety k} {m : ℕ} {F : Fan m} {i : Fin m}
  {D : TwoFloors X W} {C : Crossing D}

theorem principalPull (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {M : Divisor X} {G : Divisor Y} (hr : RCartier M) (hp : PullsTo a M G)
    (hm : QPrincipal M) : QPrincipal G := by
  obtain ⟨n,t,hn,ht⟩ := hm
  have hh := pullsSmul a hp (n:ℝ)
  rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul] at hh
  refine ⟨n,a.pull t,hn,(map_ne_zero a.pull).mpr ht.1,fun E => ?_⟩
  have he : EquationOn (n • M) ⊤ t := ⟨ht.1,fun Q _ => ht.2 Q⟩
  exact (hh E).unique (he.pullCoeff a E trivial) hx

theorem degreeOfPrincipal [IsAlgClosed k] (f : Modification X W) (hx : IsNormal X.S)
    (hf : QFactorial X) {M : Divisor X} (hm : QPrincipal M) (A : Curve X)
    (ha : A.Vertical f.f) : degree A M = 0 := by
  obtain ⟨n,t,hn,ht⟩ := hm
  have he : RelLinEq f.f M 0 := by
    refine ⟨1,fun _ => (n:ℝ)⁻¹,fun _ => n • M,fun _ => Session5.principalTwist ht _,?_⟩
    rw [sub_zero,Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (Nat.cast_pos.mpr hn).ne']
  exact (degree_eq hx (realCartierOfFactorial hf _) realZero
    (numericalOfLinear _ f.projective hx M 0 he) ha).trans (degree_zero hx A)

variable [IsAlgClosed k]

theorem rankSpan (D : TwoFloors X W) (hr : RankOne D.f.f) (G : Divisor X) :
    ∃ t : ℝ, NumEq D.f.f G (t • (-D.S.divisor)) := by
  obtain ⟨H,hH,hne,h⟩ := hr
  have hx := D.dlt.1.2.1.1
  have rc := realCartierOfFactorial D.factorial
  obtain ⟨C,hc,h0⟩ : ∃ C : Curve X, C.Vertical D.f.f ∧ degree C H ≠ 0 := by
    by_contra! hh
    exact hne ⟨rc _,fun C hv => by simpa using hh C hv⟩
  have hn : C.cls ≠ 0 := fun he => h0 (by simpa [Curve.cls,hH] using congrFun he H)
  have hp := ample_positive D.f.f D.f.projective hx D.negative C.cls (curve_mem hc) hn
  obtain ⟨a,ha⟩ := h G (rc _)
  obtain ⟨b,hb⟩ := h (-D.S.divisor) (rc _)
  have h₁ (A : Curve X) (hv : A.Vertical D.f.f) : degree A G = a * degree A H :=
    (degree_eq hx (rc _) (rc _) ha hv).trans (degree_smul hx A hH _)
  have h₂ (A : Curve X) (hv : A.Vertical D.f.f) :
      degree A (-D.S.divisor) = b * degree A H :=
    (degree_eq hx (rc _) (rc _) hb hv).trans (degree_smul hx A hH _)
  have hb0 : b ≠ 0 := by
    intro h
    have hh : 0 < degree C (-D.S.divisor) := by simpa [Curve.cls,rc] using hp
    rw [h₂ C hc,h,zero_mul] at hh
    exact hh.false
  refine ⟨a/b,rc _,fun A hv => ?_⟩
  rw [degreeSub hx A (rc _) (rc _),degree_smul hx A (rc _),h₁ A hv,h₂ A hv,
    ← mul_assoc,div_mul_cancel₀ _ hb0,sub_self]

theorem span (hr : RankOne D.f.f) (T : FanModel F W) (a : Modification T.Y X)
    (hy : IsNormal T.Y.S) (he : a.f ≫ D.f.f = T.f.f)
    (hexc : ∀ P : Prime T.Y, Order.coheight (a.f P.val) ≠ 1 → ∃ j, T.E j = P)
    (hs : PullsTo a D.S.divisor T.total) (M : Divisor T.Y) :
    ∃ (t : ℝ) (b : Fin (m+1) → ℝ),
      NumEq T.f.f M (t • (-T.total) + ∑ j, b j • (T.E j).divisor) := by
  have hx := D.dlt.1.2.1.1
  have rc := realCartierOfFactorial T.fac
  have rd := realCartierOfFactorial D.factorial
  obtain ⟨G,hG,_⟩ := pushforwardUnique a hx hy M
  obtain ⟨N,hN,_,hp⟩ := pullbackExists hx hy a G (rd _)
  obtain ⟨t,ht⟩ := rankSpan D hr G
  let b (j : Fin (m+1)) := M (T.E j) - N (T.E j)
  have eq : (∑ j, b j • (T.E j).divisor) = M - N := by
    ext P
    rw [Finsupp.finsetSum_apply,Finsupp.sub_apply]
    by_cases hh : ∃ j, T.E j = P
    · obtain ⟨l,rfl⟩ := hh
      rw [Finset.sum_eq_single l]
      · simp [Prime.divisor,b]
      · intro j _ hj
        simp [Prime.divisor,T.distinct.ne hj]
      · simp
    · have hht : Order.coheight (a.f P.val) = 1 :=
        Classical.byContradiction fun hu => hh (hexc P hu)
      rw [hp ⟨_,hht⟩ P rfl,hG ⟨_,hht⟩ P rfl,sub_self]
      exact Finset.sum_eq_zero fun j _ => by simp [Prime.divisor,show T.E j ≠ P from fun e => hh ⟨j,e⟩]
  have hh := pullsSmul a hs (-1)
  rw [neg_one_smul,neg_one_smul] at hh
  refine ⟨t,b,rc _,fun A hv => ?_⟩
  rw [eq,show M - (t • (-T.total) + (M - N)) = N - t • (-T.total) by abel]
  rw [← he] at hv
  exact degreePullOfVertical a hx hy (rd _) (pullsSub a hN (pullsSmul a hh t))
    (fun v => v = 0) rfl ht.2 A hv

theorem rightDegree (T : FanModel F W) (hy : IsNormal T.Y.S) (ρ : ℚ)
    (hs : QPrincipal (FanBase.second F T.E + (ρ:ℝ) • T.total))
    (j : Fin (m+1)) (A : Curve T.Y) (ha : A.Vertical T.f.f) :
    degree A (right F T.E j) = degree A (left F T.E j) -
      ((F.v j).2 + (ρ:ℝ) * (F.v j).1) * degree A T.total := by
  have rc := realCartierOfFactorial T.fac
  have hz := degreeOfPrincipal T.f hy T.fac hs A ha
  rw [linearDegree hy A _ _ _ (rc _) (rc _)] at hz
  have h := congrArg (degree A) (FanBase.part_left F T.E j)
  unfold FanBase.part at h
  rw [degreeSub hy A (rc _) (rc _),degreeSub hy A (rc _) (rc _),
    ← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,
    degree_smul hy A (rc _),degree_smul hy A (rc _)] at h
  change degree A (right F T.E j) - (F.v j).1 * degree A (FanBase.second F T.E) =
    degree A (left F T.E j) - (F.v j).2 * degree A T.total at h
  rw [eq_neg_of_add_eq_zero_left hz] at h
  rw [sub_eq_iff_eq_add.mp h]
  ring

theorem rightNefAt (T : FanModel F W) (hy : IsNormal T.Y.S) (ρ : ℚ)
    (hs : QPrincipal (FanBase.second F T.E + (ρ:ℝ) • T.total))
    (hn : Nef T.f.f (-T.total)) (j : Fin (m+1)) (hρ : 0 ≤ slope ρ (F.v j)) : Nef T.f.f (right F T.E j) := by
  have rc := realCartierOfFactorial T.fac
  apply (nefCurveCriterion _ T.f.projective hy _ (rc _)).mpr
  intro A ha
  by_cases h : A.f (genericPoint A.T.S) ∈ support (right F T.E j)
  · have h' := fun hl => Set.disjoint_left.mp (FanBase.apart F T.E T.apart j) hl h
    have hl := effective_degree hy A (rc _) (FanBase.left_eff F T.E j) h'
    have ht := (nefCurveCriterion _ T.f.projective hy _ hn.1).mp hn A ha
    rw [degreeNeg hy A (rc _),neg_nonneg] at ht
    rw [rightDegree T hy ρ hs j A ha]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by unfold slope at hρ; exact_mod_cast hρ) ht).trans hl)
  exact effective_degree hy A (rc _) (FanBase.right_eff F T.E j) h

def Generic (T : FanModel F W) : Prop :=
  ∀ y : W.S, Order.coheight y ≤ 2 → ∃ V : W.S.Opens, y ∈ V ∧
    ∃ (n : ℕ) (t : T.Y.F), 0 < n ∧ EquationOn (n • T.total) (T.f.f ⁻¹ᵁ V) t

theorem generic (D : TwoFloors X W) (T : FanModel F W) (a : Modification T.Y X)
    (hy : IsNormal T.Y.S) (he : a.f ≫ D.f.f = T.f.f)
    (hs : PullsTo a D.S.divisor T.total) : Generic T := by
  intro y hy'
  obtain ⟨V,hV,hi⟩ := Adjunction.isoSmall D.f D.contr.2.1 D.small y (.inl hy')
  obtain ⟨x,hx⟩ := D.contr.2.2.1 y
  obtain ⟨n,hn,hc⟩ := D.factorial _ (primeIntegral D.S)
  obtain ⟨O,t,ho,ht⟩ := hc x
  have := isProper_of_isProjectiveMorphism _ D.f.projective.1
  let Z := D.f.f '' (O : Set X.S)ᶜ
  have hz : IsClosed Z := D.f.f.isClosedMap _ (isClosed_compl_iff.mpr O.isOpen)
  refine ⟨⟨Zᶜ,hz.isOpen_compl⟩,?_,n,a.pull t,hn,(map_ne_zero a.pull).mpr ht.1,?_⟩
  · rintro ⟨z,hz',hz⟩
    have hx' : x ∈ D.f.f ⁻¹ᵁ V := by change D.f.f x ∈ V; rwa [hx]
    have hz'' : z ∈ D.f.f ⁻¹ᵁ V := by change D.f.f z ∈ V; rwa [hz]
    have e : (⟨z,hz''⟩ : D.f.f ⁻¹ᵁ V) = ⟨x,hx'⟩ := by
      apply (D.f.f ∣_ V).homeomorph.injective
      exact Subtype.ext ((morphismRestrict_base_coe D.f.f V ⟨z,hz''⟩).trans
        ((hz.trans hx.symm).trans (morphismRestrict_base_coe D.f.f V ⟨x,hx'⟩).symm))
    exact hz' ((show z = x from congrArg Subtype.val e).symm ▸ ho)
  · intro P hP
    have h := pullsSmul a hs (n:ℝ)
    rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul] at h
    apply (h P).unique _ D.dlt.1.2.1.1
    refine EquationOn.pullCoeff (D := n • D.S.divisor) (V := O) (f := t) ht a P (Classical.byContradiction fun hh => hP ⟨_,hh,?_⟩)
    rw [← he,Scheme.Hom.comp_apply]

theorem degreeGeneric (T : FanModel F W) (hy : IsNormal T.Y.S) (hg : Generic T)
    (y : W.S) (hy' : Order.coheight y ≤ 2) :
    ∃ V : W.S.Opens, y ∈ V ∧ ∀ A : Curve T.Y, A.Vertical T.f.f →
      (∃ x, T.f.f (A.f x) ∈ V) → degree A (-T.total) = 0 := by
  obtain ⟨V,hv,n,t,hn,ht⟩ := hg y hy'
  refine ⟨V,hv,?_⟩
  rintro A ha ⟨x,hx⟩
  obtain ⟨d,hd,hc⟩ := T.fac T.total (by
    intro P
    choose z hz using fun i => primeIntegral (T.E i) P
    exact ⟨∑ i, ((F.v i).1 : ℤ) * z i,by
      simp [FanModel.total,Finsupp.finsetSum_apply,nsmul_eq_mul,hz]⟩)
  have he (z) : LocalEquation ((d*n) • T.total) (A.f z) (t^d) := by
    refine ⟨T.f.f ⁻¹ᵁ V,by change T.f.f (A.f z) ∈ V; rwa [ha z x],pow_ne_zero _ ht.1,fun P hp => ?_⟩
    rw [mul_smul,Finsupp.smul_apply,nsmul_eq_mul,ht.2 P hp,ord,ord,Scheme.ord_pow]
    push_cast
    ring
  have hr : RestrictsCartier A.f ((d*n) • T.total) 0 := by
    refine ⟨by rw [mul_comm,mul_smul]; exact cartierNat hc _,cartierZero,t^d,1,he _,
      one_ne_zero,fun P => ?_⟩
    exact ⟨t^d,1,he _,⟨1,by rw [map_one,div_self (pow_ne_zero _ ht.1)],map_one _⟩,
      one_ne_zero,by simp [ord]⟩
  rw [degreeNeg hy A (realCartierOfFactorial T.fac _),neg_eq_zero]
  apply mul_left_cancel₀ (show ((d*n:ℕ):ℝ) ≠ 0 from (Nat.cast_pos.mpr (Nat.mul_pos hd hn)).ne')
  rw [← degree_smul hy A (realCartierOfFactorial T.fac _),Nat.cast_smul_eq_nsmul,degree_cartier hy A hr]
  simp [total]

/-- Inductive data attached to the model at a ray. Keeping the signed
relations and all base points of codimension at most two in the statement
allows the current index to advance without choosing a new base open. -/
structure Frame (D : TwoFloors X W) (T : FanModel F W) where
  K : Divisor T.Y
  B : Divisor T.Y
  rat : RationalDiv B
  dlt : Dlt K ((∑ j, (T.E j).divisor) + B)
  small : 0 ≤ B ∧ (∀ j, B (T.E j) = 0) ∧ ∀ P, B P < 1
  second : QPrincipal (FanBase.second F T.E + (D.ρ:ℝ) • T.total)
  adjoint : QPrincipal (K + (∑ j, (T.E j).divisor) + B - (D.κ:ℝ) • T.total)
  span : ∀ M : Divisor T.Y, ∃ (t : ℝ) (b : Fin (m+1) → ℝ),
    NumEq T.f.f M (t • (-T.total) + ∑ j, b j • (T.E j).divisor)
  generic : Generic T
  centers : ∀ j, Order.coheight (T.f.f (T.E j).val) ≤ 2

structure State (D : TwoFloors X W) (T : FanModel F W) (l : Fin (m+1))
    extends Frame D T where
  leftNef : ∀ j, j ≠ 0 → j ≤ l → Nef T.f.f (left F T.E j)
  rightNef : ∀ j, j ≠ 0 → l ≤ j → Nef T.f.f (right F T.E j)
  initial : l.val = 0 → Nef T.f.f (-T.total)
  passed : ∀ j, j < l → ∀ A : Curve T.Y, A.Vertical T.f.f →
    Set.range A.f ⊆ (T.E j).locus → 0 ≤ degree A T.total

def State.stage {T : FanModel F W} (s : State D T i.castSucc) (pos : 0 ≤ D.ρ) :
    Stage F i T.Y W where
  π := T.f
  affine := D.affine
  normal := D.contr.2.1
  factorial := T.fac
  E := T.E
  distinct := T.distinct
  disjoint := T.apart
  K := s.K
  B := s.B
  rational := s.rat
  dlt := s.dlt
  smallB := s.small
  ρ := D.ρ
  pos := pos
  κ := D.κ
  positive := D.pos
  L := -T.total
  first := rfl
  second := by rw [smul_neg,sub_neg_eq_add]; exact s.second
  adjoint := by rw [smul_neg,← sub_eq_add_neg]; exact s.adjoint
  span := fun M _ => s.span M
  leftNef := s.leftNef
  rightNef := s.rightNef
  initial := s.initial
  passed := fun j hj A hv hA => by
    rw [degreeNeg s.dlt.1.2.1.1 A (realCartierOfFactorial T.fac _),neg_nonpos]
    exact s.passed j hj A hv hA
  generic := degreeGeneric T s.dlt.1.2.1.1 s.generic _ (s.centers i.castSucc)

/-- A zero-discrepancy place on the current model comes from a zero
place on the original pair, with the same centre on the base. -/
def Origin (D : TwoFloors X W) (T : FanModel F W) (K B : Divisor T.Y) : Prop :=
  ∀ (Y : Variety k), IsNormal Y.S → ∀ (g : Modification Y T.Y) (E : Prime Y),
    LogDiscrepancy g K ((∑ j, (T.E j).divisor) + B) E 0 →
    ∃ v : Place X, LogDiscrepancy v.a D.K (D.S.divisor + D.A.divisor + D.B) v.E 0 ∧
      D.f.f v.center = T.f.f (g.f E.val)

theorem initialFrame (hr : RankOne D.f.f) (hc : Retained C)
    (T : FanModel F W) (h : Starts C T) : ∃ st : Frame D T, Nef T.f.f (-T.total) ∧ Origin D T st.K st.B := by
  obtain ⟨a,K,B,he,h0,hL,hcent,hx',hs,ha,hK,hb,hz,hd,hpull⟩ := h
  have hx := D.dlt.1.2.1.1
  have hy := hd.1.2.1.1
  have rc := realCartierOfFactorial D.factorial
  have hsecond : QPrincipal (FanBase.second F T.E + (D.ρ:ℝ) • T.total) :=
    principalPull a hx hy (rc _) (pullbackLinear a _ _ _ _ ha hs _) D.relation
  have hnegative : Nef T.f.f (-T.total) := by
    have ht := pullsSmul a hs (-1)
    rw [neg_one_smul,neg_one_smul] at ht
    have hn := Session5.nefOfAmple D.negative
    rw [← he]
    apply (nefCurveCriterion _ (show ProjectiveOver (a.f ≫ D.f.f) by rw [he]; exact T.f.projective)
      hy _ (realCartierOfFactorial T.fac _)).mpr
    exact degreePullOfVertical a hx hy hn.1 ht (fun x => 0 ≤ x) le_rfl
      ((nefCurveCriterion _ D.f.projective hx _ hn.1).mp hn)
  have hsB (P : Prime T.Y) : (∃ Q, B P = D.B Q) ∨ B P = 0 := by
    by_cases hh : Order.coheight (a.f P.val) = 1
    · exact Or.inl ⟨⟨_,hh⟩,hb _ P rfl⟩
    · obtain ⟨j,rfl⟩ := hx' P hh
      exact Or.inr (hz j)
  refine ⟨⟨K,B,?_,hd,⟨?_,hz,?_⟩,hsecond,?_,span hr T a hy he hx' hs,
    generic D T a hy he hs,?_⟩,hnegative,?_⟩
  · intro P
    rcases hsB P with ⟨Q,hq⟩|hq
    · rw [hq]
      exact D.rational Q
    · exact ⟨0,by simpa using hq⟩
  · intro P
    change 0 ≤ B P
    rcases hsB P with ⟨Q,hq⟩|hq
    · rw [hq]
      exact D.floor.1 Q
    · exact hq.ge
  · intro P
    rcases hsB P with ⟨Q,hq⟩|hq
    · rw [hq]
      exact D.floor.2.2.2 _
    · rw [hq]
      exact zero_lt_one
  · exact principalPull a hx hy (rc _) (pullsSub a hpull (pullsSmul a hs _)) D.adjoint
  · intro j
    rw [← he,Scheme.Hom.comp_apply]
    by_cases he : j = 0
    · rw [he,h0,D.small]
      norm_num
    by_cases he' : j = Fin.last m
    · rw [he',hL,D.small]
      norm_num
    rw [hcent j he he']
    exact le_of_eq hc

  · intro Y hn g E hzero
    have hp : PullsTo a (D.K + (D.S.divisor + D.A.divisor + D.B))
        (K + ((∑ j, (T.E j).divisor) + B)) := by
      simpa only [add_assoc] using hpull
    refine ⟨⟨Y,hn,composeModification g a,E⟩,
      (crepantDiscrepancy a g (composeModification g a) rfl hn _ _ _ _ D.dlt.1.2.1 hd.1.2.1 hK hp E 0).mp hzero,?_⟩
    change D.f.f (a.f (g.f E.val)) = T.f.f (g.f E.val)
    rw [← Scheme.Hom.comp_apply,he]

theorem initialWithOrigin (hr : RankOne D.f.f) (pos : 0 ≤ D.ρ) (hc : Retained C)
    (T : FanModel F W) (h : Starts C T) : ∃ st : State D T 0, Origin D T st.K st.B := by
  obtain ⟨s,hn,ho⟩ := initialFrame hr hc T h
  refine ⟨⟨s,?_,fun j _ _ => rightNefAt T s.dlt.1.2.1.1 D.ρ s.second hn j
    (add_nonneg (Nat.cast_nonneg _) (mul_nonneg pos (Nat.cast_nonneg _))),fun _ => hn,?_⟩,ho⟩
  · intro j hj hle
    exact (hj (le_antisymm hle (Fin.zero_le _))).elim
  · intro j hj
    exact ((Fin.zero_le j).not_gt hj).elim

theorem initialState (hr : RankOne D.f.f) (pos : 0 ≤ D.ρ) (hc : Retained C)
    (T : FanModel F W) (h : Starts C T) : Nonempty (State D T 0) :=
  (initialWithOrigin hr pos hc T h).nonempty

end BCHM.Comparison.WallStart
end
