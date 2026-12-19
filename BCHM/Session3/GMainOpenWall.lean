module
import BCHM.Session4.ExDimension
import BCHM.Session4.ExPullback
public import BCHM.Session3.GMainFibreGood
import BCHM.Session1.ProjectiveAmple
import BCHM.Session1.CurveBounds
import BCHM.Session3.GMainWall
import BCHM.Session3.GStepsUpper
import BCHM.Session3.AmpleModels
import BCHM.Session4.RealLength
import BCHM.Session4.ExFloorWall
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Restriction of a wall to a neighbourhood of the marked point.
A vanishing ray is discarded. A surviving ray gives a genuine rank-one
contraction together with its descended scaling class. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Discard
open Session3 Session3.Glue Session1 Session4
variable {k : Type u} [Field k] {U V W X Y T : Variety k}

private theorem open_diagram (g : Modification X T) (hx : IsNormal X.S)
    (q : T.S ⟶ W.S) (hq : ProjectiveOver q)
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = Y.toSpec)
    (u : V.S ⟶ W.S) [IsOpenImmersion u] (hu : u ≫ W.toSpec = V.toSpec)
    (ρ : Y.S ⟶ V.S) (he : i ≫ g.f ≫ q = ρ ≫ u)
    (him : Set.range i = (g.f ≫ q) ⁻¹' Set.range u) :
    ∃ (Z : Variety k) (b : Modification Y Z) (r : Z.S ⟶ V.S) (j : Z.S ⟶ T.S),
      ProjectiveOver r ∧ IsOpenImmersion j ∧ j ≫ T.toSpec = Z.toSpec ∧
      i ≫ g.f = b.f ≫ j ∧ Set.range i = g.f ⁻¹' Set.range j ∧
      j ≫ q = r ≫ u ∧ b.f ≫ r = ρ := by
  let O := u.opensRange
  let O' := q ⁻¹ᵁ O
  have ho : (O' : Set T.S).Nonempty :=
    ⟨g.f (i (genericPoint Y.S)),him.le (Set.mem_range_self _)⟩
  let Z := Open.openPart T O' ho
  let j : Z.S ⟶ T.S := O'.ι
  let r : Z.S ⟶ V.S := (q ∣_ O) ≫ u.isoOpensRange.inv
  have hj : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion O'.ι)
  have hju : j ≫ q = r ≫ u := by
    have hu' : u.isoOpensRange.inv ≫ u = O.ι := by
      rw [← cancel_epi u.isoOpensRange.hom,Iso.hom_inv_id_assoc]
      exact u.isoOpensRange_hom_ι.symm
    unfold r
    rw [Category.assoc,hu',morphismRestrict_ι]
  have hr : ProjectiveOver r := by
    have hp : IsProjectiveMorphism (q ∣_ O) :=
      IsProjectiveMorphism.of_iso (pullbackRestrictIsoRestrict q O) (Iso.refl _)
        (by simp) (IsProjectiveMorphism.baseChange hq.1 O.ι)
    refine ⟨IsProjectiveMorphism.of_iso (Iso.refl _) u.isoOpensRange.symm (by simp [r]) hp,?_⟩
    rw [← hu,← Category.assoc,← hju,Category.assoc,hq.2]
  have him' : Set.range i = g.f ⁻¹' Set.range j := by
    rw [him,show Set.range j = _ from O'.range_ι]
    rfl
  obtain ⟨L,c,l,hl,hl',_,hc,hcl⟩ := base_open g hx j rfl
  let e := IsOpenImmersion.isoOfRangeEq i l (him'.trans hcl.symm)
  have hel : e.hom ≫ l = i := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hpr : ProjectiveOver (X := Y) (U := Z) (e.hom ≫ c.f) := by
    refine ⟨IsProjectiveMorphism.of_iso e.symm (Iso.refl _) (by simp) c.projective.1,?_⟩
    rw [Category.assoc,c.projective.2,← hl',← Category.assoc,hel,hi]
  obtain ⟨b,hb⟩ := Resolution.modification_of_birational _ hpr
    ((Open.birational (X := L) (Y := Y) e.hom).comp c.birational)
  have hb' : i ≫ g.f = b.f ≫ j := by
    rw [hb,Category.assoc,← hc,← Category.assoc,hel]
  refine ⟨Z,b,r,j,hr,hj,rfl,hb',him',hju,?_⟩
  rw [← cancel_mono u,Category.assoc,← hju,← Category.assoc,← hb',Category.assoc,he]

variable [IsAlgClosed k]

private theorem rank_open (g : Modification X T) (b : Modification Y V)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hf : QFactorial X)
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = Y.toSpec)
    (j : V.S ⟶ T.S) (he : i ≫ g.f = b.f ≫ j)
    (hr : RankOne g.f) (C : Curve Y) (hC : C.Vertical b.f) :
    RankOne b.f ∧ ∀ D, Ample b.f (-D) → D ≠ 0 := by
  obtain ⟨H,hH,-⟩ := Session1.effectiveAmple hy b.projective
  have hpos := ample_degree hy hH hC
  have hn : C.cls ≠ 0 := by
    intro hz
    exact hpos.ne' (by simpa [Curve.cls,realCartier hH.1] using congrFun hz H)
  refine ⟨Open.rank hx hy hf i hi j he hr ⟨H,fun h => ?_⟩,?_⟩
  · have h' := h.2 C hC
    rw [sub_zero] at h'
    exact hpos.ne' h'
  · rintro _ ha rfl
    have h := ample_positive _ b.projective hy ha _ (curve_mem hC) hn
    simp only [neg_zero,Curve.cls,ite_eq_left realZero,degreeZero hy] at h
    exact lt_irrefl _ h

variable {f : W.S ⟶ U.S} {z : U.S} {p n : ℕ} {s : Stage W}

private theorem keep_wall_after
    {L M : Variety k} (S : Stage L) (T : Stage M) (F : GraphFailure S)
    {r : ℝ} (hr : Nef S.π (S.D+r • S.C))
    {H : Divisor F.T} (hH : RCartier H) (hp : PullsTo F.f H (S.D+r • S.C))
    (hb : RationalDiv S.B)
    (u : M.S ⟶ L.S) [IsOpenImmersion u] (hu : u ≫ L.toSpec = M.toSpec)
    (i : T.X.S ⟶ S.X.S) [IsOpenImmersion i] (hi : i ≫ S.X.toSpec = T.X.toSpec)
    (he : i ≫ S.π = T.π ≫ u) (him : Set.range i = S.π ⁻¹' Set.range u)
    (hK : ProperRestriction i S.K T.K) (hB : ProperRestriction i S.B T.B)
    (hC : ProperRestriction i S.C T.C)
    (hgood : ∀ y : F.T.S, F.q y ∈ Set.range u → ¬FailsAt F.f S.K S.B y)
    (Z : Curve S.X) (hv : Z.Vertical F.f.f) (hz : ∀ x, Z.f x ∈ Set.range i) :
    ∃ (R : Stage M) (w : Wall T R r), w.FloorNegative ∧ Nef R.π (R.D+r • R.C) := by
  have hx := S.pair.1.2.1.1
  have hy := T.pair.1.2.1.1
  have ht := F.contraction.2.1
  obtain ⟨Y,b,q,j,hq,hj,hj',hij,hri,huq,hbq⟩ :=
    open_diagram F.f hx F.q F.proj i hi u hu T.π (by rwa [F.overBase])
      (by rwa [F.overBase])
  have hsmall := small F.f b i j hij F.small
  have hc := Models.contractionOfModification b (normal j ht)
  obtain ⟨C,hv',_⟩ := lift_curve i hi j hij hri Z hv (fun x => hri.le (hz x))
  obtain ⟨hrank,hn⟩ := rank_open F.f b hx hy S.fac i hi j hij F.rank C hv'
  obtain ⟨P,hP,hneg⟩ := F.crosses
  have hneg' : Ample b.f (-(Open.divisor i P.divisor)) := by
    rw [show -Open.divisor i P.divisor = Open.divisor i (-P.divisor) by ext; rfl]
    exact Open.ample i j hij hri (F.anti P hneg)
  have hmem : P ∈ Set.range (Open.prime i) := by
    by_contra hn'
    apply hn _ hneg'
    ext Q
    simp [Prime.divisor,show P ≠ Open.prime i Q from fun e => hn' ⟨Q,e.symm⟩]
  obtain ⟨P,rfl⟩ := hmem
  have hunit : T.B P = 1 := (((Open.proper i).mp hB).2 P).trans hP
  rw [show Open.divisor i (Open.prime i P).divisor = P.divisor by
    ext Q; simp [Prime.divisor,Finsupp.single_apply,(Open.prime i).injective.eq_iff]] at hneg'
  have eK : T.K = Open.divisor i S.K := by ext Q; exact ((Open.proper i).mp hK).2 Q
  have eB : T.B = Open.divisor i S.B := by ext Q; exact ((Open.proper i).mp hB).2 Q
  have eC : T.C = Open.divisor i S.C := by ext Q; exact ((Open.proper i).mp hC).2 Q
  have ed : T.D+r • T.C = Open.divisor i (S.D+r • S.C) := by
    unfold Stage.D
    rw [eK,eB,eC]
    ext; rfl
  have hnef : Nef T.π (T.D+r • T.C) := by
    rw [ed]
    exact nef_open hx hy S.proj T.proj T.fac i hi u he hr
  have hanti : Ample b.f (-T.D) := by
    rw [show -T.D = Open.divisor i (-S.D) by unfold Stage.D; rw [eK,eB]; ext; rfl]
    exact Open.ample i j hij hri F.negative
  have hflip : FlipExists b T.K T.B := by
    rw [eK,eB]
    apply flip_open F.f b i j hj' hij hx ht S.fac
      (Session5.ratAdd (Session5.ratOfCanonical S.pair.1.2.1.2.1) hb)
    intro y
    exact hgood _ ⟨q y,congrArg (fun l : Y.S ⟶ L.S => l y) huq.symm⟩
  have hH' : RCartier (Open.divisor j H) := by
    obtain ⟨d,c,A,G,ha,_,hg⟩ := Open.restrict_real j hH
    exact ⟨d,c,G,fun l => (ha l).2.1,hg⟩
  have hp' : PullsTo b (Open.divisor j H) (T.D+r • T.C) := by
    rw [ed]
    exact fun Q => pull_open F.f b j i hij (hp (Open.prime i Q))
  exact completeFloorWall hnef b hc hrank q hq hbq hanti (fun _ => hflip)
    (fun h => (h hsmall).elim) _ hH' hp' P hunit hneg'

theorem History.next_given_good [CharP k p] (hp : p.Prime)
    (input : GraphWallInput k p n) (hz : z ∈ Set.range f)
    (hb : RationalDiv s.B) (hc : RationalDiv s.C)
    {E : Divisor s.X} (he : FloorForm s.π s.B s.D E)
    (good : ∀ (A : History f z p n s) (F : GraphFailure A.T.stage), RationalDiv A.T.stage.B →
      ∃ O : U.S.Opens, z ∈ O ∧ ∀ y : F.T.S, f (A.j (F.q y)) ∈ O →
        ¬FailsAt F.f A.T.stage.K A.T.stage.B y)
    (A : History f z p n s) (hn : ¬Nef A.T.stage.π A.T.stage.D) :
    (∃ (B : History f z p n s) (t : Stage B.B) (r : ℝ) (w : Wall B.T.stage t r),
        Inc A.model B.model ∧ 0 < r ∧ r ≤ B.T.upper ∧ Nef t.π (t.D+r • t.C) ∧
        w.FloorNegative) ∨
      ∃ B : History f z p n s, Inc A.model B.model ∧ Removed A.model.S B.model.S := by
  by_cases hstep : ExceptionalStep A.T.stage A.T.upper
  · obtain ⟨u,ψ,L,G,J,hfac,hdlt,hu,hle,_,_,_,_,hnef,w,hw⟩ := hstep
    exact Or.inl ⟨A,_,u,w,⟨Shrink.refl _,le_rfl⟩,hu,hle,hnef,hw⟩
  obtain ⟨d,hd⟩ := A.T.modification A.b A.base_map
  obtain ⟨hB,hC⟩ := A.rat hb hc
  obtain ⟨G,hG⟩ := A.form he
  obtain ⟨F,r,hr,hle,hwall,_,hzero'⟩ := graph_failure_wall hp
    (input.atDim ((dimensionOfModification d).symm.trans A.dim)) A.T.stage A.range d hd hB hC
    hG A.T.upper A.T.positive A.T.nef hstep hn
  obtain ⟨O,hO,hgood⟩ := good A F hB
  obtain ⟨B,hAB,hup,him⟩ := A.restrict O hO hz
  have hx := A.T.stage.pair.1.2.1.1
  have rc := realCartierOfFactorial A.T.fac
  obtain ⟨C,hv,hneg,_⟩ := Zero.negative_test F.f hx A.T.fac F.rank
  by_cases hkeep : ∃ Z : Curve A.T.stage.X, Z.Vertical F.f.f ∧
      ∀ x, A.j (A.T.stage.π (Z.f x)) ∈ Set.range B.j
  · obtain ⟨Z,hZ,hZ'⟩ := hkeep
    have hq := rational_wall_class hx A.T.fac
      (Session5.ratAdd (Session5.ratOfCanonical A.T.stage.pair.1.2.1.2.1) hB)
      hC F.ray hzero' C (F.curves C hv) (neg_pos.mpr (hneg _ F.negative))
    obtain ⟨L,hL,hpull⟩ := descended_wall_class F.f hx F.contraction.2.1
      (F.descent _ hq hzero')
    obtain ⟨u,i,hu,huj,hii,hπ,hri,hK,hb',hc'⟩ := hAB.1
    have hu' : u ≫ A.B.toSpec = B.B.toSpec := by
      change u ≫ A.j = B.j at huj
      rw [← A.overK,← Category.assoc,huj,B.overK]
    have hO' (y : F.T.S) (hy : F.q y ∈ Set.range u) :
        ¬FailsAt F.f A.T.stage.K A.T.stage.B y := by
      apply hgood
      have hy' : A.j (F.q y) ∈ Set.range B.j := (Shrink.range huj).le hy
      exact (him.le hy').2
    have hr' (x) : Z.f x ∈ Set.range i := by
      rw [hri,Shrink.range huj]
      exact hZ' x
    obtain ⟨R,w,hw,hnef⟩ := keep_wall_after A.T.stage B.T.stage F hwall hL hpull hB u hu'
      i (Shrink.overK huj hπ) hπ hri hK hb' hc' hO' Z hZ hr'
    exact Or.inl ⟨B,R,r,w,hAB,hr,hle.trans_eq hup.symm,hnef,hw⟩
  · obtain ⟨α,hα,hD⟩ := negative_extremal F.f.projective hx (rc A.T.stage.D)
      C hv (hneg _ F.negative)
    obtain ⟨P,hP,hn⟩ := F.crosses
    have hpos' := ample_positive _ F.f.projective hx (F.anti P hn) α hα.1 hα.2.1
    rw [← neg_one_smul ℝ P.divisor,coneSmul hx (rc _) _ hα.1,neg_one_mul] at hpos'
    exact Or.inr ⟨B,hAB,F.T,F.f,F.q,α,F.proj,F.overBase,F.contraction.2.1,hα,
      ⟨P,hP,neg_pos.mp hpos'⟩,hD,fun Z hv he => hkeep ⟨Z,hv,he⟩⟩

theorem History.next_or_remove [CharP k p] (hp : p.Prime)
    (input : GraphWallInput k p n) (hzero : ZeroFloorInput k p n)
    (hi : LargerBases k n 0) (hf : ProjectiveOver f) (hz : z ∈ Set.range f)
    (hb : RationalDiv s.B) (hc : RationalDiv s.C)
    {E : Divisor s.X} (he : FloorForm s.π s.B s.D E)
    (hfloor : ∀ P : Prime s.X, f (s.π P.val) = z → s.B P = 1)
    (H : Divisor W) (hH : Cartier H) (hpos : 0 ≤ H) (hs : support H = f ⁻¹' {z})
    (A : History f z p n s) (hn : ¬Nef A.T.stage.π A.T.stage.D) :
    (∃ (B : History f z p n s) (t : Stage B.B) (r : ℝ) (w : Wall B.T.stage t r),
        Inc A.model B.model ∧ 0 < r ∧ r ≤ B.T.upper ∧ Nef t.π (t.D+r • t.C) ∧
        w.FloorNegative) ∨
      ∃ B : History f z p n s, Inc A.model B.model ∧ Removed A.model.S B.model.S :=
  History.next_given_good hp input hz hb hc he
    (fun C => C.good_open hp hzero hi hf hfloor H hH hpos hs) A hn

/-- The first marked scaling program has a nef endpoint over a neighbourhood
of the given fibre provided the marked open program terminates. -/
theorem marked_endpoint [CharP k p] (hp : p.Prime)
    (input : GraphWallInput k p n) (hzero : ZeroFloorInput k p n)
    (hi : LargerBases k n 0) (hf : ProjectiveOver f) (hz : z ∈ Set.range f)
    (hb : RationalDiv s.B) (hc : RationalDiv s.C)
    {E : Divisor s.X} (he : FloorForm s.π s.B s.D E)
    (a : Modification s.X W) (ha : a.f = s.π)
    (hw : IsNormal W.S) (hd : InRange p s.X) (hn : topologicalKrullDim s.X.S = n)
    (v : ℝ) (hv : 0 < v) (hu : Nef s.π (s.D+v • s.C))
    (hc' : 0 ≤ s.C) (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • s.C ≤ Fraction s.B)
    (hC : AmpleCartier s.π s.C) (hA : AmpleFraction s.π s.B)
    (hfloor : ∀ P : Prime s.X, f (s.π P.val) = z → s.B P = 1)
    (hcl : IsClosed ({z} : Set U.S))
    (H : Divisor W) (hH : Cartier H) (hpos : 0 ≤ H) (hs : support H = f ⁻¹' {z})
    (stop : Terminates f z p n) :
    ∃ A : History f z p n s, Nef A.T.stage.π A.T.stage.D :=
  histories_endpoint hp (fun {_} hdim hr => input.length hdim hr)
    a ha hz hf hw hd hn v hv hu hc' hδ hC hA hfloor hcl H hH hpos hs stop
    (History.next_or_remove hp input hzero hi hf hz hb hc he hfloor H hH hpos hs)

end BCHM.Graphs.Discard
end
