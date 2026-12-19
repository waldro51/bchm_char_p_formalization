module

public import BCHM.Types.Directed
import BCHM.Session4.ExDltComparison
import BCHM.Session4.ExStepGeometry
import BCHM.Session4.ExPullback
import BCHM.Session4.DirRestart
import BCHM.Session4.DirWall
import BCHM.Session5.MovNef
import BCHM.Session5.MovContractions
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
open Session1 Scaling

variable {k : Type u} [Field k] [IsAlgClosed k] {U X Y Z : Variety k} {s : Stage U} {u : ℝ}

/-- A wall also marks a birational contraction over the original base. -/
abbrev mapOfWall {s t : Stage U} {u : ℝ} (w : Wall s t u) : BirationalContraction s.π where
  Y := t.X
  normal := t.pair.1.2.1.1
  ρ := t.π
  projective := t.proj
  W := w.W
  normalW := w.normal
  a := w.a
  b := w.b
  overBase := by rw [← w.left,← w.right,← Category.assoc,w.comm,Category.assoc]
  noExtraction := by
    intro E hE
    apply Resolution.coheight_one w.f w.cf.2.1
    rw [← Scheme.Hom.comp_apply,w.comm,Scheme.Hom.comp_apply]
    exact w.small ⟨_,hE⟩

theorem transformsWallCanonical {s t : Stage U} {u : ℝ} (w : Wall s t u) :
    TransformsTo (mapOfWall w) s.K t.K := by
  obtain ⟨L,_,hL,hR⟩ := w.canonical
  exact fun E P Q hP hQ => (hR Q E hQ).symm.trans (hL P E hP)

/-- The endpoint remains log canonical after crossing a wall. -/
theorem upperLcAtWall {s t : Stage U} {u : ℝ} (w : Wall s t u) (hu : 0 < u)
    (h : LC s.K (s.B+u • s.C)) : LC t.K (t.B+u • t.C) := by
  let φ := mapOfWall w
  have ht : TransformsTo φ (s.B+u • s.C) (t.B+u • t.C) := by
    intro E P Q hP hQ
    change (t.B+u • t.C) Q = (s.B+u • s.C) P
    simp only [Finsupp.add_apply,Finsupp.smul_apply,w.boundary E P Q hP hQ,w.scaling E P Q hP hQ]
  obtain ⟨M,N,hM,hN,hle⟩ := Directed.wall_effective w u le_rfl hu
  exact ⟨Directed.transform_nonneg φ ht h.1,
    Directed.compare_lc φ h.2 t.pair.1.2.1.2.1 (transformsWallCanonical w)
      (realCartierOfFactorial t.fac _) (by simpa only [Stage.D,add_assoc] using hM)
      (by simpa only [Stage.D,add_assoc] using hN) hle⟩

/-- The adjoint comparison at zero is strict on every lost source prime. -/
theorem negativeAtWall {s t : Stage U} {u : ℝ} (w : Wall s t u) (hu : 0 < u) :
    Negative (mapOfWall w) s.D t.D := by
  let φ : BirationalContraction w.f.f :=
    ⟨t.X,t.pair.1.2.1.1,w.g.f,w.g.projective,w.W,w.normal,w.a,w.b,w.comm,(mapOfWall w).noExtraction⟩
  have ht : TransformsTo φ s.D t.D := by
    intro E P Q hP hQ
    have hK : t.K Q = s.K P := transformsWallCanonical w E P Q hP hQ
    simp only [Stage.D,Finsupp.add_apply,hK,w.boundary E P Q hP hQ]
  obtain ⟨_,_,M,N,_,_,hM,hN,hle,_⟩ := Directed.wall_difference w 0 hu
  exact negativeFromAmpleComparison w.f φ w.g rfl w.cf w.cg s.pair.1.2.1.1
    s.pair.1.2.1.2.2 t.pair.1.2.1.2.2 ht w.neg w.pos hM hN hle

/-- The same strict comparison holds at every parameter below the wall,
including negative parameter values relative to the chosen shift. -/
theorem negativeBelowWall {s t : Stage U} {u : ℝ} (w : Wall s t u) (hu : 0 < u)
    (x : ℝ) (hx : x < u) : Negative (mapOfWall w) (s.D+x • s.C) (t.D+x • t.C) := by
  have h₀ := negativeAtWall w hu
  have hS := s.pair.1.2.1.1
  have hT := t.pair.1.2.1.1
  obtain ⟨A,B,L,M,hA,hB,hL,hM,hle,he⟩ := Directed.wall_difference w x hu
  have hFactor : 0 < 1-x/u := sub_pos.mpr ((div_lt_one hu).mpr hx)
  have hPos : B ≤ A := by
    rw [← sub_nonneg,he]
    exact smul_nonneg hFactor.le (sub_nonneg.mpr hle)
  refine ⟨⟨realCartierOfFactorial t.fac _,fun E => ⟨A E,B E,hA E,hB E,hPos E,?_⟩⟩,?_⟩
  · intro hE
    obtain ⟨l,m,hl,hm,_,heq⟩ := h₀.1.2 E
    have hEq : M E = L E := by
      rw [(hL E).unique hl hS, (hM E).unique hm hT, heq hE]
    have hDiff := congrArg (fun F : Divisor w.W => F E) he
    simp only [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,hEq,sub_self,mul_zero] at hDiff
    exact (sub_eq_zero.mp hDiff).symm
  · intro E hE hE'
    obtain ⟨l,m,hl,hm,hlt⟩ := h₀.2 E hE hE'
    have hLt : M E < L E := by
      rwa [(hL E).unique hl hS, (hM E).unique hm hT]
    have hD := congrArg (fun F : Divisor w.W => F E) he
    simp only [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul] at hD
    exact ⟨A E,B E,hA E,hB E,sub_pos.mp (hD.symm ▸ mul_pos hFactor (sub_pos.mpr hLt))⟩

/-- The adjoint stays anti-ample on the left contraction at every smaller
parameter. Its degree is a positive multiple of the degree at zero. -/
theorem antiAmpleBelowWall {s t : Stage U} {u : ℝ} (w : Wall s t u) (hu : 0 < u)
    (x : ℝ) (hx : x < u) : Ample w.f.f (-(s.D+x • s.C)) := by
  have hn := s.pair.1.2.1.1
  have hreal := realCartierOfFactorial s.fac
  obtain ⟨H,hH,_⟩ := w.descent
  have hz (C : Curve s.X) (hC : C.Vertical w.f.f) : degree C (s.D+u • s.C) = 0 := by
    rcases NV.restrictDegree w.cf.2.1 hn w.f.f w.f.projective.2 hH C with hz | ⟨D,hr,_⟩
    · exact hz
    · obtain ⟨a,b,hab⟩ := D.nonconstant
      obtain ⟨m,hm⟩ := hr ▸ Set.mem_range_self (f := D.f) a
      obtain ⟨n,hn'⟩ := hr ▸ Set.mem_range_self (f := D.f) b
      exact (hab (hm.symm.trans ((hC m n).trans hn'))).elim
  let q := 1-x/u
  have hq : 0 < q := sub_pos.mpr ((div_lt_one hu).mpr hx)
  have he (C : Curve s.X) (hC : C.Vertical w.f.f) :
      degree C (-(s.D+x • s.C)) = degree C (q • (-s.D)) := by
    have hDeg := hz C hC
    rw [linearDegree hn _ _ _ _ (hreal _) (hreal _)] at hDeg
    rw [degreeNeg hn C (hreal _),linearDegree hn _ _ _ _ (hreal _) (hreal _),
      degree_smul hn C (hreal (-s.D)),degreeNeg hn C (hreal s.D)]
    have hMul := congrArg (fun a : ℝ => x*a) hDeg
    dsimp [q]
    field_simp [hu.ne']
    nlinarith only [hMul]
  apply (ampleConeCriterion _ w.f.projective hn _ (hreal _)).mpr
  intro α hα hα₀
  have hzero : α 0 = 0 := by
    simpa using (cone_linear hn (realZero (X := s.X)) realZero 1 hα).symm
  have hscale : α (q • (-s.D)) = q*α (-s.D) := by
    simpa only [zero_add,hzero] using cone_linear hn realZero (hreal (-s.D)) q hα
  rw [cone_eq (hreal _) (hreal _) he hα,hscale]
  exact mul_pos hq ((ampleConeCriterion _ w.f.projective hn _ (hreal (-s.D))).mp w.neg α hα hα₀)

theorem nef_down {π : X.S ⟶ U.S} {q : Y.S ⟶ U.S}
    (f : Modification X Y) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hπ : ProjectiveOver π) (hq : ProjectiveOver q) (he : f.f ≫ q = π)
    {D : Divisor X} {H : Divisor Y} (hn : Nef π D) (hH : RCartier H)
    (ht : PullsTo f H D) : Nef q H := by
  apply (nefCurveCriterion q hq hy _ hH).mpr
  intro C hv
  have hc : C.cls ∈ ConeOn q (Set.range f.f) := by
    rw [Set.range_eq_univ.mpr (Resolution.surjective f)]
    exact curve_mem hv
  obtain ⟨α,hα,hpush⟩ := pushClosedCone hy hx q hq f.f f.projective C.cls hc
  have hα' : α ∈ Cone π := by rwa [← he]
  have hdeg := cone_nonneg hn.1 ((nefCurveCriterion _ hπ hx _ hn.1).mp hn) hα'
  rw [hpush H D (restrictsOfPull f hy hx hH ht)] at hdeg
  simpa only [Curve.cls,ite_eq_left hH] using hdeg



theorem floorFlipOrIdentity (f : Modification s.X Z) (hf : Contraction f.f)
    (hrank : RankOne f.f) (hflip : Small f → FlipExists f s.K s.B)
    (hfac : ¬ Small f → QFactorial Z) :
    ∃ (φ : BirationalContraction f.f) (g : Modification φ.Y Z) (D : Divisor φ.Y),
      g.f = φ.ρ ∧ Small g ∧ Contraction g.f ∧ QFactorial φ.Y ∧
      TransformsTo φ s.D D ∧ Ample g.f D ∧
      ((Small f ∧ RankOne g.f) ∨ (¬ Small f ∧ IsIso g.f)) := by
  have hx := s.pair.1.2.1.1
  by_cases hs : Small f
  · obtain ⟨φ,g,D,he,hg,hc,hy,ht,ha⟩ := hflip hs
    refine ⟨φ,g,D,he,hg,hc,hy,ht,ha,.inl ⟨hs,?_⟩⟩
    rw [he]
    refine rank_flip f.projective hx s.fac hrank φ hy ?_
    intro E hE
    apply Resolution.coheight_one g hf.2.1
    rw [← Scheme.Hom.comp_apply,he,← φ.overBase,Scheme.Hom.comp_apply]
    exact hs ⟨_,hE⟩
  have hy := hfac hs
  let g := Modification.identity Z
  let φ : BirationalContraction f.f :=
    ⟨Z,hf.2.1,g.f,g.projective,s.X,hx,.identity s.X,f,
      by change 𝟙 _ ≫ f.f = f.f ≫ 𝟙 _; simp,fun E _ => E.property⟩
  obtain ⟨D,hD,_⟩ := transformUnique hx φ s.D
  exact ⟨φ,g,D,rfl,fun E => E.property,NV.contractionOfModification g hf.2.1,hy,hD,
    ample_id hf.2.1 (realCartierOfFactorial hy D),.inr ⟨hs,show IsIso (𝟙 Z.S) by infer_instance⟩⟩

/-- Assemble a dlt wall from its contraction, descent and flip data. -/
theorem completeDltWall (hn : Nef s.π (s.D+u • s.C))
    (f : Modification s.X Z) (hf : Contraction f.f) (hrank : RankOne f.f)
    (q : Z.S ⟶ U.S) (hq : ProjectiveOver q) (hl : f.f ≫ q = s.π)
    (ha : Ample f.f (-s.D)) (hflip : Small f → FlipExists f s.K s.B)
    (hfac : ¬ Small f → QFactorial Z) (H : Divisor Z) (hH : RCartier H)
    (hpull : PullsTo f H (s.D+u • s.C)) :
    ∃ (t : Stage U) (w : Wall s t u),
      (∀ D : Divisor s.X, Ample f.f D → Ample w.f.f D) ∧
      Nef t.π (t.D+u • t.C) := by
  have hx := s.pair.1.2.1.1
  obtain ⟨φ,g,D,hg,hs,hc,hy,ht,ha',hstep⟩ := floorFlipOrIdentity f hf hrank hflip hfac
  have hcomm : φ.a.f ≫ f.f = φ.b.f ≫ g.f := by rw [hg,φ.overBase]
  obtain ⟨L,⟨hL,haL⟩,_⟩ := canonicalLift φ.a hx φ.normalW _ s.pair.1.2.1.2.1
  obtain ⟨K,hK,hbL⟩ := canonical_down φ.b φ.normalW φ.normal hL
  obtain ⟨B,hB,_⟩ := transformUnique hx φ s.B
  obtain ⟨C,hC,_⟩ := transformUnique hx φ s.C
  have htK : TransformsTo φ s.K K := fun E P Q hP hQ =>
    (hbL Q E hQ).symm.trans (haL P E hP)
  have htD : TransformsTo φ s.D (K+B) := fun E P Q hP hQ =>
    congrArg₂ (· + ·) (htK E P Q hP hQ) (hB E P Q hP hQ)
  have hpos : Ample g.f (K+B) := by
    rwa [← (transformUnique hx φ s.D).unique ht htD]
  have hKB := realCartierOfFactorial hy (K+B)
  obtain ⟨M,hM,_,_⟩ := pullbackExists hx φ.normalW φ.a s.D s.pair.1.2.1.2.2
  obtain ⟨N,hN,_,_⟩ := pullbackExists φ.normal φ.normalW φ.b (K+B) hKB
  have hNeg : TransformsTo φ (-s.D) (-(K+B)) := fun E P Q hP hQ => by
    simp only [Finsupp.neg_apply, htD E P Q hP hQ]
  have hle : N ≤ M := neg_le_neg_iff.mp (Directed.compare_ample φ f.projective hx hy hNeg ha
    (by simpa only [neg_one_smul] using pullsSmul φ.a hM (-1))
    (by simpa only [neg_one_smul] using pullsSmul φ.b hN (-1)))
  have hdlt : Dlt K B := dltFromAmpleComparison f φ g hg hf hc s.pair hK hKB htK hB ha hpos hM hN hle
  let t : Stage U := ⟨φ.Y,g.f ≫ q,
    ⟨IsProjectiveMorphism.comp g.projective.1 hq.1,by rw [Category.assoc,hq.2,g.projective.2]⟩,
    hy,K,B,C,hdlt⟩
  have hpull' : PullsTo g H (t.D+u • t.C) := by
    apply pullsToWallTransform f hf.2.1 hx φ g hg hs hH hpull
    intro E P Q hP hQ
    change (K+B) Q + u • C Q = s.D P + u • s.C P
    rw [htD E P Q hP hQ,hC E P Q hP hQ]
  have hres := restrictsOfPull g hf.2.1 φ.normal hH hpull'
  have hnef := nef_down f hx hf.2.1 s.proj hq hl hn hH hpull
  exact ⟨t,⟨Z,q,hq,f,g,hl,rfl,hf,hc,hrank,hs,hstep,ha,hpos,φ.W,φ.normalW,φ.a,φ.b,
      hcomm,⟨L,hL,haL,hbL⟩,hB,hC,hn,⟨H,restrictsOfPull f hf.2.1 hx hH hpull,hres⟩⟩,
    fun _ h => h,NV.nefOfRestriction hf.2.1 φ.normal t.proj hq g.f rfl hnef hres⟩

/-- Retain the negative floor prime on the wall. -/
theorem completeFloorWall (hn : Nef s.π (s.D+u • s.C))
    (f : Modification s.X Z) (hf : Contraction f.f) (hrank : RankOne f.f)
    (q : Z.S ⟶ U.S) (hq : ProjectiveOver q) (hl : f.f ≫ q = s.π)
    (ha : Ample f.f (-s.D)) (hflip : Small f → FlipExists f s.K s.B)
    (hfac : ¬ Small f → QFactorial Z) (H : Divisor Z) (hH : RCartier H)
    (hpull : PullsTo f H (s.D+u • s.C))
    (P : Prime s.X) (hP : s.B P = 1) (hPneg : Ample f.f (-P.divisor)) :
    ∃ (t : Stage U) (w : Wall s t u), w.FloorNegative ∧ Nef t.π (t.D+u • t.C) := by
  obtain ⟨t,w,h,ht⟩ := completeDltWall hn f hf hrank q hq hl ha hflip hfac H hH hpull
  exact ⟨t,w,⟨P,hP,h _ hPneg⟩,ht⟩

end BCHM.Session4
end
end
