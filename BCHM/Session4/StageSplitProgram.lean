module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.StageMoriSplit
public import BCHM.Session4.StageSplitCarry
public import BCHM.Session4.FaceInputs
import BCHM.Session4.StageFaceConnected
import BCHM.Session4.StageRelativePull
import BCHM.Session4.DirFrame
import BCHM.Session4.DirSNC
import BCHM.Session4.DirFibreDimension
import BCHM.Session4.DirTermination
import BCHM.Session4.ExThreshold
import BCHM.Session4.ExFloorWall
import BCHM.Session4.ExDimension
import BCHM.Session4.QuotientFrame
import BCHM.Session4.Reserve
import BCHM.Session4.Mobile
import BCHM.Session4.StageEquivalence
import BCHM.Session5.Vertices
import BCHM.Session5.Relative
import BCHM.Session5.MovNef
import BCHM.Session1.Linear
import BCHM.Session2.PencilNumericalLine
import BCHM.Session4.ExDiscrepancyComparison
import BCHM.Session4.DirRestart
import BCHM.Session5.Ample

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k}
    {π : X.S ⟶ U.S} {K Δ : Divisor X} {p d : ℕ} [InductionBound.{u} p] [CharP k p]

private def SplitEnd (U : Variety k) : Prop :=
    ∃ (Y : Variety k) (v : Y.S ⟶ U.S) (K' B : Divisor Y),
      QFactorial Y ∧ Contraction v ∧ Dlt K' B ∧ RationalDiv B ∧
      ((∃ E : Divisor Y, 0 ≤ E ∧ QCartier E ∧ Nef v (-E) ∧ ¬ ConnectedOver v (support E)) ∨
       ∃ (T : Variety k) (r : Y.S ⟶ T.S) (P Q : Prime Y),
        Contraction r ∧ RankOne r ∧ Ample r (-(K'+B)) ∧
        topologicalKrullDim T.S < topologicalKrullDim Y.S ∧ B P = 1 ∧ B Q = 1 ∧
        Ample r P.divisor ∧ Disjoint P.locus Q.locus ∧
        ∀ y : T.S, (Q.locus ∩ r ⁻¹' {y}).Finite)

private structure SplitStage (p d : ℕ) [InductionBound.{u} p] (U : Variety k) where
  s : Stage U
  dim : InScope p s.X
  dimLt : topologicalKrullDim s.X.S < d
  data : SplitBoundaryState s
  upper : ℝ
  pos : 0 < upper
  effective : 0 ≤ s.C
  lc : LC s.K (s.B+upper • s.C)
  nef : Nef s.π (s.D+upper • s.C)

private theorem splitNefEnd {s : Stage U} (S : SplitBoundaryState s)
    (hn : Nef s.π s.D) : SplitEnd U := by
  have hnE := nefOfEquivalent s.proj s.pair.1.2.1.1 hn
    (realCartierOfFactorial s.fac (-S.C)) (realOfQRel S.adjoint)
  refine ⟨s.X,s.π,s.K,s.B,s.fac,S.contraction,s.pair,S.rational,
    .inl ⟨S.C,S.nonneg,S.cartier,hnE,?_⟩⟩
  intro hconn
  obtain ⟨hF,hG,hd,z,⟨x,hx,hxz⟩,⟨y,hy,hyz⟩⟩ := S.split
  have he : support S.C = S.F ∪ S.G := S.floor.trans S.cover.symm
  have hs : support S.C ∩ s.π ⁻¹' {z} ⊆ S.F ∪ S.G := by
    rw [← he]
    exact Set.inter_subset_left
  obtain ⟨w,_,hwF,hwG⟩ := isPreconnected_closed_iff.mp (hconn.fibre z)
    S.F S.G hF hG hs ⟨x,⟨he.symm ▸ (Or.inl hx),hxz⟩,hx⟩
    ⟨y,⟨he.symm ▸ (Or.inr hy),hyz⟩,hy⟩
  exact Set.disjoint_left.mp hd hwF hwG

private theorem splitMoriEnd {s : Stage U} (S : SplitBoundaryState s)
    {Z : Variety k} {f : s.X.S ⟶ Z.S} (hf : Contraction f) (q : Z.S ⟶ U.S)
    (he : f ≫ q = s.π) (hr : RankOne f)
    (hd : topologicalKrullDim Z.S < topologicalKrullDim s.X.S)
    (ha : Ample f (-s.D)) : SplitEnd U := by
  have hQ := qlinRelFactor f q (he.symm ▸ S.adjoint)
  obtain ⟨P,hP,hPQ,hPa⟩ := ampleUnitPrimeAtMoriEndpoint f hf s.pair.1.2.1.1 s.fac hr
    (K := s.K) (B := s.B) ha S.nonneg S.floor hQ
  obtain ⟨hF,hG,hdis,z,⟨x,hx,_⟩,⟨y,hy,_⟩⟩ := S.split
  obtain ⟨Q,hQ',hdis',hfin⟩ := moriOtherPrime f hf.1 s.pair.1.2.1.1 P hP hPQ hPa _ _
    hF hG hdis ⟨x,hx⟩ ⟨y,hy⟩ S.cover
  exact ⟨s.X,s.π,s.K,s.B,s.fac,S.contraction,s.pair,S.rational,
    .inr ⟨Z,f,P,Q,hf,hr,ha,hd,hP,hQ',hPa,hdis',hfin⟩⟩

set_option maxHeartbeats 1600000 in
private theorem splitNext (hp : p.Prime) (I : Face.StepInputs p k d)
    (hend : ¬ SplitEnd U) (A : SplitStage p d U) :
    ∃ B : SplitStage p d U, B.upper ≤ A.upper ∧ Nonempty (Wall A.s B.s B.upper) := by
  let s := A.s
  have hn : ¬ Nef s.π s.D := fun h => hend (splitNefEnd A.data h)
  obtain ⟨v,α,hv,hle,hmin,hα,hneg,hw⟩ := lcScalingThreshold hp A.dim s.proj
    s.K s.B s.C A.upper A.pos s.pair.1 A.lc A.nef hn
  obtain ⟨Z,f,⟨hc,hrank,⟨q,hq,he⟩,_⟩,ha,hd⟩ :=
    I.contract A.dim A.dimLt s.proj s.K s.B s.pair s.fac α hα hneg
  rcases lt_or_ge (topologicalKrullDim Z.S) (topologicalKrullDim s.X.S) with hdim|hdim
  · exact (hend (splitMoriEnd A.data hc q he hrank hdim ha)).elim
  obtain ⟨a,rfl⟩ := Scaling.dimension_alternative hc s.pair.1.2.1.1 hdim
  obtain ⟨L,hL⟩ := (hd (s.D+v • s.C) hmin.1.2.1 hw).1
  obtain ⟨H,hH,hpull⟩ := Scaling.normalize_descent a hL
  obtain ⟨t,w,_,ht⟩ := completeDltWall (s := s) (u := v) hmin.1.2 a hc hrank q hq he ha
    (fun hs => I.flip A.dim A.dimLt a hc hs hrank s.fac s.K s.B s.pair ha)
    (I.factorial A.dim A.dimLt s.K s.B s.pair s.fac a hc hrank ha) H hH hpull
  obtain ⟨D⟩ := carrySplitBoundary w hp hv A.dim A.data
  have heqdim : topologicalKrullDim t.X.S = topologicalKrullDim s.X.S := by
    rw [← dimensionOfModification w.b,dimensionOfModification w.a]
  have hlow : LC s.K (s.B+v • s.C) := lcLower A.lc (realCartierOfFactorial s.fac _)
    (add_nonneg s.pair.1.1 (smul_nonneg hv.le A.effective))
    (add_le_add_right (smul_le_smul_of_nonneg_right hle A.effective) s.B)
  let B : SplitStage p d U := ⟨t,⟨A.dim.1,heqdim.symm ▸ A.dim.2⟩,heqdim.symm ▸ A.dimLt,
    D,v,hv,Directed.transform_nonneg (mapOfWall w) w.scaling A.effective,upperLcAtWall w hv hlow,ht⟩
  exact ⟨B,hle,⟨w⟩⟩

/-- On the flipped side the effective remainder has negative degree on
every contracted curve. Such a flip cannot avoid the floor. -/
private theorem splitMeets {s t : Stage U} {v : ℝ} (w : Wall s t v)
    (D : SplitBoundaryState t) (hs : Small w.f) (hav : w.Avoids) : False := by
  have hr := (w.step.resolve_right (fun h => h.1 hs)).2
  obtain ⟨C,hC⟩ := Comparison.PencilNumerical.vertical hr
  have hx := t.pair.1.2.1.1
  have hD := realCartierOfFactorial t.fac D.C
  have hcv : C.Vertical t.π := by
    rw [← w.right]
    exact fun x y => congrArg w.q (hC x y)
  have heq := degreeEqQRel hx C t.pair.1.2.1.2.2
    (realCartierOfFactorial t.fac (-D.C)) D.adjoint hcv
  have hpos := NV.amplePositiveDegree hx C w.pos hC
  rw [heq,degreeNeg hx C hD] at hpos
  have hsub : Set.range (⇑C.f) ⊆ support D.C := by
    by_contra hn
    exact (neg_pos.mp hpos).not_ge (degreeEffectiveOnCurve hx C D.cartier D.nonneg hn).1
  rw [D.floor] at hsub
  obtain ⟨x,y,hxy⟩ := C.nonconstant
  exact hxy (Directed.iso_injective w.g (hav.2 _ (hsub (Set.mem_range_self x))) (hC y x))

private theorem splitFinish (hp : p.Prime) (I : Face.StepInputs p k d)
    (A : SplitStage p d U) (ha : Ample A.s.π A.s.C)
    (hf : ∀ v : ℝ, 0 ≤ v → v ≤ A.upper →
      Dlt A.s.K (A.s.B+v • A.s.C) ∧ (1/2 : ℝ) • A.s.C ≤ Fraction (A.s.B+v • A.s.C)) :
    SplitEnd U := by
  by_contra h
  choose next le wall using splitNext hp I h
  let seq : ℕ → SplitStage p d U := Nat.rec A (fun _ a => next a)
  let r : Run U := ⟨fun i => (seq i).s,fun i => (seq (i+1)).upper,
    fun i => (seq (i+1)).pos,antitone_nat_of_succ_le (fun i => le (seq (i+1))),
    fun i => (wall (seq i)).some⟩
  have hr : InScope p (r.s 0).X := A.dim
  obtain ⟨u,hu,hle,ht⟩ := Directed.limitExists hp r hr.inRange
  have hf0 := (hf 0 le_rfl A.pos.le).2
  rw [zero_smul,add_zero] at hf0
  have hctl : r.Controlled := ⟨A.effective,1/2,by norm_num,hf0⟩
  obtain ⟨hpair,hfrac⟩ := hf u hu ((hle 0).trans (le A))
  have hamp : AmpleFraction (r.s 0).π ((r.s 0).B+u • (r.s 0).C) :=
    ⟨(1/2 : ℝ) • A.s.C,smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) A.effective,
      ampleScale ha (by norm_num),hfrac⟩
  obtain ⟨i,hi,hav⟩ :=
    ((smallTail hp r hr.inRange).and (directedTermination hp r hr hctl u ht hpair hamp).1).exists
  exact splitMeets (r.w i) (seq (i+1)).data hi hav

set_option maxHeartbeats 1800000 in
/-- Run the split-floor program using just the single-step results in the
specified range. No connectedness input is needed at this stage. -/
theorem splitEndpointFromSteps (hp : p.Prime) (I : Face.StepInputs p k d)
    (hd : InScope p X) (hlt : topologicalKrullDim X.S < d) (hfac : QFactorial X) (hc : Contraction π) (_hu : IsAffine U.S)
    (h : Dlt K Δ) (hq : RationalDiv Δ) (ha : HasAmplePart π Δ)
    (C : Divisor X) (he : 0 ≤ C) (hrC : QCartier C) (hs : support C = FloorLocus Δ)
    (hl : QRel π (K+Δ) (-C)) (F G : Set X.S)
    (hfg : SplitSupport π F G) (hf : F ∪ G = FloorLocus Δ) :
    ∃ (Y : Variety k) (v : Y.S ⟶ U.S) (K' B : Divisor Y),
      QFactorial Y ∧ Contraction v ∧ Dlt K' B ∧ RationalDiv B ∧
      ((∃ E : Divisor Y, 0 ≤ E ∧ QCartier E ∧ Nef v (-E) ∧ ¬ ConnectedOver v (support E)) ∨
       ∃ (T : Variety k) (r : Y.S ⟶ T.S) (P Q : Prime Y),
        Contraction r ∧ RankOne r ∧ Ample r (-(K'+B)) ∧
        topologicalKrullDim T.S < topologicalKrullDim Y.S ∧ B P = 1 ∧ B Q = 1 ∧
        Ample r P.divisor ∧ Disjoint P.locus Q.locus ∧
        ∀ y : T.S, (Q.locus ∩ r ⁻¹' {y}).Finite) := by
  have hπ := hc.1
  have hpair := h
  have hr := hq
  obtain ⟨A,hA,ha,hpos,hsmall⟩ := ha
  have hx := hpair.1.2.1.1
  obtain ⟨ε,hε,hopen⟩ := ampleOpen π hπ hx A (K+Δ) ha hpair.1.2.1.2.2
  obtain ⟨n,hn'⟩ := exists_nat_gt ε⁻¹
  have hnR : 0 < (n : ℝ) := (inv_pos.mpr hε).trans hn'
  have hnQ : 0 < (n : ℚ) := by exact_mod_cast hnR
  have hsmall' : |(n : ℝ)⁻¹| < ε := by
    rw [abs_of_pos (inv_pos.mpr hnR)]
    exact (inv_lt_comm₀ hnR hε).mpr hn'
  have hupper : Ample π (K+Δ+(n : ℝ) • A) := by
    simpa only [smul_add,smul_smul,mul_inv_cancel₀ hnR.ne',one_smul,add_comm] using
      ampleScale (hopen _ hsmall') hnR
  obtain ⟨B,H,hB,hlin,hH,hqc,heH,hamp,hhalf,hfamily⟩ :=
    reserveWithClass hp hπ hpair hr A hA ha hpos hsmall n hnQ
  have hdlt (t : ℝ) (ht : 0 ≤ t) (hle : t ≤ (n : ℝ)) : Dlt K (B+t • H) :=
    (hfamily t ht (by simpa using hle)).1
  have hb : Dlt K B := by simpa using hdlt 0 le_rfl hnR.le
  have hfB : Floor B = Floor Δ := by
    simpa using (hfamily 0 le_rfl (by positivity)).2
  have hsupport (D : Divisor X) : support (Floor D) = FloorLocus D := by
    ext x
    simp [support,FloorLocus,Finsupp.mem_support_iff,Floor]
  have heq : FloorLocus B = FloorLocus Δ := by rw [← hsupport,← hsupport,hfB]
  have hK := ratOfCanonical hpair.1.2.1.2.1
  have hKB := (RelLinEq.refl π K).add hlin
  have hAdj := (qRelOfReal (ratAdd hK hB) (ratAdd hK hr) hKB).compose hl
  have hu := ampleOfRealEquivalent hx hπ (realCartierOfFactorial hfac _)
    hupper (hKB.add (hH.smul (n : ℝ)))
  let s : Stage U := ⟨X,π,hπ,hfac,K,B,H,hb⟩
  let D : SplitBoundaryState s := ⟨hB,hc,C,he,hrC,hs.trans heq.symm,hAdj,
    F,G,hfg,hf.trans heq.symm⟩
  let A₀ : SplitStage p d U := ⟨s,hd,hlt,D,n,hnR,heH,(hdlt _ hnR.le le_rfl).1,nefOfAmple hu⟩
  apply splitFinish hp I A₀ hamp
  intro v hv hvle
  refine ⟨hdlt v hv hvle,?_⟩
  change (1/2 : ℝ) • H ≤ Fraction (B+v • H)
  have hfrac (E : Divisor X) : Fraction E = E - Floor E := by
    ext Q
    by_cases h : E Q = 1 <;> simp [Fraction,Floor,h]
  rw [hfrac,(hfamily v hv (by simpa using hvle)).2,← hfB]
  exact hhalf.trans (sub_le_sub (le_add_of_nonneg_right (smul_nonneg hv heH)) le_rfl)

end BCHM.BPF
end
