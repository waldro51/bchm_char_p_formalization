module

public import BCHM.Session1.CriticalCompareFan
public import BCHM.Session2.ComparisonReturn
public import BCHM.Session2.CrossingFrame
public import BCHM.Session2.ResolutionLocalDlt
public import BCHM.Session2.ResolutionCut
public import BCHM.Session2.ResolutionPencilDlt
public import BCHM.Session2.ResolutionPencilField
import all BCHM.Session2.ResolutionFan
import all BCHM.Session2.ResolutionLocal
import all BCHM.Session2.ResolutionCutBridge
import all BCHM.Session2.ResolutionPencilAmple
import all BCHM.Session2.ResolutionPencilConclusion
import BCHM.GraphsSteps
import BCHM.Induction
import BCHM.Session3.AmpleModels
import BCHM.Session3.GStepsNormalizeFloor
import BCHM.Session5.Ample
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Returning from the fan and the pencil. To isolate a single crossing
one uses connectedness on the normalized first floor, still in the
strict characteristic range. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FanDescent
open Session1
variable {k : Type u} [Field k] {X Y W : Variety k} {D : TwoFloors X W}

theorem semiOfZeroCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (D : TwoFloors X W) {L : Divisor X} (hl : QCartier L)
    (hz : ∀ C : Curve X, C.Vertical D.f.f → degree C L = 0) :
    SemiampleQ D.f.f L := by
  have hx := D.dlt.1.2.1.1
  have hn := (nefCurveCriterion D.f.f D.f.projective hx L
    (realCartierOfFactorial D.factorial _)).mpr fun C h => (hz C h).ge
  have hs : (D.S.divisor + D.A.divisor + D.B) D.S = 1 := by
    simp [Prime.divisor,D.floor.2.1,D.distinct]
  refine Graphs.criticalGenerateFloor hp hd D.factorial D.f.f D.f.projective _ _ L D.dlt
    D.S hs hl hn ?_ 1 one_pos ?_
  · simpa only [sub_eq_add_neg,add_comm] using
      ampleAddNef D.f.f D.f.projective hx _ _ (negativeAdjoint D) hn
  · simpa [sub_eq_add_neg,add_comm] using
      ampleAddNef D.f.f D.f.projective hx _ _ D.negative hn

theorem factorialCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (D : TwoFloors X W) (hr : RankOne D.f.f)
    (b : Modification Y W) (hy : IsNormal Y.S) (hb : Small b) (G : Divisor Y)
    (hg : ∀ (P : Prime X) (Q : Prime Y), D.f.f P.val = b.f Q.val → D.S.divisor P = G Q)
    (ha : Ample b.f G) : QFactorial Y := by
  have hw := D.contr.2.1
  have hx := D.dlt.1.2.1.1
  have hG : IntegralDiv G := by
    intro Q
    obtain ⟨P,he,_⟩ := D.f.primeOver hw ⟨_,hb Q⟩
    rw [← hg P Q he]
    exact primeIntegral D.S P
  obtain ⟨d,hd',hc⟩ := Session3.Models.ampleMultiple (ratInt hG) ha
  intro M hm
  obtain ⟨F,hF,_⟩ := pushforwardUnique b hw hy M
  let j (P : Prime X) : Prime W := ⟨_,D.small P⟩
  have hj : Function.Injective j := by
    intro P P' he
    exact (D.f.primeOver hw (j P')).unique (congrArg Subtype.val he) rfl
  let L := F.comapDomain j hj.injOn
  have hl (P : Prime X) (Q : Prime Y) (h : D.f.f P.val = b.f Q.val) : L P = M Q :=
    (hF (j P) Q h.symm).symm
  have hi : IntegralDiv L := by
    intro P
    obtain ⟨Q,he,_⟩ := b.primeOver hw (j P)
    rw [hl P Q he.symm]
    exact hm Q
  obtain ⟨q,hq⟩ := proportional D hr L hi
  let U := L - (q : ℝ) • D.S.divisor
  have hrU : RationalDiv U := by
    intro P
    obtain ⟨u,hu⟩ := ratInt hi P
    obtain ⟨v,hv⟩ := ratInt (primeIntegral D.S) P
    exact ⟨u-q*v,by simp [U,hu,hv]⟩
  have hrU' : RationalDiv (-U) := by
    intro P
    obtain ⟨u,hu⟩ := hrU P
    exact ⟨-u,by simp [hu]⟩
  have hpos := semiOfZeroCritical hp hd D (Session5.qcOfRat D.factorial hrU) hq
  have hneg := semiOfZeroCritical hp hd D (Session5.qcOfRat D.factorial hrU') (by
    intro E he
    have he' : degree E U = 0 := hq E he
    simpa [he'] using degree_smul hx E (realCartierOfFactorial D.factorial U) (-1))
  apply combineCartier M G q _ ⟨d,hd',hc.1⟩
  exact descent D.f b hw hx hy D.affine hb U _ (fun P Q he => by
      simp [U,hl P Q he,hg P Q he]) hpos hneg

theorem flipOfModelCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (D : TwoFloors X W) (hr : RankOne D.f.f)
    (b : Modification Y W) (hy : IsNormal Y.S) (hb : Small b) (G : Divisor Y)
    (hg : ∀ (P : Prime X) (Q : Prime Y), D.f.f P.val = b.f Q.val → D.S.divisor P = G Q)
    (ha : Ample b.f G) : HasFlip D := by
  have hw := D.contr.2.1
  obtain ⟨Z,a,c,hz,hcomm⟩ := commonModel hw D.f b
  have hbase (z : Z.S) : D.f.f (a.f z) = b.f (c.f z) :=
    congrArg (fun q : Z.S ⟶ W.S => q z) hcomm
  have hn (E : Prime Z) (he : Order.coheight (c.f E.val) = 1) :
      Order.coheight (a.f E.val) = 1 := by
    apply Resolution.coheight_one D.f hw
    rw [hbase]
    exact hb ⟨_,he⟩
  let φ : BirationalContraction D.f.f := ⟨Y,hy,b.f,b.projective,Z,hz,a,c,hcomm,hn⟩
  obtain ⟨m,s,hm,hs⟩ := D.adjoint
  let t := b.pull (D.f.pull.symm s)
  have ht : t ≠ 0 := (map_ne_zero_iff _ b.pull.injective).mpr
    ((map_ne_zero_iff _ D.f.pull.symm.injective).mpr hs.1)
  obtain ⟨F,hF,_⟩ := principalExists t ht
  have hq : QPrincipal ((m : ℝ)⁻¹ • F) := by
    refine ⟨m,t,hm,?_⟩
    rwa [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ (by positivity : (m : ℝ) ≠ 0),
      one_smul]
  refine ⟨φ,b,(D.κ : ℝ) • G + (m : ℝ)⁻¹ • F,rfl,hb,
    Session3.Models.contractionOfModification b hw,factorialCritical hp hd D hr b hy hb G hg ha,?_,
    ampleTranslate b hy _ _ (scaled b ha _ (by exact_mod_cast D.pos)) hq⟩
  intro E P Q hP hQ
  have he : D.f.f P.val = b.f Q.val := by
    change a.f E.val = P.val at hP
    change c.f E.val = Q.val at hQ
    rw [← hP,← hQ,hbase]
  have ho : ord Q t = ord P s := by
    let R : Prime W := ⟨_,hb Q⟩
    unfold t
    rw [b.ord_pull hw hy Q R rfl,← D.f.ord_pull hw D.dlt.1.2.1.1 P R he,
      D.f.pull.apply_symm_apply]
  change (D.κ : ℝ) * G Q + (m : ℝ)⁻¹ * F Q =
    (D.K + (D.S.divisor + D.A.divisor + D.B)) P
  rw [hF.2 Q,ho,← hs.2 P,← hg P Q he]
  simp only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,nsmul_eq_mul]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end BCHM.Comparison.FanDescent
end
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open scoped Classical
universe u
namespace BCHM.Comparison.FanDescent
variable {k : Type u} [Field k] {X Y Z W : Variety k} {D : TwoFloors X W}

theorem flipOfFGCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (D : TwoFloors X W) (hr : RankOne D.f.f)
    (E : Divisor X) (he : IntegralDiv E) (hEq : LinEq D.S.divisor E)
    (hfg : FinitelyGeneratedOver D.f.f E) : HasFlip D := by
  have hw := D.contr.2.1
  have hx := D.dlt.1.2.1.1
  obtain ⟨H,hH,_⟩ := pushforwardUnique D.f hw hx E
  have hi : IntegralDiv H := by
    intro P
    obtain ⟨Q,hQ,_⟩ := D.f.primeOver hw P
    rw [← hH P Q hQ]
    exact he Q
  have hfin := (agreesSmall (Modification.identity W) D.f D.f hw
    (Category.comp_id _) D.small hH).finite hfg
  have : IsAffine W.S := D.affine
  obtain ⟨Y,b,G,hy,hb,hg,ha⟩ := Session3.Models.small_of_generation hw H hi 1 one_pos
    (by rw [one_smul]; exact hfin)
  obtain ⟨s,hs⟩ := hEq
  let t := b.pull (D.f.pull.symm s)
  have ht : t ≠ 0 := (map_ne_zero_iff _ b.pull.injective).mpr
    ((map_ne_zero_iff _ D.f.pull.symm.injective).mpr hs.1)
  obtain ⟨F,hF,_⟩ := principalExists t ht
  apply flipOfModelCritical hp hd D hr b hy hb (G+F) _ (ampleTranslate b hy G F ha
    ⟨1,t,one_pos,by simpa using hF⟩)
  intro P Q hPQ
  let R : Prime W := ⟨_,hb Q⟩
  have ho : ord Q t = ord P s := by
    unfold t
    rw [b.ord_pull hw hy Q R rfl,← D.f.ord_pull hw hx P R hPQ,D.f.pull.apply_symm_apply]
  rw [Finsupp.add_apply,hF.2 Q,ho,← hs.2 P,Finsupp.sub_apply,hg R Q rfl,← hH R P hPQ]
  abel

variable {m : ℕ} {F : Fan m}
end BCHM.Comparison.FanDescent
end
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.CrossingFrame
variable {k : Type u} [Field k] {X W : Variety k}

theorem inRangeCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hr : ThroughChar p X)
    (D : TwoFloors X W) (x : X.S) (hx : Order.coheight x = 2)
    (hc : D.S.locus ∩ D.A.locus = closure {x}) : ∃ C : Crossing D, C.x = x := by
  obtain ⟨V,hV,hz⟩ := D.dlt.2
  have hm : x ∈ D.S.locus ∩ D.A.locus := hc.symm ▸ subset_closure (Set.mem_singleton x)
  exact ofSnc D x hx hc (hV _ (doubleInOpenPositive hp D.dlt.1 (V := V) hz x hx D.S D.A
    (unitFloors D).1 (unitFloors D).2 hm.1 hm.2 D.distinct))

end BCHM.Comparison.CrossingFrame
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.CrossingLocal
open Session3.Open
variable {k : Type u} [Field k] {X Y V W : Variety k}

theorem fromCutCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : ThroughChar p X) (hd : 3 ≤ topologicalKrullDim X.S) (D : TwoFloors X V)
    (rank : RankOne D.f.f) (pos : 0 ≤ D.ρ) (off : D.ρ = 0 → OffSecond D)
    (a : Modification Y W) (i : Y.S ⟶ X.S) (j : W.S ⟶ V.S)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (hi : i ≫ X.toSpec = Y.toSpec) (hy : IsNormal Y.S)
    (hc : i ≫ D.f.f = a.f ≫ j) (hr : Set.range i = D.f.f ⁻¹' Set.range j)
    (ha : Contraction a.f) (hw : IsAffine W.S)
    (x : X.S) (hx : Order.coheight x = 2) (hx' : x ∈ Set.range i)
    (hs : x ∈ D.S.locus ∩ D.A.locus)
    (hcut : ∀ y : X.S, y ∈ Set.range i → y ∈ D.S.locus ∩ D.A.locus → x ⤳ y) :
    LocalFG D.f.f D.S.divisor j.opensRange := by
  have hS := (specializes_iff_mem_closure.mpr hs.1).mem_open i.isOpenEmbedding.isOpen_range hx'
  have hA := (specializes_iff_mem_closure.mpr hs.2).mem_open i.isOpenEmbedding.isOpen_range hx'
  obtain ⟨T,ht,h1,h2,hρ⟩ := pair D a i j hi hy hc hr ha hw hS hA
  subst a
  have := Session4.finiteTypeStructure X
  have hd' : topologicalKrullDim X.S = topologicalKrullDim Y.S :=
    (topologicalKrullDim_eq_of_isOpen k X.S X.toSpec _ i.isOpenEmbedding.isOpen_range
      (Set.range_nonempty i)).trans i.isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.symm
  have hr' : ThroughChar p Y := ⟨range.1,hd'.symm.trans_lt range.2⟩
  apply WallGeneration.ofOpen D.f D.contr.2.1 D.small T.f ha.2.1 T.small j D.S.divisor
    T.S.divisor (weights D T i j hc h1)
  by_cases hn : ∃ D : Divisor Y, ¬ NumEq T.f.f D 0
  · have hRank := Session3.Open.rank D.dlt.1.2.1.1 hy D.factorial i hi j hc rank hn
    obtain ⟨y,rfl⟩ := hx'
    have hxy : Order.coheight y = 2 := (coheight_eq_of_isOpenImmersion i).symm.trans hx
    have hsy : y ∈ T.S.locus := (locus i h1 y).mp hs.1
    have hay : y ∈ T.A.locus := (locus i h2 y).mp hs.2
    have hC : T.S.locus ∩ T.A.locus = closure {y} := by
      apply Set.Subset.antisymm
      · intro z hz
        exact specializes_iff_mem_closure.mp (i.isOpenEmbedding.isInducing.specializes_iff.mp
          (hcut (i z) ⟨z,rfl⟩ ⟨(locus i h1 z).mpr hz.1,(locus i h2 z).mpr hz.2⟩))
      · exact closure_minimal (Set.singleton_subset_iff.mpr ⟨hsy,hay⟩)
          (isClosed_closure.inter isClosed_closure)
    obtain ⟨C,-⟩ := CrossingFrame.inRangeCritical hp hr' T y hxy hC
    exact singleFGCritical hp hr' (hd.trans_eq hd') T hRank (by rwa [hρ])
      (fun hz => offOpen D T i j hc hr h1 h2 (off (hρ.symm.trans hz))) C
  · have hnum : NumEq T.f.f T.S.divisor 0 := Classical.byContradiction fun h => hn ⟨_,h⟩
    exact semiampleAlgebra T.f.projective hy _
      (FanDescent.semiOfZeroCritical hp hr' T (T.factorial _ (primeIntegral T.S))
        (fun C h => by simpa using hnum.2 C h))

theorem affineCutCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : ThroughChar p X) (hd : 3 ≤ topologicalKrullDim X.S) (D : TwoFloors X V)
    (rank : RankOne D.f.f) (pos : 0 ≤ D.ρ) (off : D.ρ = 0 → OffSecond D)
    (U : V.S.Opens) (hU : IsAffineOpen U) (x : X.S)
    (hx : Order.coheight x = 2) (hx' : D.f.f x ∈ U)
    (hs : x ∈ D.S.locus ∩ D.A.locus)
    (hcut : ∀ y : X.S, D.f.f y ∈ U → y ∈ D.S.locus ∩ D.A.locus → x ⤳ y) :
    LocalFG D.f.f D.S.divisor U := by
  let A := D.f.f ⁻¹ᵁ U
  have hu : (U : Set V.S).Nonempty := ⟨_,hx'⟩
  have hv : (A : Set X.S).Nonempty := ⟨x,hx'⟩
  obtain ⟨b,hb⟩ := openModel D.f U hu hv
  have ha : Contraction b.f := by rw [hb]; exact contractionOpen D.contr U hu hv
  have hi : Set.range A.ι = (A : Set X.S) := A.range_ι
  have hj : Set.range U.ι = (U : Set V.S) := U.range_ι
  have hcomm : A.ι ≫ D.f.f = b.f ≫ U.ι := by rw [hb,morphismRestrict_ι]
  have hr : Set.range A.ι = D.f.f ⁻¹' Set.range U.ι := by rw [hi,hj]; rfl
  have h := fromCutCritical hp range hd D rank pos off b A.ι U.ι rfl
    (normalOpenPart X D.dlt.1.2.1.1 A) hcomm hr ha hU x hx
    (by rw [hi]; exact hx') hs (fun y h => hcut y (by rw [hi] at h; exact h))
  rwa [Scheme.Opens.opensRange_ι] at h

theorem fromUniqueCutCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : ThroughChar p X) (hd : 3 ≤ topologicalKrullDim X.S) (D : TwoFloors X V)
    (rank : RankOne D.f.f) (pos : 0 ≤ D.ρ) (off : D.ρ = 0 → OffSecond D)
    (hcut : ∀ y : V.S, IsClosed ({y} : Set V.S) → D.f.f ⁻¹' {y} ⊆ D.S.locus →
      y ∈ D.f.f '' D.A.locus → ∃ U : V.S.Opens, y ∈ U ∧ IsAffineOpen U ∧
        ∃ x : X.S, Order.coheight x = 2 ∧ D.f.f x ∈ U ∧ x ∈ D.S.locus ∩ D.A.locus ∧
        ∀ t : X.S, D.f.f t ∈ U → t ∈ D.S.locus ∩ D.A.locus → x ⤳ t) : HasFlip D := by
  have hx := D.dlt.1.2.1.1
  apply FanDescent.flipOfFGCritical hp range D rank D.S.divisor (primeIntegral D.S)
    ⟨1,one_ne_zero,fun P => by simp [ord]⟩
  apply FiniteCover.glue hx D.f
  intro v
  have := Session4.finiteTypeStructure V
  have := LocallyOfFiniteType.jacobsonSpace V.toSpec
  obtain ⟨y,hy,hc⟩ := nonempty_inter_closedPoints
    (show (closure ({v} : Set V.S)).Nonempty from ⟨v,subset_closure (Set.mem_singleton _)⟩)
    isClosed_closure.isLocallyClosed
  have hv := specializes_iff_mem_closure.mpr hy
  have := isProper_of_isProjectiveMorphism _ D.f.projective.1
  by_cases hs : y ∈ D.f.f '' D.S.locus
  · by_cases ha : y ∈ D.f.f '' D.A.locus
    · have he : support D.S.divisor = D.S.locus := by
        ext x
        simp [support,Prime.divisor,Finsupp.mem_support_iff]
      have hS : D.f.f ⁻¹' {y} ⊆ D.S.locus := by
        rw [← he] at hs ⊢
        exact Graphs.saturatedSupport D.f D.contr hx _ (primeEffective D.S)
          (Session5.nefOfAmple D.negative) y hc hs
      obtain ⟨U,hu,ha',x,hx',hux,hsx,hU⟩ := hcut y hc hS ha
      exact ⟨U,hv.mem_open U.isOpen hu,affineCutCritical hp range hd D rank pos off U ha' x hx' hux hsx hU⟩
    let U : V.S.Opens := ⟨(D.f.f '' D.A.locus)ᶜ,
      (D.f.f.isClosedMap _ isClosed_closure).isOpen_compl⟩
    refine ⟨U,hv.mem_open U.isOpen ha,?_⟩
    rcases pos.eq_or_lt with h|h
    · exact off h.symm
    exact outsideSecond D h U (fun t => t ⟨_,subset_closure (Set.mem_singleton _),rfl⟩)
  let U : V.S.Opens := ⟨(D.f.f '' D.S.locus)ᶜ,
    (D.f.f.isClosedMap _ isClosed_closure).isOpen_compl⟩
  refine ⟨U,hv.mem_open U.isOpen hs,WallGeneration.fromEquation D.f hx _ U 1 one_pos
    1 one_ne_zero fun P hP => ?_⟩
  have hne : D.S ≠ P := by
    rintro rfl
    exact hP ⟨_,subset_closure (Set.mem_singleton _),rfl⟩
  simp [ord,Prime.divisor,hne]

end BCHM.Comparison.CrossingLocal
end
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.CrossingLocal
open Session1 Session4
variable {k : Type u} [Field k] {X Y V W : Variety k}

private theorem rationalDifferentCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (D : TwoFloors X V) (N : PrimeNormalization D.S)
    (h : Dlt D.K (D.S.divisor+(D.A.divisor+D.B))) (L Θ : Divisor N.T)
    (hr : IsDifferent N D.K (D.A.divisor+D.B) L Θ) : RationalDiv Θ := by
  let B := D.A.divisor+D.B
  have hb : RationalDiv B := by
    intro P
    obtain ⟨u,hu⟩ := primeIntegral D.A P
    obtain ⟨v,hv⟩ := D.rational P
    exact ⟨u+v,by simp [B,hu,hv]⟩
  choose b he using hb
  intro Q
  rcases Bounded.Meeting.differentCoefficientCritical hp D.K B h.1 N L Θ hr Q with hQ|⟨m,l,_,hQ,_⟩
  · exact ⟨1,by simpa using hQ⟩
  refine ⟨1-(1-∑ R ∈ B.support, (l R : ℚ)*b R)/m,?_⟩
  rw [hQ]
  simp only [Rat.cast_sub,Rat.cast_div,Rat.cast_sum,Rat.cast_one,Rat.cast_mul,
    Rat.cast_natCast,he]

theorem cutOverFibreCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : ThroughChar p X) (D : TwoFloors X V)
    (y : V.S) (hy : _root_.IsConnected (D.f.f ⁻¹' {y})) (hs : D.f.f ⁻¹' {y} ⊆ D.S.locus)
    (ha : y ∈ D.f.f '' D.A.locus) :
    ∃ U : V.S.Opens, y ∈ U ∧ IsAffineOpen U ∧ ∃ x : X.S, Order.coheight x = 2 ∧
      D.f.f x ∈ U ∧ x ∈ D.S.locus ∩ D.A.locus ∧
      ∀ t : X.S, D.f.f t ∈ U → t ∈ D.S.locus ∩ D.A.locus → x ⤳ t := by
  obtain ⟨N,hN,himage,hdim⟩ := Graphs.normalizeFloor D.S
  have hdl : Dlt D.K (D.S.divisor+(D.A.divisor+D.B)) := by rw [← add_assoc]; exact D.dlt
  have hb : (D.A.divisor + D.B) D.S = 0 := by
    simp [Prime.divisor,D.distinct,D.floor.2.1]
  obtain ⟨hinj,_⟩ := Bounded.Meeting.normalizeCritical hp D.factorial _ _ hdl hb N
  have := N.closed
  have hi : Function.Injective N.ν := N.i.isClosedEmbedding.injective.comp N.n.f.injective
  have := isProper_of_isProjectiveMorphism _ hN.1
  obtain ⟨L,Θ,hΘ,hLC⟩ := Bounded.Meeting.adjunctionCritical hp _ _ hdl.1 hb N
  obtain ⟨hdlt,_,hstr,hfloor⟩ := Bounded.Meeting.dltAdjunctionCritical hp range _ _ hdl hb D.factorial N L Θ hΘ
  rw [floorLocus D] at hfloor
  have hdis := disjoint D N.ν hi himage Θ (fun Z h => ((hstr Z).mp h).1) hfloor
  obtain ⟨ν,e⟩ := normalizationData N hN himage
  have hcod (P : Prime N.T) : Order.coheight (N.ν P.val) = 2 := by
    obtain ⟨n,hn,_⟩ := hLC.2.1.2.1
    obtain ⟨K,_⟩ := frameOfCanonical D.K hdl.1.2.1.2.1
      (show topologicalKrullDim X.S = ↑(n+1) by rw [hdim,hn,Nat.cast_add,Nat.cast_one])
    obtain ⟨R,_⟩ := frameOfCanonical L hLC.2.1.2.1 hn
    rw [← e]
    exact (Adjunction.codimensionOfPrime ν K R P).1
  apply uniqueCut D N.ν himage N.ν.isClosedMap Θ hfloor hdis hcod y hs ha
  have hdlt' : topologicalKrullDim N.T.S < topologicalKrullDim X.S := by
    obtain ⟨n,hn,_⟩ := hLC.2.1.2.1
    rw [hdim,hn,← Nat.cast_one (R := WithBot ℕ∞),← Nat.cast_add]
    exact_mod_cast Nat.lt_succ_self n
  obtain ⟨d,hd⟩ := dimensionNatural X
  have hr : InRange p N.T := range.lower hd hdlt'
  obtain ⟨m,hm⟩ := dimensionNatural N.T
  have hm' : m < p := Nat.cast_lt.mp (hm.symm.trans_lt hr.2)
  have pr := byDimension p m hp (max_lt hr.1 hm') k m le_rfl
  have hp' : ProjectiveOver (N.ν ≫ D.f.f) :=
    ⟨IsProjectiveMorphism.comp hN.1 D.f.projective.1,by rw [Category.assoc,D.f.projective.2,hN.2]⟩
  apply floorFibre hm pr _ hp' L Θ hdlt (rationalDifferentCritical hp range D N hdl L Θ hΘ)
    (qFloor D N ν e Θ hfloor hdis) (ampleDifferent D N hN L Θ hΘ hLC.2.1.2.2)
  exact hy.preimage_of_isClosedMap
    hi N.ν.isClosedMap (hs.trans himage.ge)

end BCHM.Comparison.CrossingLocal
end
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn
open Session4 Session1
variable {k : Type u} [Field k] {X Y Z W : Variety k}
variable {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}
variable {B : Pencil J}
namespace Data
variable (R : Data B)

theorem returnFGCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (hr : RankOne D.f.f) (hb : B.Properties)
    (hs : SemiampleQ R.π.f R.M) : HasFlip D := by
  have hx := D.dlt.1.2.1.1
  let b := composeModification B.f B.s
  have he := FanDescent.agreesPull D.f b B.r hx B.gx.1 B.comm.symm B.pull
  obtain ⟨H,hH⟩ := FanDescent.pushDivisor B.f B.gw.1 B.P
  have hM : PushesTo R.a R.M H := by
    intro P Q hQ
    obtain ⟨L,hL⟩ := (B.f.primeOver B.gw.1 P).exists
    exact (R.coeff L Q (hL.trans hQ.symm)).symm.trans (hH P L hL)
  have hB := FanDescent.agreesSmall B.s b B.f B.gw.1 rfl hb.2.1 hH
  have hR := FanDescent.agreesSmall B.s R.π R.a B.gw.1 rfl R.small hM
  have hfg := hR.finite (semiampleAlgebra R.π.projective R.normal R.M hs)
  have ha : FanDescent.Agrees b B.P B.s H := fun V n s => (hB V n s).symm
  have hi : IntegralDiv C.P := by
    intro P
    obtain ⟨n,hn⟩ := primeIntegral D.S P
    have he := C.divt.2 P
    rw [Finsupp.sub_apply,hn] at he
    exact ⟨n - ord P C.t,by rw [Int.cast_sub]; linarith⟩
  exact FanDescent.flipOfFGCritical hp hd D hr C.P hi ⟨_,C.divt⟩ (he.finite (ha.finite hfg))

end Data
end BCHM.Comparison.PencilReturn
end
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
namespace Data
variable {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C} {B : Pencil J}
variable (R : Data B)

theorem returnOfGeneratedCritical {p : ℕ} [CharP k p] (hp : p.Prime) (range : ThroughChar p X)
    (rank : RankOne D.f.f) (hb : B.Properties)
    (hgenFloor : QCartier R.F.divisor → GeneratedOn (J.m • R.M) R.F.locus) : HasFlip D := by
  let z := D.f.pull.symm J.μ
  have hz : z ≠ 0 := (map_ne_zero_iff _ D.f.pull.symm.injective).mpr
    (div_ne_zero (mul_ne_zero (inv_ne_zero J.rel.1) (pow_ne_zero _ C.divu.1))
      (pow_ne_zero _ C.divt.1))
  have hu := (map_ne_zero_iff _ B.s.pull.injective).mpr hz
  obtain ⟨A,hA⟩ := poleExists hu
  have hAmp := graphAmple B.s hz B.gw hA
  have hc := (hA.generated B.gw.1 hu B.gw.2.1 B.s.f).1
  obtain ⟨H,hH,hEq⟩ := Resolution.pull_cartier R.a B.gw.1 _ hc
  have hpull : PullsTo R.a A H := by
    intro Q
    obtain ⟨V,t,hv,ht,ha,hq⟩ := hEq (R.a.f Q.val)
    rw [hq Q hv]
    exact EquationOn.pullCoeff ⟨ht,ha⟩ R.a Q hv
  have hPole : Pole (R.a.pull (B.s.pull z)) H := by
    intro Q
    let V : Prime B.V := ⟨_,R.small Q⟩
    rw [hpull.pushesTo B.gw.1 R.normal V Q rfl,hA V,R.a.ord_pull B.gw.1 R.normal Q V rfl]
  have hgen : SemiampleQ R.π.f H := by
    refine ⟨1,one_pos,?_⟩
    rw [one_smul]
    apply hPole.generated R.normal ((map_ne_zero _).mpr hu)
    intro x
    rcases B.gw.2.1 (R.a.f x) with ⟨s,hs⟩|⟨s,hs⟩
    · exact Or.inl ⟨R.a.f.stalkMap x s,(R.a.pull_stalk x s).trans (congrArg R.a.pull hs)⟩
    · exact Or.inr ⟨R.a.f.stalkMap x s,by rw [R.a.pull_stalk,hs,map_inv₀]⟩
  have hl := R.weight hb hA hpull
  have hj : 0 < J.g := Nat.gcd_pos_of_pos_left _ J.pos.1
  have ha : 0 < J.a := Nat.div_pos (Nat.le_of_dvd J.pos.2 (Nat.gcd_dvd_right _ _)) hj
  have hpos := Nat.mul_pos J.pos.1 ha
  have hscaled : Ample R.a.f (J.m • R.M) := by
    simpa only [Nat.cast_smul_eq_nsmul] using Session3.Glue.scale R.ample
      (Nat.cast_pos.mpr J.pos.1 : (0 : ℝ) < J.m)
  have hf := floorCartier hpos (ampleReal hscaled) hH hl
  have hg := hgenFloor hf
  have hm : QCartier (J.m • R.M) := by
    obtain ⟨d,hd,hc⟩ := R.qCartier
    exact ⟨d,hd,by rw [smul_comm]; exact cartierNat hc _⟩
  have hn := pencilNef R.normal R.π.f R.π.projective D.affine _ _ R.F hf hm hgen _ hpos hl hg
  obtain ⟨r,hr,hr'⟩ := Session3.Models.ampleMultiple (Session5.ratOfQC hm) hscaled
  have := isProper_of_isProjectiveMorphism B.s.f B.s.projective.1
  obtain ⟨n,hN⟩ := Resolution.ample_composite B.s R.a R.π rfl B.gw.1 R.normal A H _
    (Resolution.ample_cartier A hc hAmp) hH hr' hEq
  obtain ⟨E,hq,he,hs,ha'⟩ := perturb R.π R.normal hr hf hl (ampleOfCartier hN)
  obtain ⟨d,hd,hgen'⟩ := frobeniusExtension hp R.normal R.π.f R.π.projective D.affine
    _ E hm hn hq he ha' (generatedSubset hg hs)
  apply R.returnFGCritical hp range rank hb
  exact ⟨d*J.m,Nat.mul_pos hd J.pos.1,by rw [mul_smul]; exact hgen'⟩

end Data
end BCHM.Comparison.PencilReturn
end
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn
open Session3.Open Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y V W : Variety k}
variable {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C} {B : Pencil J}
variable {G : Cut C} {r n : ℕ} {p : ℕ} [CharP k p]
namespace Data
variable (R : Data B)

theorem onPatchCritical (hp : p.Prime) (range : ThroughChar p X) (hb : B.Properties)
    (hf : QCartier R.F.divisor) (hg : G.Valid) (T : PencilModel B G) (ht : T.Compares)
    (s : Fin r → G.G.F) (hs : ∀ i, s i ≠ 0) (hsec : ∀ i, IsSection G.H ⊤ n (s i))
    (hgen : ∀ y, ∃ i, GeneratesAt G.H n (s i) y)
    (b : Fin r → W.F) (hb' : ∀ i, RestrictsFunction G.π (b i) (s i))
    (O : B.V.S.affineOpens) (ho : B.f.f B.E.val ∈ O.1)
    (j : V.S ⟶ B.V.S) [IsOpenImmersion j] (hr : Set.range j = (O.1 : Set B.V.S))
    (a : Modification Y V) (i : Y.S ⟶ R.Z.S) [IsOpenImmersion i] (hi : i ≫ R.Z.toSpec = Y.toSpec)
    (hy : IsNormal Y.S) (he : i ≫ R.a.f = a.f ≫ j) (hr' : Set.range i = R.a.f ⁻¹' Set.range j)
    (L : Prime Y) (hl : prime i L = R.F) (y : Y.S) (hyl : y ∈ L.locus) :
    At R.F R.M (fun l => R.π.pull (b l)) n (i y) := by
  have := dominant j
  have := dominant i
  let e := B.f.pull.symm.trans ((RingEquiv.ofBijective (dominantFunctionFieldMap j)
    (open_bijective j)).trans a.pull)
  have he' (c) : RestrictsFunction (a.f ≫ j) c (e (B.f.pull c)) := by
    simp only [e,RingEquiv.trans_apply,RingEquiv.symm_apply_apply,RingEquiv.ofBijective_apply]
    exact along (Adjunction.mapGeneric a) (restrictsDominant j _) (pullRes a _)
  have hq : QCartier (divisor i R.M) := by
    obtain ⟨d,hd,hc⟩ := R.qCartier
    refine ⟨d,hd,?_⟩
    rw [show d • divisor i R.M = divisor i (d • R.M) by ext; rfl]
    exact cartier i hc
  have hP (A : Prime B.Y) (Q : Prime Y) (eq : B.f.f A.val = j (a.f Q.val)) :
      B.P A = divisor i R.M Q := by
    apply R.coeff
    change B.f.f A.val = (i ≫ R.a.f) Q.val
    rw [he]
    exact eq
  have hL : B.f.f B.E.val = j (a.f L.val) := by
    rw [R.floor,← hl]
    change (i ≫ R.a.f) L.val = _
    rw [he]; rfl
  obtain ⟨Z,ν,l,H,hl',_,hcomm,hH,hH'⟩ := pencilTransform hb T ht O ho j
    (by infer_instance) hr a (Session3.Glue.small R.a a i j he R.small) hy e he'
    _ hq (Session3.Open.ample i j he hr' R.ample) hP L hL
  have := dominant l
  let t (d : Fin r) := dominantFunctionFieldMap l (T.R.ι (s d))
  have ht' (d) : t d ≠ 0 := (map_ne_zero _).mpr ((map_ne_zero _).mpr (hs d))
  have hress (d) : RestrictsFunction ν.ι (dominantFunctionFieldMap i (R.π.pull (b d))) (t d) := by
    have hsq : (ν.ι ≫ i) ≫ R.π.f = l ≫ T.R.π ≫ G.π := by
      change (ν.ι ≫ i) ≫ R.a.f ≫ B.s.f = _
      rw [Category.assoc,← Category.assoc i,he,Category.assoc,← T.comm,
        ← Category.assoc l,hcomm]
      simp only [Category.assoc]
    have hres := along (genericPoint_eq_of_isOpenImmersion l)
      (along T.R.dominant (hb' d) (T.R.pull _)) (restrictsDominant l _)
    rw [← hsq] at hres
    obtain ⟨u,hu,hu'⟩ := through hres
    rw [restrictUnique hu (pullRes R.π _)] at hu'
    obtain ⟨v,hv,hv'⟩ := through hu'
    rw [restrictUnique hv (restrictsDominant i _)] at hv'
    exact hv'
  have hsec' (d) : IsSection H ⊤ n (t d) ∧
      ∀ z, GeneratesAt G.H n (s d) (T.R.π (l z)) → GeneratesAt H n (t d) z := by
    obtain ⟨h₁,h₂⟩ := transferSections G.normal T.pol ((map_ne_zero _).mpr (hs d))
      (T.R.pull _) (hsec d)
    obtain ⟨h₃,h₄⟩ := transferSections T.R.normal hH (ht' d) (restrictsDominant l _) h₁
    exact ⟨h₃,fun z h => h₄ z (h₂ _ h)⟩
  obtain ⟨K,Θ,hθ,h1⟩ := R.boundary hp hb
  have hd : ThroughChar p Y := by
    have := finiteTypeStructure R.Z
    have heq : topologicalKrullDim R.Z.S = topologicalKrullDim Y.S :=
      (topologicalKrullDim_eq_of_isOpen k R.Z.S R.Z.toSpec _ i.isOpenEmbedding.isOpen_range
        (Set.range_nonempty i)).trans i.isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.symm
    refine ⟨range.1,?_⟩
    rw [← heq,dimensionOfModification R.π,← dimensionOfModification D.f]
    exact range.2
  have hν := liftInTwoCritical hp hd ν (CrossingLocal.dlt_on_open i hi hy hθ)
    (by rw [Session3.Open.coeff,hl];exact h1)
  rw [← hl]
  refine At.ofOpen i L y (At.ofChart hp hy ν hν (alongOpen i hl hf) (image ν)
    (by rw [Session3.Open.coeff,hl,R.floorZero]) hH' t ht' hress (fun d => (hsec' d).1) ?_ y hyl)
  intro z
  obtain ⟨d,hd⟩ := hgen (T.R.π (l z))
  exact ⟨d,(hsec' d).2 z hd⟩

theorem generatedCritical (hp : p.Prime) (range : ThroughChar p X) (hb : B.Properties)
    (hc : Retained C) (hf : QCartier R.F.divisor) (hg : G.Valid) (T : PencilModel B G)
    (ht : T.Compares) : GeneratedOn (J.m • R.M) R.F.locus := by
  have := D.affine
  obtain ⟨n,r,s,hn,_,hs,hsec,hgen⟩ := finiteSections G.π
    (generatedOfAmple G.normal hg.2.1 hg.2.2.1)
  choose b hb' _hred using fun i => representative hc G hg (s i)
  apply patch (b := fun i => R.π.pull (b i)) R.normal R.qCartier R.floorZero hn _ J.pos.1
  intro x hx
  obtain ⟨O,ha,hx',_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (R.a.f x))
  have hO : (O : Set B.V.S).Nonempty := ⟨_,hx'⟩
  let V := openPart B.V O hO
  let j : V.S ⟶ B.V.S := O.ι
  have hr : Set.range j = (O : Set B.V.S) := O.range_ι
  obtain ⟨Y,a,i,hi,hk,hy,he,hr'⟩ := Session3.Glue.base_open (T := V) R.a R.normal j rfl
  have hm : x ∈ Set.range i := by rw [hr',hr]; exact hx'
  have hs' := (specializes_iff_mem_closure.mpr hx).mem_open i.isOpenEmbedding.isOpen_range hm
  have ho : B.f.f B.E.val ∈ O := by rw [R.floor]; rw [hr',hr] at hs'; exact hs'
  obtain ⟨L,hl⟩ := prime_of_image i R.F hs'
  obtain ⟨y,rfl⟩ := hm
  have hyl : y ∈ L.locus := by
    rw [← hl] at hx
    exact specializes_iff_mem_closure.mp (i.isOpenEmbedding.isInducing.specializes_iff.mp
      (specializes_iff_mem_closure.mpr hx))
  exact R.onPatchCritical hp range hb hf hg T ht s hs hsec hgen b hb' ⟨O,ha⟩ ho j hr
    a i hk hy he hr' L hl y hyl

end Data

theorem returnPencilCritical (hp : p.Prime) (range : ThroughChar p X) (hd : 3 ≤ topologicalKrullDim X.S)
    (rank : RankOne D.f.f) (hc : Retained C) (B : Pencil J) (hb : B.Properties)
    (h : FinitelyGeneratedOver B.f.f B.P) : HasFlip D := by
  obtain ⟨R⟩ := ampleModel B hb h
  obtain ⟨G,hg⟩ := (twoFloorComparisonCritical hp range hd C).2.1 hc
  obtain ⟨T,ht⟩ := pencilComparisonCritical hp range hd rank hc B hb G hg
  exact R.returnOfGeneratedCritical hp range rank hb (fun hf => R.generatedCritical hp range hb hc hf hg T ht)

end BCHM.Comparison.PencilReturn
end
end
