module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.FirstModelPrime
public import BCHM.Effective
public import BCHM.Session4.ExDimension
public import BCHM.Session4.ExPullback
public import BCHM.Session4.FibreDimensions
import BCHM.Session5.DesGenerated
import BCHM.Session5.MovContractions
import BCHM.Session5.Principal
import BCHM.Session5.Vertices
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k} {π : X.S ⟶ U.S}
    {L : Divisor X} {R : Quotient π L}

namespace First

theorem targetContraction (hx : IsNormal X.S) (hπ : Contraction π)
    (φ : BirationalContraction π) : Contraction φ.ρ := by
  have hc := NV.contractionComp (NV.contractionOfModification φ.a hx) hπ
  rw [φ.overBase] at hc
  refine ⟨φ.projective,hπ.2.1,fun z => ?_,fun V => ?_⟩
  · obtain ⟨w,hw⟩ := hc.2.2.1 z
    exact ⟨φ.b.f w,hw⟩
  · have h := hc.2.2.2 V
    have hb := (NV.contractionOfModification φ.b φ.normal).2.2.2 (φ.ρ ⁻¹ᵁ V)
    exact (isIso_comp_right_iff (φ.ρ.app V) (φ.b.f.app (φ.ρ ⁻¹ᵁ V))).mp h

theorem minusSemi {D : Divisor X} (hx : IsNormal X.S) (S : Prime X)
    (hl : QLin D (-(1/2 : ℝ) • S.divisor)) (hg : SemiampleQ π D) :
    SemiampleQ π (-S.divisor) := by
  obtain ⟨m,hm,t,ht⟩ := hl
  obtain ⟨n,hn,hg⟩ := hg
  obtain ⟨_,hgen⟩ := NV.generatedTwist hx (principalTwist ht π)
  refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
  have he : (m*n) • (-S.divisor) =
      (2*m) • n • D + (2*n) • -(m • D - m • (-(1/2 : ℝ) • S.divisor)) := by
    simp only [← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_mul,Nat.cast_ofNat]
    module
  rw [he]
  exact NV.generatedAdd (NV.generatedNat hg _) (NV.generatedNat hgen _)

theorem minusNef {D : Divisor X} (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (hf : QFactorial X) (S : Prime X)
    (hl : QLin D (-(1/2 : ℝ) • S.divisor)) (hn : Nef π D) :
    Nef π (-S.divisor) := by
  obtain ⟨m,hm,t,ht⟩ := hl
  have hs := realCartierOfFactorial hf S.divisor
  refine (nefCurveCriterion π hπ hx _ (realCartierOfFactorial hf _)).mpr ?_
  intro C hc
  have he := degreeEqQRel hx C hn.1 (realSmul hs (-(1/2 : ℝ)))
    (show QRel π D (-(1/2 : ℝ) • S.divisor) from
      ⟨m,0,hm,Bounded.twistZero π,t,by simpa using ht⟩) hc
  rw [degree_smul hx C hs] at he
  rw [degreeNeg hx C hs]
  linarith only [he,(nefCurveCriterion π hπ hx _ hn.1).mp hn C hc]

theorem fibre (hx : IsNormal X.S) (hπ : Contraction π)
    (hf : QFactorial X) (S : Prime X) (hn : Nef π (-S.divisor))
    (z : U.S) (hz : IsClosed ({z} : Set U.S)) (he : π S.val = z) :
    S.locus = π ⁻¹' {z} := by
  have hnn : 0 ≤ S.divisor := by
    intro Q
    by_cases h : S = Q
    · subst Q; simp [Prime.divisor]
    · simp [Prime.divisor,h]
  have hq : QCartier S.divisor := by
    apply hf
    intro Q
    by_cases h : S = Q
    · subst Q; exact ⟨1,by simp [Prime.divisor]⟩
    · exact ⟨0,by simp [Prime.divisor,h]⟩
  have hs : support S.divisor = S.locus := by
    simp [support,Prime.divisor]
  refine Set.Subset.antisymm (closure_minimal (Set.singleton_subset_iff.mpr he)
    (hz.preimage π.continuous)) ?_
  rw [← hs]
  exact supportSaturatedOfConnectedClosedFibre hx hπ S.divisor hq hnn hn z hz
    (connectedSingleton hx hπ z) ⟨S.val,he,by rw [hs]; exact subset_closure (Set.mem_singleton _)⟩

end First

/-- Retain the klt adjoint and its two transformed summands for the
polarization program. The linear equivalence alone would lose the
identification of the boundary on the punctured open. -/
structure LoweredModel (A : LocalStart R) where
  φ : BirationalContraction (A.extract.f ≫ A.f)
  S : Prime φ.Y
  K : Divisor φ.Y
  B : Divisor φ.Y
  factorial : QFactorial φ.Y
  contraction : Contraction φ.ρ
  marked : TransformsTo φ A.S.divisor S.divisor
  canonical : TransformsTo φ A.K K
  boundary : TransformsTo φ ((1/2 : ℝ) • A.S.divisor + A.Λ) B
  pair : KltPair K B
  index : QCartier (K+B)
  big : Big φ.ρ B
  negative : Negative φ A.adjoint (K+B)
  relation : QLin (K+B) (-(1/2 : ℝ) • S.divisor)
  fibre : S.locus = φ.ρ ⁻¹' {A.z}
  nef : Nef φ.ρ (-S.divisor)
  semi : SemiampleQ φ.ρ (-S.divisor)

theorem LocalStart.dimension_le (A : LocalStart R) :
    topologicalKrullDim A.X₁.S ≤ topologicalKrullDim X.S := by
  have := A.openSource.1
  rw [dimensionOfModification A.extract]
  exact A.i.isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le

theorem LoweredModel.dimension_le {A : LocalStart R} (M : LoweredModel A) :
    topologicalKrullDim M.φ.Y.S ≤ topologicalKrullDim X.S := by
  rw [← dimensionOfModification M.φ.b,dimensionOfModification M.φ.a]
  exact A.dimension_le

/-- The first strict model on a positive-dimensional quotient. The
semiampleness input is needed only over the positive-dimensional open. -/
theorem loweredModelBounded {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (free : ∀ {T V : Variety k} {f : T.S ⟶ V.S} {K B : Divisor T},
      topologicalKrullDim T.S ≤ topologicalKrullDim X.S →
      InScope p T → Contraction f → 0 < topologicalKrullDim V.S → KltPair K B →
      QCartier (K+B) → Big f B → Nef f (K+B) → SemiampleQ f (K+B))
    (A : LocalStart R) (hd : InScope p A.X₁) (hy : 0 < topologicalKrullDim R.Y.S) :
    Nonempty (LoweredModel A) := by
  have hu : 0 < topologicalKrullDim A.U.S := by
    obtain ⟨n,hU⟩ := dimensionNatural A.U
    by_cases h : n = 0
    · have := pointSubsingleton (U := A.U) (by rw [PointBase,hU,h,Nat.cast_zero])
      exact (A.notGeneric hy (Subsingleton.elim _ _)).elim
    rw [hU]
    exact_mod_cast Nat.pos_of_ne_zero h
  let f := A.extract.f ≫ A.f
  let B := (1/2 : ℝ) • A.S.divisor + A.Λ
  have hc : Contraction f := NV.contractionComp
    (NV.contractionOfModification A.extract A.originalNormal) A.original.1
  have hx := A.pair.2.1.1
  have hb : Big f B := by
    obtain ⟨H,ha,hle⟩ := A.big
    refine ⟨H,ha,hle.trans (le_add_of_nonneg_left ?_)⟩
    refine smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) ?_
    intro P
    by_cases h : A.S = P
    · subst P; simp [Prime.divisor]
    · simp [Prime.divisor,h]
  have he : EffectiveClass f (A.K+B) := by
    obtain ⟨D,hD,hq⟩ := firstEffective A hy
    have hr := realCartierOfFactorial A.factorial D
    have hk := A.pair.2.1.2.2
    refine ⟨D,hD,hr,realSub hk hr,fun C hC => ?_⟩
    rw [degreeSub hx C hk hr,degreeEqQRel hx C hk hr hq hC,sub_self]
  obtain ⟨φ,hfac,K,G,hK,htK,htG,hG,hk,hneg,hn⟩ :=
    effectiveModel hc.1 hp hd A.factorial A.K B A.pair.2 hb he
  have htr : TransformsTo φ A.adjoint (K+G) := by
    intro J P Q he hq
    change (K+G) Q = (A.K+B) P
    rw [Finsupp.add_apply,Finsupp.add_apply,htK J P Q he hq,htG J P Q he hq]
  have hlin : QLin A.adjoint (-(1/2 : ℝ) • A.S.divisor) := by
    obtain ⟨m,hm,t,ht⟩ := A.trivial
    refine ⟨m,hm,t,?_⟩
    rw [← smul_sub,show A.adjoint - -(1/2 : ℝ) • A.S.divisor = A.K + A.S.divisor + A.Λ by
      unfold LocalStart.adjoint; module]
    simpa using ht
  obtain ⟨J,S,hj,hjs,ht,hl⟩ := First.retained hx A.S htr hneg hlin
  have hcon := First.targetContraction hx hc φ
  have hnf := First.minusNef φ.normal φ.projective hfac S hl hn
  have hz : φ.ρ S.val = A.z := by
    rw [← hjs,← Scheme.Hom.comp_apply,← φ.overBase,Scheme.Hom.comp_apply,hj]
    exact A.exceptional.2
  have hr : RationalDiv B := by
    refine ratAdd ?_ A.avoids.2
    intro P
    by_cases h : A.S = P
    · subst P; exact ⟨1/2,by simp [Prime.divisor]⟩
    · exact ⟨0,by simp [Prime.divisor,h]⟩
  have hq : QCartier (K+G) := by
    apply qcOfRat hfac
    refine ratAdd (ratOfCanonical hK) ?_
    intro Q
    obtain ⟨E,hE⟩ := (φ.b.primeOver φ.normal Q).exists
    let P : Prime A.X₁ := ⟨_,φ.noExtraction E (by rw [hE]; exact Q.property)⟩
    rw [htG E P Q rfl hE]
    exact hr P
  have hdim : InScope p φ.Y :=
    ⟨hd.1,by rw [← dimensionOfModification φ.b,dimensionOfModification φ.a]; exact hd.2⟩
  have hpair : KltPair K G := ⟨⟨φ.normal,hK,hn.1⟩,hG,hk⟩
  have hbig := bigTransform hc.1 hx φ B G hb htG
  refine ⟨⟨φ,S,K,G,hfac,hcon,ht,htK,htG,hpair,hq,hbig,hneg,hl,
    First.fibre φ.normal hcon hfac S hnf A.z A.closed hz,
    hnf,First.minusSemi φ.normal S hl ?_⟩⟩
  have hle : topologicalKrullDim φ.Y.S ≤ topologicalKrullDim X.S := by
    rw [← dimensionOfModification φ.b,dimensionOfModification φ.a]
    exact A.dimension_le
  exact free hle hdim hcon hu hpair hq hbig hn

/-- The first strict model on a positive-dimensional quotient. The
semiampleness input is needed only over the positive-dimensional open. -/
theorem loweredModelOfPositive {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (free : ∀ {T V : Variety k} {f : T.S ⟶ V.S} {K B : Divisor T},
      InScope p T → Contraction f → 0 < topologicalKrullDim V.S → KltPair K B →
      QCartier (K+B) → Big f B → Nef f (K+B) → SemiampleQ f (K+B))
    (A : LocalStart R) (hd : InScope p A.X₁) (hy : 0 < topologicalKrullDim R.Y.S) :
    Nonempty (LoweredModel A) := by
  exact loweredModelBounded hp (fun _ => free) A hd hy

/-- The first model statement with the dimension condition used by
the local replacement argument. -/
theorem firstModelOfPositive {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (free : ∀ {T V : Variety k} {f : T.S ⟶ V.S} {K B : Divisor T},
      InScope p T → Contraction f → 0 < topologicalKrullDim V.S → KltPair K B →
      QCartier (K+B) → Big f B → Nef f (K+B) → SemiampleQ f (K+B))
    (A : LocalStart R) (hd : InScope p A.X₁) (hy : 0 < topologicalKrullDim R.Y.S) :
    ∃ (φ : BirationalContraction (A.extract.f ≫ A.f)) (S : Prime φ.Y) (D : Divisor φ.Y),
      QFactorial φ.Y ∧ Contraction φ.ρ ∧ TransformsTo φ A.S.divisor S.divisor ∧
      Negative φ A.adjoint D ∧ QLin D (-(1/2 : ℝ) • S.divisor) ∧ S.locus = φ.ρ ⁻¹' {A.z} ∧
      Nef φ.ρ (-S.divisor) ∧ SemiampleQ φ.ρ (-S.divisor) := by
  obtain ⟨M⟩ := loweredModelOfPositive hp free A hd hy
  exact ⟨M.φ,M.S,M.K+M.B,M.factorial,M.contraction,M.marked,M.negative,
    M.relation,M.fibre,M.nef,M.semi⟩

theorem LocalStart.inRange {p : ℕ} [InductionBound.{u} p] (A : LocalStart R) (hd : InScope p X) :
    InScope p A.X₁ := by
  have := A.openSource.1
  refine ⟨hd.1,?_⟩
  rw [dimensionOfModification A.extract]
  exact A.i.isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le.trans_lt hd.2

end BCHM.BPF
end
