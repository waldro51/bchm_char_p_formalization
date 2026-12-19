module

public import BCHM.Types.Nonvanishing
public import BCHM.Session5.DesPullback
public import BCHM.Session5.DesRestriction
public import BCHM.Session5.DesWeil
import BCHM.Session5.DesExceptionSign
import BCHM.Session5.DesFlattenGraph
import BCHM.Session5.DesMatrix
import BCHM.Session5.DesWeightedIndex
import BCHM.Session5.DesAverage
import BCHM.Session5.DesTraceCurve
import BCHM.Session5.DesComplete
import BCHM.Session2.DilutionRegular
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Contraction
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
open Filter
open scoped Topology
variable {k : Type u} [Field k] {X Y W U V Z : Variety k}

variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

/-- A single modification of the fibration, chosen independently of the movable
class. The last two conditions isolate exactly the exceptional supports used below. -/
structure DescentDiagram (f : X.S ⟶ Z.S) where
  W : Variety k
  V : Variety k
  old : Modification W X
  base : Modification V Z
  g : W.S ⟶ V.S
  regW : Regular W
  regV : Regular V
  projW : IsHProjective W.toSpec
  projV : IsHProjective V.toSpec
  contraction : Contraction g
  comm : g ≫ base.f = old.f ≫ f
  vertical : ∀ F, Exceptional old F → g F.val ≠ genericPoint V.S
  exceptional : ∀ F : Prime W, 2 ≤ Order.coheight (g F.val) → Exceptional old F
  main : Variety k
  normalMain : IsNormal main.S
  resolve : Modification W main
  down : main.S ⟶ V.S
  factor : resolve.f ≫ down = g
  smallImage : ∀ F : Prime W, 2 ≤ Order.coheight (g F.val) → Exceptional resolve F
  polar : ∃ G : Divisor W, Cartier G ∧ 0 ≤ G ∧ Ample old.f (-G) ∧
    ∀ F, Exceptional old F → 0 < G F

-- @supports nv:lem:descent
-- @proof descent:diagram | 11357 | research
/-- Flatten the family, resolve the base, then normalize and resolve the main
transform. Every prime mapping into codimension at least two on the new base is
exceptional over the original source, and all exceptional primes are vertical. -/
theorem prepareDescent {p b : ℕ} [CharP k p] [Infinite k] (hp : p.Prime)
    (hb : ∃ z : Fin (p^b) → k, ∀ t : k, ∃ a : Fin (p^b) → k, t = ∑ i, a i ^ p * z i)
    (f : X.S ⟶ Z.S) (hf : Contraction f) (hx : Regular X) (hz : Regular Z)
    (hpx : IsHProjective X.toSpec) (hpz : IsHProjective Z.toSpec) :
    Nonempty (DescentDiagram f) := by
  have : Fact p.Prime := ⟨hp⟩
  have hr := Flatten.finiteP hb
  obtain ⟨V,b,r,hrv,hrel,hlen⟩ := Flatten.modifiedBase hr f hf hz hpx
  have := isProper_of_isProjectiveMorphism b.f b.projective.1
  obtain ⟨O,⟨z,hz⟩,hi⟩ := isoOpenOfBirational b.f b.birational
  obtain ⟨x,rfl⟩ := hf.2.2.1 z
  have hη : f (genericPoint X.S) ∈ O := (genericPoint_specializes x).mem_open (f ⁻¹ᵁ O).isOpen hz
  obtain ⟨G,a,g,hg,he,ha,hj⟩ := graphOpenStrong f hf.1 b O hη hi
  have hn := normalOfRegular hx
  have hnv := normalOfRegular hrv
  have hc : Contraction g := cancelBaseModification b g hg hnv (by
    rw [he]
    exact contractionComp (contractionOfModification a hn) hf)
  have hd := hlen G a g hg hc.2.2.1 hj he
  obtain ⟨T,ν,ht,hν⟩ := Resolution.normalization G
  obtain ⟨W,w,_,hw,hw',_⟩ := initialResolution hr ht
  let e := chainMod w ν
  let old := chainMod e a
  let q := e.f ≫ g
  have hp : ProjectiveOver q := ⟨IsProjectiveMorphism.comp e.projective.1 hg.1,by
    unfold q
    rw [Category.assoc,hg.2,e.projective.2]⟩
  have hq : q ≫ b.f = old.f ≫ f := by
    change (e.f ≫ g) ≫ b.f = (e.f ≫ a.f) ≫ f
    rw [Category.assoc,he,Category.assoc]
  have hqc : Contraction q := cancelBaseModification b q hp hnv (by
    rw [hq]
    exact contractionComp (contractionOfModification old hn) hf)
  have hdim : topologicalKrullDim T.S = topologicalKrullDim V.S + r := by
    rw [modelDimension ν,modelDimension a,modelDimension b,hrel]
  have small (F : Prime W) (hF : 2 ≤ Order.coheight (q F.val)) : Exceptional w F :=
    fun ht => Flatten.smallImage ν hν g hdim hd _ ht hF
  refine ⟨⟨W,V,old,b,q,hw,hrv,?_,?_,hqc,hq,?_,?_,T,ht,w,ν.f ≫ g,(Category.assoc _ _ _).symm,
    small,Flatten.strongPolar old hx hw⟩⟩
  · rw [← old.projective.2]
    exact IsProjectiveMorphism.comp old.projective.1 hpx
  · rw [← b.projective.2]
    exact IsProjectiveMorphism.comp b.projective.1 hpz
  · intro F hF hq'
    apply hF
    refine Flatten.horizontal a hx ν hν w hw' F ⟨f ⁻¹ᵁ O,?_,ha⟩
    change f (old.f F.val) ∈ O
    rw [← Scheme.Hom.comp_apply,← hq,Scheme.Hom.comp_apply,hq',GeneralFibre.generic]
    exact (genericPoint_specializes (f x)).mem_open O.isOpen hz
  intro F hF h'
  apply small F hF
  exact Resolution.coheight_one (chainMod ν a) hn (w.f F.val) h'

def OverPrime (g : W.S ⟶ V.S) (D : Prime V) (T : Prime W) := g T.val = D.val

/-- A coefficientwise pushforward cannot identify branches with distinct
coefficients above the same prime of a nonnormal variety. -/
theorem noPushesToOfUnequalCoefficients (a : Modification W X) (D : Divisor W)
    (P : Prime X) (E F : Prime W) (he : a.f E.val = P.val) (hf : a.f F.val = P.val)
    (hne : D E ≠ D F) : ¬ ∃ R : Divisor X, PushesTo a D R := by
  rintro ⟨R,h⟩
  exact hne ((h P E he).trans (h P F hf).symm)

/-- The edges are precisely the positive off-diagonal entries. -/
def ConnectedMatrix {m : ℕ} (M : Fin m → Fin m → ℝ) : Prop :=
  ∀ J : Set (Fin m), J.Nonempty → J ≠ Set.univ →
    ∃ i ∈ J, ∃ j ∉ J, 0 < M i j

-- @supports descent:ratios
-- @proof descent:kernel | 11504 | standard
/-- If a symmetric matrix kills a strictly positive vector, any coordinatewise
nonnegative vector in its image is zero. -/
theorem imageZero {m : ℕ} (M : Fin m → Fin m → ℝ) (n r : Fin m → ℝ)
    (hs : ∀ i j, M i j = M j i) (hn : ∀ i, 0 < n i)
    (hk : ∀ i, ∑ j, M i j * n j = 0) (hp : ∀ i, 0 ≤ ∑ j, M i j * r j) :
    ∀ i, ∑ j, M i j * r j = 0 := by
  have hsum : ∑ i, n i * (∑ j, M i j * r j) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    calc
      ∑ i, n i * (M i j * r j) = (∑ i, M j i * n i) * r j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, mul_comm (n i), hs i j]
      _ = 0 := by rw [hk j, zero_mul]
  intro i
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hn j).le (hp j))).mp hsum i (Finset.mem_univ i)
  exact (mul_eq_zero.mp h).resolve_left (hn i).ne'

-- @supports descent:remove
-- @proof descent:ratios | 11507 | standard
/-- For a connected fibre matrix with nonnegative off-diagonal entries, the
maximum ratio test forces any vector with nonnegative image to be proportional
to the strictly positive multiplicity vector in the kernel. -/
theorem fibreRatios {m : ℕ} (M : Fin m → Fin m → ℝ) (n r : Fin m → ℝ)
    (hs : ∀ i j, M i j = M j i) (ho : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hc : ConnectedMatrix M) (hn : ∀ i, 0 < n i)
    (hk : ∀ i, ∑ j, M i j * n j = 0) (hp : ∀ i, 0 ≤ ∑ j, M i j * r j) :
    ∃ a : ℝ, ∀ i, r i = a * n i := by
  cases isEmpty_or_nonempty (Fin m) with
  | inl h => exact ⟨0, isEmptyElim⟩
  | inr h =>
    obtain ⟨q, _, hq⟩ := Finset.exists_max_image Finset.univ (fun i => r i / n i)
      Finset.univ_nonempty
    let a := r q / n q
    have hmax (i : Fin m) : r i ≤ a * n i :=
      (div_le_iff₀ (hn i)).mp (hq i (Finset.mem_univ i))
    let J := {i | r i = a * n i}
    have hmem : q ∈ J := (div_mul_cancel₀ (r q) (hn q).ne').symm
    suffices J = Set.univ from ⟨a, fun i => show i ∈ J by simp [this]⟩
    by_contra hJ
    obtain ⟨i, hi, j, hj, hij⟩ := hc J ⟨q, hmem⟩ hJ
    have hlt : (∑ k, M i k * r k) < ∑ k, M i k * (a * n k) := by
      apply Finset.sum_lt_sum
      · intro k _
        by_cases hik : i = k
        · subst k
          exact le_of_eq (congrArg (M i i * ·) hi)
        exact mul_le_mul_of_nonneg_left (hmax k) (ho i k hik)
      · exact ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (lt_of_le_of_ne (hmax j) hj) hij⟩
    simp_rw [mul_left_comm (M i _) a, ← Finset.mul_sum, hk, mul_zero] at hlt
    exact (imageZero M n r hs hn hk hp i).ge.not_gt hlt

section
variable [inf : Infinite k] {f : X.S ⟶ Z.S} (D : DescentDiagram f)
    (r : ℕ) (hr : 0 < r)
    (hd : topologicalKrullDim D.W.S = topologicalKrullDim D.V.S + r)
include inf hr hd

-- @supports nv:lem:descent
-- @proof descent:average | 11467 | research
/-- The fibre average of a movable real class against r very ample factors
exists as a movable class on the regular base. -/
theorem averageMovable (P H : Divisor D.W) (hp : ClosedMovable P) (hh : VeryAmple H) :
    ∃ B : Divisor D.V, ClosedMovable B ∧ FibreAverage D.g r P H B := by
  exact Increment.Pencil.average D.regV D.regW D.projW D.projV hd D.contraction.1.2
    D.contraction.2.2.1 hh hp

/-- On a normal source the divisorial pushforward is unique. Its real
Cartier property is precisely the extra condition for numerical triviality. -/
theorem traceOfDifferenceIff (hx : IsNormal X.S)
    (P H L : Divisor D.W) (B : Divisor D.V)
    (hp : ClosedMovable P) (ht : TrivialOnOpen D.g P) (hh : VeryAmple H)
    (hb : FibreAverage D.g r P H B) (hl : Restricts D.g B L) :
    (∃ R : Divisor X, PushesTo D.old (P-L) R ∧ FieldTrivial R) ↔
      RCartier (Increment.Pencil.push D.old.f (P-L)) := by
  constructor
  · rintro ⟨R,hR,htr⟩
    have he : Increment.Pencil.push D.old.f (P-L) = R := by
      ext Q
      obtain ⟨E,hE⟩ := (D.old.primeOver hx Q).exists
      exact (Increment.pushModification D.old hx (P-L) Q E hE).symm.trans (hR Q E hE)
    exact he.symm ▸ htr.1
  exact Increment.Sweep.normalOfReal D.old hx D.regW D.regV D.projW D.projV D.contraction
    D.exceptional hr hd hp ht hh hb hl

/-- A normal Q-factorial source makes every divisorial pushforward real Cartier. -/
theorem traceOfDifferenceQFactorial (hx : IsNormal X.S) (hf : QFactorial X)
    (P H L : Divisor D.W) (B : Divisor D.V)
    (hp : ClosedMovable P) (ht : TrivialOnOpen D.g P) (hh : VeryAmple H)
    (hb : FibreAverage D.g r P H B) (hl : Restricts D.g B L) :
    ∃ R : Divisor X, PushesTo D.old (P-L) R ∧ FieldTrivial R :=
  (traceOfDifferenceIff D r hr hd hx P H L B hp ht hh hb hl).mpr
    (realCartierOfFactorial hf _)

-- @supports descent:exceptional
-- @proof descent:trace | 11480 | research
/-- On the original regular source, the pushforward of the difference
between the movable class and its pulled-back average is numerically trivial. -/
theorem traceOfDifference (hx : Regular X)
    (P H L : Divisor D.W) (B : Divisor D.V)
    (hp : ClosedMovable P) (ht : TrivialOnOpen D.g P) (hh : VeryAmple H)
    (hb : FibreAverage D.g r P H B) (hl : Restricts D.g B L) :
    ∃ R : Divisor X, PushesTo D.old (P-L) R ∧ FieldTrivial R := by
  exact Increment.Sweep.regular D.old hx D.regW D.regV D.projW D.projV D.contraction
    D.exceptional hr hd hp ht hh hb hl

alias traceOfDifferenceRegular := traceOfDifference

-- @supports descent:remove
-- @proof descent:matrix | 11492 | research
/-- At a prime of the base, enumerate all dominating components of its
pullback. Their fibre intersection matrix is symmetric and connected, kills
the multiplicities, and sends the vertical error coefficients to nonnegative
entries by movability. -/
theorem fibreMatrix (P R L : Divisor D.W) (B : Divisor D.V) (hp : ClosedMovable P)
    (hl : Restricts D.g B L) (he : FieldTrivial (P-(L+R)))
    (hv : ∀ F ∈ R.support, D.g F.val ≠ genericPoint D.V.S)
    (Q : Prime D.V) (G : Divisor D.W) (hg : ProperRestriction D.g Q.divisor G) :
    ∃ (m : ℕ) (T : Fin m ↪ Prime D.W) (M : Fin m → Fin m → ℝ),
      Set.range T = {F | OverPrime D.g Q F} ∧
      (∀ i, 0 < G (T i)) ∧ (∀ i j, M i j = M j i) ∧
      (∀ i j, i ≠ j → 0 ≤ M i j) ∧ ConnectedMatrix M ∧
      (∀ i, ∑ j, M i j * G (T j) = 0) ∧ ∀ i, 0 ≤ ∑ j, M i j * R (T j) := by
  have hn := normalOfRegular D.regW
  obtain ⟨A,ha,_⟩ := Session1.effectiveAmple hn (overSpec D.W D.projW)
  have := isProper_of_isProjectiveMorphism _ D.contraction.1.1
  have hc := D.g.isConnected_preimage_singleton_of_isIso_app D.contraction.2.2.2 Q.val
  have hQ := Dilution.primeCartierOnRegular (normalOfRegular D.regV) D.regV Q
  obtain ⟨m,T,M,hT,hG,hs,ho,hk,hm⟩ := matrixExists hc D.regW D.projW D.contraction hp hl he hv
    hQ hg ha (by
      rintro F T hn hf _ ⟨x,hx,hxF,hxT⟩
      exact Cutting.crossingFamily D.contraction.1.2 D.regW D.projW F T hn x
        (hf.trans hx.symm) hxF hxT ha.1)
  refine ⟨m,T,M,hT,hG,hs,fun i j h => (ho i j h).le,?_,hk,hm⟩
  rintro J ⟨i,hi⟩ hJ
  obtain ⟨j,hj⟩ : ∃ j, j ∉ J := by_contra fun h => hJ (Set.eq_univ_of_forall fun j =>
    by_contra fun hj => h ⟨j,hj⟩)
  exact ⟨i,hi,j,hj,ho i j (by rintro rfl;exact hj hi)⟩

-- @supports nv:lem:descent
-- @proof descent:normalize | 11519 | hard
/-- If an error supported above codimension two remains after a base correction,
the defining projection formula for the fibre average forces that correction
to be numerically trivial. -/
theorem averageCorrection (P H L R : Divisor D.W) (B C : Divisor D.V)
    (hh : VeryAmple H) (hb : FibreAverage D.g r P H B)
    (hc : RCartier C) (hl : Restricts D.g (B+C) L)
    (he : FieldTrivial (P-(L+R))) (hv : ∀ F ∈ R.support, 2 ≤ Order.coheight (D.g F.val)) :
    FieldTrivial C := by
  exact Increment.Fibre.correction D.regW D.projW D.regV D.projV
    (realOfCartier hh.1) hb hl he hv
end

-- @supports nv:lem:descent
-- @proof descent:exceptional | 11484 | hard
/-- Subtracting the pullback of the numerically trivial pushforward represents
the difference by a divisor supported on old exceptional primes. -/
theorem exceptionalDifference {f : X.S ⟶ Z.S} (D : DescentDiagram f) (hx : Regular X)
    (A : Divisor D.W) (J : Divisor X) (hj : FieldTrivial J) (h : PushesTo D.old A J) :
    ∃ R : Divisor D.W, FieldTrivial (A-R) ∧ ∀ F ∈ R.support, Exceptional D.old F := by
  have hX := normalOfRegular hx
  have hW := normalOfRegular D.regW
  obtain ⟨G, hg, hc, hp⟩ := pullbackExists hX hW D.old J hj.1
  refine ⟨A-G, ?_, ?_⟩
  · rw [sub_sub_cancel]
    exact fieldTrivialPull D.old hX hW hj hg hc
  · intro F hF he
    let P : Prime X := ⟨D.old.f F.val, he⟩
    exact Finsupp.mem_support_iff.mp hF
      (sub_eq_zero.mpr ((h P F rfl).trans (hp P F rfl).symm))

-- @supports nv:lem:descent
-- @proof descent:remove | 11516 | hard
/-- If each vertical coefficient vector is proportional to the fibre
multiplicities, subtracting the pullback of one finite base divisor removes
all terms dominating primes. -/
theorem removeVertical {f : X.S ⟶ Z.S} (D : DescentDiagram f) (R : Divisor D.W)
    (hv : ∀ F ∈ R.support, D.g F.val ≠ genericPoint D.V.S)
    (ha : ∀ Q : Prime D.V, ∃ (G : Divisor D.W) (c : ℝ),
      ProperRestriction D.g Q.divisor G ∧ ∀ F, OverPrime D.g Q F → R F = c * G F) :
    ∃ (C : Divisor D.V) (L : Divisor D.W), ProperRestriction D.g C L ∧
      ∀ F ∈ (R-L).support, 2 ≤ Order.coheight (D.g F.val) := by
  choose G c hG hc using ha
  let J : Finset (Prime D.V) :=
    (R.support.image (fun F => D.g F.val)).preimage Subtype.val Subtype.val_injective.injOn
  let L := ∑ Q ∈ J, c Q • G Q
  have hl : ProperRestriction D.g (∑ Q ∈ J, c Q • Q.divisor) L := properSum hG c J
  refine ⟨_, L, hl, ?_⟩
  intro F hF
  have hne : R F ≠ L F := sub_ne_zero.mp
    (show R F - L F ≠ 0 from Finsupp.mem_support_iff.mp hF)
  have hgen : D.g F.val ≠ genericPoint D.V.S := by
    intro h
    have hr : R F = 0 := by
      by_contra hn
      exact hv F (Finsupp.mem_support_iff.mpr hn) h
    exact hne (hr.trans (properHorizontal D.contraction.2.2.1 hl F h).symm)
  have hpos : 0 < Order.coheight (D.g F.val) := by
    have hle : D.g F.val ≤ genericPoint D.V.S := genericPoint_specializes _
    exact lt_of_le_of_ne bot_le fun hz =>
      hgen (Specializes.antisymm ((Order.coheight_eq_zero.mp hz.symm) hle)
        (genericPoint_specializes _)).eq
  have hone : 1 ≤ Order.coheight (D.g F.val) := by
    simpa using (ENat.add_one_le_iff (by decide : (0 : ℕ∞) ≠ ⊤)).mpr hpos
  change (1 : ℕ∞) + 1 ≤ _
  apply (ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr
  refine lt_of_le_of_ne hone fun he => hne ?_
  let Q : Prime D.V := ⟨D.g F.val, he.symm⟩
  have hzero (P : Prime D.V) (hP : P ≠ Q) : (c P • G P) F = 0 := by
    have hp : P.divisor Q = 0 := Finsupp.single_eq_of_ne hP.symm
    rw [Finsupp.smul_apply, properOffPrime D.contraction.2.2.1 D.contraction.2.1
      (hG P) F Q rfl hp, smul_zero]
  unfold L
  rw [Finsupp.finsetSum_apply]
  by_cases hQ : Q ∈ J
  · rw [Finset.sum_eq_single_of_mem Q hQ (fun P _ hp => hzero P hp),
      Finsupp.smul_apply, smul_eq_mul]
    exact hc Q F rfl
  · rw [Finset.sum_eq_zero (fun P hp => hzero P (fun h => hQ (h ▸ hp)))]
    by_contra h
    exact hQ (Finset.mem_preimage.mpr
      (Finset.mem_image.mpr ⟨F, Finsupp.mem_support_iff.mpr h, rfl⟩))

-- @supports nv:lem:descent
-- @proof descent:sign | 11524 | research
/-- The vertical remainder above codimension two is nonpositive. A positive
coefficient would give a covering family in an exceptional prime of negative
movable degree on the normalized main transform. -/
theorem exceptionalSign [Infinite k] {f : X.S ⟶ Z.S} (D : DescentDiagram f)
    (P R L : Divisor D.W) (B : Divisor D.V) (hp : ClosedMovable P)
    (hl : Restricts D.g B L) (he : FieldTrivial (P-(L+R)))
    (hv : ∀ F ∈ R.support, 2 ≤ Order.coheight (D.g F.val)) : R ≤ 0 := by
  refine exceptionalMovable D.resolve D.normalMain D.regW D.projW hp he
    (fun F hF => D.smallImage F (hv F hF)) D.contraction.2.1 hl ?_
  intro C h x y
  rw [← D.factor,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,h x y]

end BCHM.NV
end
end

