module

public import BCHM.Numerical
public import BCHM.Session5.Rational
public import BCHM.Session5.Vertices
public import BCHM.Session5.Box
public import BCHM.Session5.BigEffective
public import BCHM.Session5.DescendTwists
public import BCHM.Session1.ProjectiveAmple
public import BCHM.Session4.ExDimension
public import BCHM.Session5.Residues
public import BCHM.Session5.Generation
public import BCHM.Session5.Compare
public import BCHM.Session5.Small
public import BCHM.Session5.Cancellation
public import BCHM.Session5.JointWeights
public import BCHM.Session5.NoHorizontal
public import BCHM.Session5.CanonicalTarget
public import BCHM.Session5.JointStein
public import BCHM.Session5.DesSplitting
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

def GoodModel {π : X.S ⟶ U.S} (φ : BirationalContraction π) (K B : Divisor X) : Prop :=
  LogTerminalModel φ K B ∧ ∃ D, TransformsTo φ (K + B) D ∧ Semiample φ.ρ D

def EffectiveClass (π : X.S ⟶ U.S) (D : Divisor X) : Prop :=
  ∃ M, 0 ≤ M ∧ RCartier M ∧ NumEq π D M

def SmallFactorializations (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ {X : Variety k}, topologicalKrullDim X.S = n →
    ∀ K B : Divisor X, KltPair K B →
      ∃ (Y : Variety k) (a : Modification Y X), IsNormal Y.S ∧ QFactorial Y ∧ Small a

def NonvanishingIn (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ {X U : Variety k} (π : X.S ⟶ U.S), ProjectiveOver π → topologicalKrullDim X.S = n →
    QFactorial X → ∀ K B : Divisor X, KltPair K B → Big π B →
      PseudoEffective π (K+B) → EffectiveClass π (K+B)

def EffectiveModelsIn (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ {X U : Variety k} (π : X.S ⟶ U.S), ProjectiveOver π → topologicalKrullDim X.S = n →
    QFactorial X → ∀ K B : Divisor X, KltPair K B → Big π B →
      EffectiveClass π (K+B) → ∃ φ : BirationalContraction π, LogTerminalModel φ K B

def ShortGenerator (π : X.S ⟶ U.S) (D : Divisor X) (n : ℕ) (α : CurveClass X) : Prop :=
  ∃ C : Curve X, C.Vertical π ∧ OnRay α C.cls ∧ 0 < -degree C D ∧ -degree C D ≤ 2*n

def LengthIn (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ {X U : Variety k} (π : X.S ⟶ U.S), ProjectiveOver π → topologicalKrullDim X.S = n →
    QFactorial X → ∀ K B : Divisor X, KltPair K B →
      ∀ α, Extremal π α → α (K+B) < 0 → ShortGenerator π (K+B) n α

def FreedomIn (k : Type u) [Field k] (n : ℕ) (bigOnly : Bool := false) : Prop :=
  ∀ {X U : Variety k} (π : X.S ⟶ U.S), ProjectiveOver π → topologicalKrullDim X.S = n →
    QFactorial X → ∀ K B L : Divisor X, KltPair K B → RationalDiv B →
      QCartier L → Nef π L → (bigOnly = true → Big π L) → Ample π (L-(K+B)) → SemiampleQ π L

def BigConclusions (π : X.S ⟶ U.S) (K B : Divisor X) : Prop :=
  (∃ φ : BirationalContraction π, GoodModel φ K B) ∧
  (Big π (K+B) → ∃ ψ : BirationalContraction π, LogCanonicalModel ψ (K+B)) ∧
  (QCartier (K+B) → FinitelyGeneratedOver π (K+B))

/-- Polynomials supported in one residue class of degrees. -/
def ResiduePart (π : X.S ⟶ U.S) (D : Divisor X) (V : U.S.Opens) (r j : ℕ) :=
  {f ∈ SectionAlgebra π D V | ∀ m, m % r ≠ j → f.coeff m = 0}

def SameAlgebra {π : X.S ⟶ U.S} (φ : BirationalContraction π) (D : Divisor X)
    (G : Divisor φ.Y) : Prop :=
  ∀ V, Polynomial.map (φ.a.pull.trans φ.b.pull.symm).toRingHom '' SectionAlgebra π D V =
    SectionAlgebra φ.ρ G V

variable [alg : IsAlgClosed k]
include alg
variable {π : X.S ⟶ U.S}

-- @proof bridge:small | 242 | hard
/-- On a normal small factorialization the strict transforms give a crepant klt
pair. Bigness of the boundary and of the adjoint passes to the new source. -/
theorem smallCrepant (hπ : ProjectiveOver π) (K B : Divisor X) (h : KltPair K B)
    (a : Modification Y X) (hy : IsNormal Y.S) (hf : QFactorial Y) (hs : Small a) :
    ∃ L G, KltPair L G ∧ PushesTo a L K ∧ PushesTo a G B ∧ PullsTo a (K+B) (L+G) ∧
      (Big π B → Big (a.f ≫ π) G) ∧ (Big π (K+B) → Big (a.f ≫ π) (L+G)) := by
  exact Session5.smallPair hπ h hy hs

-- @proof bridge:pushBig | 261 | hard
/-- A birational contraction of a normal variety sends big real Weil divisors
to big divisors over the same base. -/
theorem bigTransform (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (φ : BirationalContraction π) (D : Divisor X) (G : Divisor φ.Y)
    (hd : Big π D) (ht : TransformsTo φ D G) : Big φ.ρ G := by
  obtain ⟨H, hh, hdH⟩ := hd
  obtain ⟨C, hC, _, hc⟩ := pullbackExists hx φ.normalW φ.a H (Session1.ampleReal hh)
  have hb := (birationalPositivity π hπ hx φ.a φ.normalW H C (Session1.ampleReal hh) hC).1.mp
    (show Big π H from ⟨H, hh, le_rfl⟩)
  rw [φ.overBase] at hb
  obtain ⟨A, ha, _⟩ := Session1.effectiveAmple φ.normal φ.projective
  obtain ⟨L, _, hrL, hL⟩ := pullbackExists φ.normal φ.normalW φ.b A (Session1.realCartier ha.1)
  have hproj : ProjectiveOver (φ.b.f ≫ φ.ρ) := ⟨IsProjectiveMorphism.comp
    φ.b.projective.1 φ.projective.1, by rw [Category.assoc, φ.projective.2, φ.b.projective.2]⟩
  obtain ⟨B, hB, hBC⟩ := hb
  obtain ⟨ε, hε, hu⟩ := ampleOpen _ hproj φ.normalW _ _ hB hrL
  obtain ⟨t, ht', hte⟩ := exists_between hε
  have hb' : Big (φ.b.f ≫ φ.ρ) (C - t • L) := by
    refine ⟨B - t • L, ?_, sub_le_sub hBC le_rfl⟩
    simpa only [neg_smul, ← sub_eq_add_neg] using hu (-t) (by rwa [abs_neg, abs_of_pos ht'])
  obtain ⟨J, hJ, he⟩ := Session5.bigEffective φ.normalW hb'
  obtain ⟨T, hT, htT⟩ := Session5.downDifference φ.b φ.normal φ.normalW (π := φ.ρ) he
  have hbig : Big φ.ρ (t • A + T) := by
    have hlin : RelLinEq φ.ρ (t • A) (t • A + T) :=
      by simpa using (RelLinEq.refl φ.ρ (t • A)).add hT.symm
    have hnum := numericalOfLinear _ φ.projective φ.normal _ _ hlin
    exact bigOfNumerical _ φ.projective φ.normal _ _ hnum
      ⟨_, Session5.scaleAmple (Session1.ampleOfCartier ha) ht', le_rfl⟩
  obtain ⟨M, hm, hle⟩ := hbig
  refine ⟨M, hm, hle.trans (fun Q => ?_)⟩
  obtain ⟨E, he, _⟩ := φ.b.primeOver φ.normal Q
  let P : Prime X := ⟨_, φ.noExtraction E (by rw [he, Q.property])⟩
  rw [Finsupp.add_apply, ← htT Q E he, Finsupp.sub_apply, Finsupp.sub_apply,
    Finsupp.smul_apply, Finsupp.smul_apply, hL Q E he, hc P E rfl, ht E P Q rfl he]
  simp only [smul_eq_mul]
  linarith [show H P ≤ D P from hdH P, show 0 ≤ J E from hJ E]

-- @proof bridge:cancel | 251 | hard
/-- If a larger klt boundary gives a positive multiple of the original adjoint
up to relative real linear equivalence, its strict model works for the smaller
boundary too, including semiampleness when present. -/
theorem cancelPerturbation (hπ : ProjectiveOver π) (K B G : Divisor X)
    (hb : KltPair K B) (hg : KltPair K G) (hle : B ≤ G)
    (c : ℝ) (hc : 0 < c) (he : RelLinEq π (K+G) (c • (K+B)))
    (φ : BirationalContraction π) (hm : LogTerminalModel φ K G) :
    LogTerminalModel φ K B ∧ (GoodModel φ K G → GoodModel φ K B) := by
  obtain ⟨hb', hs⟩ := Session5.cancelModel hb hle hc he φ hm
  refine ⟨hb', ?_⟩
  rintro ⟨_, D, hd, hsemi⟩
  exact ⟨hb', hs D hd hsemi⟩

-- @proof bridge:forgetSmall | 252 | hard
/-- A good model of the crepant transform under a small factorialization gives
a good model of the original pair and extracts no divisor. -/
theorem forgetSmall (hπ : ProjectiveOver π) (K B : Divisor X)
    (h : KltPair K B) (a : Modification Y X) (ha : Small a)
    (L G : Divisor Y) (hy : KltPair L G) (hl : PushesTo a L K) (hg : PushesTo a G B)
    (φ : BirationalContraction (a.f ≫ π)) (hm : GoodModel φ L G) :
    ∃ ψ : BirationalContraction π, GoodModel ψ K B := by
  obtain ⟨hm, D, hd, hs⟩ := hm
  have hp : PushesTo a (L+G) (K+B) := by
    intro P E he
    rw [Finsupp.add_apply, Finsupp.add_apply, hl P E he, hg P E he]
  exact ⟨Session5.forget a ha φ, Session5.forgetModel ha φ h hy hl hg hm,
    D, Session5.forgetTransform ha φ hp hd, hs⟩

-- @supports bridge:vertices
-- @proof bridge:box | 268 | hard
/-- Retain a rational ample part and enclose the effective remainder in a
finite rational klt polytope on which bigness persists when required. -/
theorem rationalBox {p : ℕ} [CharP k p] (hp : p.Prime) (hr : InRange p X)
    (hπ : ProjectiveOver π) (hf : QFactorial X) (K B : Divisor X)
    (hk : KltPair K B) (hb : Big π B) :
    ∃ (A G : Divisor X) (F : Finset (Divisor X)), QCartier A ∧ Ample π A ∧
      RelLinEq π B (A+G) ∧ G ∈ convexHull ℝ (F : Set (Divisor X)) ∧
      (∀ E ∈ F, RationalDiv E) ∧ ∀ E ∈ convexHull ℝ (F : Set (Divisor X)),
        KltPair K E ∧ (Big π (K+B) → Big π (K+A+E)) := by
  obtain ⟨H, hh, hq, hle⟩ := Session5.reserveAmple hb hk.2.1
  have hc := realCartierOfFactorial hf
  obtain ⟨ε, hε, hsmall⟩ := kltSmallAddition hp K B (B-H) hk (hc _) (sub_nonneg.mpr hle)
  obtain ⟨t, ht, hte⟩ := exists_rat_btwn (lt_min one_pos hε)
  have ht' := (lt_min_iff.mp hte)
  let A := (t : ℝ) • H
  let G := B - A
  have hr : RationalDiv A := by
    intro P
    obtain ⟨q, he⟩ := hq P
    exact ⟨t*q, by simp only [A, Finsupp.smul_apply, smul_eq_mul, he, Rat.cast_mul]⟩
  have hg : 0 ≤ G := by
    apply sub_nonneg.mpr
    exact (smul_le_smul_of_nonneg_left hle ht.le).trans
      (by simpa using smul_le_smul_of_nonneg_right ht'.1.le hk.2.1)
  have hgk : KltPair K G := by
    apply Session5.kltDown hf (hsmall t ht.le ht'.2.le) hg
    rw [smul_sub, ← add_sub_assoc]
    exact sub_le_sub (le_add_of_nonneg_right (smul_nonneg ht.le hk.2.1)) le_rfl
  obtain ⟨η, hη, hmore⟩ := kltSmallAddition hp K G G hgk (hc _) hg
  have htotal : K + A + G = K + B := by simp [G, add_assoc]
  have hchoose : ∃ δ : ℝ, 0 < δ ∧ δ ≤ min η 1 ∧
      (Big π (K+B) → Big π (K+B - δ • G)) := by
    by_cases had : Big π (K+B)
    · obtain ⟨D, hd, hleD⟩ := had
      obtain ⟨s, hs, hs'⟩ := ampleOpen π hπ hk.1.1 D G hd (hc _)
      obtain ⟨δ, hδ, hu⟩ := exists_between (lt_min (lt_min hη one_pos) hs)
      refine ⟨δ, hδ, (lt_min_iff.mp hu).1.le, fun _ =>
        ⟨D - δ • G, ?_, sub_le_sub hleD le_rfl⟩⟩
      simpa only [neg_smul, ← sub_eq_add_neg] using
        hs' (-δ) (by rw [abs_neg, abs_of_pos hδ]; exact (lt_min_iff.mp hu).2)
    exact ⟨min η 1, lt_min hη one_pos, le_rfl, fun h => False.elim (had h)⟩
  obtain ⟨δ, hδ, hleδ, hb'⟩ := hchoose
  obtain ⟨F, hF, hrat, hi⟩ := Session5.boxHull hg δ hδ
  refine ⟨A, G, F, Session5.qcOfRat hf hr, Session5.scaleAmple hh ht,
    ⟨0, 0, 0, fun i => Fin.elim0 i, by simp [G]⟩, hF, hrat, fun E he => ?_⟩
  obtain ⟨hl, hu⟩ := hi E he
  have he0 : 0 ≤ E := by
    refine le_trans (sub_nonneg.mpr ?_) hl
    simpa using smul_le_smul_of_nonneg_right (le_min_iff.mp hleδ).2 hg
  refine ⟨Session5.kltDown hf (hmore δ hδ.le (le_min_iff.mp hleδ).1) he0 hu, fun h => ?_⟩
  obtain ⟨D, hd, hd'⟩ := hb' h
  rw [← htotal, add_sub_assoc] at hd'
  exact ⟨D, hd, hd'.trans (add_le_add le_rfl hl)⟩

-- @supports bridge:finiteTest
-- @proof bridge:negativeVertex | 277 | hard
/-- A ray negative somewhere on the shifted polytope is negative at a
vertex, so the length estimate supplies a curve of bounded ample degree. -/
theorem negativeVertex (n : ℕ) (hd : topologicalKrullDim X.S = n) (hπ : ProjectiveOver π)
    (hlen : LengthIn k n) (hf : QFactorial X) (K A : Divisor X) (ha : Ample π A)
    (F : Finset (Divisor X)) (h : ∀ E ∈ F, KltPair K E)
    (G : Divisor X) (hg : G ∈ convexHull ℝ (F : Set (Divisor X)))
    (α : CurveClass X) (he : Extremal π α) (hn : α (K+A+G) < 0) :
    ∃ C : Curve X, C.Vertical π ∧ OnRay α C.cls ∧ degree C A < 2*n ∧
      degree C (K+A+G) < 0 := by
  obtain ⟨E₀, he₀⟩ := convexHull_nonempty_iff.mp ⟨G, hg⟩
  have hx := (h E₀ he₀).1.1
  have hc := realCartierOfFactorial hf
  have hadd (D E : Divisor X) : α (D+E) = α D + α E := by
    simpa using Session1.cone_linear hx (hc D) (hc E) 1 he.1
  have hsm (t : ℝ) (D : Divisor X) : α (t • D) = t * α D := by
    have hz : α 0 = 0 := by simpa using (hadd 0 0).symm
    simpa [hz] using Session1.cone_linear hx (hc 0) (hc D) t he.1
  have hex : ∃ E ∈ F, α (K+A+E) < 0 := by
    by_contra! hh
    have hconv : Convex ℝ {E | 0 ≤ α (K+A+E)} := by
      intro D hD E hE a b ha hb hab
      change 0 ≤ α (K+A+(a • D + b • E))
      have h' := add_nonneg (mul_nonneg ha (show 0 ≤ α (K+A+D) from hD))
        (mul_nonneg hb (show 0 ≤ α (K+A+E) from hE))
      rw [hadd (K+A), hadd (K+A)] at h'
      rw [hadd (K+A), hadd (a • D), hsm, hsm]
      linarith [congrArg (fun t => t * α (K+A)) hab]
    exact hn.not_ge (convexHull_min (fun E hE => hh E hE) hconv hg)
  obtain ⟨E, hE, hneg⟩ := hex
  have hpos := (ampleConeCriterion π hπ hx A (hc A)).mp ha α he.1 he.2.1
  rw [add_right_comm, hadd (K+E)] at hneg
  obtain ⟨C, hv, hr, hlt, hle⟩ := hlen π hπ hd hf K E (h E hE) α he (by linarith)
  have ht (D : Divisor X) (hD : α D < 0) : degree C D < 0 := by
    obtain ⟨t, ht, heq⟩ := hr
    have ht0 : t ≠ 0 := by
      intro h0
      have hval := congrFun heq (K+E)
      simp [Curve.cls, hc, h0] at hval
      linarith
    have heval := congrFun heq D
    simpa [Curve.cls, hc] using
      (show C.cls D < 0 from heval.trans_lt (mul_neg_of_pos_of_neg (lt_of_le_of_ne ht ht0.symm) hD))
  refine ⟨C, hv, hr, ?_, ht _ hn⟩
  have hce := ht (K+E+A) (by rwa [hadd (K+E)])
  have heq : degree C (K+E+A) = degree C (K+E) + degree C A := by
    simpa using linearDegree hx C (K+E) A 1 (hc _) (hc _)
  linarith

/-- Maximize minus the test degree on the compact Cartier slice. A point
extreme in this exposed face gives an extremal ray of the cone. -/
private theorem negativeRayOfCurve (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (H D : Divisor X) (ha : AmpleCartier π H) (hd : RCartier D)
    (C : Curve X) (hv : C.Vertical π) (hn : degree C D < 0) :
    ∃ α, Extremal π α ∧ α D < 0 := by
  obtain ⟨hc, hp⟩ := compactBase hx π hπ H ha
  let S := {α ∈ Cone π | α H = 1}
  have hh (α : CurveClass X) (h : α ∈ Cone π) (h0 : α ≠ 0) :
      (α H)⁻¹ • α ∈ S :=
    ⟨Session1.cone_scale h (inv_pos.mpr (hp α h h0)).le, inv_mul_cancel₀ (hp α h h0).ne'⟩
  have hm := Session1.curve_mem hv
  have hn' : C.cls D < 0 := by simpa [Curve.cls, hd] using hn
  have h0 : C.cls ≠ 0 := by intro h; simp [h] at hn'
  have hC := hh _ hm h0
  let l : CurveClass X →L[ℝ] ℝ := -(ContinuousLinearMap.proj D)
  have hl : IsExposed ℝ S {y ∈ S | ∀ z ∈ S, l z ≤ l y} := fun _ => ⟨l, rfl⟩
  obtain ⟨z, hz, hz'⟩ := hc.exists_isMaxOn ⟨_, hC⟩ l.continuous.continuousOn
  obtain ⟨α, hα⟩ := (hl.isCompact hc).extremePoints_nonempty ⟨z, hz, hz'⟩
  obtain ⟨⟨hαc, hαH⟩, he⟩ := mem_extremePoints.mp
    (hl.isExtreme.extremePoints_subset_extremePoints hα)
  refine ⟨α, ⟨hαc, by intro h; simp [h] at hαH, ?_⟩, ?_⟩
  · intro β hβ γ hγ heq
    by_cases hβ0 : β = 0
    · rw [hβ0, zero_add] at heq
      exact ⟨⟨0, le_rfl, by simp [hβ0]⟩, ⟨1, zero_le_one, by simp [heq]⟩⟩
    by_cases hγ0 : γ = 0
    · rw [hγ0, add_zero] at heq
      exact ⟨⟨1, zero_le_one, by simp [heq]⟩, ⟨0, le_rfl, by simp [hγ0]⟩⟩
    have hb := hp _ hβ hβ0
    have hg := hp _ hγ hγ0
    have hsum : β H + γ H = 1 := (congrFun heq H).symm.trans hαH
    obtain ⟨eb, eg⟩ := he _ (hh _ hβ hβ0) _ (hh _ hγ hγ0)
      ⟨β H, γ H, hb, hg, hsum, by rw [smul_inv_smul₀ hb.ne', smul_inv_smul₀ hg.ne', ← heq]⟩
    exact ⟨⟨_, hb.le, by rw [← eb, smul_inv_smul₀ hb.ne']⟩,
      ⟨_, hg.le, by rw [← eg, smul_inv_smul₀ hg.ne']⟩⟩
  · have hle : -((C.cls H)⁻¹ * C.cls D) ≤ -α D := hα.1.2 _ hC
    exact (neg_le_neg_iff.mp hle).trans_lt (mul_neg_of_pos_of_neg
      (inv_pos.mpr (hp _ hm h0)) hn')

-- @supports bridge:vertices
-- @proof bridge:finiteTest | 281 | hard
/-- One finite collection of vertical curves tests nefness at every
point of the shifted polytope. -/
theorem finiteNefTest (n : ℕ) (hd : topologicalKrullDim X.S = n) (hπ : ProjectiveOver π)
    (hlen : LengthIn k n) (hf : QFactorial X) (K A : Divisor X) (ha : Ample π A)
    (F : Finset (Divisor X)) (h : ∀ E ∈ F, KltPair K E) :
    ∃ S : Finset (Curve X), (∀ C ∈ S, C.Vertical π ∧ degree C A < 2*n) ∧
      ∀ G ∈ convexHull ℝ (F : Set (Divisor X)),
        Nef π (K+A+G) ↔ ∀ C ∈ S, 0 ≤ degree C (K+A+G) := by
  by_cases hF : (F : Set (Divisor X)).Nonempty
  · obtain ⟨E, hE⟩ := hF
    have hx := (h E hE).1.1
    have hc := realCartierOfFactorial hf
    let T := {α | ∃ C : Curve X, C.Vertical π ∧ α = C.cls ∧ degree C A < 2*n}
    have hfin : T.Finite := by
      refine (boundedCurveClasses π hπ hx A ha (2*n)).subset ?_
      rintro α ⟨C, hv, he, hl⟩
      exact ⟨C, hv, he, hl.le⟩
    have : Fintype T := hfin.fintype
    choose C hv he hl using (fun α : T => α.property)
    refine ⟨Finset.univ.image C, ?_, fun G hg => ⟨?_, ?_⟩⟩
    · intro D hD
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hD
      exact ⟨hv a, hl a⟩
    · intro hn D hD
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hD
      exact (nefCurveCriterion π hπ hx _ (hc _)).mp hn _ (hv a)
    · intro htest
      apply (nefCurveCriterion π hπ hx _ (hc _)).mpr
      intro D hdv
      by_contra! hn
      obtain ⟨_, _, H, hH, _⟩ := id ha
      obtain ⟨α, hα, hneg⟩ := negativeRayOfCurve hπ hx (H 0) _ (hH 0).2 (hc _) D hdv hn
      obtain ⟨B, hb, _, hbound, hbad⟩ := negativeVertex n hd hπ hlen hf K A ha F h G hg α hα hneg
      let b : T := ⟨B.cls, B, hb, rfl, hbound⟩
      have ht := htest (C b) (Finset.mem_image_of_mem C (Finset.mem_univ b))
      have eq : B.cls (K+A+G) = (C b).cls (K+A+G) := congrFun (he b) _
      simp [Curve.cls, hc] at eq
      exact hbad.not_ge (eq.symm ▸ ht)
  · have h0 := Set.not_nonempty_iff_eq_empty.mp hF
    exact ⟨∅, by simp, by simp [h0]⟩

omit alg in
-- @supports bridge:vertices
-- @proof bridge:rationalSlice | 282 | hard
/-- A point of the probability simplex satisfying finitely many rational
linear inequalities is a convex combination of rational feasible points. -/
theorem rationalSlice {n m : ℕ} (A : Fin m → Fin n → ℚ) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (ha : ∀ j, 0 ≤ ∑ i, (A j i : ℝ)*x i) :
    x ∈ convexHull ℝ {y : Fin n → ℝ | ∃ q : Fin n → ℚ, (∀ i, y i = q i) ∧
      (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ ∀ j, 0 ≤ ∑ i, A j i*q i} := by
  let y (j : Fin m) : ℝ := ∑ i, (A j i : ℝ) * x i
  let S := Finset.univ.image x ∪ Finset.univ.image y
  apply Session5.rationalHull x S
  intro f hf hpos hr
  choose q hq using hr
  have hn (a : ℝ) (ha : a ∈ S) (ha' : 0 ≤ a) : 0 ≤ f a := by
    rcases ha'.eq_or_lt with h0 | hp
    · rw [← h0, map_zero]
    exact (hpos a ha hp).le
  refine ⟨q, hq, fun i => ?_, ?_, fun j => ?_⟩
  · have hi := hn _ (Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i))) (hx i)
    rw [hq] at hi
    exact_mod_cast hi
  · have he := congrArg f hs
    rw [map_sum, hf] at he
    simp only [hq] at he
    exact_mod_cast he
  · have he := hn _ (Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ j))) (ha j)
    simp only [y, map_sum, Session5.linear_rat_mul, hq] at he
    exact_mod_cast he

-- @supports bridge:stein
-- @proof bridge:joint | 285 | research
/-- Take the Stein factor of the joint maps of the generated multiples.
Their pullbacks on the intermediate base have ample positive weighted sum. -/
theorem jointGenerated (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (r : ℕ) (A : Fin r → Divisor X) (ha : ∀ i, SemiampleQ π (A i)) :
    ∃ (Z : Variety k) (g : X.S ⟶ Z.S) (q : Z.S ⟶ U.S) (L : Fin r → Divisor Z),
      Contraction g ∧ ProjectiveOver q ∧ g ≫ q = π ∧
      (∀ i, QCartier (L i) ∧ Restricts g (L i) (A i)) ∧
      ∀ c : Fin r → ℝ, (∀ i, 0 < c i) → Ample q (∑ i, c i • L i) := by
  exact Session5.semiampleStein hπ hx A ha

-- @supports bridge:stein
-- @proof bridge:denominators | 291 | hard
/-- Rationalize positive weights and clear the common denominators,
absorbing the base twist in an ample Cartier divisor on the Stein target. -/
theorem clearOnJoint {Z : Variety k} (hx : IsNormal X.S)
    (g : X.S ⟶ Z.S) (q : Z.S ⟶ U.S) (hg : Contraction g)
    (hq : ProjectiveOver q) (hc : g ≫ q = π) (r : ℕ)
    (L : Fin r → Divisor Z) (A : Fin r → Divisor X) (D : Divisor X)
    (hl : ∀ i, QCartier (L i) ∧ QCartier (A i) ∧ Restricts g (L i) (A i))
    (ha : ∀ c : Fin r → ℝ, (∀ i, 0 < c i) → Ample q (∑ i, c i • L i))
    (hd : QCartier D) (c : Fin r → ℝ) (hp : ∀ i, 0 < c i)
    (he : RelLinEq π D (∑ i, c i • A i)) :
    ∃ (m : ℕ) (H : Divisor Z), 0 < m ∧ AmpleCartier q H ∧ RestrictsCartier g H (m • D) := by
  have hres := Session5.restrictWeighted Finset.univ (fun i => (hl i).2.2) c
  rw [← hc] at he
  exact Session5.jointMultiple hg hq hres (ha c hp) hd he

-- @proof bridge:vertices | 266 | research
/-- A nef klt adjoint with big boundary on a factorial model is a positive sum
of nef rational divisors with ample differences from rational klt adjoints,
up to relative real linear equivalence. Bigness can be kept at every vertex. -/
theorem nefVertices (n : ℕ) (hd : topologicalKrullDim X.S = n) (hπ : ProjectiveOver π)
    {p : ℕ} [CharP k p] (hp : p.Prime) (hr : InRange p X) (hlen : LengthIn k n)
    (hf : QFactorial X) (K B : Divisor X) (h : KltPair K B) (hb : Big π B)
    (hn : Nef π (K+B)) :
    ∃ (r : ℕ) (w : Fin (r+1) → ℝ) (L G : Fin (r+1) → Divisor X),
      RelLinEq π (K+B) (∑ i, w i • L i) ∧
      ∀ i, 0 < w i ∧ KltPair K (G i) ∧ RationalDiv (G i) ∧ QCartier (L i) ∧
        Nef π (L i) ∧ Ample π (L i - (K+G i)) ∧ (Big π (K+B) → Big π (L i)) := by
  obtain ⟨A, R, F, hq, ha, he, hR, hrF, hF⟩ := rationalBox hp hr hπ hf K B h hb
  have hx := h.1.1
  have hc := realCartierOfFactorial hf
  have he' : RelLinEq π (K+B) (K+A+R) := by
    obtain ⟨m, c, D, ht, heq⟩ := he
    exact ⟨m, c, D, ht, by rwa [add_assoc K A, add_sub_add_left_eq_sub]⟩
  obtain ⟨S, hs, htest⟩ := finiteNefTest n hd hπ hlen hf K A ha F
    (fun D hD => (hF D (subset_convexHull ℝ _ hD)).1)
  have hsR (C) (hC : C ∈ S) : 0 ≤ degree C (K+A+R) := by
    have hv := (hs C hC).1
    rw [← Session1.degree_eq hx (hc _) (hc _) (numericalOfLinear π hπ hx _ _ he') hv]
    exact (nefCurveCriterion π hπ hx _ (hc _)).mp hn C hv
  have hrat := Session5.ratAdd (Session5.ratOfCanonical h.1.2.1) (Session5.ratOfQC hq)
  obtain ⟨r, w, G, hw, hw1, hg, hsum⟩ :=
    Session5.positiveCombination (Session5.testedHull hx hf (K+A) hrat F hrF hR S hsR)
  refine ⟨r, w, fun i => K+A+G i, G, ?_, fun i => ?_⟩
  · simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw1, one_smul, hsum]
    exact he'
  · obtain ⟨hi, hiq, hit⟩ := hg i
    obtain ⟨hki, hbi⟩ := hF _ hi
    exact ⟨hw i, hki, hiq, Session5.qcOfRat hf (Session5.ratAdd hrat hiq),
      (htest _ hi).mpr hit, by rwa [add_sub_add_right_eq_sub, add_sub_cancel_left], hbi⟩

-- @proof bridge:stein | 282 | research
/-- A semiample real divisor comes from an ample real divisor on the joint
Stein contraction. For a rational Cartier divisor one multiple is the pullback
of an ample Cartier divisor up to linear equivalence. -/
theorem jointContraction (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (D : Divisor X) (hs : Semiample π D) :
    ∃ (Z : Variety k) (g : X.S ⟶ Z.S) (q : Z.S ⟶ U.S),
      Contraction g ∧ ProjectiveOver q ∧ g ≫ q = π ∧
      (∃ A G, Ample q A ∧ Restricts g A G ∧ RelLinEq π D G) ∧
      (QCartier D → ∃ (r : ℕ) (L : Divisor Z), 0 < r ∧ AmpleCartier q L ∧
        RestrictsCartier g L (r • D)) := by
  obtain ⟨r, c, A, hc, he⟩ := hs
  obtain ⟨Z, g, q, L, hg, hq, hcomp, hl, ha⟩ :=
    jointGenerated hπ hx r A (fun i => (hc i).2)
  have hp := fun i => (hc i).1
  have hr (s : Finset (Fin r)) : Restricts g (∑ i ∈ s, c i • L i) (∑ i ∈ s, c i • A i) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨0, 0, 0, 0, fun i => Fin.elim0 i, by simp, by simp⟩
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm, add_comm (c i • A i)]
      exact Session1.restrictLinear ih (hl i).2 (c i)
  refine ⟨Z, g, q, hg, hq, hcomp, ⟨_, _, ha c hp, hr _, he⟩, fun hd =>
    clearOnJoint hx g q hg hq hcomp r L A D (fun i => ⟨(hl i).1, ?_, (hl i).2⟩) ha hd c hp he⟩
  obtain ⟨m, hm, hgen⟩ := (hc i).2
  exact ⟨m, hm, hgen.1⟩

omit alg in
-- @proof bridge:rational | 287 | hard
/-- Positive real weights in a finite rational system of coefficient equations
can be replaced by positive rational weights. -/
theorem rationalWeights (m n : ℕ) (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (he : ∀ i, ∑ j, A i j * w j = (b i : ℝ)) :
    ∃ v : Fin n → ℚ, (∀ i, 0 < v i) ∧ ∀ i, ∑ j, A i j * v j = b i := by
  let P := {v : Fin n → ℝ | ∃ q : Fin n → ℚ, (∀ j, v j = q j) ∧
    (∀ j, 0 < q j) ∧ ∀ i, ∑ j, A i j * q j = b i}
  have hmem : w ∈ convexHull ℝ P := by
    apply Session5.rationalHull w (Finset.univ.image w)
    intro f hf hpos hr
    choose q hq using hr
    refine ⟨q, hq, fun j => ?_, fun i => ?_⟩
    · have hj := hpos _ (Finset.mem_image_of_mem w (Finset.mem_univ j)) (hw j)
      rw [hq] at hj
      exact_mod_cast hj
    · have hi := congrArg f (he i)
      simp only [map_sum, Session5.linear_rat_mul, Session5.linear_rat f hf, hq] at hi
      exact_mod_cast hi
  obtain ⟨_, q, _, hq⟩ := convexHull_nonempty_iff.mp ⟨w, hmem⟩
  exact ⟨q, hq⟩

-- @proof bridge:clear | 289 | hard
/-- A rational Cartier divisor semiample as a real divisor has a relatively
generated positive integral multiple. -/
theorem clearSemiample (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (D : Divisor X) (hr : QCartier D) (hs : Semiample π D) : SemiampleQ π D := by
  obtain ⟨m, _, n, c, R, hm, hc, ht, he⟩ := NV.existsFreeFamily hx hr
    (le_refl (0 : Divisor X)) (by simpa using hs) 1 one_pos
  have hex : ∃ i, 0 < c i := by
    by_contra! hn
    have hz := Finset.sum_eq_zero (s := Finset.univ) (f := c)
      (fun i _ => le_antisymm (hn i) (ht i).1)
    exact one_ne_zero (hc.symm.trans hz)
  obtain ⟨i, hi⟩ := hex
  have hzero : R i = 0 := by
    apply le_antisymm _ (ht i).2.1
    intro P
    have hle : c i * R i P ≤ ∑ j, c j * R j P :=
      Finset.single_le_sum (f := fun j => c j * R j P)
        (fun j _ => mul_nonneg (ht j).1 ((ht j).2.1 P)) (Finset.mem_univ i)
    have eq := congrArg (fun A : Divisor X => A P) he
    simp only [smul_zero, Finsupp.zero_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      smul_eq_mul] at eq
    exact nonpos_of_mul_nonpos_right (hle.trans_eq eq.symm) hi
  exact ⟨m, hm, by simpa only [hzero, sub_zero] using (ht i).2.2.2⟩

-- @proof bridge:canonical | 294 | hard
/-- The contraction of a big semiample adjoint on a good model is birational
and supplies the log canonical model over the original base. -/
theorem canonicalFromGood (hπ : ProjectiveOver π) (K B : Divisor X) (h : KltPair K B)
    (hb : Big π (K+B)) (φ : BirationalContraction π) (hm : GoodModel φ K B) :
    ∃ ψ : BirationalContraction π, LogCanonicalModel ψ (K+B) := by
  obtain ⟨⟨_,L,G,_,hL,hG,_,_,hn,_⟩,D,ht,hs⟩ := hm
  have hlg : TransformsTo φ (K+B) (L+G) := by
    intro E P Q he hq
    rw [Finsupp.add_apply,Finsupp.add_apply,hL E P Q he hq,hG E P Q he hq]
  have heq := (transformUnique h.1.1 φ (K+B)).unique ht hlg
  subst D
  have hd := bigTransform hπ h.1.1 φ _ _ hb hlg
  obtain ⟨Z,g,q,hg,hq,hc,⟨A,F,ha,hf,he⟩,_⟩ := jointContraction φ.projective φ.normal _ hs
  rw [← hc] at he hd
  obtain ⟨H,hH,hr⟩ := Session5.adjustRestriction hg hq ha hf he
  have hbir := Session5.bigRestrictionBirational φ.normal hg q hr hd
  obtain ⟨a,rfl⟩ := Resolution.modification_of_birational (T := φ.Y) (X := Z) g hg.1 hbir
  exact Session5.canonicalTarget φ a hg.2.1 hq hc hn.1 hH hr

-- @proof round:compare | 312 | hard
/-- Under a nonpositive birational contraction every rounded degree on every
base open is preserved by the common function field identification. -/
theorem roundedComparison (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (φ : BirationalContraction π) (D : Divisor X) (G : Divisor φ.Y)
    (hd : QCartier D) (hg : QCartier G) (hn : NonPositive φ D G) :
    SameAlgebra φ D G := by
  exact Residues.compareSections hx φ D G hn

omit alg in
-- @supports round:serre
-- @proof round:shift | 320 | standard
/-- Moving by a Cartier period commutes with round-down even for
negative rational coefficients. -/
theorem integralShift (D : Divisor X) (r : ℕ) (h : IntegralDiv (r • D))
    (a j : ℕ) (P : Prime X) :
    ⌊((a*r+j : ℕ) : ℝ)*D P⌋ = (a : ℤ)*⌊(r : ℝ)*D P⌋ + ⌊(j : ℝ)*D P⌋ := by
  obtain ⟨z, hz⟩ := h P
  rw [Finsupp.smul_apply, nsmul_eq_mul] at hz
  rw [Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc, hz, Int.floor_intCast,
    ← Int.cast_natCast a, ← Int.cast_mul, Int.floor_intCast_add]

-- @supports round:serre round:veronese
-- @proof round:fixedDegree | 322 | hard
/-- In one fixed degree the rounded divisorial sheaf has finitely many
section generators over each affine base open. -/
theorem finiteFixedDegree (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (D : Divisor X) (m : ℕ) (V : U.S.affineOpens) [Nonempty (π ⁻¹ᵁ V.1)] :
    ∃ (n : ℕ) (G : Fin n → X.F), (∀ i, IsSection D (π ⁻¹ᵁ V.1) m (G i)) ∧
      ∀ f : X.F, IsSection D (π ⁻¹ᵁ V.1) m f → ∃ a : Fin n → Γ(U.S, V.1),
        f = ∑ i, X.S.germToFunctionField (π ⁻¹ᵁ V.1) (π.app V.1 (a i)) * G i := by
  exact (Residues.generation hπ hx V (Residues.frameZero D _) m).1

-- @supports round:serre round:veronese
-- @proof round:multiply | 324 | research
/-- Surjectivity of multiplication in each sufficiently large residue
degree, by a finite normalization bound for the graded module. -/
theorem eventualMultiplication (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (D : Divisor X) (r : ℕ) (hr : 0 < r) (h : Generated π (r • D))
    (V : U.S.affineOpens) [Nonempty (π ⁻¹ᵁ V.1)] (j : Fin r) :
    ∃ N : ℕ, ∀ a ≥ N, ∀ s : X.F, IsSection D (π ⁻¹ᵁ V.1) ((a+1)*r+j.val) s →
      ∃ (n : ℕ) (f g : Fin n → X.F),
        (∀ i, IsSection D (π ⁻¹ᵁ V.1) r (f i) ∧ IsSection D (π ⁻¹ᵁ V.1) (a*r+j.val) (g i)) ∧
        s = ∑ i, f i * g i := by
  exact (Residues.generation hπ hx V (Residues.frameOfGenerated h) j.val).2

omit alg in
-- @supports round:assemble
-- @proof round:decompose | 327 | standard
/-- Split a polynomial into its finitely many degree residue classes
without changing the section condition on any coefficient. -/
theorem splitByResidue (D : Divisor X) (r : ℕ) (hr : 0 < r) (V : U.S.Opens)
    (f : Polynomial X.F) (hf : f ∈ SectionAlgebra π D V) :
    ∃ g : Fin r → Polynomial X.F, (∀ j, g j ∈ ResiduePart π D V r j.val) ∧
      f = ∑ j, g j := by
  let g (j : Fin r) := ∑ n ∈ f.support, Polynomial.monomial n
    (if n % r = j.val then f.coeff n else 0)
  have hc (j : Fin r) (m : ℕ) : (g j).coeff m =
      if m % r = j.val then f.coeff m else 0 := by
    simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hm
      simp [Polynomial.notMem_support_iff.mp hm]
  refine ⟨g, fun j => ⟨fun m => ?_, fun m hm => by rw [hc, ite_eq_right hm]⟩, ?_⟩
  · rw [hc]
    split
    · exact hf m
    · exact Or.inl rfl
  · ext m
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (⟨m%r, Nat.mod_lt m hr⟩ : Fin r)]
    · simp [hc]
    · intro j _ hj
      rw [hc, ite_eq_right (fun he => hj (Fin.ext he.symm))]
    · simp

-- @proof round:serre | 320 | research
/-- If the r-th multiple is generated, each degree residue class on an affine
open is a finite module over the r-th Veronese algebra. -/
theorem finiteResidue (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (D : Divisor X) (r : ℕ) (hr : 0 < r) (h : Generated π (r • D))
    (V : U.S.affineOpens) [Nonempty (π ⁻¹ᵁ V.1)] (j : Fin r) :
    ∃ (n : ℕ) (G : Fin n → Polynomial X.F), (∀ i, G i ∈ ResiduePart π D V.1 r j) ∧
      ∀ f ∈ ResiduePart π D V.1 r j, ∃ a : Fin n → Polynomial X.F,
        (∀ i, a i ∈ ResiduePart π D V.1 r 0) ∧ f = ∑ i, a i * G i := by
  exact Residues.finitePart (π := π) (V := V.1) (D := D) hx
    (fun m => finiteFixedDegree hπ hx D m V) j
    (eventualMultiplication hπ hx D r hr h V j)

private theorem finiteOfPeriod (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (D : Divisor X) (r : ℕ) (hr : 0 < r) (h : Generated π (r • D)) :
    FinitelyGeneratedOver π D := by
  intro V hv
  exact Residues.finiteOnOpen (π := π) (V := V.1) (D := D) (r := r) hx
    (fun m => finiteFixedDegree hπ hx D m V)
    (eventualMultiplication hπ hx D r hr h V)
    (splitByResidue (π := π) D r hr V.1)

-- @proof round:veronese | 325 | research
/-- The section algebra of a relatively generated Cartier divisor on a normal
projective source is finitely generated over the base. -/
theorem generatedAlgebra (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (D : Divisor X) (h : Generated π D) : FinitelyGeneratedOver π D := by
  exact finiteOfPeriod hπ hx D 1 Nat.one_pos (by simpa using h)

-- @proof round:assemble | 327 | hard
/-- A semiample rational Cartier divisor has finitely generated full rounded
algebra, by combining finitely many residue modules and the Veronese. -/
theorem semiampleAlgebra (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (D : Divisor X) (h : SemiampleQ π D) : FinitelyGeneratedOver π D := by
  obtain ⟨r, hr, hg⟩ := h
  exact finiteOfPeriod hπ hx D r hr hg

-- @proof lem:round | 305 | hard
/-- Under the strict pullback formula with rational Cartier divisors and
semiample target, the two rounded algebras agree, and both are finitely generated. -/
theorem allResidueClasses (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (φ : BirationalContraction π) (D : Divisor X) (G : Divisor φ.Y)
    (hd : QCartier D) (hg : QCartier G) (hn : Negative φ D G)
    (hs : SemiampleQ φ.ρ G) :
    SameAlgebra φ D G ∧ FinitelyGeneratedOver π D ∧ FinitelyGeneratedOver φ.ρ G := by
  have he := roundedComparison hπ hx φ D G hd hg hn.1
  have hf := semiampleAlgebra φ.projective φ.normal G hs
  exact ⟨he, Residues.transport (G := D) φ G he hf, hf⟩

private theorem goodFromFreedom {p n : ℕ} [CharP k p] (hp : p.Prime) (hr : InRange p X)
    (hd : topologicalKrullDim X.S = n) (hπ : ProjectiveOver π)
    (K B : Divisor X) (h : KltPair K B) (hb : Big π B)
    (hlen : LengthIn k n) {bigOnly : Bool} (hfree : FreedomIn k n bigOnly)
    (hbig : bigOnly = true → Big π (K+B))
    (φ : BirationalContraction π) (hm : LogTerminalModel φ K B) : GoodModel φ K B := by
  refine ⟨hm, ?_⟩
  obtain ⟨hf, L, G, hL, htL, htG, hG, hk, _, hn⟩ := hm
  have htr : TransformsTo φ (K+B) (L+G) := by
    intro E P Q ha hb
    rw [Finsupp.add_apply, Finsupp.add_apply, htL E P Q ha hb, htG E P Q ha hb]
  have he : topologicalKrullDim φ.Y.S = topologicalKrullDim X.S :=
    (Session4.dimensionOfModification φ.b).symm.trans (Session4.dimensionOfModification φ.a)
  have hy : InRange p φ.Y := ⟨hr.1, he ▸ hr.2⟩
  have hpair : KltPair L G := ⟨⟨φ.normal, hL, hn.1⟩, hG, hk⟩
  obtain ⟨r, w, D, A, hw, ht⟩ := nefVertices n (he.trans hd) φ.projective hp hy hlen hf L G
    hpair (bigTransform hπ h.1.1 φ B G hb htG) hn
  refine ⟨L+G, htr, r+1, w, D, ?_, hw⟩
  intro i
  obtain ⟨hi, hki, hqi, hdi, hni, hai, hbi⟩ := ht i
  exact ⟨hi, hfree φ.ρ φ.projective (he.trans hd) hf L (A i) (D i) hki hqi hdi hni
    (fun h' => hbi (bigTransform hπ h.1.1 φ _ _ (hbig h') htr)) hai⟩

private theorem finiteFromGood (hπ : ProjectiveOver π) (K B : Divisor X) (h : KltPair K B)
    (φ : BirationalContraction π) (hm : GoodModel φ K B) (hd : QCartier (K+B)) :
    FinitelyGeneratedOver π (K+B) := by
  obtain ⟨⟨hf, L, G, _, hL, hG, _, _, hn, _⟩, M, ht, hs⟩ := hm
  have htr : TransformsTo φ (K+B) (L+G) := by
    intro E P Q ha hb
    rw [Finsupp.add_apply, Finsupp.add_apply, hL E P Q ha hb, hG E P Q ha hb]
  obtain rfl := (transformUnique h.1.1 φ (K+B)).unique ht htr
  have hq : QCartier (L+G) := by
    apply Session5.qcOfRat hf
    intro Q
    obtain ⟨E, he⟩ := (φ.b.primeOver φ.normal Q).exists
    let P : Prime X := ⟨φ.a.f E.val, φ.noExtraction _ (by rw [he]; exact Q.property)⟩
    rw [htr E P Q rfl he]
    exact Session5.ratOfQC hd P
  exact (allResidueClasses hπ h.1.1 φ _ _ hd hq hn
    (clearSemiample φ.projective φ.normal _ hq hs)).2.1

variable {p : ℕ} [ch : CharP k p] (hp : p.Prime) (hr : InRange p X)
include ch hp hr

-- @proof bridge:perturb | 246 | hard
/-- On a factorial klt pair with big adjoint, enlarge the boundary to a big
klt boundary whose adjoint is a positive multiple of the old one over the base. -/
theorem bigPerturbation (hπ : ProjectiveOver π) (hf : QFactorial X)
    (K B : Divisor X) (h : KltPair K B) (hb : Big π (K+B)) :
    ∃ (G : Divisor X) (t : ℝ), B ≤ G ∧ 0 < t ∧ KltPair K G ∧ Big π G ∧
      RelLinEq π (K+G) ((1+t) • (K+B)) ∧ EffectiveClass π (K+G) := by
  obtain ⟨M, he, hl⟩ := Session5.bigEffective h.1.1 hb
  have hc := realCartierOfFactorial hf M
  have hm := bigOfNumerical π hπ h.1.1 _ _ (numericalOfLinear π hπ h.1.1 _ _ hl) hb
  obtain ⟨t, ht, hk⟩ := kltSmallAddition hp K B M h hc he
  let G := B + t • M
  have heq : RelLinEq π (K+G) ((1+t) • (K+B)) := by
    rw [add_smul, one_smul]
    exact ((RelLinEq.refl π (K+B)).add (hl.symm.smul t)).congrDiff (by
      unfold G
      rw [add_assoc K B (t • M)])
  refine ⟨G, t, le_add_of_nonneg_right (smul_nonneg ht.le he), ht,
    hk t ht.le le_rfl, ?_, heq, (1+t) • M,
    smul_nonneg (add_pos one_pos ht).le he, Session1.realSmul hc _,
    numericalOfLinear π hπ h.1.1 _ _ (heq.trans (hl.smul (1+t)))⟩
  obtain ⟨A, ha, hle⟩ := hm
  exact ⟨t • A, Session5.scaleAmple ha ht, (smul_le_smul_of_nonneg_left hle ht.le).trans
    (le_add_of_nonneg_left h.2.1)⟩

-- @proof thm:bridge | 216 | hard
/-- Small factorialization, numerical nonvanishing, effective models, short
rays and base point freeness imply the two big cases, including the canonical
model for big adjoint and finite generation for rational Cartier adjoint.
For a big adjoint only big base point freeness is needed and nonvanishing drops out. -/
theorem twoBigCases (n : ℕ) (hd : topologicalKrullDim X.S = n) (hπ : ProjectiveOver π)
    (K B : Divisor X) (h : KltPair K B)
    (hb : (Big π B ∧ PseudoEffective π (K+B)) ∨ Big π (K+B))
    (hsmall : SmallFactorializations k n) (hnv : ¬ Big π (K+B) → NonvanishingIn k n)
    (heff : EffectiveModelsIn k n) (hlen : LengthIn k n)
    (hfree : if Big π (K+B) then FreedomIn k n true else FreedomIn k n false) :
    BigConclusions π K B := by
  obtain ⟨Y, a, hy, hf, hs⟩ := hsmall hd K B h
  obtain ⟨L, R, hpair, hL, hR, hcrep, hboundary, hadjoint⟩ := smallCrepant hπ K B h a hy hf hs
  have hY : ProjectiveOver (a.f ≫ π) :=
    ⟨IsProjectiveMorphism.comp a.projective.1 hπ.1,
      by rw [Category.assoc, hπ.2, a.projective.2]⟩
  have he := Session4.dimensionOfModification a
  have hrY : InRange p Y := ⟨hr.1, by rw [he]; exact hr.2⟩
  have hdY := he.trans hd
  have model : ∃ φ : BirationalContraction (a.f ≫ π), GoodModel φ L R := by
    by_cases hbig : Big π (K+B)
    · rw [ite_eq_left hbig] at hfree
      obtain ⟨G, t, hle, ht, hG, hgb, hlin, hec⟩ :=
        bigPerturbation hp hrY hY hf L R hpair (hadjoint hbig)
      obtain ⟨φ, hm⟩ := heff _ hY hdY hf L G hG hgb hec
      have hbG : Big (a.f ≫ π) (L+G) := by
        obtain ⟨A, ha, hl⟩ := hadjoint hbig
        exact ⟨A, ha, hl.trans (add_le_add le_rfl hle)⟩
      have hg := goodFromFreedom hp hrY hdY hY L G hG hgb hlen hfree (fun _ => hbG) φ hm
      exact ⟨φ, (cancelPerturbation hY L R G hpair hG hle _ (add_pos one_pos ht) hlin φ hm).2 hg⟩
    · rw [ite_eq_right hbig] at hfree
      obtain ⟨hbB, heffD⟩ := hb.resolve_right hbig
      have hpse := (birationalPositivity π hπ h.1.1 a hy _ _ h.1.2.2 hcrep).2.mp heffD
      have hec := hnv hbig _ hY hdY hf L R hpair (hboundary hbB) hpse
      obtain ⟨φ, hm⟩ := heff _ hY hdY hf L R hpair (hboundary hbB) hec
      exact ⟨φ, goodFromFreedom hp hrY hdY hY L R hpair (hboundary hbB) hlen hfree
        (fun h => by contradiction) φ hm⟩
  obtain ⟨φ, hm⟩ := model
  obtain ⟨ψ, hg⟩ := forgetSmall hπ K B h a hs L R hpair hL hR φ hm
  exact ⟨⟨ψ, hg⟩, fun hb' => canonicalFromGood hπ K B h hb' ψ hg,
    finiteFromGood hπ K B h ψ hg⟩

end BCHM
end
end

