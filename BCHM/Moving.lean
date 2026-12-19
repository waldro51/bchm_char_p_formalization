module

public import BCHM.Types.Nonvanishing
public import BCHM.Types.NefReduction
import BCHM.Session5.MovConcavity
import BCHM.Session5.MovCut
import BCHM.Session5.MovFibreVolume
import BCHM.Session5.MovChoices
import Mathlib.Topology.NoetherianSpace
import BCHM.Session5.MovRealization
import BCHM.Session5.MovDetect
import BCHM.Session5.ChainConclusion
import BCHM.Session5.NullResolutionCurve
import BCHM.Session5.MovFieldVanishing
public import BCHM.Session5.MovSingle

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

attribute [local instance] Variety.scalars

def UniformSlope (G : Polarized ζ) (z : Z.S) (b : ℝ) : Prop :=
  ∀ C : Curve Z, C.Vertical ζ → Meets C z → ∀ m, pointOrder C z m →
    ∀ d, GraphDegree G C d → b * m < d

def ZeroThrough (G : ℕ → Polarized π) (x : X.S) : Prop :=
  ∃ C : Curve X, Meets C x ∧ NullCurve G C

-- @supports moving:fixedSlope
-- @proof moving:length | 11047 | standard
/-- A curve that violates the proposed nef bound contradicts the previous
wall's Seshadri estimate once the chosen multiplier exceeds η divided by t. -/
theorem impossibleRay (n m k η s t a b p' y : ℝ) (hn : 0 < n) (hm : 0 ≤ m)
    (hη : 0 < η) (hs : 0 < s) (ht : 0 < t) (hk : η/t < k)
    (ha : 0 ≤ a) (hp : 0 < p') (hneg : (m+k)*p' < b/2)
    (hshort : b/2 + (η+m*s)*a - m*p' ≤ 2*n)
    (hlo : 6*n*t/η < y) (hhi : y ≤ p' + (t-s)*a) : False := by
  have hkp : η * p' < k * t * p' :=
    mul_lt_mul_of_pos_right ((div_lt_iff₀ ht).mp hk) hp
  have hcost : k * p' + η * a < 2 * n := by
    linarith [mul_nonneg (mul_nonneg hm hs.le) ha]
  have hyt : η * y ≤ η * (p' + t * a) :=
    mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hs.le ha]) hη.le
  linarith [mul_lt_mul_of_pos_right hcost ht, (div_lt_iff₀ hη).mp hlo, mul_pos hn ht]

-- @supports nv:eq:grow
-- @proof moving:rescale | 10858 | standard
/-- A positive uniform mixed degree and comparison at half the parameter
force the normalized top degrees to diverge as the parameters tend to zero. -/
theorem rescaleVolume (d : ℕ) (t v : ℕ → ℝ) (h : Tendsto t atTop (𝓝 0))
    (hp : ∀ i, 0 < t i) (c : ℝ) (hc : 0 < c)
    (hm : ∀ᶠ i in atTop, (t i/2)^d*c ≤ v i) :
    Tendsto (fun i => v i / (t i)^(d+1)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hsmall : ∀ᶠ i in atTop, b * t i < c / 2 ^ d :=
    (h.const_mul b).eventually (gt_mem_nhds (by rw [mul_zero]; positivity))
  filter_upwards [hm, hsmall] with i hi hbi
  apply (le_div_iff₀ (pow_pos (hp i) _)).2
  calc
    b * t i ^ (d+1) = (b * t i) * t i ^ d := by ring
    _ ≤ c / 2 ^ d * t i ^ d := mul_le_mul_of_nonneg_right hbi.le (pow_pos (hp i) _).le
    _ = (t i / 2) ^ d * c := by rw [div_pow]; ring
    _ ≤ v i := hi

-- @supports nv:separate
-- @proof moving:lower | 11708 | standard
/-- A positive lower bound for the lifted moving degrees survives division by
a fixed cover degree and subtraction of a perturbation tending to zero. -/
theorem lowerOnBase (a b t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0)) (r h : ℝ)
    (hr : 0 < r) (he : ∀ᶠ i in atTop, b i ≤ r*a i + t i*h)
    (hb : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ b i) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ a i := by
  obtain ⟨c, hc, hbc⟩ := hb
  refine ⟨(c/2)/r, by positivity, ?_⟩
  have hsmall : ∀ᶠ i in atTop, t i * h < c/2 :=
    (ht.mul_const h).eventually (gt_mem_nhds (by rw [zero_mul]; positivity))
  filter_upwards [he, hbc, hsmall] with i hi hbi hti
  rw [div_le_iff₀ hr]
  linarith

variable [alg : IsAlgClosed k] [unc : Uncountable k]
include alg unc

-- @supports nv:eq:grow nv:prop:null
-- @proof moving:hilbert | 10821 | research
/-- A null curve through a point outside each prescribed countable exceptional
union spreads to a covering family whose very general member is null for
the entire sequence of graphs. -/
theorem familyOfNullCurves (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (G : ℕ → Polarized π) (h : ¬ VeryGeneral X (fun x => ¬ ZeroThrough G x)) :
    NullFamily G := by
  exact familyOfVeryGeneral hπ G h

-- @supports nv:eq:grow
-- @proof moving:ratios | 10834 | research
/-- On every vertical curve through a very general point the moving degrees
decrease with the parameters and the degrees divided by the parameters increase. -/
theorem degreeMonotonicity (P : LimitProblem π ζ) (S : MovingSequence P) :
    VeryGeneral Z fun z => ∀ C : Curve Z, C.Vertical ζ → Meets C z →
      ∃ d : ℕ → ℝ, (∀ i, GraphDegree (S.G i) C (d i) ∧ 0 ≤ d i) ∧
        Antitone d ∧ Monotone (fun i => d i / S.t i) := by
  have hg := VeryGeneral.forallNat _ fun i => veryGeneralDegree P.base (S.G i)
  have ht := VeryGeneral.forallNat _ fun i => VeryGeneral.forallNat _ fun j =>
    VeryGeneral.forallNat _ fun l => curveSupportingLine S i j l
  apply (hg.inter ht).imp
  rintro z ⟨hg,ht⟩ C hc hm
  choose d hd using fun i => hg i C hm hc
  refine ⟨d,hd,monotoneOfSupportingLines d S.t (fun i => (hd i).2)
    (fun i => (S.T i).pos) S.decreasing.antitone S.tends ?_⟩
  exact fun i j l => ht i j l C hm hc _ _ _ (hd i).1 (hd j).1 (hd l).1

-- @supports nv:eq:grow
-- @proof moving:cut | 10866 | research
/-- If no covering null family exists, then inside each positive-dimensional
vertical integral set through a very general point one graph cuts out a
proper closed subset. The required slope holds for all curves escaping it. -/
theorem cutExceptionalSet (P : LimitProblem π ζ) (S : MovingSequence P)
    (h : ¬ NullFamily S.G) :
    VeryGeneral Z fun z => ∀ (V : Set Z.S), z ∈ V → IsClosed V → IsIrreducible V →
      V ≠ {z} → V ⊆ ζ ⁻¹' {ζ z} → ∀ R : ℝ,
        ∃ (i : ℕ) (F : Set Z.S), IsClosed F ∧ F ⊂ V ∧
          ∀ C : Curve Z, Meets C z → Set.range C.f ⊆ V → ¬ Set.range C.f ⊆ F →
            ∀ m, pointOrder C z m → ∀ d, GraphDegree (S.G i) C d → R*S.t i*m < d := by
  have hz : VeryGeneral Z (fun z => ¬ ZeroThrough S.G z) :=
    Classical.byContradiction fun hn =>
      h (familyOfNullCurves P.base P.contraction.2.1 S.G hn)
  obtain ⟨V,hV,hx⟩ := ((degreeMonotonicity P S).inter hz).inter (MovingJet.chartRegular S)
  refine ⟨V,hV,fun z hz hz' => ?_⟩
  obtain ⟨⟨hm,hn⟩,hr⟩ := hx z hz hz'
  refine MovingJet.cutAtPoint S z hz hr (MovingJet.positiveThrough P.base
    P.contraction.2.1 S.G z hn ?_)
  intro C hc hC
  obtain ⟨d,hd,ha,-⟩ := hm C hc hC
  exact ⟨d,hd,ha⟩

/-- Run the Noetherian induction on closed vertical sets. The two branches in
the reducible case have a common tail, since a curve lands in one of them. -/
private theorem eventually_on_closed_sets {z : Z.S} (hz : IsClosed ({z} : Set Z.S))
    (hζ : ProjectiveOver ζ) (T : ℕ → Curve Z → Prop)
    (cut : ∀ V : Set Z.S, z ∈ V → IsClosed V → IsIrreducible V → V ≠ {z} →
      V ⊆ ζ ⁻¹' {ζ z} → ∃ F : Set Z.S, IsClosed F ∧ F ⊂ V ∧
        ∀ᶠ i in atTop, ∀ C : Curve Z, C.Vertical ζ → Meets C z →
          Set.range C.f ⊆ V → ¬ Set.range C.f ⊆ F → T i C) :
    ∀ᶠ i in atTop, ∀ C : Curve Z, C.Vertical ζ → Meets C z → T i C := by
  have : CompactSpace Z.S := Z.compact
  have : AlgebraicGeometry.IsNoetherian Z.S := {}
  have : IsProper ζ := isProper_of_isProjectiveMorphism ζ hζ.1
  have hz' : IsClosed ({ζ z} : Set U.S) := by
    rw [← Set.image_singleton]
    exact ζ.isClosedMap _ hz
  let R (s : Closeds Z.S) := ∀ᶠ i in atTop, ∀ C : Curve Z,
    C.Vertical ζ → Meets C z → Set.range C.f ⊆ s → T i C
  have h : ∀ s : Closeds Z.S, (s : Set Z.S) ⊆ ζ ⁻¹' {ζ z} → R s := by
    intro s
    apply wellFounded_lt.induction s
    clear s
    intro s ih hv
    by_cases hm : z ∈ s
    · by_cases hsing : (s : Set Z.S) = {z}
      · refine Eventually.of_forall fun i C _ _ hc => ?_
        obtain ⟨x, y, hne⟩ := C.nonconstant
        rw [hsing] at hc
        exact (hne ((show C.f x = z from hc ⟨x, rfl⟩).trans
          (show C.f y = z from hc ⟨y, rfl⟩).symm)).elim
      by_cases hi : IsPreirreducible (s : Set Z.S)
      · obtain ⟨F, hf, hfs, hc⟩ := cut _ hm s.isClosed ⟨⟨z,hm⟩,hi⟩ hsing hv
        have hf' := ih ⟨F, hf⟩ hfs (hfs.1.trans hv)
        filter_upwards [hf', hc] with i h₁ h₂
        intro C hC hCz hCs
        by_cases hCF : Set.range C.f ⊆ F
        · exact h₁ C hC hCz hCF
        exact h₂ C hC hCz hCs hCF
      simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at hi
      obtain ⟨a, b, ha, hb, hab, hna, hnb⟩ := hi
      lift a to Closeds Z.S using ha
      lift b to Closeds Z.S using hb
      have ha' := ih (s ⊓ a) (inf_lt_left.2 hna) (Set.inter_subset_left.trans hv)
      have hb' := ih (s ⊓ b) (inf_lt_left.2 hnb) (Set.inter_subset_left.trans hv)
      filter_upwards [ha', hb'] with i h₁ h₂
      intro C hC hCz hCs
      have hirr : IsPreirreducible (Set.range C.f) := by
        rw [← Set.image_univ]
        exact PreirreducibleSpace.isPreirreducible_univ.image _ C.f.continuous.continuousOn
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hirr _ _
          a.isClosed b.isClosed (hCs.trans hab) with h|h
      · exact h₁ C hC hCz (Set.subset_inter hCs h)
      · exact h₂ C hC hCz (Set.subset_inter hCs h)
    exact Eventually.of_forall fun i C _ hCz hCs => (hm (hCs hCz)).elim
  filter_upwards [h ⟨ζ ⁻¹' {ζ z}, hz'.preimage ζ.continuous⟩ Set.Subset.rfl] with i hi
  intro C hv hm
  apply hi C hv hm
  obtain ⟨y, rfl⟩ := hm
  rintro _ ⟨x, rfl⟩
  exact hv x y

/-- In the absence of a covering family of limiting degree zero, the degree
divided by perturbation size and point multiplicity grows uniformly beyond
every fixed bound for curves through a very general point. -/
theorem lateSlopeGrowth (P : LimitProblem π ζ)
    (S : MovingSequence P) (h : ¬ NullFamily S.G) :
    VeryGeneral Z fun z => ∀ R : ℝ, ∀ᶠ i in atTop,
      ∀ C : Curve Z, C.Vertical ζ → Meets C z → ∀ m, pointOrder C z m →
        ∀ d, GraphDegree (S.G i) C d → R * S.t i * m < d := by
  obtain ⟨A, ha, hboth⟩ := (degreeMonotonicity P S).inter (cutExceptionalSet P S h)
  refine ⟨A, ha, fun z hz hz' R => ?_⟩
  obtain ⟨hmono, hcut⟩ := hboth z hz hz'
  refine eventually_on_closed_sets hz P.base
    (fun j C => ∀ m, pointOrder C z m → ∀ e, GraphDegree (S.G j) C e → R * S.t j * m < e) ?_
  intro V hv hcl hi hne hvert
  obtain ⟨i, F, hf, hfs, hiF⟩ := hcut V hv hcl hi hne hvert R
  refine ⟨F, hf, hfs, ?_⟩
  filter_upwards [eventually_ge_atTop i] with j hj
  intro C hcv hcz hC hn m hm e he
  obtain ⟨d, hd, -, hr⟩ := hmono C hcv hcz
  rw [GraphDegree.unique P.base P.contraction.2.1 he (hd j).1, mul_right_comm]
  apply (lt_div_iff₀ (S.T j).pos).mp
  apply lt_of_lt_of_le _ (hr hj)
  rw [lt_div_iff₀ (S.T i).pos, mul_right_comm]
  exact hiF C hcz hC hn m hm _ (hd i).1


theorem commonSlope (P : LimitProblem π ζ)
    (S : MovingSequence P) (h : ¬ NullFamily S.G)
    (R : ℝ) : ∃ i, VeryGeneral Z fun z => UniformSlope (S.G i) z (R * S.t i) := by
  obtain ⟨i,hi⟩ := uniformChoices P.base S.G
    (fun i m d => R * S.t i * m < d i) ((lateSlopeGrowth P S h).imp (by
      intro z hz
      obtain ⟨i,hi⟩ := (hz R).exists
      exact ⟨i,fun C hv hm m ho d hd => hi C hv hm m ho _ (hd i)⟩))
  refine ⟨i,(hi.inter (degreeMonotonicity P S)).imp ?_⟩
  rintro z ⟨h,h'⟩ C hv hm m ho e he
  obtain ⟨d,hd,-⟩ := h' C hv hm
  rw [GraphDegree.unique P.base P.contraction.2.1 he (hd i).1]
  exact h C hv hm m ho d (fun j => (hd j).1)

-- @supports nv:prop:null
-- @proof moving:field | 11189 | research
/-- The constant field of the null families has a normal projective model
over the base with a Stein graph of smaller target dimension. Its function
field pulls back to exactly the prescribed subfield. -/
theorem realizeField (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (G : ℕ → Polarized π) (h : NullFamily G) (L : IntermediateField k X.F)
    (hl : NR.ChainField G L) :
    ∃ (Q : MapGraph π) (e : Q.Y.F →ₐ[k] X.F),
      Contraction Q.b ∧ topologicalKrullDim Q.Y.S < topologicalKrullDim X.S ∧
      e.fieldRange = L ∧ ∃ a : X.F →ₐ[k] Q.W.F,
        NR.FieldMap Q.a.f a ∧ NR.FieldMap Q.b (a.comp e) := by
  obtain ⟨Q,e,hc,he,hf⟩ := NR.steinRealization hl hπ
  exact ⟨Q,e,hc,hl.dimension hπ h e he,he,hf⟩

def DetectsFamilies (G : ℕ → Polarized π) (Q : MapGraph π) : Prop :=
  VeryGeneral X fun x => ∀ C : Curve X, Meets C x → NullCurve G C → Contracted Q C

-- @supports nv:prop:null
-- @proof moving:detect | 11141 | research
/-- A rational graph whose function field is constant along each incidence
family contracts every null curve through a very general point. -/
theorem contractsNull (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (G : ℕ → Polarized π) (Q : MapGraph π) (e : Q.Y.F →ₐ[k] X.F)
    (a : X.F →ₐ[k] Q.W.F) (ha : NR.FieldMap Q.a.f a) (hb : NR.FieldMap Q.b (a.comp e))
    (hl : NR.ChainField G e.fieldRange) : DetectsFamilies G Q := by
  exact NR.detectAll hπ G Q e a ha hb hl

-- @supports nv:prop:null
-- @proof moving:fibres | 11290 | research
/-- Passing nullity along an incidence chain shows that the constant-field
quotient has asymptotically zero mixed degree on normalized very general
fibres of any resolving model. -/
theorem nullityOnResolution (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (G : ℕ → Polarized π) (h : NullFamily G) (Q : MapGraph π)
    (e : Q.Y.F →ₐ[k] X.F) (a : X.F →ₐ[k] Q.W.F) (ha : NR.FieldMap Q.a.f a)
    (hb : NR.FieldMap Q.b (a.comp e)) (hl : NR.ChainField G e.fieldRange)
    (c : Modification W X) (g : W.S ⟶ Q.Y.S) (hw : IsNormal W.S)
    (hc : Resolves Q c g) : NullOnFibre G c g := by
  obtain ⟨O,hO,hi⟩ := Resolution.iso_generic c
  have hdeg := NullResolution.degrees hπ hx G h Q e a ha hb hl c g hw hc (fun _ => O) (fun _ => hO)
  have hchain := NR.Links.onFibres (Q := Q) (c := c) (g := g) hπ h e a ha hb hl hc
    (NullResolution.projective hπ Q c g hc).2
  refine (hdeg.inter hchain).imp ?_
  rintro y ⟨⟨F,hη,hF⟩,hpair⟩
  let q := F.a.f ≫ F.i ≫ c.f
  have hq := (NullResolution.fibreProjective c F).2
  have hr : FieldJet.Reach (FieldJet.NullImage G hq) := by
    intro R V hR hV
    obtain ⟨B,hB,hb⟩ := Resolution.iso_generic F.a
    let A : F.F.S.Opens := q ⁻¹ᵁ O ⊓ F.a.f ⁻¹ᵁ B
    obtain ⟨w,hw⟩ := Resolution.surjective F.a (genericPoint F.R.S)
    have hA : genericPoint F.F.S ∈ A := ⟨hη 0,
      (genericPoint_specializes w).mem_open (F.a.f ⁻¹ᵁ B).isOpen (show F.a.f w ∈ B from hw.symm ▸ hB)⟩
    obtain ⟨n,x,hx,hx',hC⟩ := hpair F R _ hR (hV.inter (VeryGeneral.ofOpen A ⟨_,hA⟩))
    refine ⟨n,x,hx,fun i => ⟨(hx' i).1,(hx' i).2.1⟩,fun i => ?_⟩
    obtain ⟨C,hN,hC,h₁,h₂⟩ := hC i
    obtain ⟨l,hl,hx,hy⟩ := NullResolution.liftCurve hπ Q c hc F C hC _ _ h₁ h₂
      ⟨O,(hx' i.castSucc).2.2.1,hi⟩ ⟨O,(hx' i.succ).2.2.1,hi⟩
      ⟨B,(hx' i.castSucc).2.2.2,hb⟩ ⟨B,(hx' i.succ).2.2.2,hb⟩
    have hn : ∃ x y, (l ≫ q) x ≠ (l ≫ q) y := hl.symm ▸ C.nonconstant
    let D : Curve F.F := ⟨C.T,C.normal,C.dim,C.proper,l,
      by rw [← hq,← Category.assoc,hl,C.overK],by
        obtain ⟨x,y,hxy⟩ := hn
        exact ⟨x,y,fun h => hxy (congrArg q h)⟩⟩
    have he : FieldJet.imageCurve hq D hn = C := by
      cases C
      simpa only [FieldJet.imageCurve,D,q,Curve.mk.injEq,heq_eq_eq,true_and] using hl
    exact ⟨D,⟨hn,he.symm ▸ hN⟩,hx,hy⟩
  refine ⟨F,fun H hH => ?_⟩
  obtain ⟨d,hm,hd⟩ := hF H hH
  exact ⟨d,FieldJet.vanishing hπ G hq (NullResolution.fibreVertical Q c hc F)
    F.normal F.proper hr hH hm hd,hm⟩

-- @supports nv:lem:moving
-- @proof moving:volume | 11070 | research
/-- A uniform positive lower bound on the Seshadri slopes of all late moving
parts at very general points forces the original base class to be big. -/
theorem bigOfUniformSlope (P : LimitProblem π ζ) (S : MovingSequence P)
    (c : ℝ) (hc : 0 < c) (hs : ∀ᶠ i in atTop, VeryGeneral Z fun z => UniformSlope (S.G i) z c) :
    Big ζ P.M := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  have hu := VeryGeneral.forallNat (fun i => fun z : Z.S =>
    UniformSlope (S.G (N+i)) z c) (fun i => hN _ (Nat.le_add_right _ i))
  refine Specialize.bigOverProjective P.base P.contraction.2.1 P.pseudo.1
    ((hu.inter (MovingJet.upperGood S)).imp ?_)
  rintro z ⟨hz,hz'⟩ hcl W f _ w n hw hp hd hf hζ rfl hc' hη' L hL
  obtain ⟨H,hH⟩ := Session1.restrictCartier_exists P.contraction.2.1 f P.ample.1
  refine MovingJet.bigOnModel S f hf hζ hw hp hd w hc' hη' hcl hz' hL
    (H := H) ⟨1,fun _ => 1,fun _ => P.A,fun _ => H,fun _ => hH,by simp,by simp⟩ c hc ?_
  filter_upwards [eventually_ge_atTop N] with i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  exact hz j

variable {p : ℕ} [ch : CharP k p] (hp : p.Prime) (hr : InRange p X)
include ch hp hr

theorem choosePlace (P : LimitProblem π ζ) (S : MovingSequence P)
    (h : ¬ NullFamily S.G) (hd : topologicalKrullDim U.S < topologicalKrullDim Z.S) :
    ∃ (i : ℕ) (η : ℝ), 0 < η ∧ VeryGeneral (S.T i).C (MovingPlace.Prepared (S.T i) η) := by
  obtain ⟨d,hX⟩ := MovingPlace.positiveDimensions P hd
  obtain ⟨η,hη,hm,hb⟩ := P.margin
  obtain ⟨i,hi⟩ := commonSlope P S h (6*(↑(d+1 : ℕ) : ℝ)/η)
  exact ⟨i,η,hη,MovingPlace.prepare hp hd S hη hm hb hX i hi⟩

-- @supports moving:fixedSlope
-- @proof moving:unique | 10906 | research
/-- At a very general smooth base point, a multiple of the moving class
admits an lc representative after adding the adjusted boundary. There is
exactly one normalized lc place, centred over that point. -/
theorem uniquePlace (P : LimitProblem π ζ) (S : MovingSequence P)
    (h : ¬ NullFamily S.G) (hd : topologicalKrullDim U.S < topologicalKrullDim Z.S)
    (hπ : Function.Surjective π) :
    ∃ (i : ℕ) (m : ℝ), 1 < m ∧ VeryGeneral (S.T i).C fun z =>
      ∃ (K B : Divisor (S.T i).φ.Y) (v : Place (S.T i).φ.Y),
        LC K B ∧ RelLinEq (S.T i).φ.ρ (K+B) (m • (S.T i).D) ∧
        (S.T i).g v.center = z ∧ LogDiscrepancy v.a K B v.E 0 ∧
        ∀ w : Place (S.T i).φ.Y, LogDiscrepancy w.a K B w.E 0 → w.value = v.value := by
  obtain ⟨i,η,hη,hi⟩ := choosePlace hp hr P S h hd
  refine ⟨i,1+η/S.t i,lt_add_of_pos_right _ (div_pos hη (S.T i).pos),hi.imp ?_⟩
  rintro z ⟨_,K,B,v,_,_,_,h₁,h₂,h₃⟩
  exact ⟨K,B,v,h₁.1,h₃,h₂,h₁.2.1,fun w hw => funext fun f => (h₁.2.2 w hw f).symm⟩

end BCHM.NV
end
end

