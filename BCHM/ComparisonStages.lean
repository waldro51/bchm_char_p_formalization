module

import BCHM.Session1.SystemsTwists
public import BCHM.Types.Comparison
public import BCHM.Resolution
public import BCHM.Session2.Sections
public import BCHM.Session2.SurfaceAll
public import BCHM.Session2.AmbientWeight
public import BCHM.Session2.Residues
public import BCHM.Session2.Coefficients
import BCHM.Session1.Linear
import BCHM.Divisors
import BCHM.Numerical
import BCHM.Session2.ResolutionProduct
import BCHM.Session2.ResolutionSystems
import BCHM.Session2.ChartBase
import BCHM.Session3.GStepsSupport
import BCHM.Session4.ExDimension
import BCHM.Session2.LocalOrders
import BCHM.Session2.InitialForm
import BCHM.Session2.Primitive
import BCHM.Session2.PencilDegrees
import BCHM.Session2.FinalFan
import BCHM.Session5.JointStein
import BCHM.Session2.Regrade
import BCHM.Session2.Lower
import BCHM.Session2.Complement
import BCHM.Session2.DilutionRegular
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.Rounding
import BCHM.Session2.TraceSplit
import BCHM.Session2.Retained
import BCHM.Session2.TraceMargin
import BCHM.Session2.TraceModel
import BCHM.Session2.TraceIdeal
import BCHM.Session2.TraceLift
import BCHM.Session2.ResidueSmooth
import BCHM.Session2.ResiduePeriod
import BCHM.Session2.ResidueTrace
import BCHM.Session2.KeelerVanishing
import BCHM.Session2.LatticeH1
import BCHM.Session2.LatticeGeneration
import BCHM.Session2.LatticeTests
import BCHM.Session5.AmpleSums
import BCHM.Session2.SourceWeight
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
public import BCHM.Session2.Approximation
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Intermediate steps for the comparison, approximation and two-floor arguments

The free parts and inequalities below are defined by the actual residue
systems, including on models where the system has base points. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Comparison
variable {k : Type u} [Field k] {X Y Z W U : Variety k} {n r : ℕ} {A : Setup k n}

def Allowed (A : Setup k n) (m : ℕ) : Prop := 0 < m ∧ Cartier (m • A.P)

def Leading (A : Setup k n) (g : Modification Y A.S) (m : ℕ) : Set Y.F :=
  g.pull '' Image A.ν (m • A.P)

/-- The restricted system generates m times the moving divisor everywhere. -/
def FreePart (A : Setup k n) (g : Modification Y A.S) (m : ℕ) (D : Divisor Y) : Prop :=
  Allowed A m ∧ Cartier (m • D) ∧ Leading A g m ⊆ Sections (m • D) ∧
    ∀ y : Y.S, ∃ f ∈ Leading A g m, GeneratesAt D m f y

/-- P is bounded above by the normalized moving divisor in degree m.
This can be tested without principalizing the system on Y. -/
def Below (A : Setup k n) (g : Modification Y A.S) (m : ℕ) (P : Divisor Y) : Prop :=
  ∀ (Z : Variety k), IsNormal Z.S → ∀ (h : Modification Z Y) (E : Prime Z) (b : ℝ),
    PullbackCoeff h P E b →
      ∃ f ∈ Leading A g m, f ≠ 0 ∧ (ord E (h.pull f) : ℝ) + m*b ≤ 0

def Approximable (A : Setup k n) (g : Modification Y A.S) (B P : Divisor Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ l : ℕ, Allowed A l ∧ Below A g l (P - ε • B)

-- @supports cmp:upper cmp:approx
-- @proof cmp:principalize | 3218 | hard
/-- After a common principalization of finitely many restricted systems,
their normalized free parts exist and are nef over the normalized base. -/
theorem resolveSystems (A : Setup k n) (hY : IsNormal Y.S) (g : Modification Y A.S)
    (m : Fin r → ℕ) (hm : ∀ i, Allowed A (m i)) :
    ∃ (Z : Variety k) (h : Modification Z Y) (a : Modification Z A.S),
      IsNormal Z.S ∧ a.f = h.f ≫ g.f ∧ ∀ i, ∃ D : Divisor Z,
        FreePart A a (m i) D ∧ Nef (a.f ≫ A.g.f) D := by
  exact Systems.resolve A g m hm

-- @supports cmp:upper cmp:freeParts cmp:approx
-- @proof cmp:combine | 3230 | standard
/-- Multiplying powers of sections combines two simultaneous lower bounds
with weights given by the two total degrees. -/
theorem combineBounds (A : Setup k n) (g : Modification Y A.S)
    (i j u v : ℕ) (hi : Allowed A i) (hj : Allowed A j) (h : 0 < u*i+v*j)
    (P Q : Divisor Y) (hp : RCartier P) (hq : RCartier Q)
    (hb : Below A g i P) (hc : Below A g j Q) :
    Below A g (u*i+v*j)
      ((((u*i : ℕ) : ℝ) / (u*i+v*j : ℕ)) • P + (((v*j : ℕ) : ℝ) / (u*i+v*j : ℕ)) • Q) := by
  intro Z hZ a E x hx
  let d := u*i+v*j
  have hd : (0 : ℝ) < d := by exact_mod_cast h
  have he : ((u*i : ℕ) : ℝ) / d + ((v*j : ℕ) : ℝ) / d = 1 := by
    rw [← add_div, ← Nat.cast_add]
    exact div_self hd.ne'
  obtain ⟨y, z, hy, hz, rfl⟩ := coeffSplit hp hq _ _ he hx
  obtain ⟨_, ⟨f, hf, rfl⟩, hf0, hf'⟩ := hb Z hZ a E y hy
  obtain ⟨_, ⟨b, hB, rfl⟩, hb0, hb'⟩ := hc Z hZ a E z hz
  refine ⟨g.pull f ^ u * g.pull b ^ v, ⟨f^u * b^v, ?_, by simp⟩,
    mul_ne_zero (pow_ne_zero _ hf0) (pow_ne_zero _ hb0), ?_⟩
  · rw [add_smul, mul_smul, mul_smul]
    exact imageMul (imagePow hf u) (imagePow hB v)
  · rw [map_mul, map_pow, map_pow, ord, Scheme.ord_mul
      (pow_ne_zero _ ((map_ne_zero _).mpr hf0)) (pow_ne_zero _ ((map_ne_zero _).mpr hb0)),
      Scheme.ord_pow, Scheme.ord_pow]
    have hdiag : (d : ℝ) * (((u*i : ℕ) : ℝ) / d * y + ((v*j : ℕ) : ℝ) / d * z) =
        ((u*i : ℕ) : ℝ) * y + ((v*j : ℕ) : ℝ) * z := by field_simp
    rw [hdiag]
    push_cast
    unfold ord at hf' hb'
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) u) (neg_nonneg.mpr hf'),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) v) (neg_nonneg.mpr hb')]

-- @supports cmp:upper
-- @proof cmp:limit | 3236 | hard
/-- On any fixed normal model the infima of normalized orders are the
negatives of the coefficients of one finitely supported real divisor.
A fixed nonzero restricted section gives an effective principal translate. -/
theorem orderLimit (A : Setup k n) (hY : IsNormal Y.S) (g : Modification Y A.S) :
    ∃ (D : Divisor Y) (i : ℕ) (b : Y.F), Allowed A i ∧ b ∈ Leading A g i ∧
      b ≠ 0 ∧ b ∈ Sections (i • D) ∧
      ∀ E : Prime Y, IsGLB {x : ℝ | ∃ (m : ℕ) (a : ℤ),
        Allowed A m ∧ a ∈ Orders A (fun s => ord E (g.pull s)) m ∧
          x = (a : ℝ)/m} (-D E) := by
  obtain ⟨H, hH⟩ := normalizedBound A hY g
  obtain ⟨i, hi, hc⟩ := A.index
  have hi' : Allowed A i := ⟨hi, hc⟩
  obtain ⟨Z, _, a, _, _, h⟩ := resolveSystems A hY g (fun _ : Fin 1 => i) (fun _ => hi')
  obtain ⟨_, hfree, _⟩ := h 0
  obtain ⟨_, ⟨s, hs, rfl⟩, hnz, _⟩ := hfree.2.2.2 (genericPoint Z.S)
  have hs0 : s ≠ 0 := (map_ne_zero _).mp hnz
  let b := g.pull s
  have hb : b ≠ 0 := (map_ne_zero _).mpr hs0
  let R (E : Prime Y) := {x : ℝ | ∃ (m : ℕ) (a : ℤ), Allowed A m ∧
    a ∈ Orders A (fun s => ord E (g.pull s)) m ∧ x = (a : ℝ)/m}
  have hm (E : Prime Y) : (ord E b : ℝ) / i ∈ R E :=
    ⟨i, _, hi', ⟨s, hs, hs0, rfl⟩, rfl⟩
  have hl (E : Prime Y) : -H E ∈ lowerBounds (R E) := by
    rintro _ ⟨m, a, ha, hv, rfl⟩
    exact hH E m ha.1 a hv
  have hg (E : Prime Y) := isGLB_csInf (Set.nonempty_of_mem (hm E)) ⟨_, hl E⟩
  have hf : (Function.support fun E => -sInf (R E)).Finite := by
    refine (H.support.finite_toSet.union (finiteOrderSupport b)).subset ?_
    intro E he
    by_contra h'
    obtain ⟨h1, h2⟩ := not_or.mp h'
    have h₁ : H E = 0 := Finsupp.notMem_support_iff.mp h1
    have h₂ : ord E b = 0 := not_not.mp h2
    have he₁ := (hg E).2 (hl E)
    have he₂ := (hg E).1 (hm E)
    rw [h₁, neg_zero] at he₁
    rw [h₂, Int.cast_zero, zero_div] at he₂
    apply he
    exact neg_eq_zero.mpr (le_antisymm he₂ he₁)
  let D := Finsupp.ofSupportFinite _ hf
  refine ⟨D, i, b, hi', ⟨s, hs, rfl⟩, hb, fun x => .inr fun E _ => ?_, fun E => ?_⟩
  · have hiR : (0 : ℝ) < i := by exact_mod_cast hi
    have he := (le_div_iff₀ hiR).mp ((hg E).1 (hm E))
    rw [Finsupp.smul_apply, nsmul_eq_mul]
    change 0 ≤ (ord E b : ℝ) + i * (-sInf (R E))
    linarith
  · change IsGLB (R E) (- -sInf (R E))
    rw [neg_neg]
    exact hg E

-- @supports cmp:upper
-- @proof cmp:terminalPerturb | 3243 | hard
/-- On the terminalization an ample plus effective decomposition of the
negative adjoint and a small perturbation give a klt complement with
rationally trivial adjoint. -/
theorem terminalComplement [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (A : Setup k n) (hd : InRange p A.X) (g : Modification Z A.S) (hz : QFactorial Z)
    (K Δ : Divisor Z) (hk : KltPair K Δ) (hq : RationalDiv Δ)
    (h : PullsTo g (A.R.K + A.Δ) (K+Δ)) :
    ∃ B : Divisor Z, Δ ≤ B ∧ RationalDiv B ∧ KltPair K B ∧ QPrincipal (K+B) := by
  obtain ⟨G,he,_,hlt,hr⟩ := Dilution.subKltPerturbation hp K Δ hk.1 hk.2.2
    (fun _ : Fin 1 => (1 : ℝ)) (fun _ => one_pos) (fun _ => -(K+Δ))
    (fun _ => Complement.negativeFree A g h)
  obtain ⟨hg,m,hm,f,hf⟩ := hr (fun _ => ⟨1,by simp⟩)
  have eq : m • G - m • (∑ _ : Fin 1, (1:ℝ) • (-(K+Δ))) = m • (K+(Δ+G)) := by
    simp only [Fin.sum_univ_one,one_smul,smul_neg,sub_neg_eq_add,smul_add]
    abel
  rw [eq] at hf
  refine ⟨Δ+G,le_add_of_nonneg_right he,fun Q => ?_,
    ⟨⟨hk.1.1,hk.1.2.1,realCartierOfFactorial hz _⟩,add_nonneg hk.2.1 he,hlt⟩,m,f,hm,hf⟩
  obtain ⟨a,ha⟩ := hq Q
  obtain ⟨b,hb⟩ := hg Q
  exact ⟨a+b, by simp [ha,hb]⟩

-- @supports cmp:upper
-- @proof cmp:perturbLimit | 3251 | hard
/-- A real divisor with an effective principal translate on the factorial
terminalization can be realized, up to positive scaling and real linear
equivalence, as a big klt adjoint over the birational base. -/
theorem realizeLimit [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (A : Setup k n) (hd : InRange p A.X) (g : Modification Z A.S) (hz : QFactorial Z)
    (K B D : Divisor Z) (hb : KltPair K B) (hk : QPrincipal (K+B))
    (i : ℕ) (hi : 0 < i) (f : Z.F) (hf : f ≠ 0) (hs : f ∈ Sections (i • D)) :
    ∃ (Δ : Divisor Z) (ε : ℝ), 0 < ε ∧ KltPair K Δ ∧
      Big (g.f ≫ A.g.f) (K+Δ) ∧ RLinEq (K+Δ) (ε • D) := by
  obtain ⟨F, hF, _⟩ := principalExists f hf
  let M := i • D + F
  have hm : 0 ≤ M := by
    intro P
    change 0 ≤ (i • D + F) P
    rw [Finsupp.add_apply, hF.2, add_comm]
    exact sectionAtPrime hs hf P
  obtain ⟨t, ht, ht'⟩ := kltSmallAddition hp K B M hb (realCartierOfFactorial hz M) hm
  let a := Resolution.compose A.g g
  refine ⟨B + t • M, t * i, mul_pos ht (by exact_mod_cast hi), ht' t ht.le le_rfl,
    bigOverBirational a.f a.projective hb.1.1 a rfl _ (realCartierOfFactorial hz _), ?_⟩
  obtain ⟨d, b, hd', hkb⟩ := hk
  refine ⟨2, ![(d : ℝ)⁻¹, t], ![d • (K+B), F], ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨b, hkb⟩
    · exact ⟨f, hF⟩
  · rw [Fin.sum_univ_two]
    change K + (B + t • (i • D + F)) - (t * i) • D =
      (d : ℝ)⁻¹ • (d • (K + B)) + t • F
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ d, smul_smul (d : ℝ)⁻¹,
      inv_mul_cancel₀ (by exact_mod_cast hd'.ne'), one_smul, smul_add, ← mul_smul]
    abel

-- @supports cmp:upper
-- @proof cmp:excludeLostPrime | 3261 | standard
/-- If a strict good model bounds all normalized orders above on the old
model, equality with their limiting coefficients rules out losing any prime. -/
theorem noLoss (A : Setup k n) (g : Modification Z A.S) (D M : Divisor Z)
    (E : Prime Z) (h : IsGLB {x : ℝ | ∃ (m : ℕ) (a : ℤ), Allowed A m ∧
      a ∈ Orders A (fun s => ord E (g.pull s)) m ∧ x = (a : ℝ)/m} (-D E))
    (hu : ∀ m, Allowed A m → ∀ a ∈ Orders A (fun s => ord E (g.pull s)) m,
      0 ≤ (a : ℝ) + m * M E) (hl : M E ≤ D E) : M E = D E := by
  have hle : -M E ≤ -D E := by
    apply h.2
    rintro _ ⟨m, a, hm, ha, rfl⟩
    apply (le_div_iff₀ (by exact_mod_cast hm.1 : (0 : ℝ) < m)).2
    linarith [hu m hm a ha]
  exact le_antisymm hl (neg_le_neg_iff.mp hle)

-- @supports cmp:upper
-- @proof cmp:realStein | 3272 | hard
/-- A semiample real divisor over a normal affine birational base is an
actual pullback in its prescribed frame of an ample real divisor on a
normal projective birational contraction. -/
theorem realStein [IsAlgClosed k] (g : Modification X U)
    (hx : IsNormal X.S) (hu : IsNormal U.S) (ha : IsAffine U.S)
    (D : Divisor X) (hs : Semiample g.f D) :
    ∃ (T : Variety k) (f : Modification X T) (τ : Modification T U) (H : Divisor T),
      Contraction f.f ∧ f.f ≫ τ.f = g.f ∧ Ample τ.f H ∧ PullsTo f H D := by
  obtain ⟨l, c, B, hb, he⟩ := hs
  obtain ⟨T, f, q, L, hf, hq, hcomp, hr, ha'⟩ :=
    Session5.semiampleStein g.projective hx B (fun i => (hb i).2)
  have hbi : IsBirational (f ≫ q) := by rw [hcomp]; exact g.birational
  have : Surjective f := ⟨hf.2.2.1⟩
  have hq' := Resolution.birational_of_section f q hbi
  have hf' : IsBirational f := by
    have hη : genericPoint X.S ∈ genericPoints X.S := by rw [genericPoints_eq_singleton]; rfl
    have hi : f (genericPoint X.S) = genericPoint T.S := by
      refine IsGenericPoint.eq ?_ (genericPoint_spec T.S)
      simpa only [Set.image_univ,f.denseRange.closure_range] using
        (genericPoint_spec X.S).image f.continuous
    refine Resolution.generic_birational f hi ?_
    have h := hbi.isIso_stalkMap _ hη
    rw [Scheme.Hom.stalkMap_comp] at h
    have := hq'.isIso_stalkMap (f (genericPoint X.S))
      (by rw [genericPoints_eq_singleton, Set.mem_singleton_iff]; exact hi)
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ (q.stalkMap (f (genericPoint X.S)))
      (f.stalkMap (genericPoint X.S)) inferInstance h
  obtain ⟨a, rfl⟩ := Resolution.modification_of_birational f hf.1 hf'
  obtain ⟨b, rfl⟩ := Resolution.modification_of_birational q hq hq'
  rw [← hcomp] at he
  obtain ⟨H, hH, h⟩ := Session5.adjustRestriction hf hq (ha' c (fun i => (hb i).1))
    (Session5.restrictWeighted Finset.univ (fun i => (hr i).2) c) he
  obtain ⟨M, hm, hp⟩ := Session5.amplePull a hq hf.2.1 hH h
  exact ⟨T, a, b, M, hf, hcomp, hm, hp⟩

/-! ## Approximation on smooth models -/

variable {M : Envelope A}

/-- A smooth common refinement. B is the pullback of the fixed bad divisor,
R the reduced exceptional divisor over the terminalization, and H the
pullback of the real candidate. -/
structure Chart (M : Envelope A) (D : Divisor M.V) where
  Y : Variety k
  normal : IsNormal Y.S
  h : Modification Y M.V
  μ : Modification Y M.Z
  r : Modification Y A.S
  π : Modification Y M.T
  cm : μ.f = h.f ≫ M.μ.f
  cr : r.f = μ.f ≫ M.r.f
  cp : π.f = h.f ≫ M.π.f
  B : Divisor Y
  R : Divisor Y
  H : Divisor Y
  K : Frame Y n
  Γ : Divisor Y
  crepant : PushesTo μ K.K M.KZ ∧ PullsTo μ (M.KZ + M.ΔZ) (K.K+Γ)
  pull : PullsTo h D B ∧ PullsTo π M.H H
  bad : Cartier B ∧ 0 ≤ B ∧ (∀ y, SNCAt B y)
  exc : ∀ E, R E = if Exceptional μ E then 1 else 0
  supp : R.support ⊆ B.support ∧ Γ.support ⊆ B.support ∧ H.support ⊆ B.support
  good : ∀ y : Y.S, y ∉ support B →
    IsoAt r.f (r.f y) ∧ SNCAt A.L.divisor (A.ν.ι (r.f y)) ∧
      IsoAt A.smallMap.f (A.smallMap.f (A.ν.ι (r.f y))) ∧ A.ν.ι (r.f y) ∉ support A.P

variable {D : Divisor M.V}

open Refinement in
open Resolution in
set_option maxHeartbeats 1600000 in
-- @supports cmp:approx
-- @proof cmp:badDivisor | 3296 | research
/-- One effective Cartier bad divisor works for smooth refinements determining
every requested finite list of free parts. The refinements admit an effective
anti-ample divisor with exactly the same support and bounded by the pullback. -/
theorem prepareCharts [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (A : Setup k n) (hd : InRange p A.X) (M : Envelope A) :
    ∃ D : Divisor M.V, Cartier D ∧ 0 ≤ D ∧
      ∀ (r : ℕ) (m : Fin r → ℕ), (∀ i, Allowed A (m i)) →
      ∃ (V : Chart M D) (E : Divisor V.Y), QCartier E ∧ 0 ≤ E ∧ E ≤ V.B ∧
        E.support = V.B.support ∧ Ample (V.r.f ≫ A.g.f) (-E) ∧
        ∀ i, ∃ N : Divisor V.Y, FreePart A V.r (m i) N ∧ N.support ⊆ V.B.support := by
  have := A.affine
  have := A.finite
  have := isAffine_of_isAffineHom A.base
  let r₀ := compose M.r M.μ
  let u := toBase M
  have hz := M.crepant.2.2.2.1.1
  obtain ⟨H₀,hh₀,hr₀,_⟩ := pullbackExists M.normal M.normalV M.π M.H (Session1.ampleReal M.ample)
  obtain ⟨O,ho,hparts⟩ := partsOpen A r₀ M.normalV
  obtain ⟨U,hu,hsys⟩ := fixedOpen A
  let V := O ⊓ clearOpen H₀
  obtain ⟨Q⟩ := baseExists hp M (V := V) ⟨ho,Session3.genericOutside H₀⟩ hu
  obtain ⟨D,hd',hpD⟩ := principalPull u Q.principal
  refine ⟨D,fun _ => ⟨⊤,_,trivial,hd'.1,fun P _ => hd'.2 P⟩,
    fun P => (hpD P).nonneg A.normalU Q.eff,fun l m hm => ?_⟩
  choose t b ht hb hoff using fun i => hsys (m i) (hm i).1
  let I (i : Fin l) := Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range (b i)))
  obtain ⟨Y,a,h,B,E,hy,hi,ha,hI,hB,hc,h0,hs,hbad,hE,hE0,hle,he,ham⟩ :=
    Refinement.resolve hp A.normalU Q.principal Q.eff Q.reg u Q.iv I
      (fun i x hx => hoff i x (Q.sys hx))
  let μ := compose M.μ h
  let r := compose M.r μ
  let π := compose M.π h
  have ha' : r.f ≫ A.g.f = a.f := by
    change ((h.f ≫ M.μ.f) ≫ M.r.f) ≫ A.g.f = a.f
    change h.f ≫ (M.μ.f ≫ M.r.f) ≫ A.g.f = a.f at ha
    simpa only [Category.assoc] using ha
  have hμ' : μ.f ≫ (compose A.g M.r).f = a.f := (Category.assoc _ _ _).symm.trans ha'
  have hhr : h.f ≫ r₀.f = r.f := (Category.assoc _ _ _).symm
  have hr : IsIso (r.f ∣_ A.g.f ⁻¹ᵁ clearOpen Q.D) :=
    isoFactor (f := r.f) (g := A.g.f) (by rw [ha'];exact hi) Q.isS
  have hμ : IsIso (μ.f ∣_ (compose A.g M.r).f ⁻¹ᵁ clearOpen Q.D) :=
    isoFactor (f := μ.f) (g := (compose A.g M.r).f) (by rw [hμ'];exact hi) Q.iz
  have hh : IsIso (h.f ∣_ u.f ⁻¹ᵁ clearOpen Q.D) :=
    isoFactor (f := h.f) (g := u.f) (by rw [ha];exact hi) Q.iv
  have hx (y : Y.S) (hy' : y ∉ support B) : a.f y ∈ clearOpen Q.D := by
    rw [hbad] at hy'; exact hy'
  have ho' (P : Prime Y) (hp' : P ∉ B.support) : a.f P.val ∈ clearOpen Q.D :=
    hx P.val (primeOutside (Finsupp.notMem_support_iff.mp hp'))
  have hne (P : Prime Y) (hp' : P ∉ B.support) : Order.coheight (μ.f P.val) = 1 :=
    (localHeight hμ _ (show (μ.f ≫ (compose A.g M.r).f) P.val ∈ clearOpen Q.D by
      rw [hμ'];exact ho' P hp')).trans P.property
  let exc (P : Prime Y) := if Exceptional μ P then (1:ℝ) else 0
  have hsub : Function.support exc ⊆ (B.support : Set (Prime Y)) := by
    intro P hP
    by_contra hn
    exact hP (if_neg (show ¬Exceptional μ P from fun he => he (hne P hn)))
  let R := Finsupp.ofSupportFinite exc (B.support.finite_toSet.subset hsub)
  have hRs : R.support ⊆ B.support := fun _ hp' => hsub (Finsupp.mem_support_iff.mp hp')
  obtain ⟨K,⟨hk,hK⟩,_⟩ := canonicalLift μ hz hy M.KZ M.crepant.1
  obtain ⟨F,hF⟩ := Refinement.frame K hk ((Session4.dimensionOfModification r).trans A.R.dim)
  subst K
  obtain ⟨J,hJ,_,hpJ⟩ := pullbackExists hz hy μ _ M.crepant.2.2.2.1.2.2
  let Γ := J-F.K
  have hΓ : Γ.support ⊆ B.support := by
    intro P hp'
    by_contra hn
    let L : Prime M.Z := ⟨_,hne P hn⟩
    have hoff' : L.val ∉ support M.ΔZ := Q.bound (show
        (μ.f ≫ (compose A.g M.r).f) P.val ∈ clearOpen Q.D by rw [hμ'];exact ho' P hn)
    have hz' : M.ΔZ L = 0 := by_contra fun h' => hoff' (Graphs.support_of_coeff h')
    apply Finsupp.mem_support_iff.mp hp'
    change (J-F.K) P = 0
    rw [Finsupp.sub_apply,hpJ L P rfl,hK L P rfl,Finsupp.add_apply,hz',add_zero,sub_self]
  obtain ⟨H,hH,_,_⟩ := pullbackExists M.normalV hy h H₀ hr₀
  have hHs : H.support ⊆ B.support := by
    intro P hP
    by_contra hn
    have h' := Q.free (show (h.f ≫ u.f) P.val ∈ clearOpen Q.D by rw [ha]; exact ho' P hn)
    exact h'.2 (Graphs.pull_support_subset M.normalV hH
      (Graphs.support_of_coeff (Finsupp.mem_support_iff.mp hP)))
  have hpH : PullsTo π M.H H :=
    PullsTo.compose rfl M.normal M.normalV hh₀ hH (Session1.ampleReal M.ample)
  have hpB : PullsTo h D B := fun P =>
    (pullCoeffComposite (a := u) (b := h) (c := a) ha A.normalU M.normalV
      (show RCartier Q.D from by
        have hdc : Cartier Q.D := fun _ => ⟨⊤,_,trivial,Q.principal.1,fun E _ => Q.principal.2 E⟩
        exact Session1.realCartier hdc) hpD P _).mpr (hB P)
  let C : Chart M D := ⟨Y,hy,h,μ,r,π,rfl,rfl,rfl,B,R,H,F,Γ,
    ⟨hK,by simpa [Γ] using hJ⟩,⟨hpB,hpH⟩,⟨hc,h0,hs⟩,fun _ => rfl,⟨hRs,hΓ,hHs⟩,
    fun y hy' => by
      have hmem : (r.f ≫ A.g.f) y ∈ clearOpen Q.D := by rw [ha'];exact hx y hy'
      exact ⟨⟨_,hmem,hr⟩,Q.good _ hmem⟩⟩
  refine ⟨C,E,hE,hE0,hle,he,show Ample (r.f ≫ A.g.f) (-E) by rw [ha'];exact ham,fun i => ?_⟩
  obtain ⟨N,hN,hsec,hgen,_⟩ := Systems.from_ideal A (hm i).1 (t i) (ht i)
    (b i) (hb i) r hy (by rw [ha'];exact hI i)
  refine ⟨N,⟨hm i,hN,hsec,hgen⟩,?_⟩
  change N.support ⊆ B.support
  intro P hP
  by_contra hn
  have hm' : (h.f ≫ u.f) P.val ∈ clearOpen Q.D := by rw [ha]; exact ho' P hn
  exact Finsupp.mem_support_iff.mp hP (hparts Y h r hy hhr P (Q.free hm').1
    ((localHeight hh _ hm').trans P.property) (m i) (hm i).1 N hsec hgen)

theorem Chart.real (V : Chart M D) (P : Divisor V.Y) : RCartier P :=
  Dilution.realCartierOnRegular V.normal (fun x => (V.bad.2.2 x).1) P

theorem belowMono (V : Chart M D) {i : ℕ} {P Q : Divisor V.Y}
    (h : Below A V.r i Q) (he : P ≤ Q) : Below A V.r i P := by
  intro Y hy g E d hd
  obtain ⟨b, hb⟩ := coeffExists g E (V.real Q)
  obtain ⟨f, hf, hne, hl⟩ := h Y hy g E b hb
  have hle := sub_nonneg.mp ((coeffSub hb hd).nonneg V.normal (sub_nonneg.mpr he))
  exact ⟨f, hf, hne, (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))).trans hl⟩

theorem freeBelow (V : Chart M D) {i : ℕ} {N : Divisor V.Y}
    (h : FreePart A V.r i N) : Below A V.r i N := by
  intro Y hy g E b hb
  obtain ⟨f, hf, hf0, W, hw, he⟩ := h.2.2.2 (g.f E.val)
  have hcoeff : PullbackCoeff g (i • N) E (-(ord E (g.pull f) : ℝ)) := by
    refine ⟨W, 1, fun _ => -1, fun _ => f, hw, fun _ => hf0, fun P hp => ?_, by simp⟩
    have ht := he P hp
    simp only [Finset.univ_unique, Finset.sum_singleton, neg_mul, one_mul,
      Finsupp.smul_apply, nsmul_eq_mul]
    linarith
  have h' := coeffSmul hb i
  rw [Nat.cast_smul_eq_nsmul] at h'
  have heq := h'.unique hcoeff V.normal
  exact ⟨f, hf, hf0, by rw [heq, add_neg_cancel]⟩

-- @supports cmp:approx
-- @proof cmp:closedApprox | 3457 | standard
/-- Approximability is closed under limits in the finite span of the bad
components, using their effective sum to bound coefficient errors. -/
theorem closedApproximation (V : Chart M D) (P : Divisor V.Y)
    (h : ∀ ε : ℝ, 0 < ε → ∃ Q : Divisor V.Y, Approximable A V.r V.B Q ∧
      P ≤ Q + ε • V.B) : Approximable A V.r V.B P := by
  intro ε hε
  obtain ⟨Q, ha, hl⟩ := h (ε/2) (half_pos hε)
  obtain ⟨m, hm, hb⟩ := ha (ε/2) (half_pos hε)
  refine ⟨m, hm, belowMono V hb (fun E => ?_)⟩
  have hE := hl E
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hE ⊢
  linarith

def SurjectiveTrace (K : Frame X n) (Ξ : Divisor X) (q : ℕ) (x : X.S) : Prop :=
  ∃ w, Local ((1 - (q : ℝ)) • (K.K + Ξ)) x w ∧ Trace K q w 1

/-! ## Local trace and twisting steps -/

-- @supports cmp:twist
-- @proof cmp:traceIdeal | 3428 | hard
/-- The iterated trace images form an eventually constant ideal. Wherever
the first trace is surjective the stable ideal is the unit ideal. -/
theorem traceIdeal [IsAlgClosed k] {p e : ℕ} [CharP k p] (hp : p.Prime)
    (he : 0 < e) (K : Frame X n) (hx : IsNormal X.S) (Ξ : Divisor X)
    (hΞ : 0 ≤ Ξ) (hc : Cartier ((p^e-1) • (K.K+Ξ))) :
    ∃ (I : X.S.IdealSheafData) (N : ℕ),
      (∀ x, SurjectiveTrace K Ξ (p^e) x → x ∉ I.support) ∧
      ∀ j ≥ N, ∀ x : X.S, ∀ f : X.F, InIdeal I x f ↔
        ∃ b, Local ((1 - (((p^e)^j : ℕ) : ℝ)) • (K.K+Ξ)) x b ∧
          Trace K ((p^e)^j) b f := by
  have : Fact p.Prime := ⟨hp⟩
  exact Frobenius.stableIdeal hp he K hx Ξ hΞ hc

-- @supports Kee
-- @proof cmp:keelerVanishing | 3442 | research
/-- For one torsion-free sheaf, first cohomology vanishes after a
sufficiently high ample twist uniformly over all nef Cartier twists. -/
theorem keelerVanishing [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (π : X.S ⟶ W.S) (hπ : ProjectiveOver π) (hw : IsAffine W.S) (hx : IsNormal X.S)
    (M : Lattice X r) (H : Divisor X) (hH : AmpleCartier π H) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ N : Divisor X, Cartier N → Nef π N →
      H1Zero M (m • H + N) := by
  have : M.moduleSheaf.IsCoherent := M.coherent
  obtain ⟨b,hb⟩ := Keeler.vanishing hp π hπ hw hx M.moduleSheaf H hH
  exact ⟨b,fun m hm N hN hn => M.h1Zero hx _ (cartierAdd (cartierNat hH.1 m) hN)
    (hb m hm N hN hn)⟩

open Session1 in
-- @supports cmp:twist
-- @proof cmp:nefTail | 3440 | standard
/-- All twists obtained in the trace iteration retain an arbitrarily large
fixed ample margin, uniformly over the number of iterations. -/
theorem nefTraceTail [IsAlgClosed k] (π : X.S ⟶ U.S) (hx : IsNormal X.S)
    (hπ : ProjectiveOver π) (C : ℕ → Divisor X) (hC : AmpleMargin π C)
    (N H : Divisor X) (hc : Cartier N) (hh : AmpleCartier π H) (q : ℕ) (hq : 1 < q)
    (a : ℕ) : ∃ i₀, ∀ i ≥ i₀, ∀ j : ℕ,
      Nef π ((q^j) • C i + (∑ t ∈ Finset.range j, q^t) • N - a • H) := by
  obtain ⟨L, hL, ht⟩ := hC
  have hl := realCartier hL.1
  have hn := realCartier hc
  have hr := realCartier hh.1
  obtain ⟨d, hd, hN⟩ := coneBound π hπ hx (ampleOfCartier hL) N
  obtain ⟨b, hb, hH⟩ := coneBound π hπ hx (ampleOfCartier hL) H
  obtain ⟨m, hm⟩ := exists_nat_gt (d + a * b)
  obtain ⟨i₀, hi₀⟩ := ht m
  refine ⟨i₀, fun i hi j => ?_⟩
  have hci := hi₀ i hi
  rw [← Nat.cast_smul_eq_nsmul ℝ, sub_eq_add_neg, ← neg_smul] at hci
  have hreal : RCartier (C i) := by
    simpa using realAdd hci.1 (realSmul hl m)
  have hs : (∑ t ∈ Finset.range j, q^t) + 1 ≤ q^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hmul := Nat.mul_le_mul_left (q^j) (show 2 ≤ q from hq)
      omega
  let s := ∑ t ∈ Finset.range j, q^t
  let r := q^j
  have hs' : (s : ℝ) ≤ r := by exact_mod_cast (show s ≤ r from (Nat.le_succ s).trans hs)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by change s+1 ≤ r at hs; omega)
  change Nef π (r • C i + s • N - a • H)
  simp only [← Nat.cast_smul_eq_nsmul ℝ, sub_eq_add_neg, ← neg_smul]
  have hrc := realSmul hreal r
  have hsum := realAdd hrc (realSmul hn s)
  apply (nefCurveCriterion π hπ hx _ (realAdd hsum (realSmul hr (-a)))).mpr
  intro Z hz
  have hbound := (nefCurveCriterion π hπ hx _ hci.1).mp hci Z hz
  rw [linearDegree hx Z _ _ _ hreal hl] at hbound
  have h1 := hN _ (curve_mem hz)
  have h2 := hH _ (curve_mem hz)
  simp only [Curve.cls, ite_eq_left hn, ite_eq_left hr, ite_eq_left hl] at h1 h2
  have hpos : 0 ≤ degree Z L := nonneg_of_mul_nonneg_right
    ((abs_nonneg _).trans h1) hd
  have hlarge : d * degree Z L + a * (b * degree Z L) ≤ degree Z (C i) := by
    linarith [mul_le_mul_of_nonneg_right hm.le hpos]
  have e1 := mul_le_mul hs' (le_refl (d * degree Z L))
    (mul_nonneg hd.le hpos) (by positivity)
  have e2 := mul_le_mul hr' (le_refl ((a : ℝ) * (b * degree Z L)))
    (by positivity) (by positivity)
  rw [linearDegree hx Z _ _ _ hsum hr, linearDegree hx Z _ _ _ hrc hn,
    degree_smul hx Z hreal]
  linarith [mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_left (abs_le.mp h1).1 (Nat.cast_nonneg (α := ℝ) s),
    mul_le_mul_of_nonneg_left (abs_le.mp h2).2 (Nat.cast_nonneg (α := ℝ) a)]

-- @supports cmp:lift
-- @proof cmp:residueCost | 3390 | hard
/-- In finitely many residue degrees, multiplying by a fixed power of the
bad divisor forces local residue sections into the actual ambient image. -/
theorem residueCost [IsAlgClosed k] (hx : IsNormal X.S) {L : Prime X}
    (ν : Normalization L Y) (hν : IsClosedImmersion ν.ι)
    (K : Frame X (n+1)) (R : Frame Y n) (hr : Residue ν K R)
    (F : Divisor X) (G B : Divisor Y) (hf : F L = 0) (hg : Restriction ν.ι F G)
    (hb : Cartier B) (he : 0 ≤ B)
    (hs : ∀ x : Y.S, x ∉ support B → SNCAt L.divisor (ν.ι x)) (d : ℕ) :
    ∃ a : ℕ, ∀ j < d, ∀ y : Y.S, ∀ f : Y.F,
      Local (R.K + RoundUp (j • G) - a • B) y f →
      f ∈ LocalImage ν (K.K + L.divisor + RoundUp (j • F)) (ν.ι y) := by
  choose a ha using fun j : Fin d => ResiduePower.cost hx hν hb he
    (fun y hy => ResiduePower.smooth hx hν K R hr hf hg j.val y (hs y hy))
  refine ⟨Finset.univ.sup a,fun j hj => ?_⟩
  exact ha ⟨j,hj⟩ _ (Finset.le_sup (f := a) (Finset.mem_univ _))

-- @proof Kee | 3442 | research
/-- On a normal projective scheme over an affine variety, sufficiently high powers
of one ample bundle give generation and first cohomology vanishing for the fixed
torsion-free sheaf, uniformly after tensoring by any nef bundle. -/
theorem uniformFujita [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (π : X.S ⟶ W.S) (hπ : ProjectiveOver π) (hw : IsAffine W.S) (hx : IsNormal X.S)
    (M : Lattice X r) (H : Divisor X) (hH : AmpleCartier π H) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ N : Divisor X, Cartier N → Nef π N →
      TwistedGeneration M (m • H + N) ∧ H1Zero M (m • H + N) := by
  obtain ⟨d,hd,h⟩ := finiteSpans (Session1.ampleOfCartier hH)
    ⟨1,one_pos,by simpa using hH.1⟩
  obtain ⟨_,l,s,hs,hg⟩ := h d (dvd_refl _)
  have hg' : ∀ y, ∃ i, GeneratesAt (d • H) 1 (s i) y := by
    simpa [GeneratesAt,nsmul_eq_mul] using hg
  obtain ⟨a,ha⟩ := keelerVanishing hp π hπ hw hx M H hH
  obtain ⟨b,hb⟩ := keelerVanishing hp π hπ hw hx
    ((M.copies l).cut (LinearMap.ker (Lattice.combine r s))) H hH
  refine ⟨max a b,fun m hm N hc hn => ⟨?_,ha m (by omega) N hc hn⟩⟩
  apply M.generate hx (cartierAdd (cartierNat hH.1 m) hc) (Session5.natAmpleCartier hH hd) s hs hg'
  intro j
  have he : m • H + N + j • (d • H) = (m+j*d) • H + N := by
    rw [add_smul,mul_smul]; abel
  rw [he]
  exact hb _ (by omega) N hc hn

open Frobenius in
-- @proof cmp:twist | 3414 | research
/-- For a trace with integral Cartier twist, one ideal works for all high
weights with growing ample margin and every iterate. The ideal is the unit ideal
at points of surjectivity. Its twists are generated and every section lifts. -/
theorem uniformTrace [IsAlgClosed k] {p e : ℕ} [CharP k p] (hp : p.Prime)
    (he : 0 < e) (π : X.S ⟶ W.S) (hπ : ProjectiveOver π)
    (hw : IsAffine W.S) (hx : IsNormal X.S) (K : Frame X n)
    (Ξ : Divisor X) (hΞ : 0 ≤ Ξ) (hQ : RationalDiv Ξ)
    (hN : Cartier ((1 - ((p^e : ℕ) : ℝ)) • (K.K + Ξ))) :
    ∃ I : X.S.IdealSheafData,
      (∀ x : X.S, (∃ w, Local ((1 - ((p^e : ℕ) : ℝ)) • (K.K + Ξ)) x w ∧
        Trace K (p^e) w 1) → x ∉ I.support) ∧
      ∀ C : ℕ → Divisor X, (∀ m, Cartier (C m)) → AmpleMargin π C →
      ∃ m₀ : ℕ, ∀ m ≥ m₀, GeneratedProduct I (C m) ∧
        ∀ (j : ℕ) (f : X.F), f ∈ IdealSections I (C m) →
          let q := (p^e)^j
          ∃ w ∈ Sections (q • C m - (q - 1) • (K.K + Ξ)), Trace K q w f := by
  have : Fact p.Prime := ⟨hp⟩
  let N := twistDiv K Ξ (p^e)
  have hn : Cartier N := hN
  have hq := pow_pos hp.pos e
  have hc : Cartier ((p^e-1) • (K.K+Ξ)) := by
    rw [show N = _ from twist_negative K Ξ hq] at hn
    simpa only [neg_one_zsmul,neg_neg] using cartierInt hn (-1)
  obtain ⟨I,l,hu,hl⟩ := traceIdeal hp he K hx Ξ hΞ hc
  have h : Stable K p e I N := by
    refine ⟨l,fun j hj x f => ?_⟩
    rw [hl j hj,show N = twistDiv K Ξ (p^e) from rfl,weight_twist K Ξ hq]
    simp only [← trace_iff,pow_mul,twistDiv]
  obtain ⟨r,⟨B⟩⟩ := coordinates K p e
  refine ⟨I,hu,fun C hC ha => ?_⟩
  obtain ⟨H,hh,hlarge⟩ := ha
  obtain ⟨a,ha⟩ := uniformFujita hp π hπ hw hx (Lattice.ideal I) H hh
  obtain ⟨b,hb⟩ := keelerVanishing hp π hπ hw hx (B.kernel K I hx N hn) H hh
  obtain ⟨i,hi⟩ := hlarge a
  obtain ⟨i',hi'⟩ := nefTraceTail π hx hπ C ⟨H,hh,hlarge⟩ N H hn hh (p^e)
    (one_lt_pow₀ hp.one_lt he.ne') b
  have hsub (G : Divisor X) (hg : Cartier G) (d : ℕ) : Cartier (G - d • H) := by
    simpa only [sub_eq_add_neg,neg_one_zsmul] using cartierAdd hg (cartierInt (cartierNat hh.1 d) (-1))
  refine ⟨max i i',fun m hm => ⟨?_,?_⟩⟩
  · apply Lattice.generateIdeal hx (hC m)
    have hg := (ha a le_rfl _ (hsub _ (hC m) a) (hi m (by omega))).1
    rwa [add_comm,sub_add_cancel] at hg
  · intro j f hf
    have hz (t : ℕ) :
        H1Zero (B.kernel K I hx N hn) ((p^e)^t • C m + weight (p^e) t • N) := by
      have hct := cartierAdd (cartierNat (hC m) ((p^e)^t)) (cartierNat hn (weight (p^e) t))
      have hz' := hb b le_rfl _ (hsub _ hct b) (hi' m (by omega) t)
      rwa [add_comm,sub_add_cancel] at hz'
    obtain ⟨w,hw,ht⟩ := B.liftAll h hx hn (hC m) hz hf j
    have hchoice := idealSections_subset hx
      (cartierAdd (cartierNat (hC m) ((p^e)^j)) (cartierNat hn (weight (p^e) j))) hw
    rw [show N = _ from twist_negative K Ξ hq,smul_neg,← mul_smul,weight_mul _ _ hq] at hchoice
    exact ⟨w,hchoice,by rw [← pow_mul]; exact (trace_iff K p (e*j) _ _).mpr ht⟩

-- @supports cmp:surface
-- @proof cmp:surfaceUpper | 3826 | hard
/-- A local section of a rational Cartier divisor avoiding the prime
restricts to a normalized section by testing a Cartier multiple. -/
theorem surfaceUpper {L : Prime X} (hx : IsNormal X.S) (ν : Normalization L Y)
    (F : Divisor X) (G : Divisor Y) (hf : F L = 0) (hg : Restriction ν.ι F G)
    (x : X.S) (hl : x ∈ L.locus) :
    LocalImage ν F x ⊆ FibreSections ν G x := by
  rintro s ⟨f, hloc, hr⟩ y hy
  rcases eq_or_ne s 0 with rfl | hs
  · exact .inl rfl
  refine .inr fun P hp => restrictionOrder hx ν.ι P s hs ?_ hr hg
  exact hloc.imp_right fun h Q hQ => h Q
    (hQ.trans ((ν.ι.base.hom.map_specializes hp).trans (specializes_of_eq hy)))

section
variable {S : Variety k} {L : Prime X}

open ResidueGlue in
-- @proof cmp:lift | 3373 | research
/-- On a birational model with smooth strict transform, a fixed multiple of
the bad divisor suffices for lifting all large Frobenius traces into the
original restricted system in the specified weight. -/
theorem residueLifting [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (f : Modification X W) (hw : IsAffine W.S) (hx : IsNormal X.S)
    (ν : Normalization L S) (D₀ : Divisor X) (hD₀ : D₀ L = 0)
    (Y V : Variety k) (g : Modification Y X) (hY : IsNormal Y.S)
    (L' : Prime Y) (hL : g.f L'.val = L.val) (ν' : Normalization L' V)
    (j : IsClosedImmersion ν'.ι) (h : Modification V S)
    (comm : ν'.ι ≫ g.f = h.f ≫ ν.ι)
    (K : Frame Y (n+1)) (R : Frame V n) (hr : Residue ν' K R)
    (D : Divisor Y) (D' A : Divisor V)
    (hamp : Ample (g.f ≫ f.f) D) (hD : D L' = 0) (hrD : Restriction ν'.ι D D')
    (hpush : PushesTo g (K.K + L'.divisor + RoundUp D) D₀)
    (hA : Cartier A) (hpos : 0 ≤ A)
    (hgood : ∀ x : V.S, x ∉ support A → SNCAt L'.divisor (ν'.ι x)) :
    ∃ a₀ : ℕ, 0 < a₀ ∧ ∃ e₀ : ℕ, ∀ e ≥ e₀,
      ∀ b ∈ Sections (R.K + RoundUp ((p^e) • D') - a₀ • A),
        ∀ z : V.F, Trace R (p^e) b z → h.pull.symm z ∈ Image ν D₀ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu,huc,hug,heq⟩ := period hY hD hrD
  obtain ⟨l,hl,hl'⟩ := Session5.ampleMultiple
    (Bounded.rationalOfQCartier (show QCartier D from ⟨u,hu,huc⟩)) hamp
  let d := l*u
  have hd : 0 < d := Nat.mul_pos hl hu
  have ha : AmpleCartier (g.f ≫ f.f) (d • D) := by
    rw [show d = u*l from Nat.mul_comm _ _,mul_smul]
    exact Session5.natAmpleCartier hl' hu
  have hc : Cartier (d • D') := by rw [show d = l*u from rfl,mul_smul]; exact cartierNat hug _
  have heq' (y : V.S) : ∃ (t : Y.F) (s : V.F),
      LocalEquation (d • D) (ν'.ι y) t ∧ LocalEquation (d • D') y s ∧ RestrictsFunction ν'.ι t s := by
    obtain ⟨t,s,ht,hs,h⟩ := heq y
    rw [show d = l*u from rfl,mul_smul,mul_smul]
    exact ⟨_,_,Lattice.eqnPow ht _,Lattice.eqnPow hs _,restrictPow h _⟩
  obtain ⟨a,hab⟩ := residueCost hY ν' j K R hr D D' A hD hrD hA hpos hgood d
  let M (i : Fin d) := Lattice.divisorial hY
    (K.K+L'.divisor+RoundUp (i.val • D)-L'.divisor)
  have hπ : ProjectiveOver (g.f ≫ f.f) := (Resolution.compose f g).projective
  have hzero : Nef (g.f ≫ f.f) 0 :=
    (nefCurveCriterion _ hπ hY _ (Session1.realCartier cartierZero)).mpr
      (fun C _ => (Session1.degree_zero hY C).ge)
  choose N hN using fun i => keelerVanishing hp _ hπ hw hY (M i) _ ha
  refine ⟨a+1,Nat.succ_pos _,Finset.univ.sup N*d,fun e he b hb z hz => ?_⟩
  let i : Fin d := ⟨p^e % d,Nat.mod_lt _ hd⟩
  let m := p^e / d
  have hq : p^e = i.val + m*d := by
    dsimp [i,m]; rw [Nat.mul_comm _ d,Nat.mod_add_div]
  have hlarge : N i ≤ m := (Finset.le_sup (Finset.mem_univ i)).trans
    ((Nat.le_div_iff_mul_le hd).mpr (he.trans (Nat.lt_pow_self hp.one_lt).le))
  have hvan := hN i m hlarge _ cartierZero hzero
  rw [add_zero] at hvan
  have hb' : b ∈ Sections (R.K+RoundUp ((i.val+m*d) • D')-a • A) := by
    rw [← hq]
    exact fun y => localMono (sub_le_sub_left (by
      rw [succ_nsmul]; exact le_add_of_nonneg_right hpos) _) (hb y)
  apply pushImage hx hY g h comm hD₀ hpush
  apply traceImage hY K R hr D e b z _ hz
  rw [hq]
  exact liftPeriod hY K R hr hD d ha.1 hc heq' (a • A) i.val m (hab _ i.isLt) hvan b hb'

end

def TraceBoundary (p : ℕ) (V : Chart M D) (e : ℕ) (Θ : Divisor V.Y) : Prop :=
  0 < e ∧ 0 ≤ Θ ∧ RationalDiv Θ ∧ Θ.support ⊆ V.B.support ∧
  (∀ E, Θ E < 1) ∧ Cartier ((p^e-1) • (V.K.K + Θ)) ∧
  (∀ E ∈ V.B.support, V.Γ E + V.R E < Θ E) ∧
  ∀ y : V.Y.S, ∃ w, Local ((1 - ((p^e : ℕ) : ℝ)) • (V.K.K+Θ)) y w ∧
    Trace V.K (p^e) w 1

-- @supports cmp:approx cmp:advance
-- @proof cmp:sncTrace | 3464 | hard
/-- Terminality over the old model gives room for a boundary with denominator
dividing a Frobenius power minus one. The smooth monomial trace is onto at
every point of this boundary. -/
theorem sncTraceBoundary [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (V : Chart M D) : ∃ (e : ℕ) (Θ : Divisor V.Y), TraceBoundary p V e Θ := by
  apply sncBoundary hp V.normal V.K V.B (V.Γ+V.R) V.bad.2.2
  intro E
  rw [Finsupp.add_apply,V.exc]
  split
  · rename_i hex
    have ht := M.terminal V.Y V.normal V.μ E
      (lt_of_le_of_ne (centrePositive V.μ E) (Ne.symm hex)) (1 - V.Γ E)
      ⟨V.K.K,frameCanonical V.K,V.crepant.1,by
        rw [show 1 + V.K.K E - (1 - V.Γ E) = (V.K.K+V.Γ) E by
          rw [Finsupp.add_apply]; ring]
        exact V.crepant.2 E⟩
    linarith
  · have hn := M.crepant.2.2.2.1.1
    obtain ⟨L,hL,hl,hk⟩ := M.crepant.2.2.2.2.2 V.Y V.normal V.μ
    have he := (canonicalLift V.μ hn V.normal M.KZ M.crepant.1).unique
      ⟨hL,hl⟩ ⟨frameCanonical V.K,V.crepant.1⟩
    obtain ⟨d,hd,hlt⟩ := hk E
    rw [he,hd.unique (V.crepant.2 E) hn,Finsupp.add_apply] at hlt
    linarith

/-- The approximation error is bounded and the trace margin dominates one
fixed positive multiple of the bad divisor throughout the sequence. -/
def TraceSequence (V : Chart M D) (P Θ : Divisor V.Y) (m : ℕ → ℕ)
    (J : ℕ → Divisor V.Y) : Prop :=
  StrictMono m ∧ (∀ i, Allowed A (m i) ∧ Cartier (J i)) ∧
    ∃ c b : ℝ, 0 < c ∧ 0 < b ∧ ∀ i,
      c • V.B ≤ m i • P - J i + Θ - V.Γ ∧
      -(b • V.B) ≤ m i • P - J i ∧ m i • P - J i ≤ b • V.B

-- @supports cmp:advance
-- @proof cmp:highTraces | 3485 | hard
/-- Uniform twisting for the surjective smooth trace gives generation and
trace preimages in all iterates for every sufficiently late weight. -/
theorem highTracePreimages [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (V : Chart M D) (P Θ : Divisor V.Y) (m : ℕ → ℕ) (J : ℕ → Divisor V.Y)
    (ha : Ample (V.r.f ≫ A.g.f) P) (e : ℕ) (he : TraceBoundary p V e Θ)
    (hs : TraceSequence V P Θ m J) :
    ∃ N : ℕ, ∀ i ≥ N, Generated (V.r.f ≫ A.g.f) (J i) ∧
      ∀ f ∈ Sections (J i), ∀ j : ℕ, let q := (p^e)^j
        ∃ b ∈ Sections (q • J i - (q-1) • (V.K.K + Θ)), Trace V.K q b f := by
  have := A.affine
  have := A.finite
  have hu := isAffine_of_isAffineHom A.base
  have hπ : ProjectiveOver (V.r.f ≫ A.g.f) := (Resolution.compose A.g V.r).projective
  obtain ⟨he,hΘ,hq,_,_,hc,_,htr⟩ := he
  have ht : Cartier ((1 - ((p^e : ℕ) : ℝ)) • (V.K.K + Θ)) := by
    have hp' : 1 ≤ p^e := pow_pos hp.pos _
    have heq : (1 - ((p^e : ℕ) : ℝ)) • (V.K.K + Θ) =
        (-1 : ℤ) • ((p^e-1) • (V.K.K + Θ)) := by
      rw [neg_one_zsmul,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_sub hp',Nat.cast_one,
        ← neg_smul,neg_sub]
    rw [heq]
    exact cartierInt hc _
  obtain ⟨I,hI,hg⟩ := uniformTrace hp he _ hπ hu V.normal V.K Θ hΘ hq ht
  have heI : I = ⊤ := (Scheme.IdealSheafData.support_eq_bot_iff I).mp
    (bot_unique fun x hx => False.elim (hI x (htr x) hx))
  subst I
  obtain ⟨hm,hJ,_,b,_,_,h⟩ := hs
  have hJ' (i) := (hJ i).2
  have ham := supportedMargin V.normal (fun x => (V.bad.2.2 x).1) hπ P ha m hm J hJ'
    V.B b (fun i => (h i).2)
  obtain ⟨N,hN⟩ := hg J hJ' ham
  exact ⟨N,fun i hi => ⟨generatedOfProduct V.normal (hJ' i) (hN i hi).1,
    fun f hf j => (hN i hi).2 j f (topIdealSection hf)⟩⟩

/-- Ambient model used for one fixed degree after approximating on V.
The divisor on the strict transform includes the positive margin needed
to absorb a fixed cost of residue lifting. -/
structure LiftModel (V : Chart M D) (m : ℕ) (J Θ : Divisor V.Y) where
  Y : Variety k
  Z : Variety k
  normal : IsNormal Y.S
  g : Modification Y A.X
  L : Prime Y
  ν : Normalization L Z
  closed : IsClosedImmersion ν.ι
  h : Modification Z V.Y
  a : Modification Z A.S
  eq : g.f L.val = A.L.val ∧ ν.ι ≫ g.f = a.f ≫ A.ν.ι ∧ a.f = h.f ≫ V.r.f
  K : Frame Y (n+1)
  R : Frame Z n
  residue : Residue ν K R ∧ PushesTo h R.K V.K.K
  F : Divisor Y
  G : Divisor Z
  B : Divisor Z
  positive : Ample (g.f ≫ A.smallMap.f) F ∧ F L = 0 ∧ Restriction ν.ι F G
  push : PushesTo g (K.K + L.divisor + RoundUp F) (m • A.P)
  bad : PullsTo h V.B B ∧ Cartier B ∧ 0 ≤ B ∧
    ∀ z : Z.S, z ∉ support B → SNCAt L.divisor (ν.ι z)
  error : ∃ (c : ℝ) (H P : Divisor Z), 0 < c ∧ PullsTo h (V.K.K + Θ) H ∧
    PullsTo h J P ∧ c • B ≤ G - (P-H) ∧ ∀ E, R.K E < H E → E ∈ B.support

abbrev Chart.ambient (V : Chart M D) : Ambient.Input A V.Y :=
  ⟨V.r,V.normal,V.B,V.bad.1,V.bad.2.1,V.K,
    PushesTo.compose V.cr.symm A.ν.normal M.crepant.2.2.2.1.1 M.crepant.2.1 V.crepant.1,
    V.good⟩

theorem Chart.composite (V : Chart M D) :
    PullsTo V.r (A.R.K + A.Δ) (V.K.K+V.Γ) :=
  PullsTo.compose V.cr.symm A.ν.normal M.crepant.2.2.2.1.1
    M.crepant.2.2.1 V.crepant.2 A.klt.1.2.2

theorem Chart.lowerAt (V : Chart M D) {l : ℕ} (U : Ambient.Model V.ambient l)
    {P : Divisor V.Y} (hs : Below A V.r l P) (E : Prime U.Z) {b : ℝ}
    (hb : PullbackCoeff U.h P E b) : (l:ℝ)*b ≤ U.N E := by
  obtain ⟨_,⟨s,hs',rfl⟩,hn,h⟩ := hs _ U.ν.normal U.h E b hb
  have he := V.r.pull_comp U.h U.a U.eq.2.2.symm s
  rw [he] at h
  have hl := sectionAtPrime (U.sections s hs') (by rw [← he];exact (map_ne_zero _).mpr hn) E
  linarith only [hl,h]

set_option maxHeartbeats 1600000 in
-- @supports cmp:advance cmp:lift
-- @proof cmp:ambientMargin | 3488 | research
/-- With the degree fixed first, choose an approximation and a small
exceptional perturbation on an ambient model with the required rounded
pushforward and strictly positive residue margin. -/
theorem ambientMargin [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : InRange p A.X) (V : Chart M D) (P Θ J : Divisor V.Y)
    (hs : Approximable A V.r V.B P) (e : ℕ) (he : TraceBoundary p V e Θ)
    (m : ℕ) (hm : Allowed A m) (hj : Cartier J) (c : ℝ) (hc : 0 < c)
    (h : c • V.B ≤ m • P - J + Θ - V.Γ) : Nonempty (LiftModel V m J Θ) := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm.1
  let ε := c/4/(m:ℝ)
  have hε : 0 < ε := div_pos (by linarith) hm'
  obtain ⟨l,hl,hlo⟩ := hs ε hε
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl.1
  let r := (m:ℚ)/l
  have hr : 0 < r := div_pos (Nat.cast_pos.mpr hm.1) (Nat.cast_pos.mpr hl.1)
  have hrl : (r:ℝ)*l = m := by simp [r,div_mul_cancel₀ _ hl'.ne']
  obtain ⟨U⟩ := Ambient.model hp V.ambient l
  obtain ⟨H,hH,_⟩ := pullbackExists V.normal U.ν.normal U.h _ (V.real (V.K.K+Θ))
  obtain ⟨J',hJ,_⟩ := pullbackExists V.normal U.ν.normal U.h J (V.real J)
  obtain ⟨Z,hZ,_⟩ := pullbackExists V.normal U.ν.normal U.h _ (V.real (V.K.K+V.Γ))
  have ha : PullsTo U.a (A.R.K+A.Δ) Z := PullsTo.compose U.eq.2.2.symm
    A.ν.normal V.normal V.composite hZ A.klt.1.2.2
  have hn : PullsTo U.a (-(A.R.K+A.Δ)) (-Z) := by
    intro Q
    simpa only [neg_one_smul,Finsupp.neg_apply,neg_one_mul] using coeffSmul (ha Q) (-1)
  let K := A.K.K + A.L.divisor + A.B
  have hk : QCartier (-K) := by
    obtain ⟨d,hd,hc,_⟩ := A.adj.2.2.2
    refine ⟨d,hd,?_⟩
    rw [smul_neg]
    simpa only [neg_one_zsmul] using cartierInt hc (-1)
  have hz : (-K) A.L = 0 := by
    simp [K,A.adj.1.1,A.adj.2.1,Prime.divisor]
  have heq : (r:ℝ) • l • A.P + -K = m • A.P - (A.K.K+A.L.divisor+A.B) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ l,smul_smul,hrl,Nat.cast_smul_eq_nsmul,sub_eq_add_neg]
  have hr' : ProperRestriction A.ν.ι (-K) (-(A.R.K+A.Δ)) := by
    have h' := rationalProper A.adj.2.2.2
    simpa only [sub_self,zero_sub] using Adjunction.properSub (Adjunction.properSub h' h') h'
  obtain ⟨F,G,hF,hFL,hG,hpush,hmargin⟩ := U.weight r hr (Ambient.negative A) hk hz
    (integralOfCartier hm.2) A.adj.2.2.1 A.Bsmall heq hr' hn (c/4) (by linarith)
  refine ⟨⟨U.Y,U.Z,U.normal,U.g,U.L,U.ν,U.closed,U.h,U.a,U.eq,U.K,U.R,U.residue,F,G,U.B,
    ⟨hF,hFL,hG⟩,hpush,⟨U.bad.1,U.bad.2.1,U.bad.2.2,fun z _ => U.snc z⟩,
    c/2,H,J',by linarith,hH,hJ,?_,?_⟩⟩
  · intro Q
    obtain ⟨b,hb⟩ := coeffExists U.h Q (V.real P)
    have hlb := V.lowerAt U hlo Q (coeffSub hb (coeffSmul (U.bad.1 Q) ε))
    have hlow := mul_le_mul_of_nonneg_left hlb (show 0 ≤ (r:ℝ) by exact_mod_cast hr.le)
    rw [← mul_assoc,hrl] at hlow
    have he : 0 ≤ (m:ℝ) • P - J + (V.K.K+Θ) - (V.K.K+V.Γ) - c • V.B := by
      rw [Nat.cast_smul_eq_nsmul,show m • P - J + (V.K.K+Θ) - (V.K.K+V.Γ) =
        m • P - J + Θ - V.Γ by abel]
      exact sub_nonneg.mpr h
    have hcmp := (coeffSub (coeffSub (coeffAdd (coeffSub (coeffSmul hb (m:ℝ))
      (hJ Q)) (hH Q)) (hZ Q)) (coeffSmul (U.bad.1 Q) c)).nonneg V.normal he
    have hmE : (m:ℝ)*ε = c/4 := mul_div_cancel₀ _ hm'.ne'
    rw [mul_sub,← mul_assoc,hmE] at hlow
    have haux := hmargin Q
    change ((c/2) • U.B) Q ≤ (G-(J'-H)) Q
    simp only [Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.neg_apply,
      smul_eq_mul] at haux ⊢
    linarith only [hlow,haux,hcmp]
  intro E hE
  by_contra hne
  have hz' := Finsupp.notMem_support_iff.mp hne
  let Q : Prime V.Y := ⟨_,U.off E hz'⟩
  have hq : V.B Q = 0 := ((U.bad.1.pushesTo V.normal U.ν.normal Q E rfl).symm.trans hz')
  have hΘ : Θ Q = 0 := Finsupp.notMem_support_iff.mp
    fun h' => Finsupp.mem_support_iff.mp (he.2.2.2.1 h') hq
  have hK : U.R.K E = V.K.K Q := U.residue.2 Q E rfl
  rw [hK,hH.pushesTo V.normal U.ν.normal Q E rfl,Finsupp.add_apply,hΘ,add_zero] at hE
  exact (lt_irrefl _ hE)

-- @supports cmp:advance cmp:lower
-- @proof cmp:absorb | 3502 | standard
/-- A strictly positive error on the bad components absorbs both the
negative canonical correction and any fixed multiple needed for residue
lifting when the trace power is sufficiently large. -/
theorem absorbError (B G K P H : Divisor X) (hb : 0 ≤ B) (c : ℝ) (hc : 0 < c)
    (h : c • B ≤ G - (P-H)) (hs : ∀ E, K E < H E → E ∈ B.support) (a : ℕ) :
    ∃ N : ℕ, ∀ q ≥ N, q • P - (q-1) • H ≤ K + RoundUp (q • G) - a • B := by
  have bound : ∀ E ∈ B.support, ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
      H E - K E + a * B E ≤ (q : ℝ) * (c * B E) := by
    intro E hE
    have hp : 0 < B E := lt_of_le_of_ne (hb E) (Finsupp.mem_support_iff.mp hE).symm
    obtain ⟨N, hN⟩ := exists_nat_gt ((H E - K E + a * B E) / (c * B E))
    refine ⟨N, fun q hq => (div_le_iff₀ (mul_pos hc hp)).mp ?_⟩
    exact hN.le.trans (by exact_mod_cast hq)
  choose! N hN using bound
  refine ⟨B.support.sup N + 1, fun q hq E => ?_⟩
  have hq' : 1 ≤ q := by omega
  have hh : H E - K E + a * B E ≤ (q : ℝ) * (c * B E) := by
    by_cases hE : E ∈ B.support
    · exact hN E hE q ((Finset.le_sup hE).trans (by omega))
    · have hle := le_of_not_gt (mt (hs E) hE)
      rw [Finsupp.notMem_support_iff.mp hE]
      simpa using sub_nonpos.mpr hle
  have he := h E
  have hceil := Int.le_ceil ((q : ℝ) * G E)
  simp only [RoundUp, Finsupp.mapRange_apply, Finsupp.sub_apply, Finsupp.add_apply,
    Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_sub hq', Nat.cast_one] at he ⊢
  linarith only [hh, hceil, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg q)]

-- @supports cmp:advance
-- @proof cmp:tracedInclusion | 3510 | hard
/-- On an ambient model with the prescribed error, every sufficiently
high trace of a section in the indicated twist belongs to the restricted system. -/
theorem tracedInclusion [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (V : Chart M D) (m : ℕ) (J Θ : Divisor V.Y) (hj : Cartier J)
    (e : ℕ) (he : TraceBoundary p V e Θ) (B : LiftModel V m J Θ) :
    ∃ N : ℕ, ∀ j ≥ N, let q := (p^e)^j
      ∀ b ∈ Sections (q • J - (q-1) • (V.K.K + Θ)), ∀ f : V.Y.F,
        Trace V.K q b f → f ∈ Leading A V.r m := by
  obtain ⟨a,_,e₀,hl⟩ := residueLifting hp A.smallMap A.affine A.normalX A.ν (m • A.P)
    (by simp [A.Pavoids]) B.Y B.Z B.g B.normal B.L B.eq.1 B.ν B.closed B.a B.eq.2.1
    B.K B.R B.residue.1 B.F B.G B.B B.positive.1 B.positive.2.1 B.positive.2.2 B.push
    B.bad.2.1 B.bad.2.2.1 B.bad.2.2.2
  obtain ⟨c,H,P,hc,hH,hP,hpos,hbad⟩ := B.error
  obtain ⟨N,hN⟩ := absorbError B.B B.G B.R.K P H B.bad.2.2.1 c hc hpos hbad a
  refine ⟨max e₀ N,fun j hj => ?_⟩
  let q := (p^e)^j
  have hq : 0 < q := pow_pos (pow_pos hp.pos _) _
  have hjq : N ≤ q := (le_of_max_le_right hj).trans
    (Nat.lt_pow_self (one_lt_pow₀ hp.one_lt he.1.ne')).le
  have hje : e₀ ≤ e*j := (le_of_max_le_left hj).trans
    (by simpa using Nat.mul_le_mul_right j he.1)
  have hl' := hl (e*j) hje
  rw [pow_mul] at hl'
  have hpu : PullsTo B.h (q • J - (q-1) • (V.K.K+Θ)) (q • P - (q-1) • H) := by
    intro E
    have ht := coeffSub (coeffSmul (hP E) (q : ℝ)) (coeffSmul (hH E) ((q-1 : ℕ) : ℝ))
    simpa only [Nat.cast_smul_eq_nsmul,Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul] using ht
  dsimp only
  intro b hb f hf
  obtain ⟨d,hd,htr⟩ := liftTrace B.h V.normal B.ν.normal V.K B.R B.residue.2 hpu hq hb hf
  have him := hl' d (fun x => localMono (hN q hjq) (hd x)) _ htr
  refine ⟨_,him,?_⟩
  apply B.h.pull.injective
  rw [V.r.pull_comp B.h B.a B.eq.2.2.symm,RingEquiv.apply_symm_apply]

-- @supports cmp:advance
-- @proof cmp:generationBound | 3513 | standard
/-- When the restricted system contains all sections of a generated
Cartier divisor, the normalized moving divisor dominates its quotient
by the positive degree at every divisorial valuation. -/
theorem generationBound (A : Setup k n) (g : Modification Y A.S) (hY : IsNormal Y.S)
    (m : ℕ) (hm : Allowed A m) (J : Divisor Y) (hj : Generated (g.f ≫ A.g.f) J)
    (hs : Sections J ⊆ Leading A g m) : Below A g m ((m : ℝ)⁻¹ • J) := by
  intro Z hn a E b hb
  have := A.affine
  have := A.finite
  have := isAffine_of_isAffineHom A.base
  obtain ⟨f, hf, hf0, V, hv, he⟩ := hj.2 ⟨⊤, isAffineOpen_top _⟩ (a.f E.val) trivial
  have hl : f ∈ Sections J := by
    intro x
    simpa using sectionOn.mp hf x (by trivial)
  refine ⟨f, hs hl, hf0, ?_⟩
  have hf' : PullbackCoeff a J E (-(ord E (a.pull f) : ℝ)) := by
    refine ⟨V, 1, fun _ => -1, fun _ => f, hv, fun _ => hf0, fun P hP => ?_, by simp⟩
    have ht := he P hP
    simp only [Nat.cast_one, one_mul] at ht
    simp only [Finset.univ_unique, Finset.sum_singleton, neg_mul, one_mul]
    linarith
  have hr := Session1.realSmul (Session1.realCartier hj.1) (m : ℝ)⁻¹
  rw [(pullbackCoeffUnique hY hn a E _ hr).unique hb (coeffSmul hf' _)]
  rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hm.1.ne'), one_mul, add_neg_cancel]

-- @supports cmp:approx
-- @proof cmp:advance | 3481 | hard
/-- An approximable ample class with a uniform trace margin advances to
actual sections and hence to normalized moving divisor bounds along the sequence. -/
theorem advance [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : InRange p A.X) (V : Chart M D) (P Θ : Divisor V.Y)
    (m : ℕ → ℕ) (J : ℕ → Divisor V.Y) (e : ℕ) (he : TraceBoundary p V e Θ)
    (ha : Ample (V.r.f ≫ A.g.f) P) (hb : Approximable A V.r V.B P)
    (hs : TraceSequence V P Θ m J) :
    ∃ N : ℕ, ∀ i ≥ N, Sections (J i) ⊆ Leading A V.r (m i) ∧
      Below A V.r (m i) ((m i : ℝ)⁻¹ • J i) := by
  obtain ⟨N, hN⟩ := highTracePreimages hp V P Θ m J ha e he hs
  refine ⟨N, fun i hi => ?_⟩
  obtain ⟨hg, hl⟩ := hN i hi
  obtain ⟨hm, hj⟩ := hs.2.1 i
  obtain ⟨c, _, hc, _, h⟩ := hs.2.2
  obtain ⟨B⟩ := ambientMargin hp hd V P Θ (J i) hb e he (m i) hm hj c hc (h i).1
  obtain ⟨j, ht⟩ := tracedInclusion hp V (m i) (J i) Θ hj e he B
  have hsub : Sections (J i) ⊆ Leading A V.r (m i) := by
    intro f hf
    obtain ⟨b, hb', ht'⟩ := hl f hf j
    exact ht j le_rfl b hb' f ht'
  exact ⟨hsub, generationBound A V.r V.normal (m i) hm (J i) hg hsub⟩

-- @supports cmp:approx
-- @proof cmp:finitePrimes | 3526 | standard
/-- For any finite set of primes on the terminalization, one common
divisible degree approaches all the limiting orders to prescribed positive
tolerances. -/
theorem simultaneousOrders (A : Setup k n) (M : Envelope A)
    (H : Divisor M.V) (G : Divisor M.Z) (hh : PullsTo M.π M.H H) (hg : PushesTo M.μ H G)
    (s : Finset (Prime M.Z)) (ε : Prime M.Z → ℝ) (he : ∀ E ∈ s, 0 < ε E)
    (i : ℕ) (hi : Allowed A i) :
    ∃ j : ℕ, Allowed A j ∧ i ∣ j ∧ ∀ E ∈ s, ∃ f ∈ Leading A M.r j,
      f ≠ 0 ∧ (ord E f : ℝ) + j * G E < j * ε E := by
  have near (E : Prime M.Z) (hE : E ∈ s) : ∃ (m : ℕ) (f : A.S.F), 0 < m ∧
      f ∈ Image A.ν (m • A.P) ∧ f ≠ 0 ∧
        (ord E (M.r.pull f) : ℝ) + m * G E < m * ε E := by
    obtain ⟨_, ⟨m, a, hm, _, ⟨f, hf, hfn, rfl⟩, rfl⟩, _, hl⟩ :=
      (M.sharp H G hh hg E).exists_between (lt_add_of_pos_right _ (he E hE))
    refine ⟨m, f, hm, hf, hfn, ?_⟩
    rw [div_lt_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)] at hl
    linarith
  choose! m f hm hf hfn hb using near
  let d := ∏ E ∈ s, m E
  have hd : 0 < d := Finset.prod_pos hm
  refine ⟨d*i, ⟨mul_pos hd hi.1, by rw [mul_smul]; exact cartierNat hi.2 _⟩,
    dvd_mul_left _ _, fun E hE => ?_⟩
  have hdiv : m E ∣ d*i := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem m hE) _
  obtain ⟨b, hbe⟩ := hdiv
  have hpos : 0 < b := Nat.pos_of_ne_zero fun hz =>
    (mul_pos hd hi.1).ne' (by rw [hbe, hz, mul_zero])
  rw [hbe, mul_comm (m E)]
  refine ⟨M.r.pull (f E ^ b), ⟨_, by rw [mul_smul]; exact imagePow (hf E hE) b, rfl⟩,
    (map_ne_zero _).mpr (pow_ne_zero _ (hfn E hE)), ?_⟩
  rw [map_pow, ord, Scheme.ord_pow]
  push_cast
  have ha := hb E hE
  unfold ord at ha
  linarith only [mul_lt_mul_of_pos_left ha (by exact_mod_cast hpos : (0 : ℝ) < b)]

-- @supports cmp:approx
-- @proof cmp:minimum | 3538 | hard
/-- Along the segment from the upper class to the moving part minus an
effective error, the set of approximable parameters has a least element. -/
theorem leastParameter (V : Chart M D) (i : ℕ) (N E : Divisor V.Y)
    (h : FreePart A V.r i N) (he : 0 ≤ E)
    (hs : (V.H - N + E).support ⊆ V.B.support) :
    ∃ b : ℝ, IsLeast {x : ℝ | x ∈ Set.Icc 0 1 ∧
      Approximable A V.r V.B (V.H - x • (V.H-N+E))} b := by
  let G := V.H - N + E
  let S := {x : ℝ | x ∈ Set.Icc 0 1 ∧ Approximable A V.r V.B (V.H - x • G)}
  have h1 : 1 ∈ S := by
    refine ⟨⟨zero_le_one, le_rfl⟩, fun ε hε => ⟨i, h.1, belowMono V (freeBelow V h) ?_⟩⟩
    intro P
    simp only [one_smul, G, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have hp : 0 ≤ E P := he P
    have hp' : 0 ≤ V.B P := V.bad.2.1 P
    linarith [mul_nonneg hε.le hp']
  have hs0 : 0 ∈ lowerBounds S := fun _ hx => hx.1.1
  have hb := isGLB_csInf (Set.nonempty_of_mem h1) ⟨0, hs0⟩
  refine ⟨sInf S, ⟨⟨hb.2 hs0, hb.1 h1⟩, ?_⟩, hb.1⟩
  obtain ⟨c, hc, hbound⟩ := supportBound V.B G V.bad.2.1 hs
  apply closedApproximation V
  intro ε hε
  obtain ⟨t, ht, ht'⟩ := (isGLB_lt_iff hb).mp (lt_add_of_pos_right _ (div_pos hε hc))
  refine ⟨_, ht.2, fun P => ?_⟩
  have hp : G P ≤ c * V.B P := hbound P
  have hp' : 0 ≤ V.B P := V.bad.2.1 P
  have he' : (t - sInf S) * c ≤ ε :=
    ((lt_div_iff₀ hc).mp (by linarith : t - sInf S < ε / c)).le
  change (V.H - sInf S • G) P ≤ (V.H - t • G + ε • V.B) P
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr (hb.1 ht)),
    mul_le_mul_of_nonneg_right he' hp']

-- @supports cmp:approx
-- @proof cmp:transverse | 3542 | standard
/-- Strict improvement off the exceptional primes becomes strict improvement
on every bad component after adding the reduced exceptional divisor and
scaling the difference by a sufficiently small positive rational. -/
theorem transverseImprovement (V : Chart M D) (N P : Divisor V.Y)
    (h : ∀ E ∈ V.B.support, ¬ Exceptional V.μ E → P E < N E) :
    ∃ τ : ℚ, 0 < τ ∧ ∀ E ∈ V.B.support, 0 < (V.R + (τ : ℝ) • (N-P)) E := by
  have hsmall : ∀ E ∈ V.B.support, ∃ t : ℝ, 0 < t ∧
      ∀ s : ℝ, 0 < s → s < t → 0 < (V.R + s • (N-P)) E := by
    intro E hE
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul, V.exc]
    split
    · refine ⟨1 / (|N E - P E| + 1), by positivity, fun s hs hst => ?_⟩
      have hu := (lt_div_iff₀ (by positivity : 0 < |N E - P E| + 1)).mp hst
      linarith [mul_le_mul_of_nonneg_left (neg_le_abs (N E - P E)) hs.le]
    · rename_i he
      exact ⟨1, one_pos, fun s hs _ => by simpa using mul_pos hs (sub_pos.mpr (h E hE he))⟩
  choose! t ht using hsmall
  by_cases hn : V.B.support.Nonempty
  · obtain ⟨E, hE, hmin⟩ := Finset.exists_min_image V.B.support t hn
    obtain ⟨τ, hτ, hτ'⟩ := exists_rat_btwn (ht E hE).1
    exact ⟨τ, by exact_mod_cast hτ, fun F hF =>
      (ht F hF).2 _ hτ (hτ'.trans_le (hmin F hF))⟩
  · exact ⟨1, one_pos, fun E hE => (hn ⟨E, hE⟩).elim⟩

-- @supports cmp:approx
-- @proof cmp:roundSequence | 3549 | hard
/-- Simultaneous approximation in divisible degrees gives integral weights
whose error after subtracting the reduced exceptional divisor tends to zero.
They retain a uniform positive trace margin. -/
theorem roundingSequence {p : ℕ} (V : Chart M D) (P Θ : Divisor V.Y)
    (hs : P.support ⊆ V.B.support) (e : ℕ) (he : TraceBoundary p V e Θ) :
    ∃ (m : ℕ → ℕ) (J : ℕ → Divisor V.Y), TraceSequence V P Θ m J ∧
      ∀ ε : ℝ, 0 < ε → ∃ i₀, ∀ i ≥ i₀,
        -(ε • V.B) ≤ J i - m i • P - V.R ∧ J i - m i • P - V.R ≤ ε • V.B := by
  have hc : ∀ E : Prime V.Y, Cartier E.divisor :=
    Dilution.primeCartierOnRegular V.normal (fun x => (V.bad.2.2 x).1)
  have hR : Cartier V.R := by
    have eq : V.R = ∑ E ∈ V.R.support, E.divisor := by
      ext E
      rw [Finset.sum_apply']
      by_cases h : E ∈ V.R.support
      · rw [Finset.sum_eq_single_of_mem E h]
        · have hne := Finsupp.mem_support_iff.mp h
          rw [V.exc] at hne ⊢
          split
          · simp [Prime.divisor]
          · rename_i hne'
            simp [hne'] at hne
        · intro P _ hne
          simp [Prime.divisor, hne]
      · rw [Finsupp.notMem_support_iff.mp h]
        symm
        apply Finset.sum_eq_zero
        intro P hp
        have hne : P ≠ E := by rintro rfl; contradiction
        simp [Prime.divisor, hne]
    rw [eq]
    exact cartierSum _ _ hc
  have hR0 : 0 ≤ V.R := by
    intro E
    rw [Finsupp.zero_apply, V.exc]
    split <;> simp
  have hsup : (Θ - V.Γ - V.R).support ⊆ V.B.support := by
    intro E hE
    by_contra h
    exact Finsupp.mem_support_iff.mp hE (by
      simp [Finsupp.notMem_support_iff.mp (mt (fun a => he.2.2.2.1 a) h),
        Finsupp.notMem_support_iff.mp (mt (fun a => V.supp.2.1 a) h),
        Finsupp.notMem_support_iff.mp (mt (fun a => V.supp.1 a) h)])
  obtain ⟨c, hc0, hsmall⟩ := uniformMargin V.B _ V.bad.2.1 hsup (fun E hE => by
    simp only [Finsupp.sub_apply]
    linarith only [he.2.2.2.2.2.2.1 E hE])
  obtain ⟨b, hb, hb'⟩ := supportBound V.B V.R V.bad.2.1 V.supp.1
  obtain ⟨d, hd, hd'⟩ := A.index
  obtain ⟨m, J, hm, hJ, ha⟩ := roundCartier V.B P V.bad.1 V.bad.2.1 hs hc d hd
  obtain ⟨N, hN⟩ := ha (c/2) (half_pos hc0)
  refine ⟨fun i => m (N+i), fun i => J (N+i) + V.R,
    ⟨fun i j hij => hm (Nat.add_lt_add_left hij N), fun i => ?_,
      c/2, b+c/2, by positivity, by positivity, fun i => ?_⟩, ?_⟩
  · obtain ⟨hpos, hv, hcart⟩ := hJ (N+i)
    refine ⟨⟨hpos, ?_⟩, cartierAdd hcart hR⟩
    obtain ⟨l, hl⟩ := hv
    change Cartier (m (N+i) • A.P)
    rw [hl, mul_comm, mul_smul]
    exact cartierNat hd' l
  · have hpoint (E : Prime V.Y) := And.intro ((hN (N+i) (by omega)).1 E)
      ((hN (N+i) (by omega)).2 E)
    refine ⟨fun E => ?_, fun E => ?_, fun E => ?_⟩ <;>
      have hh := hpoint E <;> have hc' := hsmall E <;>
      have hr : 0 ≤ V.R E := hR0 E <;> have hb'' := hb' E <;>
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.neg_apply, smul_eq_mul, nsmul_eq_mul] at hh hc' hb'' ⊢ <;> linarith
  · intro ε hε
    obtain ⟨l, hl⟩ := ha ε hε
    refine ⟨l, fun i hi => ?_⟩
    rw [show J (N+i) + V.R - m (N+i) • P - V.R = J (N+i) - m (N+i) • P by abel]
    exact hl _ (by omega)

-- @supports cmp:approx
-- @proof cmp:mixWeights | 3562 | standard
/-- The small rational interpolation parameter is realized exactly as the
ratio of the second degree to the total after multiplying both systems by powers. -/
theorem mixingWeights (m j : ℕ) (hm : 0 < m) (hj : 0 < j)
    (τ : ℚ) (h : 0 < τ) (hτ : τ < m) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ (v*j : ℕ) / ((u*m+v*j : ℕ) : ℚ) = τ/m := by
  let x := (m : ℚ) * τ / ((j : ℚ) * (m - τ))
  have hx : 0 < x := div_pos (by positivity) (mul_pos (by positivity) (sub_pos.mpr hτ))
  have hn : 0 < x.num := Rat.num_pos.mpr hx
  have hd := x.den_pos
  have hr : (x.num.natAbs : ℚ) / x.den = x := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hn, Rat.num_div_den]
  unfold x at hr
  rw [div_eq_div_iff (by positivity) (mul_ne_zero (by positivity) (sub_ne_zero.mpr hτ.ne'))] at hr
  refine ⟨x.den, x.num.natAbs, hd, Int.natAbs_pos.mpr hn.ne', ?_⟩
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linarith only [hr]

-- @supports cmp:approx
-- @proof cmp:decrease | 3558 | hard
/-- If a positive parameter has a strict improving direction on every
nonexceptional component then combining the trace weights and a fixed
moving divisor makes a strictly smaller parameter approximable. -/
theorem improveParameter [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : InRange p A.X) (V : Chart M D) (G N : Divisor V.Y) (b : ℝ)
    (hb : 0 < b) (hs : G.support = V.B.support) (hG : 0 ≤ G)
    (ha : Ample (V.r.f ≫ A.g.f) (V.H - b • G))
    (h : Approximable A V.r V.B (V.H - b • G)) (j : ℕ) (hj : FreePart A V.r j N)
    (hsN : N.support ⊆ V.B.support)
    (ht : ∀ E ∈ V.B.support, ¬ Exceptional V.μ E → (V.H - b • G) E < N E) :
    ∃ x : ℝ, 0 ≤ x ∧ x < b ∧ Approximable A V.r V.B (V.H - x • G) := by
  let P := V.H - b • G
  have hsP : P.support ⊆ V.B.support := by
    intro E hE
    by_contra hn
    have h1 : V.H E = 0 := Finsupp.notMem_support_iff.mp (mt (fun a => V.supp.2.2 a) hn)
    have h2 : G E = 0 := Finsupp.notMem_support_iff.mp (by rwa [hs])
    exact Finsupp.mem_support_iff.mp hE (by simp [P, h1, h2])
  obtain ⟨τ, hτ, htrans⟩ := transverseImprovement V N P ht
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hsub : (V.R + (τ : ℝ) • (N-P)).support ⊆ V.B.support := by
    intro E hE
    by_contra hn
    have h1 : V.R E = 0 := Finsupp.notMem_support_iff.mp (mt (fun a => V.supp.1 a) hn)
    have h2 : N E = 0 := Finsupp.notMem_support_iff.mp (mt (fun a => hsN a) hn)
    have h3 : P E = 0 := Finsupp.notMem_support_iff.mp (mt (fun a => hsP a) hn)
    exact Finsupp.mem_support_iff.mp hE (by simp [h1, h2, h3])
  obtain ⟨c, hc, hdir⟩ := uniformMargin V.B _ V.bad.2.1 hsub htrans
  obtain ⟨d, hd', hG'⟩ := supportBound V.B G V.bad.2.1 hs.le
  obtain ⟨e, Θ, he⟩ := sncTraceBoundary hp V
  obtain ⟨m, J, hm, herr⟩ := roundingSequence V P Θ hsP e he
  obtain ⟨l, hl⟩ := advance hp hd V P Θ m J e he ha h hm
  obtain ⟨l', hl'⟩ := herr (c/2) (half_pos hc)
  let i := max l l'
  have hlow := (hl' i (le_max_right _ _)).1
  have hJ := (hl i (le_max_left _ _)).2
  have hi := (hm.2.1 i).1
  have hmi := hi.1
  let t : ℚ := m i * τ / (m i + τ)
  have ht0 : 0 < t := by unfold t; positivity
  have htm : t < m i := by
    unfold t
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [show (0 : ℚ) < m i by positivity]
  obtain ⟨u, v, hu, hv, hw⟩ := mixingWeights (m i) j hmi hj.1.1 t ht0 htm
  let r := u*m i+v*j
  have hr : 0 < r := Nat.add_pos_left (Nat.mul_pos hu hmi) _
  have hallow : Allowed A r := by
    refine ⟨hr, ?_⟩
    unfold r
    rw [add_smul, mul_smul, mul_smul]
    exact cartierAdd (cartierNat hi.2 u) (cartierNat hj.1.2 v)
  have hmix := combineBounds A V.r _ _ u v hi hj.1 hr _ _ (V.real _) (V.real _) hJ
    (freeBelow V hj)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hmi' : (0 : ℝ) < m i := by exact_mod_cast hmi
  have hov : ((v*j : ℕ) : ℝ) / r = (τ : ℝ) / (m i + τ) := by
    have hh : ((v*j : ℕ) : ℝ) / r = (t : ℝ) / m i := by
      unfold r
      simpa using congrArg (fun q : ℚ => (q : ℝ)) hw
    rw [hh]
    unfold t
    push_cast
    field_simp
  have hou : ((u*m i : ℕ) : ℝ) / r = (m i : ℝ) / (m i + τ) := by
    have hsum : ((u*m i : ℕ) : ℝ) / r + ((v*j : ℕ) : ℝ) / r = 1 := by
      rw [← add_div, ← Nat.cast_add]
      exact div_self hr'.ne'
    rw [hov] at hsum
    have hden := div_self (by positivity : (m i : ℝ) + τ ≠ 0)
    rw [add_div] at hden
    linarith
  let δ := min b (c / 2 / (d * (m i + τ)))
  have hδ : 0 < δ := lt_min hb (by positivity)
  refine ⟨b-δ, sub_nonneg.mpr (min_le_left _ _), sub_lt_self _ hδ, fun ε hε =>
    ⟨r, hallow, belowMono V hmix (fun E => ?_)⟩⟩
  have hδ' : δ * (d * (m i + τ)) ≤ c / 2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hpos : 0 ≤ V.B E := V.bad.2.1 E
  have h1 := hlow E
  have h2 := hdir E
  have h3 : G E ≤ d * V.B E := hG' E
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply,
    Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul, P] at h1 h2 ⊢
  change _ ≤ ((u*m i : ℕ) : ℝ) / r * ((m i : ℝ)⁻¹ * J i E) + ((v*j : ℕ) : ℝ) / r * N E
  rw [hou, hov, ← mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ hmi'.ne',
    div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ (by positivity)]
  linarith only [h1, h2, mul_le_mul_of_nonneg_right hδ' hpos,
    mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ δ * (m i + (τ : ℝ))),
    mul_nonneg (mul_nonneg hε.le hpos) (by positivity : (0 : ℝ) ≤ m i + τ)]

-- @supports cmp:approx
-- @proof cmp:uniformError | 3568 | standard
/-- An inequality between two effective divisors with the same support
persists with one fixed comparison constant on every higher normal model. -/
theorem uniformError (hx : IsNormal X.S) (D E : Divisor X)
    (hd : Cartier D) (he : RCartier E) (hz : 0 ≤ D) (hs : E.support ⊆ D.support) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Y : Variety k), IsNormal Y.S → ∀ g : Modification Y X,
      ∀ D' E', PullsTo g D D' → PullsTo g E E' → E' ≤ c • D' := by
  obtain ⟨c, hc, hec⟩ := supportBound D E hz hs
  refine ⟨c, hc, fun Y hy g D' E' hD hE => ?_⟩
  have hr := Session1.realSub (Session1.realSmul (Session1.realCartier hd) c) he
  apply sub_nonneg.mp
  apply effectivePullback g hx hy _ _ hr (sub_nonneg.mpr hec)
  intro P
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  exact coeffSub (coeffSmul (hD P) c) (hE P)

/-! ## The shifted trace test, rationality and conductor -/

def Envelope.field (M : Envelope A) : A.S.F ≃+* M.T.F :=
  (M.r.pull.trans M.μ.pull).trans M.π.pull.symm

def Envelope.system (M : Envelope A) (J : Divisor A.X) (m : ℤ) : Set M.T.F :=
  M.field '' Image A.ν (m • A.P + J)

theorem envelopeOrder (M : Envelope A) (E : Prime M.T) (m : ℕ) (hm : Allowed A m)
    (s : A.S.F) (hs : s ∈ Image A.ν (m • A.P)) (hs0 : s ≠ 0) :
    0 ≤ (ord E (M.field s) : ℝ) + m * M.H E := by
  obtain ⟨P, hp, _⟩ := M.π.primeOver M.normal E
  obtain ⟨H, hh, hr, hpush⟩ := pullbackExists M.normal M.normalV M.π M.H
    (Session1.ampleReal M.ample)
  obtain ⟨d, hd⟩ := coeffExists (Modification.identity M.V) P hr
  have he := (identityCoeff H P hd).trans (hpush E P hp)
  have h := M.upper M.V M.normalV (Modification.identity M.V) P m hm.1 hm.2 H d hh hd
    _ ⟨s, hs, hs0, rfl⟩
  rw [he] at h
  rw [← M.π.ord_pull M.normal M.normalV P E hp]
  simpa [Envelope.field, Modification.identity] using h

theorem rationalOrder (M : Envelope A) (E : Prime M.T) (q : ℚ) (hq : 0 < q)
    (s : A.S.F) (hs : s ∈ Image A.ν ((q : ℝ) • A.P)) (hs0 : s ≠ 0) :
    0 ≤ (ord E (M.field s) : ℝ) + (q : ℝ) * M.H E := by
  obtain ⟨i, hi, hc⟩ := A.index
  let n := q.num.natAbs
  have hn : 0 < n := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
  have hd := q.den_pos
  have hq' : (n : ℝ) = q.den * (q : ℝ) := by
    have hh : (n : ℚ) / q.den = q := by
      unfold n
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos (Rat.num_pos.mpr hq), Rat.num_div_den]
    have hh' := (div_eq_iff (by positivity : (q.den : ℚ) ≠ 0)).mp hh
    rw [mul_comm] at hh'
    simpa only [Rat.cast_natCast, Rat.cast_mul] using congrArg (fun x : ℚ => (x : ℝ)) hh'
  have hm : Allowed A (n*i) := ⟨Nat.mul_pos hn hi, by rw [mul_smul]; exact cartierNat hc _⟩
  have hpow := imagePow hs (q.den*i)
  have heq : (q.den*i) • ((q : ℝ) • A.P) = (n*i) • A.P := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ (n*i), smul_smul,
      Nat.cast_mul, Nat.cast_mul, hq']
    ring_nf
  rw [heq] at hpow
  have h := envelopeOrder M E _ hm _ hpow (pow_ne_zero _ hs0)
  rw [map_pow, ord, Scheme.ord_pow] at h
  push_cast at h
  rw [hq'] at h
  apply nonneg_of_mul_nonneg_right _ (by positivity : (0 : ℝ) < q.den * (i : ℝ))
  unfold ord
  linarith only [h]

-- @supports cmp:comparison cmp:ceiling
-- @proof cmp:positiveWeights | 3579 | hard
/-- Clearing the principal relation by powers gives the upper inclusion
in every shifted degree of strictly positive combined weight, before
rationality of the polarization has been established. -/
theorem positiveWeights (M : Envelope A) (J : Shift A) (G : Divisor M.T)
    (h : M.transfer J.J J.θ G) (m : ℤ) (hm : 0 < (m : ℚ) + J.θ) :
    M.system J.J m ⊆ Sections (m • M.H + G) := by
  obtain ⟨d, f, b, hd, hf, hb, hg⟩ := h
  rintro _ ⟨s, hs, rfl⟩ x
  by_cases h0 : s = 0
  · exact .inl (by simp [h0])
  have hb0 : b ≠ 0 := by
    intro he
    exact hg.1 (by simp [he])
  let q := (d : ℚ) * ((m : ℚ) + J.θ)
  have hq : 0 < q := mul_pos (by positivity) hm
  have him : s^d*b ∈ Image A.ν ((q : ℝ) • A.P) := by
    have hr : b ∈ Image A.ν (-(d • (J.J - (J.θ : ℝ) • A.P))) :=
      ⟨f, fun y => negativeLocal hf y, hb⟩
    have he := imageMul (imagePow hs d) hr
    have eq : d • (m • A.P + J.J) + -(d • (J.J - (J.θ : ℝ) • A.P)) = (q : ℝ) • A.P := by
      unfold q
      push_cast
      rw [mul_smul, add_smul, Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul,
        smul_add, smul_add, smul_sub]
      abel
    rwa [eq] at he
  refine .inr fun E _ => ?_
  have horder := rationalOrder M E q hq _ him (mul_ne_zero (pow_ne_zero _ h0) hb0)
  have ht : (d • (G - (J.θ : ℝ) • M.H)) E = (ord E (M.field b) : ℝ) := hg.2 E
  unfold ord at ht
  rw [map_mul, map_pow, ord, Scheme.ord_mul (pow_ne_zero _ ((map_ne_zero _).mpr h0))
    ((map_ne_zero _).mpr hb0), Scheme.ord_pow, Int.cast_add, ← ht] at horder
  apply nonneg_of_mul_nonneg_right _ (by exact_mod_cast hd : (0 : ℝ) < d)
  unfold q at horder
  simp only [Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.add_apply, smul_eq_mul,
    zsmul_eq_mul, nsmul_eq_mul, ord] at horder ⊢
  push_cast at horder
  linarith only [horder]

structure ShiftTest (M : Envelope A) where
  J : Shift A
  G : Divisor M.T
  eq : M.transfer J.J J.θ G
  K : Frame M.T n
  Λ : Divisor M.T
  B : Divisor A.X
  c : ℚ
  lowered : TestBoundary A B c
  target : M.transfer (A.K.K + A.L.divisor + B) c (K.K+Λ)
  frame : ∃ KV : Divisor M.V, IsCanonical KV ∧ PushesTo M.μ KV M.KZ ∧ PushesTo M.π KV K.K
  m : ℕ → ℕ
  increases : StrictMono m
  C : ℕ → Divisor M.T
  cartier : ∀ i, Cartier (C i)
  V₀ : Divisor M.T
  realCartier : RCartier V₀
  U : ℕ → Divisor M.T
  error : ∀ i, m i • M.H + G - C i = V₀ + U i
  tends : ∃ (r : ℕ) (H : Fin r → Divisor M.T) (u : ℕ → Fin r → ℝ),
    (∀ j, Cartier (H j)) ∧ (∀ i, U i = ∑ j, u i j • H j) ∧
    (∀ ε : ℝ, 0 < ε → ∃ i₀, ∀ i ≥ i₀, ∀ j, |u i j| < ε)

def StrictMargins (V : Chart M D) (S : ShiftTest M)
    (C Ξ : Divisor M.T) : Prop :=
  Cartier C ∧ RationalDiv Ξ ∧ 0 ≤ Ξ ∧
  ∃ (P : Divisor A.S) (P' R H₀ : Divisor V.Y),
    Restriction A.ν.ι A.P P ∧ PullsTo V.r P P' ∧
    PullsTo V.π (S.V₀ - C + Ξ - S.Λ) R ∧ PullsTo V.π (S.K.K+Ξ) H₀ ∧ 0 ≤ R ∧
    ∀ E, E ∈ V.B.support ∨ (P'-V.H) E ≠ 0 ∨
      (∃ i d, PullbackCoeff V.π (S.U i) E d ∧ d ≠ 0) ∨ V.K.K E < H₀ E → 0 < R E

-- @supports cmp:ceiling cmp:lower
-- @proof cmp:prescribedOrder | 3668 | hard
/-- At a prescribed prime the trace twist can have a coefficient strictly
above any specified number below one and still give a surjective trace there. -/
theorem traceAtPrime [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (M : Envelope A) (K : Frame M.T n) (E : Prime M.T) (t : ℝ) (ht : t < 1) :
    ∃ (e : ℕ) (Ξ : Divisor M.T), 0 < e ∧ RationalDiv Ξ ∧ 0 ≤ Ξ ∧
      t < Ξ E ∧ Ξ E < 1 ∧ Cartier ((p^e-1) • (K.K+Ξ)) ∧ SurjectiveTrace K Ξ (p^e) E.val := by
  have := A.affine
  have := A.finite
  have := isAffine_of_isAffineHom A.base
  obtain ⟨e,he,hq,hlt⟩ := chooseTracePower hp {t} (by simpa)
  obtain ⟨Ξ,hΞ,hn,hl,hu,hc⟩ := primeBoundary M.normal M.ample K E t (p^e-1)
    hq (hlt t (Finset.mem_singleton_self t))
  exact ⟨e,Ξ,he,hΞ,hn,hl,hu,hc,primeSplitting M.normal K E Ξ hu _ (pow_pos hp.pos e)⟩

-- @supports cmp:ceiling
-- @proof cmp:marginAtPrime | 3678 | hard
/-- Subtracting Cartier divisors away from a prime supplies strict margins
on every required centre without changing the chosen ceiling at that prime. -/
theorem marginAtPrime (V : Chart M D) (S : ShiftTest M) (E : Prime M.T)
    (Ξ : Divisor M.T) (hq : RationalDiv Ξ) (he : 0 ≤ Ξ) (hc : QCartier (S.K.K + Ξ))
    (h : (⌈S.V₀ E - S.Λ E⌉ : ℝ) - S.V₀ E + S.Λ E < Ξ E) :
    ∃ C : Divisor M.T, C E = (⌈S.V₀ E - S.Λ E⌉ : ℝ) ∧ StrictMargins V S C Ξ := by
  have := A.affine
  have := A.finite
  have := isAffine_of_isAffineHom A.base
  obtain ⟨P,hP,_,hr⟩ := restrictionExists A.normalX A.ν A.index A.Pavoids
  obtain ⟨P',hP',_⟩ := pullbackExists A.ν.normal V.normal V.r P hr
  obtain ⟨H₀,hH,_⟩ := pullbackExists M.normal V.normal V.π _ (realOfQCartier hc)
  have hr' : RCartier (S.V₀ + Ξ - S.Λ) := by
    rw [show S.V₀ + Ξ - S.Λ = S.V₀ + ((S.K.K+Ξ) - (S.K.K+S.Λ)) by abel]
    exact Session1.realAdd S.realCartier (Session1.realSub (realOfQCartier hc) (transferReal S.target))
  obtain ⟨R,hR,_,hp⟩ := pullbackExists M.normal V.normal V.π _ hr'
  obtain ⟨r,H,u,hcH,hu,_⟩ := S.tends
  obtain ⟨s,hs⟩ := finitePullSupports M.normal V.π H hcH
  let S₀ := V.B.support ∪ (P'-V.H).support ∪ s ∪ (H₀-V.K.K).support
  obtain ⟨G,L,hG,hGE,hL,hle,hlt⟩ := prescribe M.normal V.normal V.π M.ample E
    (-⌈S.V₀ E - S.Λ E⌉) (-R) S₀ (fun Q hQ => by
      rw [Finsupp.neg_apply,hp E Q hQ,Finsupp.sub_apply,Finsupp.add_apply,Int.cast_neg]
      linarith)
  refine ⟨-G,by rw [Finsupp.neg_apply,hGE,Int.cast_neg,neg_neg],?_,hq,he,
    P,P',R+L,H₀,hP,hP',?_,hH,neg_le_iff_add_nonneg'.mp hle,fun Q hQ => ?_⟩
  · simpa only [neg_one_zsmul] using cartierInt hG (-1)
  · rw [show S.V₀ - -G + Ξ - S.Λ = S.V₀ + Ξ - S.Λ + G by abel]
    intro Q
    rw [Finsupp.add_apply]
    exact coeffAdd (hR Q) (hL Q)
  · have hm : Q ∈ S₀ := by
      rcases hQ with hQ | hQ | ⟨i,d,hd,hne⟩ | hQ
      · simp [S₀,hQ]
      · have : Q ∈ (P'-V.H).support := Finsupp.mem_support_iff.mpr hQ
        simp [S₀,this]
      · rw [hu] at hd
        have := hs _ Q d hd hne
        simp [S₀,this]
      · have : Q ∈ (H₀-V.K.K).support := Finsupp.mem_support_iff.mpr
          (by rw [Finsupp.sub_apply]; exact (sub_pos.mpr hQ).ne')
        simp [S₀,this]
    have ht := hlt Q hm
    rw [Finsupp.neg_apply] at ht
    rw [Finsupp.add_apply]
    linarith

-- @supports cmp:rational
-- @proof cmp:coefficientRational | 3693 | standard
/-- The limiting ceiling inequality excludes an irrational coefficient.
Indeed approximations with a negative error approach zero from below. -/
theorem coefficientRational (x : Fin r → ℝ) (w : Fin r → ℤ) (t : ℝ) (ht : t < 1)
    (h : ∀ (m : ℕ → ℕ) (a : ℕ → Fin r → ℤ), StrictMono m →
      (∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j, |m i * x j - a i j| < ε) →
      ∃ N, ∀ i ≥ N, (⌈-t⌉ : ℝ) ≤ ∑ j, (w j : ℝ) * (m i * x j - a i j)) :
    ∃ q : ℚ, ∑ j, (w j : ℝ)*x j = (q : ℝ) := by
  by_contra hirr
  obtain ⟨m, a, hm, he, hneg⟩ := approximationSequence x
    (fun d b => ∑ j, (w j : ℝ) * (d * x j - b j) < 0)
    (negativeApproximation x w hirr)
  obtain ⟨N, hN⟩ := h m a hm he
  have hlt : (-1 : ℤ) < ⌈-t⌉ := by
    rw [Int.lt_ceil]
    push_cast
    linarith
  have hn : (0 : ℝ) ≤ ⌈-t⌉ := by exact_mod_cast (show 0 ≤ ⌈-t⌉ by omega)
  exact (hneg N).not_ge (hn.trans (hN N le_rfl))

-- @supports cmp:rational
-- @proof cmp:rationalSystem | 3702 | standard
/-- A real Cartier divisor with rational coefficients is rational Cartier
by solving a finite rational linear system on the union of its supports. -/
theorem rationalSystem (D : Divisor X) (hr : RCartier D) (hq : RationalDiv D) :
    QCartier D := by
  obtain ⟨m, c, H, hc, hd⟩ := hr
  -- Project the real solution onto ℚ by a ℚ-linear retraction fixing 1.
  obtain ⟨π, hπ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective)
  have fix (q : ℚ) : π (q : ℝ) = q := by
    simpa using LinearMap.congr_fun hπ q
  have eq (P : Prime X) : D P = ∑ i, (π (c i) : ℝ) * H i P := by
    obtain ⟨q, hq'⟩ := hq P
    have ht := congrArg (fun A : Divisor X => A P) hd
    simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, hq'] at ht
    have hp := congrArg π ht
    rw [fix, map_sum] at hp
    rw [hq', hp, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨a, ha⟩ := integralOfCartier (hc i) P
    rw [ha, mul_comm (c i), ← zsmul_eq_mul, map_zsmul]
    simp [zsmul_eq_mul, mul_comm]
  let d : ℕ := ∏ i, (π (c i)).den
  have hdpos : 0 < d := Finset.prod_pos fun i _ => Rat.den_pos _
  have clear (i : Fin m) : ∃ a : ℤ, (d : ℝ) * (π (c i) : ℝ) = a := by
    have hdiv : (π (c i)).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨b, hb⟩ := hdiv
    refine ⟨(π (c i)).num * b, ?_⟩
    have hc' := Rat.num_div_den (π (c i))
    rw [div_eq_iff (by exact_mod_cast (π (c i)).den_ne_zero)] at hc'
    have hh : (d : ℚ) * π (c i) = (((π (c i)).num * b : ℤ) : ℚ) := by
      rw [hb, Nat.cast_mul, Int.cast_mul, hc']
      push_cast
      ring
    exact_mod_cast hh
  choose a ha using clear
  refine ⟨d, hdpos, ?_⟩
  have heq : d • D = ∑ i, a i • H i := by
    ext P
    simp only [Finset.sum_apply', Finsupp.smul_apply, zsmul_eq_mul, nsmul_eq_mul,
      eq P, Finset.mul_sum, ← mul_assoc, ha]
  rw [heq]
  exact cartierSum _ _ fun i => cartierInt (hc i) _

-- @supports cmp:comparison cmp:marks
-- @proof cmp:rounding | 3707 | routine
/-- The ceiling test is equivalent to the fractional-part bound for any
boundary coefficient below one, including negative coefficients. -/
theorem ceilingTest (x b : ℝ) (h : b < 1) :
    ((⌈x-b⌉ : ℝ) ≤ x ↔ x - (⌊x⌋ : ℝ) ≤ b) ∧
    ((⌈x-b⌉ : ℝ) ≤ x → ⌈x-b⌉ = ⌊x⌋) := by
  have he : (⌈x-b⌉ : ℝ) ≤ x ↔ x - (⌊x⌋ : ℝ) ≤ b := by
    rw [← Int.le_floor, Int.ceil_le]
    constructor <;> intro hh <;> linarith
  refine ⟨he, fun hx => le_antisymm (Int.le_floor.mpr hx) ?_⟩
  have hl : (⌊x⌋ : ℝ) < (⌈x-b⌉ : ℝ) + 1 := by linarith [Int.floor_le x, Int.le_ceil (x-b)]
  have : ⌊x⌋ < ⌈x-b⌉ + 1 := by exact_mod_cast hl
  omega

-- @supports cmp:comparison
-- @proof cmp:cancelWeight | 3716 | standard
/-- Attainment of the exact leading order in arbitrarily large degrees
extends the positive-weight upper bound to all integer degrees. -/
theorem cancelWeight (T : Target A) (J : Shift A) (G : Divisor T.T)
    (h : ∀ m : ℤ, 0 < (m : ℚ) + J.θ → Restricted T J.J m ⊆ Sections (m • T.H + G))
    (ha : ∀ (E : Prime T.T) (N : ℕ), ∃ m ≥ N, ∃ f ∈ Restricted T 0 m,
      f ≠ 0 ∧ (ord E f : ℝ) + (m : ℝ)*T.H E = 0) :
    ∀ m : ℤ, Restricted T J.J m ⊆ Sections (m • T.H + G) := by
  intro m f hf x
  by_cases h0 : f = 0
  · exact .inl h0
  refine .inr fun E _ => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (-(m : ℚ) - J.θ)
  obtain ⟨n, hn, g, hg, hg0, he⟩ := ha E N
  have hp : 0 < ((m + n : ℤ) : ℚ) + J.θ := by
    push_cast
    linarith [show (N : ℚ) ≤ n by exact_mod_cast hn]
  have hm : f*g ∈ Restricted T J.J (m+n) := by
    obtain ⟨a, ha', rfl⟩ := hf
    obtain ⟨b, hb', rfl⟩ := hg
    refine ⟨a*b, ?_, map_mul _ _ _⟩
    rw [add_smul, add_right_comm]
    simpa only [add_zero] using imageMul ha' hb'
  have hh := sectionAtPrime (h (m+n) hp hm) (mul_ne_zero h0 hg0) E
  simp only [ord, Scheme.ord_mul h0 hg0, Finsupp.add_apply, Finsupp.smul_apply, zsmul_eq_mul,
    Int.cast_add, Int.cast_natCast] at hh he ⊢
  linarith

def GoodPoint (p : ℕ) (T : Target A) (x : T.T.S) : Prop :=
  Order.coheight x ≤ 1 ∨ ∃ B c Λ, ComparedBoundary T B c Λ ∧ Splits p T.K Λ x

def ConductorAway (p : ℕ) (T : Target A) (I : T.T.S.IdealSheafData) : Prop :=
  ∀ x, GoodPoint p T x → x ∉ I.support

/-- Equality with the limiting orders specifies the target without assuming
the full simultaneous comparison to be proved. -/
def SharpTarget (T : Target A) : Prop :=
  ∀ (Y : Variety k), IsNormal Y.S → ∀ (a : Modification Y T.T) (E : Prime Y)
    (q : ℕ), 0 < q → ∀ b, PullbackCoeff a T.H E b →
    IsGLB {x : ℝ | ∃ (m : ℕ) (f : T.T.F), 0 < m ∧ q ∣ m ∧
      f ∈ Restricted T 0 m ∧ f ≠ 0 ∧ x = (ord E (a.pull f) : ℝ) / m} (-b)

-- @supports cmp:comparison
-- @proof cmp:shiftReduction | 3769 | standard
/-- Clearing a shift relation identifies the two restricted spaces by
multiplication by its residue. This operation preserves the combined degree. -/
theorem shiftReduction (T : Target A) (J : Shift A) (D : Divisor A.X)
    (hd : D A.L = 0) (h : ℕ) (a m : ℤ) (ha : (a : ℚ) = h*J.θ)
    (f : A.X.F) (s : A.S.F) (hf : Principal (h • J.J - a • A.P) f)
    (hs : RestrictsFunction A.ν.ι f s) :
    (fun b => b * T.transport s) '' Restricted T (D + h • J.J) m =
      Restricted T D (m+a) := by
  have he : Principal ((m • A.P + (D + h • J.J)) - ((m+a) • A.P + D)) f := by
    rw [add_smul, show m • A.P + (D + h • J.J) - (m • A.P + a • A.P + D) =
      h • J.J - a • A.P by abel]
    exact hf
  have h0 : ord A.L f = 0 := by
    have hc := hf.2 A.L
    simpa [A.Pavoids, J.avoids] using hc.symm
  obtain ⟨hs0, hi⟩ := restrictInvOfOrdZero A.normalX hf.1 h0 hs
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨b, ⟨w, hw, hr⟩, rfl⟩, rfl⟩
    exact ⟨b*s, ⟨w*f, fun x => principalTransfer he (hw x), restrictMul hr hs⟩, map_mul _ _ _⟩
  · rintro _ ⟨b, ⟨w, hw, hr⟩, rfl⟩
    refine ⟨T.transport (b*s⁻¹), ⟨b*s⁻¹, ⟨w/f, fun x => principalReturn he (hw x),
      by rw [div_eq_mul_inv]; exact restrictMul hr hi⟩, rfl⟩, ?_⟩
    simp only [← map_mul, mul_assoc, inv_mul_cancel₀ hs0, mul_one]

-- @supports cmp:surface cmp:surface-trace
-- @proof cmp:dualResidue | 3828 | research
/-- On a normal local surface every normalized canonical section lifts
through the simple-pole residue map, even if the prime is nonnormal. -/
theorem canonicalResidue [IsAlgClosed k] {L : Prime X} (hx : IsNormal X.S)
    (ν : Normalization L Y) (K : Frame X (n+1)) (R : Frame Y n)
    (hr : Residue ν K R) (x : X.S) (h : Order.coheight x = 2) (hl : x ∈ L.locus) :
    FibreSections ν R.K x ⊆ LocalImage ν (K.K+L.divisor) x := by
  exact Surface.canonicalAll hx ν K R hr x h hl

end BCHM.Comparison

namespace BCHM.Comparison
variable {k : Type u} [Field k] {X Y W : Variety k}
variable {D : TwoFloors X W} {C : Crossing D} {L : Prime X}

/-! ## Cut identification and weighted coefficients -/

-- @supports cmp:two
-- @proof cmp:lowerOther | 4037 | hard
/-- Both one-floor perturbations are plt, and lowering either of the two
unit coefficients slightly leaves the adjoint multiplier positive. -/
theorem lowerOtherFloor [IsAlgClosed k] (D : TwoFloors X W) :
    ∃ δ : ℚ, 0 < δ ∧ δ < 1 ∧ 0 < D.κ + δ*D.ρ ∧ 0 < D.κ-δ ∧
      Plt D.K (D.S.divisor + (1-(δ : ℝ)) • D.A.divisor + D.B) ∧
      Plt D.K (D.A.divisor + (1-(δ : ℝ)) • D.S.divisor + D.B) := by
  let a := min 1 (D.κ / (1+|D.ρ|))
  have hk := D.pos
  have ha : 0 < a := lt_min one_pos (div_pos hk (by positivity))
  let δ := a/2
  have hδ : 0 < δ := half_pos ha
  have hd : δ < 1 := (half_lt_self ha).trans_le (min_le_left _ _)
  have he := (lt_div_iff₀ (by positivity : 0 < 1+|D.ρ|)).mp
    ((show δ < a from half_lt_self ha).trans_le (min_le_right _ _))
  have hk' : 0 < D.κ - δ := by linarith [mul_nonneg hδ.le (abs_nonneg D.ρ)]
  have hp : 0 < D.κ + δ*D.ρ := by
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs D.ρ) hδ.le]
  have hdlt : Dlt D.K (D.A.divisor + D.S.divisor + D.B) := by
    rw [add_comm D.A.divisor]
    exact D.dlt
  exact ⟨δ,hδ,hd,hp,hk',
    Floors.oneFloor D.factorial D.dlt D.distinct D.floor.1 D.floor.2.2.1
      D.floor.2.2.2 _ (by exact_mod_cast hδ) (by exact_mod_cast hd),
    Floors.oneFloor D.factorial hdlt D.distinct.symm D.floor.1 D.floor.2.1
      D.floor.2.2.2 _ (by exact_mod_cast hδ) (by exact_mod_cast hd)⟩

def CutDivisors (R : Side C D.S) (U : Side C D.A) (F : Divisor R.T) (G : Divisor U.T) : Prop :=
  R.Valid ∧ U.Valid ∧ OtherDivisor R 0 1 C.u F ∧ OtherDivisor U 1 0 C.t G ∧
    LC R.K (R.Λ+F) ∧ LC U.K (U.Λ+G) ∧ 0 ≤ F ∧ 0 ≤ G

-- @supports cmp:two
-- @proof cmp:floorDenominator | 4069 | standard
/-- If the fractional parts reach one minus the reciprocal denominator,
an additional positive coefficient in that lattice saturates the lc bound. -/
theorem floorDenominator (e : ℕ) (he : 0 < e) (x y : ℝ)
    (hx : 1 - 1/(e : ℝ) ≤ x) (hy : 1/(e : ℝ) ≤ y) (hl : x+y ≤ 1) :
    x = 1 - 1/(e : ℝ) ∧ y = 1/(e : ℝ) := by
  constructor <;> linarith

-- @supports cmp:two fan:theorem
-- @proof cmp:retained | 4091 | hard
/-- For opposite or zero signs the effective nef restricted cut cannot
be exceptional over the normalized image, so it is retained. -/
theorem retainedCrossing [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (C : Crossing D) (hs : 0 ≤ D.ρ) : Retained C := by
  obtain ⟨N,hN⟩ := reducedPrime D.S
  exact Retention.retained C hs N.comparison hN (Retention.normalizedDimension N)

-- @supports cmp:coeff
-- @proof cmp:raiseWeight | 4231 | hard
/-- In the localized ring one can replace all coefficients of a weighted
initial form by homogeneous localized representatives of their shifted
bidegrees, by successively removing lower parameter weights. -/
theorem raiseWeight (G : Cut C) (v : X.F) (e : ℕ) (hv : v ≠ 0) (he : 0 < e)
    (hs : v ∈ Sections (e • C.P)) (hb : ∃ b : G.G.F, G.reduces v b ∧ b ≠ 0)
    (kernel : ∀ i j f, f ∈ Localized C v e i j → G.reduces f 0 →
      ∃ r ∈ Localized C v e (i-1) j, ∃ s ∈ Localized C v e i (j-1), f = C.t*r + C.u*s)
    (a b d : ℕ) (ha : 0 < a) (hpos : 0 < b) (i j : ℤ) (f : X.F)
    (h : f ∈ Sections (Weight C i j)) (c : ℕ → ℕ → G.G.F) (hc : Initial G a b d f c)
    (α β : ℕ) (hw : a*α+b*β = d) :
    ∃ s ∈ Localized C v e (i-α) (j-β), G.reduces s (c α β) := by
  exact InitialForm.raiseCoefficient G v e hs hb kernel a b d ha hpos i j f h c hc α β hw

/-! ## The pencil as a comparison and its two charts -/

variable {J : PencilWeights C} {G : Cut C} {B : Pencil J}

-- @supports cmp:pencilGraph cmp:pencil-model
-- @proof cmp:weightedException | 4284 | hard
/-- The generic valuation of the exceptional prime of the pencil is the
primitive weighted order in the two crossing parameters. -/
theorem primitiveOrder (B : Pencil J) (hc : Retained C) (hb : B.Properties)
    (G : Cut C) (d : ℕ) (f : X.F) (c : ℕ → ℕ → G.G.F)
    (h : Initial G J.a J.b d f c)
    (hne : ∃ i j, J.a*i + J.b*j = d ∧ c i j ≠ 0) :
    f ≠ 0 ∧ ord B.E (B.r.pull f) = (d : ℤ) := by
  exact Primitive.order B hb G d c h hne

/- The marked pencil estimate is proved in BCHM.Comparison. -/

/-! ## Jets, actual generators, and one wall at a time -/

-- @supports jet:lift
-- @proof jet:power | 5193 | standard
/-- Taking a Frobenius power of local representatives multiplies both
the weight and the length of a divisorial jet by that power. -/
theorem powerJet {p : ℕ} [CharP k p] (hp : p.Prime) {r : ℕ}
    (U : BigOpen X r) (P : Divisor X) (E : Prime X) (m L : ℕ)
    (f : Fin r → X.F) (h : Jet U P E m L f) (n : ℕ) :
    Jet U P E (p^n*m) (p^n*L) (fun i => (f i)^(p^n)) := by
  let := X.scalars
  have : Fact p.Prime := ⟨hp⟩
  have : CharP X.F p := charP_of_injective_algebraMap (algebraMap k X.F).injective p
  constructor
  · intro i
    apply sectionOn.mpr
    intro x hx
    rw [mul_smul]
    exact localPow (sectionOn.mp (h.1 i) x hx) _
  · intro i j x hi hj
    rw [← sub_pow_char_pow, mul_smul, mul_smul, ← smul_sub]
    exact localPow (h.2 i j x hi hj) _

-- @supports jet:lift
-- @proof jet:truncate | 5195 | routine
/-- Remainder division in the principal relation leaves a jet of sufficient
length and forces the truncated length to tend to infinity. -/
theorem truncationLength (p d e m L : ℕ) (hp : 1 < p) (hd : 0 < d) (he : 0 < e)
    (hm : 0 < m) (h : m*e ≤ L*d) (N : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, N < e*(p^n*m/d) ∧ e*(p^n*m/d) ≤ p^n*L := by
  refine ⟨(N+1)*d, fun n hn => ?_⟩
  have hpow : (N+1)*d ≤ p^n := hn.trans (Nat.lt_pow_self hp).le
  have hdiv : N+1 ≤ p^n*m/d :=
    (Nat.le_div_iff_mul_le hd).mpr (hpow.trans (Nat.le_mul_of_pos_right _ hm))
  refine ⟨hdiv.trans (Nat.le_mul_of_pos_left _ he), ?_⟩
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    _ = e * (p^n*m/d*d) := mul_assoc _ _ _
    _ ≤ e * (p^n*m) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = p^n*(m*e) := by ring
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h

-- @supports jet:lift
-- @proof jet:obstruction | 5219 | hard
/-- If the two consecutive kernels in first cohomology agree, the jet
lifts in order one on the big open. Reflexivity then gives a global section. -/
theorem liftObstruction {r : ℕ} (hx : IsNormal X.S)
    (U : BigOpen X r) (P H : Divisor X) (E : Prime X) (m L j : ℕ)
    (hj : 0 < j) (hl : j ≤ L) (hf : LinEq (m • P - j • E.divisor) H)
    (f : Fin r → X.F) (h : Jet U P E m L f)
    (hk : ∀ z, Cocycle U H z → Coboundary U (H + j • E.divisor) z →
      Coboundary U (H + (j-1) • E.divisor) z) :
    ∃ g ∈ Sections (m • P), ∀ i, E.val ∈ (U.V i).1 →
      Local (m • P - E.divisor) E.val (g - f i) := by
  obtain ⟨t, ht⟩ := hf
  let z := fun i k => (f k - f i) * t
  have hz : Cocycle U H z := by
    constructor
    · exact fun i k x hi hk => principalTransfer ht (localMono
        (sub_le_sub_left (smul_le_smul_of_nonneg_right hl (primeEffective E)) _)
          (h.2 k i x hk hi))
    · intro i k l
      unfold z
      ring
  have hz' : Coboundary U (H + j • E.divisor) z := by
    refine ⟨fun i => f i * t, ?_, by intros; unfold z; ring⟩
    intro i x hi
    apply principalTransfer _ (sectionOn.mp (h.1 i) x hi)
    rwa [show m • P - (H + j • E.divisor) = m • P - j • E.divisor - H by abel]
  obtain ⟨b, hb, hd⟩ := hk z hz hz'
  let g := fun i => f i - b i/t
  have he (i k) : g i = g k := by
    have eq := hd i k
    unfold z at eq
    unfold g
    apply (mul_right_cancel₀ ht.1)
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ ht.1, div_mul_cancel₀ _ ht.1]
    linear_combination -eq
  have hb' (i x) (hi : x ∈ (U.V i).1) : Local (m • P - E.divisor) x (b i/t) := by
    apply principalReturn _ (hb i x hi)
    have hdj : j • E.divisor = (j-1) • E.divisor + E.divisor := by
      rw [← succ_nsmul, Nat.sub_add_cancel hj]
    rw [show m • P - E.divisor - (H + (j-1) • E.divisor) =
        m • P - j • E.divisor - H by rw [hdj]; abel]
    exact ht
  obtain ⟨i, _⟩ := U.large E.val (by rw [E.property]; decide)
  refine ⟨g i, ?_, fun k hk => ?_⟩
  · intro x
    by_cases h0 : g i = 0
    · exact .inl h0
    refine .inr fun Q _ => ?_
    obtain ⟨k, hk⟩ := U.large Q.val (by rw [Q.property]; decide)
    have hs : Local (m • P) Q.val (g k) := localSub hx (sectionOn.mp (h.1 k) _ hk)
      (localMono (sub_le_self _ (primeEffective E)) (hb' _ _ hk))
    rw [← he i k] at hs
    exact hs.resolve_left h0 Q (specializes_refl _)
  · rw [he i k, show g k - f k = -(b k / t) by unfold g; abel]
    simpa [Local, ord] using hb' k _ hk

/-- A local wall base, its negative prime and the leading comparison in
the original weight. The ratio is d/e, so the desired jet length is m e/d. -/
structure WallBase (X : Variety k) where
  affine : IsAffine X.S
  normal : IsNormal X.S
  E : Prime X
  P : Divisor X
  integral : IntegralDiv P
  avoids : P E = 0
  d : ℕ
  e : ℕ
  pos : 0 < d ∧ 0 < e
  principal : LinEq (d • P) (e • E.divisor)
  T : Variety k
  normalT : IsNormal T.S
  π : T.S ⟶ X.S
  projective : ProjectiveOver π
  generic : π (genericPoint T.S) = E.val
  bir : ∀ b : T.F, ∃ f : X.F, RestrictsFunction π f b
  H : Divisor T
  polar : QCartier H ∧ Ample π H
  upper : ∀ (i : ℤ) f s, f ∈ Sections (i • P) → RestrictsFunction π f s →
    s ∈ Sections (i • H)

def WallBase.Actual (A : WallBase X) (m : ℕ) : Prop :=
  0 < m ∧ Cartier (m • A.H) ∧ ∀ y : A.T.S, ∃ f ∈ Sections (m • A.P),
    ∃ b : A.T.F, RestrictsFunction A.π f b ∧ GeneratesAt A.H m b y

def WallBase.Jets (A : WallBase X) (m L : ℕ) : Prop :=
  0 < m ∧ Cartier (m • A.H) ∧ ∃ (r s : ℕ) (U : BigOpen X r)
    (f : Fin s → Fin r → X.F) (b : Fin s → A.T.F),
    (∀ j, Jet U A.P A.E m L (f j)) ∧
    (∀ j i, A.E.val ∈ (U.V i).1 → RestrictsFunction A.π (f j i) (b j)) ∧
    ∀ y : A.T.S, ∃ j, GeneratesAt A.H m (b j) y

-- @supports fan:initial jet:interior pen:charts
-- @proof jet:regrade | 5355 | hard
/-- After regrading by the negative prime, actual leading generators in
the old weight give finite generation of the whole nonnegative wall algebra. -/
theorem generatedWall (A : WallBase X) (m : ℕ) (h : A.Actual m) :
    FinitelyGeneratedOver (𝟙 X.S) A.E.divisor := by
  have := A.affine
  exact Leading.wall A.normal A.E A.generic A.projective A.normalT A.avoids
    A.pos.1 A.pos.2 A.principal A.upper m h.1 h.2.2

variable {m : ℕ} {F : Fan m}

def Reached (C : Crossing D) (i : Fin (m+1)) (T : FanModel F W) : Prop :=
  ∃ R : Fin (m+1) → FanModel F W, Starts C (R 0) ∧ R i = T ∧
    (∀ j ≤ i, IsNormal (R j).Y.S) ∧
    ∀ j : Fin m, j.castSucc < i → Advances (R j.castSucc) (R j.succ) j

structure WallMap (T : FanModel F W) (i : Fin m) where
  V : Variety k
  g : Modification T.Y V
  v : Modification V W
  M : Divisor V
  comm : g.f ≫ v.f = T.f.f
  proper : Small g ∧ Contraction g.f ∧ (IsIso g.f ∨ RankOne g.f)
  wallClass : Ample v.f M ∧ PullsTo g M (wall F T.E i)
  negative : Ample g.f (-T.total) ∧ Ample g.f (-(T.E i.castSucc).divisor)

-- @supports pen:charts
-- @proof pen:denominatorOrder | 5628 | standard
/-- If two local representatives differ by a high-order error and the
second is divisible by the desired torus denominator, division by that
denominator introduces no pole at the new neighbour. -/
theorem denominatorOrder (hx : IsNormal X.S) (E : Prime X) (μ f b : X.F)
    (hμ : μ ≠ 0) (g B N : ℕ) (h : ord E μ = (g : ℤ)) (hN : g*B ≤ N)
    (hb : Reg E.val b) (he : f-μ^B*b = 0 ∨ (N : ℤ) ≤ ord E (f-μ^B*b)) :
    Reg E.val (f / μ^B) := by
  have := primeDVR hx E
  have hr : Reg E.val ((f - μ^B*b) / μ^B) := by
    rcases he with h0 | hl
    · rw [h0, zero_div]
      exact ⟨0, map_zero _⟩
    by_cases h0 : f - μ^B*b = 0
    · rw [h0, zero_div]
      exact ⟨0, map_zero _⟩
    apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := E.val) _).mpr
    unfold ord at h hl
    rw [Scheme.ord_div _ h0 (pow_ne_zero B hμ), Scheme.ord_pow, h, sub_nonneg, mul_comm]
    exact (by exact_mod_cast hN : (g : ℤ) * B ≤ N).trans hl
  obtain ⟨a, ha⟩ := hr
  obtain ⟨c, hc⟩ := hb
  refine ⟨a + c, ?_⟩
  rw [map_add, ha, hc, sub_div, mul_div_cancel_left₀ _ (pow_ne_zero B hμ), sub_add_cancel]

-- @supports pen:return
-- @proof pen:gluedNef | 5680 | hard
/-- A weight equal to a semiample divisor plus a positive multiple of a
prime, generated on that prime after taking powers, is nef. -/
theorem pencilNef [IsAlgClosed k] (hx : IsNormal X.S)
    (π : X.S ⟶ W.S) (hπ : ProjectiveOver π) (hw : IsAffine W.S)
    (M H : Divisor X) (E : Prime X) (he : QCartier E.divisor) (hm : QCartier M)
    (hc : SemiampleQ π H) (a : ℕ) (ha : 0 < a)
    (h : LinEq M (H + a • E.divisor)) (hg : GeneratedOn M E.locus) : Nef π M := by
  obtain ⟨d, hd, hc'⟩ := hm
  have hreal := Session1.realSmul (Session1.realCartier hc') (d : ℝ)⁻¹
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at hreal
  apply (nefCurveCriterion π hπ hx M hreal).mpr
  intro C _
  by_cases hz : C.f (genericPoint C.T.S) ∈ E.locus
  · exact degreeOnClosed hx C M E.locus hg fun x =>
      ((genericPoint_specializes x).map C.f.continuous).mem_closed isClosed_closure hz
  · exact degreeAway hx C π hw M H E ⟨_, hd, hc'⟩ hc a h hz

end BCHM.Comparison
end
end
