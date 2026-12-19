module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.FibreTrivial
public import BCHM.Session4.FibreNormal
public import BCHM.Session4.ConeDescent
public import BCHM.Session4.FiniteDescentReduction

public import BCHM.Session4.SeparateEtale
public import BCHM.Types.BasePointFree
public import BCHM.Session4.FibreProblem
public import BCHM.Session4.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import BCHM.Directed
public import BCHM.NefReduction
import BCHM.Session1.Restriction
import BCHM.Session1.FrameRelations
import BCHM.Session2.ResolutionStalk
import BCHM.Session4.ExPullback
import BCHM.Session4.FibreDimensions
import BCHM.Session4.Rational
import BCHM.Session4.StageBig
import BCHM.Session4.StageRatios
public import BCHM.Session4.StageRestrict
public import BCHM.Session4.StageLineCompare
public import BCHM.Session4.StageScalarDescent
import BCHM.Session4.StageTruncate
import BCHM.Session4.StageSmall
import BCHM.Session4.StageSmallDimension
import BCHM.Session4.StageFloor
import BCHM.Session4.StageMixed
import BCHM.Session4.StageDescend
import BCHM.Session3.ValRegular
import BCHM.Session5.DesNef
import BCHM.Session5.MovCovers
import BCHM.Session5.MovStrict
import BCHM.GeographySteps
import BCHM.Session4.ExDimension
import BCHM.Session5.MovContractions
import BCHM.Session5.SteinBase
import BCHM.Session4.Divisorial
public import BCHM.Session4.StageFibreCurve
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.Tactic.Abel
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Properties.Regular

/-! # Intermediate steps for base point freeness and connectedness -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF

variable {k : Type u} [Field k] {X Y U W Z : Variety k} {S T B : Scheme.{u}}

private theorem discreteSection {S : Scheme.{u}} [DiscreteTopology S] (O : S.Opens)
    (a : ∀ y : S, y ∈ O → S.presheaf.stalk y) :
    ∃ s : Γ(S, O), ∀ y hy, S.presheaf.germ O y hy s = a y hy := by
  let V (y : O) : S.Opens := ⟨{y.val}, isOpen_discrete _⟩
  have hle (y : O) : V y ≤ O := fun _ hx => (Set.mem_singleton_iff.mp hx).symm ▸ y.property
  have hyV (y : O) : y.val ∈ V y := Set.mem_singleton _
  have hcover : O ≤ iSup V := fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩
  have hf (y : O) : ∃ s : Γ(S, V y), S.presheaf.germ _ _ (hyV y) s = a y.val y.property := by
    obtain ⟨W, hyW, t, ht⟩ := S.presheaf.exists_germ_eq (a y.val y.property)
    have hVW : V y ≤ W := fun _ hx => (Set.mem_singleton_iff.mp hx).symm ▸ hyW
    exact ⟨S.presheaf.map (homOfLE hVW).op t, by simpa only [TopCat.Presheaf.germ_res_apply] using ht⟩
  choose f hf using hf
  have hcompat : TopCat.Presheaf.IsCompatible S.presheaf V f := by
    intro y z
    apply TopCat.Presheaf.section_ext S.sheaf
    intro x hx
    have hxy : x = y.val := hx.1
    have hxz : x = z.val := hx.2
    have hyz : y = z := Subtype.ext (hxy.symm.trans hxz)
    subst z
    rfl
  obtain ⟨s, hs, _⟩ := S.sheaf.existsUnique_gluing' V O (fun y => homOfLE (hle y)) hcover f hcompat
  refine ⟨s, fun y hy => ?_⟩
  have hs' : S.presheaf.map (homOfLE (hle ⟨y, hy⟩)).op s = f ⟨y, hy⟩ := hs ⟨y, hy⟩
  have h := congrArg (S.presheaf.germ _ y (hyV ⟨y, hy⟩)) hs'
  simpa only [TopCat.Presheaf.germ_res_apply, hf] using h

section Characteristic
variable [alg : IsAlgClosed k] [unc : Uncountable k] {p : ℕ} [ch : CharP k p] (hp : p.Prime)
include alg unc ch hp

-- @supports CT:1.2
-- @proof CT:zero | 9445 | standard
/-- The fibre criterion in dimension zero follows from the existence of
a trivialization on every Artinian local component. -/
theorem zeroFibreProblem : ConnectedCase k 0 := by
  intro P
  let := P.finite
  have : IsLocallyNoetherian P.Y := LocallyOfFiniteType.isLocallyNoetherian P.base
  have : LocallyOfFiniteType P.π := by
    obtain ⟨n, i, hi, h⟩ := P.projective
    have := isProper_projectiveSpaceOver n P.Y
    rw [← h]
    infer_instance
  have : IsLocallyNoetherian P.X := LocallyOfFiniteType.isLocallyNoetherian P.π
  have : IsLocallyArtinian P.X := IsLocallyArtinian.of_topologicalKrullDim_le_zero (by simpa using P.dim)
  have : DiscreteTopology P.X := IsLocallyArtinian.discreteTopology (X := P.X)
  have hchart (y : P.X) : ∃ i, y ∈ P.L.V i := by
    have h : y ∈ iSup P.L.V := by rw [P.L.cover]; trivial
    exact Opens.mem_iSup.mp h
  choose ix hix using hchart
  refine ⟨1, Nat.one_pos, fun O x hx => ?_⟩
  let g : P.X ⟶ P.X := 𝟙 _
  let V := (g ≫ P.π) ⁻¹ᵁ O.1
  let V' (i : P.L.I) := V ⊓ (g ⁻¹ᵁ P.L.V i)
  have ht (i : P.L.I) : ∃ s : Γ(P.X, V' i), ∀ y (hy : y ∈ V' i),
      P.X.presheaf.germ _ y hy s =
        g.stalkMap y (P.X.presheaf.germ (P.L.V i ⊓ P.L.V (ix (g y))) (g y)
          ⟨hy.2, hix (g y)⟩ (P.L.u i (ix (g y))).val) :=
    discreteSection (V' i) _
  choose s hs using ht
  refine ⟨s, ?_, ix (g x), ⟨hx, hix (g x)⟩, ?_⟩
  · intro i j y hy hi hj
    rw [hs i y ⟨hy, hi⟩, hs j y ⟨hy, hj⟩, pow_one, ← map_mul]
    exact congrArg (g.stalkMap y) (P.L.cocycle i j (g y) ⟨hi, hj⟩ (ix (g y)) (hix (g y))).symm
  · exact (congrArg IsUnit (hs _ x ⟨hx, hix (g x)⟩)).mpr
      (((P.L.u _ _).isUnit.map (P.X.presheaf.germ _ _ _).hom).map (g.stalkMap x).hom)

-- @supports CT:normalInduction
-- @proof CT:corrected | 9445 | research
/-- In the corrected generic-triviality step, a normal integral source
whose line bundle has trivial generic fibre up to a power satisfies the
criterion assuming connected-fibre descent in lower dimensions. -/
theorem correctedTrivialCase {d : ℕ} (ih : ConnectedCase k d)
    (P : FibreProblem k (d+1)) (hx : IsNormal P.X) (hi : IsIntegral P.X)
    (hy : IsIntegral P.Y) (hg : TrivialPower P.L (P.π.fiberι (genericPoint P.Y))) :
    P.Generated := by
  exact FibreProblem.generatedOfGenericTriviality hp ih P hx hi hy hg

-- @supports CT:1.2
-- @proof CT:normalInduction | 9445 | research
/-- The lower-dimensional connected-fibre theorem implies the normal
integral case by taking the contraction on the generic fibre and applying
the corrected generic-triviality step. -/
theorem normalInduction (d : ℕ) (ih : ConnectedCase k d) : NormalCase k (d+1) := by
  exact normalCaseOfConnected hp ih

-- @supports CT:1.2
-- @proof CT:conductorInduction | 9445 | research
/-- Apply finite descent to the normalization. Fibrewise trivial powers
are included in the fibrewise semiample case. -/
theorem conductorInduction (d : ℕ) (ih : ConnectedCase k d)
    (ha : NormalCase k (d+1)) : ReducedTrivialCase k (d+1) := by
  exact reducedTrivialCaseOfFinite ha (affineFiniteDescent hp)

-- @supports CT:1.2
-- @proof CT:connectedInduction | 9445 | research
/-- The same finite descent argument works for arbitrary semiample fibres.
The intermediate trivial-power case is not needed here. -/
theorem connectedInduction (d : ℕ) (ih : ConnectedCase k d)
    (ha : NormalCase k (d+1)) (hb : ReducedTrivialCase k (d+1)) :
    ConnectedCase k (d+1) := by
  exact connectedCaseOfFinite ha (affineFiniteDescent hp)

end Characteristic

variable {π : X.S ⟶ U.S} {K Δ L : Divisor X}

private theorem cartierZero : Cartier (0 : Divisor X) := by
  intro x
  exact ⟨⊤, 1, Opens.mem_top x, one_ne_zero, by simp [ord]⟩

private theorem realCartierOfCartier {D : Divisor X} (h : Cartier D) : RCartier D := by
  exact ⟨1, fun _ => 1, fun _ => D, fun _ => h, by simp⟩

private theorem realCartierOfQCartier {D : Divisor X} (h : QCartier D) : RCartier D := by
  obtain ⟨m, hm, hc⟩ := h
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨1, fun _ => (m : ℝ)⁻¹, fun _ => m • D, fun _ => hc, ?_⟩
  rw [Fin.sum_univ_one, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm', one_smul]

private theorem restrictCartierToVertical (hn : IsNormal U.S)
    {P : Divisor U} {G : Divisor X} (h : RestrictsCartier π P G)
    (C : Curve X) (hv : C.Vertical π) : RestrictsCartier C.f G 0 := by
  obtain ⟨hP, hG, t, s, ht, hs, hframes⟩ := h
  obtain ⟨V, a, hy, ha, heq⟩ := hP (π (C.f (genericPoint C.T.S)))
  have ha' : EquationOn P V a := ⟨ha, heq⟩
  have hη : π (genericPoint X.S) ∈ V :=
    ((genericPoint_specializes (C.f (genericPoint C.T.S))).map π.continuous).mem_open V.isOpen hy
  obtain ⟨b, hb, hbne⟩ := Session1.restrict_ratio hn ⟨V, hη, ha'⟩ ht
  have hcoeff : EquationOn G (π ⁻¹ᵁ V) (s * b) := by
    refine ⟨mul_ne_zero hs hbne, fun E hE => ?_⟩
    obtain ⟨q, r, hq, hr, hrne, hGE⟩ := hframes E
    have horder := Session1.order_agreement hn E hq ⟨V, hE, ha'⟩ ha hr hb hbne
    rw [hGE, ord, ord, Scheme.ord_mul hs hrne, Scheme.ord_mul hs hbne]
    change ((ord E s + ord E r : ℤ) : ℝ) = (ord E s + ord E b : ℤ)
    rw [horder]
  have hl (x : C.T.S) : LocalEquation G (C.f x) (s * b) :=
    ⟨π ⁻¹ᵁ V, by change π (C.f x) ∈ V; rwa [hv x (genericPoint C.T.S)], hcoeff⟩
  refine ⟨hG, cartierZero, s * b, 1, hl _, one_ne_zero, fun E => ⟨s * b, 1, hl _, ?_, one_ne_zero, ?_⟩⟩
  · exact ⟨1, by rw [div_self hcoeff.1, map_one], by simp⟩
  · simp [ord]

/-- A rational pullback has degree zero on every curve contracted by its map. -/
theorem degreeQPull [IsAlgClosed k] (hx : IsNormal X.S) (hu : IsNormal U.S)
    {D : Divisor X} {P : Divisor U} (hq : QCartier D) (h : QPull π D P)
    (C : Curve X) (hv : C.Vertical π) : degree C D = 0 := by
  obtain ⟨m, G, hm, hG, f, hf⟩ := h
  have hc : Restricts C.f G 0 :=
    ⟨1, fun _ => 1, fun _ => G, fun _ => 0, fun _ => restrictCartierToVertical hu hG C hv, by simp, by simp⟩
  have hg : degree C G = 0 := by
    simpa using (degreeRestriction C G (realCartierOfCartier hG.2.1) hx).2 0 hc
  have hq' := realCartierOfQCartier hq
  have hp := degreePrincipal hx C hf
  rw [sub_eq_add_neg, ← Nat.cast_smul_eq_nsmul ℝ, ← neg_one_smul ℝ G,
    linearDegree hx _ _ _ _ (Session1.realSmul hq' _) (realCartierOfCartier hG.2.1), hg,
    mul_zero, add_zero, Session1.degree_smul hx _ hq'] at hp
  exact (mul_eq_zero.mp hp).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

theorem degreeEffectiveOnCurve [IsAlgClosed k] (hn : IsNormal X.S) (C : Curve X)
    {D : Divisor X} (hq : QCartier D) (he : 0 ≤ D)
    (hnot : ¬ Set.range (⇑C.f) ⊆ support D) :
    0 ≤ degree C D ∧ ((Set.range (⇑C.f) ∩ support D).Nonempty → 0 < degree C D) := by
  obtain ⟨m, hm, hc⟩ := hq
  have hsup : support (m • D) = support D := by
    have hms : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hf : (m • D).support = D.support := by
      ext E
      simp [← Nat.cast_smul_eq_nsmul ℝ, hms]
    simp [support, hf]
  have hη : C.f (genericPoint C.T.S) ∉ support (m • D) := by
    rw [hsup]
    intro hη
    apply hnot
    rintro _ ⟨x, rfl⟩
    exact ((genericPoint_specializes x).map C.f.continuous).mem_closed
      (isClosedDivisorSupport D) hη
  obtain ⟨G, hg, heG, hG⟩ := restrictEffectiveCartier C.normal hn hc (nsmul_nonneg he m) hη
  have hr : Restricts C.f (m • D) G := ⟨1, fun _ => 1, fun _ => _, fun _ => _,
    fun _ => hg, by simp, by simp⟩
  have hn' := (degreeRestriction C _ (realCartierOfCartier hc) hn).2 _ hr
  have hnG : 0 ≤ G.sum (fun _ x => x) := Finset.sum_nonneg fun E _ => heG E
  rw [← Nat.cast_smul_eq_nsmul ℝ, Session1.degree_smul hn C
    (realCartierOfQCartier ⟨m, hm, hc⟩)] at hn'
  refine ⟨nonneg_of_mul_nonneg_right (hn' ▸ hnG) (Nat.cast_pos.mpr hm), ?_⟩
  rintro ⟨_, ⟨y, rfl⟩, hy⟩
  have hyG : y ∈ support G := by rw [hG, hsup]; exact hy
  obtain ⟨E, hE, _⟩ := Set.mem_iUnion₂.mp hyG
  have hdeg : 0 < G.sum (fun _ x => x) := Finset.sum_pos'
    (fun E _ => heG E) ⟨E, hE, lt_of_le_of_ne (heG E) (Finsupp.mem_support_iff.mp hE).symm⟩
  exact pos_of_mul_pos_right (hn' ▸ hdeg) (Nat.cast_nonneg m)

/-- The support of an effective anti-nef divisor contains each connected closed fibre it meets. -/
theorem supportSaturatedOfConnectedClosedFibre [IsAlgClosed k] (hx : IsNormal X.S)
    (hc : Contraction π) (D : Divisor X) (hq : QCartier D) (he : 0 ≤ D) (hn : Nef π (-D))
    (y : U.S) (hy : IsClosed ({y} : Set U.S)) (hconn : _root_.IsConnected (π ⁻¹' {y}))
    (hm : (π ⁻¹' {y} ∩ support D).Nonempty) : π ⁻¹' {y} ⊆ support D := by
  intro x hxF
  by_contra hnot
  obtain ⟨C, hv, hhit, hout⟩ := exists_verticalCurve_crossing_of_connected hc y hy
    (support D) (isClosedDivisorSupport D) hconn hm ⟨x, hxF, hnot⟩
  have hpos := (degreeEffectiveOnCurve hx C hq he hout).2 hhit
  have hnon := (nefCurveCriterion π hc.1 hx (-D) hn.1).mp hn C hv
  have hneg : degree C (-D) = -degree C D := by
    simpa only [neg_one_smul, neg_one_mul] using
      Session1.degree_smul hx C (realCartierOfQCartier hq) (-1)
  linarith

theorem degreeEqQRel [IsAlgClosed k] (hn : IsNormal X.S) (C : Curve X)
    {D G : Divisor X} (hd : RCartier D) (hg : RCartier G) (h : QRel π D G)
    (hv : C.Vertical π) : degree C D = degree C G := by
  obtain ⟨m, E, hm, he, f, hf⟩ := h
  have he' := realCartierOfCartier he.1
  have hr : Restricts C.f E 0 := ⟨1, fun _ => 1, fun _ => E, fun _ => 0,
    fun _ => Session1.restrictBase he hv, by simp, by simp⟩
  have hz : degree C E = 0 := by simpa using (degreeRestriction C E he' hn).2 0 hr
  have hdeg := degreePrincipal hn C hf
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
    sub_eq_add_neg, ← neg_one_smul ℝ (_ + _),
    linearDegree hn C _ _ _ (Session1.realSmul hd _)
      (Session1.realAdd (Session1.realSmul hg _) he'),
    ← one_smul ℝ E, linearDegree hn C ((m : ℝ) • G) E 1 (Session1.realSmul hg _) he',
    Session1.degree_smul hn C hd, Session1.degree_smul hn C hg, hz] at hdeg
  have hmn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (m : ℝ) * (degree C D - degree C G) = 0 by
    rw [mul_sub]; linarith)).resolve_left hmn)

-- @supports CT:2.17
-- @proof CT:verticalFrame | 9935 | standard
/-- Clearing the generic trivialization makes the divisor vertical up to
a principal correction without changing relative nefness. -/
theorem verticalFrame [IsAlgClosed k] (hx : IsNormal X.S) (hc : Contraction π)
    (D : Divisor X) (hq : QCartier D) (hn : Nef π D) (ht : GenericTrivial π D) :
    ∃ V : Divisor X, QLin D V ∧ QCartier V ∧ Nef π V ∧
      ∀ E ∈ V.support, π E.val ≠ genericPoint U.S := by
  obtain ⟨m, f, hm, hf, hgeneric⟩ := ht
  obtain ⟨J, hJ, _⟩ := principalExists f hf
  let V := D - (m : ℝ)⁻¹ • J
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hlin : m • D - m • V = J := by
    simp [V, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, mul_inv_cancel₀ hm']
  have hqV : QCartier V := by
    obtain ⟨n, hn, hnc⟩ := hq
    refine ⟨n * m, Nat.mul_pos hn hm, fun x => ?_⟩
    obtain ⟨O, t, hxO, ht, hlocal⟩ := hnc x
    refine ⟨O, t ^ m / f ^ n, hxO, div_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ hf), ?_⟩
    intro P hP
    have hD := hlocal P hP
    simp only [← Nat.cast_smul_eq_nsmul ℝ, Finsupp.smul_apply, smul_eq_mul] at hD
    simp only [← Nat.cast_smul_eq_nsmul ℝ, V, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
    rw [hJ.2 P]
    simp only [ord, Scheme.ord_div P.val (pow_ne_zero _ ht) (pow_ne_zero _ hf), Scheme.ord_pow,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at *
    calc
      (n : ℝ) * m * (D P - (m : ℝ)⁻¹ * (X.S.ord f P.val : ℝ)) =
          m * (n * D P) - n * (X.S.ord f P.val : ℝ) := by field_simp
      _ = _ := by rw [hD]
  refine ⟨V, ⟨m, hm, f, hlin ▸ hJ⟩, hqV, ?_, ?_⟩
  · rw [nefCurveCriterion π hc.1 hx V (realCartierOfQCartier hqV)]
    intro C hC
    have hnonneg := (nefCurveCriterion π hc.1 hx D hn.1).mp hn C hC
    change 0 ≤ degree C (D - (m : ℝ)⁻¹ • J)
    rw [sub_eq_add_neg, ← neg_smul, linearDegree hx C D J _ hn.1 (realCartierOfCartier (cartierPrincipal hJ)),
      degreePrincipal hx C hJ, mul_zero, add_zero]
    exact hnonneg
  · intro P hP hη
    have heq := hgeneric P hη
    have hzero : V P = 0 := by
      simp only [V, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hJ.2 P, ← heq]
      rw [← mul_assoc, inv_mul_cancel₀ hm', one_mul, sub_self]
    exact (Finsupp.mem_support_iff.mp hP) hzero

private theorem primeComparison {P : Prime X} {x : X.S}
    (hx : Order.coheight x ≤ 1) (hP : x ∈ P.locus) : x = P.val := by
  have hl : x ≤ P.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hP)
  by_contra hne
  have hlt : x < P.val := lt_of_le_not_ge hl fun hge => hne
    (((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hl)).eq)
  have hh := Order.coheight_add_one_le hlt
  rw [P.property] at hh
  exact (by decide : ¬ (1 + 1 : ℕ∞) ≤ 1) (hh.trans hx)

private theorem primeInDivisorSupport {D : Divisor X} {P : Prime X} :
    P ∈ D.support ↔ P.val ∈ support D := by
  constructor
  · intro hP
    exact Set.mem_iUnion₂.mpr ⟨P, hP, subset_closure (Set.mem_singleton _)⟩
  · rintro hP
    obtain ⟨Q, hQ, hx⟩ := Set.mem_iUnion₂.mp hP
    exact (Subtype.ext (primeComparison P.property.le hx) : P = Q).symm ▸ hQ

private theorem primeFibres (hx : IsNormal X.S) (hc : Contraction π) (hu : QFactorial U)
    (hd : ∀ E : Prime X, Order.coheight (π E.val) ≤ 1) (Q : Prime U) :
    ∃ (m : ℕ) (A : Divisor X), 0 < m ∧ RestrictsCartier π (m • Q.divisor) A ∧ 0 ≤ A ∧
      A.support.Nonempty ∧ ∀ E : Prime X, E ∈ A.support ↔ π E.val = Q.val := by
  obtain ⟨m, hm, hmc⟩ := hu Q.divisor (fun P => by
    by_cases heq : Q = P
    · exact ⟨1, by simp [Prime.divisor, heq]⟩
    · exact ⟨0, by simp [Prime.divisor, heq]⟩)
  have hη : π (genericPoint X.S) = genericPoint U.S := by
    have hgen := (genericPoint_spec X.S).image π.continuous
    rw [Set.image_univ, Set.range_eq_univ.mpr hc.2.2.1, closure_univ] at hgen
    exact hgen.eq (genericPoint_spec U.S)
  have hpos : 0 ≤ m • Q.divisor := nsmul_nonneg (Finsupp.single_nonneg.2 zero_le_one) _
  have hsupp : support (m • Q.divisor) = Q.locus := by
    have hmn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hfin : (m • Q.divisor).support = {Q} := by
      ext P
      simp [← Nat.cast_smul_eq_nsmul ℝ, Prime.divisor, hmn]
    simp [support, hfin]
  have hη' : π (genericPoint X.S) ∉ support (m • Q.divisor) := by
    rw [hη, hsupp]
    intro hQ
    have hle : (⊤ : U.S) ≤ Q.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hQ)
    have heq : Q.val = (⊤ : U.S) :=
      ((Scheme.le_iff_specializes.mp hle).antisymm (genericPoint_specializes Q.val)).eq
    have hbad := Q.property
    rw [heq, Order.coheight_top] at hbad
    exact zero_ne_one hbad
  obtain ⟨A, hA, he, hs⟩ := restrictEffectiveCartier hx hc.2.1 hmc hpos hη'
  rw [hsupp] at hs
  refine ⟨m, A, hm, hA, he, ?_, fun E => ?_⟩
  · obtain ⟨x, hx⟩ := hc.2.2.1 Q.val
    have hQ : x ∈ support A := by
      rw [hs]
      change π x ∈ Q.locus
      rw [hx]
      exact subset_closure (Set.mem_singleton Q.val)
    obtain ⟨E, hE, _⟩ := Set.mem_iUnion₂.mp hQ
    exact ⟨E, hE⟩
  · rw [primeInDivisorSupport, hs]
    constructor
    · exact primeComparison (hd E)
    · intro e
      change π E.val ∈ Q.locus
      rw [e]
      exact subset_closure (Set.mem_singleton Q.val)

private theorem rationalCoefficients {D : Divisor X} (hD : QCartier D) :
    ∀ E : Prime X, ∃ q : ℚ, D E = q := by
  obtain ⟨m, hm, hc⟩ := hD
  intro E
  obtain ⟨V, f, hV, hf, he⟩ := hc E.val
  have h := he E hV
  refine ⟨(ord E f : ℚ) / m, ?_⟩
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr hm.ne')).mpr
  simpa [← Nat.cast_smul_eq_nsmul ℝ, Finsupp.smul_apply, smul_eq_mul, mul_comm] using h

-- @supports CT:2.17
-- @proof CT:subtractRatios | 9935 | hard
/-- Subtracting maximal coefficient ratios over each base prime gives
a nonpositive vertical remainder with a zero coefficient over each prime. -/
theorem subtractRatios (hx : IsNormal X.S) (hc : Contraction π) (hu : QFactorial U)
    (hd : ∀ E : Prime X, Order.coheight (π E.val) ≤ 1)
    (D : Divisor X) (hq : QCartier D) (hv : ∀ E ∈ D.support, π E.val ≠ genericPoint U.S) :
    ∃ (P : Divisor U) (H : Divisor X), QCartier P ∧ QPull π H P ∧
      D ≤ H ∧ (∀ E ∈ (D-H).support, π E.val ≠ genericPoint U.S) ∧
      ∀ Q : Prime U, ∃ E : Prime X, π E.val = Q.val ∧ D E = H E := by
  choose m A hm hA he hnon hmem using primeFibres hx hc hu hd
  choose E hE hmax using fun Q => Finset.exists_max_image (A Q).support (fun E => D E / A Q E) (hnon Q)
  choose d hd' using rationalCoefficients hq
  choose a ha' using fun Q : Prime U => rationalCoefficients (show QCartier (A Q) from
    ⟨1, Nat.one_pos, by simpa using (hA Q).2.1⟩)
  let r (Q : Prime U) : ℚ := d (E Q) / a Q (E Q)
  have hr (Q : Prime U) : (r Q : ℝ) = D (E Q) / A Q (E Q) := by
    simp [r, ← hd', ← ha']
  have primeOfSupport (B : D.support) : Order.coheight (π B.val.val) = 1 := by
    refine le_antisymm (hd B.val) (Order.one_le_iff_ne_zero.mpr ?_)
    intro hz
    have hl : genericPoint U.S ≤ π B.val.val :=
      (Order.coheight_eq_zero.mp hz) (Scheme.le_iff_specializes.mpr (genericPoint_specializes _))
    exact hv B.val B.property
      (((Scheme.le_iff_specializes.mp hl).antisymm (genericPoint_specializes _)).eq)
  let q (B : D.support) : Prime U := ⟨π B.val.val, primeOfSupport B⟩
  let active : Finset (Prime U) := Finset.univ.image q
  let P0 (Q : Prime U) : Divisor U := m Q • Q.divisor
  let P := ∑ Q ∈ active, (r Q : ℝ) • P0 Q
  let H := ∑ Q ∈ active, (r Q : ℝ) • A Q
  have hactive (Q : Prime U) (B : Prime X) (hb : π B.val = Q.val) (hB : B ∈ D.support) :
      Q ∈ active := Finset.mem_image.mpr ⟨⟨B, hB⟩, Finset.mem_univ _, Subtype.ext hb⟩
  have hw (Q : Prime U) (B : Prime X) (hB : B ∈ (A Q).support) : 0 < A Q B :=
    lt_of_le_of_ne (he Q B) (Finsupp.mem_support_iff.mp hB).symm
  have hterm (Q : Prime U) (B : Prime X) (hB : B ∈ (A Q).support) :
      D B / A Q B ≤ (r Q : ℝ) := by
    rw [hr]
    exact hmax Q B hB
  have hvalue (Q : Prime U) (B : Prime X) (hB : π B.val = Q.val) :
      H B = if Q ∈ active then (r Q : ℝ) * A Q B else 0 := by
    have hz (Q' : Prime U) (hn : Q' ≠ Q) : A Q' B = 0 := by
      apply Finsupp.notMem_support_iff.mp
      exact fun heq => hn (Subtype.ext (((hmem Q' B).mp heq).symm.trans hB))
    simp only [H, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
    by_cases hQ : Q ∈ active
    · rw [ite_eq_left hQ, Finset.sum_eq_single_of_mem Q hQ]
      exact fun Q' _ hn => by simp [hz Q' hn]
    · rw [ite_eq_right hQ]
      exact Finset.sum_eq_zero fun Q' hm' => by simp [hz Q' (by rintro rfl; exact hQ hm')]
  have hvalZero (B : Prime X) (hB : ∀ Q : Prime U, π B.val ≠ Q.val) : H B = 0 := by
    simp only [H, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun Q _ => by
      rw [Finsupp.notMem_support_iff.mp (by intro h; exact hB Q ((hmem Q B).mp h)), mul_zero]
  let n := ∏ Q ∈ active, (r Q).den
  have hn : 0 < n := Finset.prod_pos fun Q _ => (r Q).den_pos
  have hint (Q : Prime U) (hQ : Q ∈ active) : ∃ z : ℤ, (n : ℝ) * (r Q : ℝ) = z := by
    obtain ⟨j, hj⟩ := Finset.dvd_prod_of_mem (fun Q => (r Q).den) hQ
    refine ⟨(j : ℤ) * (r Q).num, ?_⟩
    rw [show n = (r Q).den * j from hj, Rat.cast_def]
    push_cast
    have hd : ((r Q).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (r Q).den_nz
    field_simp
  choose z hz using hint
  let z' (Q : Prime U) : ℤ := if hQ : Q ∈ active then z Q hQ else 0
  have hlin {V : Variety k} (B : Prime U → Divisor V) :
      n • (∑ Q ∈ active, (r Q : ℝ) • B Q) = ∑ Q ∈ active, z' Q • B Q := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [smul_smul, hz Q hQ, Int.cast_smul_eq_zsmul]
    simp [z', hQ]
  have hPH : RestrictsCartier π (n • P) (n • H) := by
    rw [show n • P = _ from hlin P0, show n • H = _ from hlin A]
    exact Session1.restrict_sum _ _ _ fun Q => Session1.restrict_int (hA Q) (z' Q)
  refine ⟨P, H, ⟨n, hn, hPH.1⟩, ⟨n, n • H, hn, hPH, 1, one_ne_zero, by simp [ord]⟩,
    ?_, ?_, ?_⟩
  · intro B
    by_cases hb : ∃ Q : Prime U, π B.val = Q.val
    · obtain ⟨Q, hQ⟩ := hb
      rw [hvalue Q B hQ]
      by_cases hQa : Q ∈ active
      · rw [ite_eq_left hQa]
        have hBs := (hmem Q B).mpr hQ
        exact (div_le_iff₀ (hw Q B hBs)).mp (hterm Q B hBs)
      · rw [ite_eq_right hQa, Finsupp.notMem_support_iff.mp (fun hB => hQa (hactive Q B hQ hB))]
    · push Not at hb
      rw [hvalZero B hb]
      exact (Finsupp.notMem_support_iff.mp (fun hB => hb (q ⟨B, hB⟩) rfl)).le
  · intro B hB hgen
    have hgenQ (Q : Prime U) : π B.val ≠ Q.val := by
      rw [hgen]
      exact fun hQ => (show Order.coheight Q.val ≠ 0 by simp [Q.property])
        (by rw [← hQ]; exact Order.coheight_top _)
    have hDzero := Finsupp.notMem_support_iff.mp (fun hD => hv B hD hgen)
    exact Finsupp.mem_support_iff.mp hB (by simp [hDzero, hvalZero B hgenQ])
  · intro Q
    have hEQ := (hmem Q (E Q)).mp (hE Q)
    refine ⟨E Q, hEQ, ?_⟩
    rw [hvalue Q _ hEQ]
    by_cases hQa : Q ∈ active
    · rw [ite_eq_left hQa, hr, div_mul_cancel₀ _ (hw Q _ (hE Q)).ne']
    · rw [ite_eq_right hQa]
      exact Finsupp.notMem_support_iff.mp (fun hB => hQa (hactive Q _ hEQ hB))

/-- The vertical remainder vanishes once closed fibres of the contraction are connected. -/
theorem verticalZeroOfConnectedClosedFibres [IsAlgClosed k] (hx : IsNormal X.S) (hc : Contraction π)
    (hd : ∀ E : Prime X, Order.coheight (π E.val) ≤ 1)
    (D : Divisor X) (hq : QCartier D) (hn : Nef π D) (he : D ≤ 0)
    (hv : ∀ E ∈ D.support, π E.val ≠ genericPoint U.S)
    (hz : ∀ Q : Prime U, ∃ E : Prime X, π E.val = Q.val ∧ D E = 0)
    (hconn : ∀ y : U.S, IsClosed ({y} : Set U.S) → _root_.IsConnected (π ⁻¹' {y})) :
    D = 0 := by
  by_contra hne
  obtain ⟨P, hP⟩ := Finset.nonempty_iff_ne_empty.mpr (fun h => hne (Finsupp.support_eq_empty.mp h))
  have hco : Order.coheight (π P.val) = 1 := by
    refine le_antisymm (hd P) (Order.one_le_iff_ne_zero.mpr ?_)
    intro hz
    have hl : genericPoint U.S ≤ π P.val :=
      (Order.coheight_eq_zero.mp hz) (Scheme.le_iff_specializes.mpr (genericPoint_specializes _))
    exact hv P hP (((Scheme.le_iff_specializes.mp hl).antisymm (genericPoint_specializes _)).eq)
  let Q : Prime U := ⟨π P.val, hco⟩
  obtain ⟨E, hEQ, hEzero⟩ := hz Q
  have hEn : E.val ∉ support D := fun h =>
    (Finsupp.mem_support_iff.mp (primeInDivisorSupport.mpr h)) hEzero
  have : LocallyOfFiniteType X.toSpec := locallyOfFiniteTypeOfVariety X
  have : JacobsonSpace X.S := LocallyOfFiniteType.jacobsonSpace X.toSpec
  have fn : (E.locus ∩ (support D)ᶜ).Nonempty := ⟨E.val, subset_closure (Set.mem_singleton _), hEn⟩
  have hcl : IsLocallyClosed (E.locus ∩ (support D)ᶜ) :=
    isClosed_closure.isLocallyClosed.inter (isClosedDivisorSupport D).isOpen_compl.isLocallyClosed
  obtain ⟨x, ⟨hxE, hxD⟩, hxc⟩ := nonempty_inter_closedPoints fn hcl
  have : IsProper π := isProper_of_isProjectiveMorphism _ hc.1.1
  let y := π x
  have hy : IsClosed ({y} : Set U.S) := by
    change IsClosed ({π x} : Set U.S)
    rw [← Set.image_singleton]
    exact π.isClosedMap _ hxc
  have hyQ : y ∈ Q.locus := by
    have hsp := ((specializes_iff_mem_closure.mpr hxE).map π.continuous)
    rw [hEQ] at hsp
    exact hsp.mem_closure
  have himage : π '' P.locus = Q.locus := by
    rw [Prime.locus, Prime.locus, ← π.isClosedMap.closure_image_eq_of_continuous π.continuous,
      Set.image_singleton]
  obtain ⟨z, hzP, hz⟩ : y ∈ π '' P.locus := himage.symm ▸ (show y ∈ (Q.locus : Set U.S) from hyQ)
  have hzm : z ∈ support D := Set.mem_iUnion₂.mpr ⟨P, hP, hzP⟩
  have hm : (π ⁻¹' {y} ∩ support D).Nonempty := ⟨z, hz, hzm⟩
  have hsup : support (-D) = support D := by simp [support]
  have hnegC : QCartier (-D) := by
    obtain ⟨m, hm, hmc⟩ := hq
    exact ⟨m, hm, by simpa only [smul_neg] using Session1.cartier_neg hmc⟩
  have hnon : 0 ≤ -D := neg_nonneg.mpr he
  have hnef : Nef π (-(-D)) := by simpa only [neg_neg] using hn
  have hs := supportSaturatedOfConnectedClosedFibre hx hc (-D) hnegC hnon hnef y hy (hconn y hy)
  rw [hsup] at hs
  exact hxD (hs hm (show x ∈ π ⁻¹' {y} from rfl))

/-- Étale separation for the entire source would decompose an
integral scheme as a disjoint union of nonempty closed subsets. -/
theorem contractionConnected [IsAlgClosed k] (hx : IsNormal X.S) (hc : Contraction π) :
    ConnectedOver π Set.univ := by
  by_contra hn
  obtain ⟨V,f,Y,g,v,A,B,_,_,_,_,_,_,he,ha,hb,hd,_,⟨x,hx',_⟩,⟨y,hy',_⟩⟩ :=
    separateEtale hx hc Set.univ isClosed_univ hn
  have hη : genericPoint Y.S ∈ A ∪ B := he ▸ (show genericPoint Y.S ∈ g ⁻¹' Set.univ from trivial)
  rcases hη with h|h
  · exact Set.disjoint_left.mp hd
      (closure_minimal (Set.singleton_subset_iff.mpr h) ha
        (specializes_iff_mem_closure.mp (genericPoint_specializes y))) hy'
  · exact Set.disjoint_left.mp hd hx'
      (closure_minimal (Set.singleton_subset_iff.mpr h) hb
        (specializes_iff_mem_closure.mp (genericPoint_specializes x)))

theorem connectedSingleton [IsAlgClosed k] (hx : IsNormal X.S) (hc : Contraction π)
    (y : U.S) : _root_.IsConnected (π ⁻¹' {y}) := by
  obtain ⟨x,hx'⟩ := hc.2.2.1 y
  exact ⟨⟨x,hx'⟩,by simpa only [Set.univ_inter] using (contractionConnected hx hc).fibre y⟩

-- @supports CT:2.17
-- @proof CT:verticalZero | 9935 | hard
/-- A nonpositive relatively nef vertical remainder vanishes if every base
prime has a zero component above it and no divisor maps to higher codimension. -/
theorem verticalZero [IsAlgClosed k] (hx : IsNormal X.S) (hc : Contraction π)
    (hd : ∀ E : Prime X, Order.coheight (π E.val) ≤ 1)
    (D : Divisor X) (hq : QCartier D) (hn : Nef π D) (he : D ≤ 0)
    (hv : ∀ E ∈ D.support, π E.val ≠ genericPoint U.S)
    (hz : ∀ Q : Prime U, ∃ E : Prime X, π E.val = Q.val ∧ D E = 0) :
    D = 0 := by
  exact verticalZeroOfConnectedClosedFibres hx hc hd D hq hn he hv hz
    (fun y _ => connectedSingleton hx hc y)

/-- A relatively nef rational Cartier divisor trivial on the generic fibre up to
a multiple descends if no prime maps into codimension two or more. -/
theorem verticalDescentOfGeneric [IsAlgClosed k]
    (π : X.S ⟶ U.S) (hx : IsNormal X.S)
    (hc : Contraction π) (hu : QFactorial U)
    (hd : ∀ E : Prime X, Order.coheight (π E.val) ≤ 1)
    (D : Divisor X) (hq : QCartier D) (hn : Nef π D) (ht : GenericTrivial π D) :
    ∃ P : Divisor U, QCartier P ∧ QPull π D P := by
  obtain ⟨V, hDV, hV, hVn, hv⟩ := verticalFrame hx hc D hq hn ht
  obtain ⟨P, H, hP, hpull, hle, hvert, hsat⟩ := subtractRatios hx hc hu hd V hV hv
  have hH : QCartier H := hpull.cartier
  have hh := hV.subDiv hH
  have hn' : Nef π (V-H) := by
    apply (nefCurveCriterion π hc.1 hx _ (realCartierOfQCartier hh)).mpr
    intro C hvC
    have hv' := (nefCurveCriterion π hc.1 hx _ hVn.1).mp hVn C hvC
    have hlin := linearDegree hx C V H (-1) hVn.1 (realCartierOfQCartier hH)
    rw [neg_one_smul, ← sub_eq_add_neg, degreeQPull hx hc.2.1 hH hpull C hvC, mul_zero,
      add_zero] at hlin
    exact hv'.trans hlin.ge
  have hz := verticalZero hx hc hd (V-H) hh hn' (sub_nonpos.mpr hle) hvert (by
    intro Q
    obtain ⟨E, he, he'⟩ := hsat Q
    exact ⟨E, he, by rw [Finsupp.sub_apply, he', sub_self]⟩)
  rw [sub_eq_zero.mp hz] at hDV
  exact ⟨P, hP, hpull.ofQLin hDV⟩

/-! ## Reduction to rational data and the positive-base cases -/

-- @supports bpf:main
-- @proof bpf:smallPull | 9412 | hard
/-- A small factorialization pulls the nef and big adjoint margin back
crepantly and reflects semiampleness of the weight. -/
theorem smallPull [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (hπ : ProjectiveOver π) (h : Margin π K Δ L) :
    ∃ (Y : Variety k) (a : Modification Y X) (K' B M : Divisor Y),
      QFactorial Y ∧ Small a ∧ PushesTo a K' K ∧ PushesTo a B Δ ∧
      PullsTo a (K+Δ) (K'+B) ∧ PullsTo a L M ∧ Margin (a.f ≫ π) K' B M ∧
      (SemiampleQ (a.f ≫ π) M → SemiampleQ π L) := by
  exact smallPullProof hp hd hπ h

-- @supports bpf:main
-- @proof bpf:baseChangeGeneration | 9410 | hard
/-- For a field extension, generation of a given power after scalar
extension descends to the original relative evaluation map. -/
theorem fieldGeneration {K : Type u} [Field K] [Algebra k K]
    (hπ : ProjectiveOver π) (P : Line X.S) (n : ℕ)
    (S T : Scheme.{u}) (f : S ⟶ X.S) (g : T ⟶ U.S) (v : S ⟶ T)
    (t : T ⟶ Spec (CommRingCat.of K))
    (ht : IsPullback g t U.toSpec (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (hs : IsPullback f v π g)
    (h : ∀ V : T.affineOpens, Generates P f n (v ⁻¹ᵁ V.1)) :
    ∀ V : U.S.affineOpens, Generates P (𝟙 X.S) n (π ⁻¹ᵁ V.1) := by
  exact fieldGenerationProof ht hs P n h

-- @supports bpf:main bpf:positive
-- @proof bpf:curve | 9430 | hard
/-- In dimensions zero and one the reduced base point free problem follows
from the degree test on curves and the genus-zero case. -/
theorem smallDimension [IsAlgClosed k] (h : ReducedSetting π K Δ L)
    (hd : topologicalKrullDim X.S ≤ 1) : SemiampleQ π L := by
  exact smallDimensionProof h hd

theorem principalSectionVanishing (hn : IsNormal X.S) (s : Γ(X.S, ⊤)) (hs : s ≠ 0)
    {D : Divisor X} (hD : Principal D (X.S.germToFunctionField ⊤ s)) :
    0 ≤ D ∧ ((X.S.basicOpen s : X.S.Opens) : Set X.S)ᶜ ⊆ support D := by
  have hg (x : X.S) : X.S.presheaf.germ ⊤ x (Opens.mem_top x) s ≠ 0 :=
    fun heq => hs ((germ_injective_of_isIntegral X.S x (Opens.mem_top x)) (heq.trans (map_zero _).symm))
  refine ⟨fun P => ?_, fun x hx => ?_⟩
  · rw [Finsupp.zero_apply, hD.2, ord, ← Scheme.algebraMap_germ_eq_germToFunctionField _ (Opens.mem_top P.val)]
    exact_mod_cast Scheme.ord_algebraMap_nonneg (hg P.val)
  · obtain ⟨V, hV, hxV, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    let i : V ⟶ (⊤ : X.S.Opens) := homOfLE le_top
    let r : Γ(X.S, V) := X.S.presheaf.map i.op s
    have hr : r ≠ 0 := by
      intro heq
      exact hg x (by simpa only [r, TopCat.Presheaf.germ_res_apply, map_zero] using
        (congrArg (X.S.presheaf.germ V x hxV) heq))
    let xp := hV.primeIdealOf ⟨x, hxV⟩
    have hxr : r ∈ xp.asIdeal := by
      by_contra hn
      apply hx
      have he := (hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxV⟩ r).mpr hn
      change x ∈ X.S.basicOpen (X.S.presheaf.map i.op s) at he
      rw [Scheme.basicOpen_res] at he
      exact he.2
    obtain ⟨q, hq, hqle⟩ := Ideal.exists_minimalPrimes_le
      (show Ideal.span {r} ≤ xp.asIdeal from Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxr))
    have hqr : r ∈ q := hq.le (Ideal.subset_span (Set.mem_singleton _))
    have : q.IsPrime := hq.isPrime
    let e : Spec Γ(X.S, V) ⟶ X.S := hV.fromSpec
    let Q : Spec Γ(X.S, V) := ⟨q, hq.isPrime⟩
    have : Nonempty V := ⟨⟨x, hxV⟩⟩
    have : IsDomain Γ(X.S, V) := IsIntegral.component_integral V
    have : IsNoetherianRing Γ(X.S, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
    have hqheight : q.height = 1 := le_antisymm
      (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hq)
      (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr
        (fun heq => hr (by simpa [heq] using hqr))))
    have hco : Order.coheight (e Q) = 1 := by
      rw [coheight_eq_of_isOpenImmersion e, ← idealHeight_eq_coheight]
      exact hqheight
    let P : Prime X := ⟨e Q, hco⟩
    have hxP : x ∈ P.locus := by
      rw [Prime.locus, ← specializes_iff_mem_closure]
      have hsp := ((PrimeSpectrum.le_iff_specializes Q xp).mp hqle).map e.continuous
      rwa [hV.fromSpec_primeIdealOf ⟨x, hxV⟩] at hsp
    have hPnot : P.val ∉ X.S.basicOpen s := by
      intro hmem
      have hpV : P.val ∈ V := hV.opensRange_fromSpec ▸ (show P.val ∈ e.opensRange from ⟨Q, rfl⟩)
      have hmem' : e Q ∈ X.S.basicOpen r := by
        simpa only [r, Scheme.basicOpen_res, Opens.mem_inf] using And.intro hpV hmem
      have heq := hV.basicOpen_fromSpec_app r
      rw [← Scheme.preimage_basicOpen] at heq
      exact (PrimeSpectrum.mem_basicOpen r Q).mp (heq ▸ hmem') hqr
    have hordne : ord P (X.S.germToFunctionField ⊤ s) ≠ 0 := by
      let A := X.S.presheaf.stalk P.val
      let a : A := X.S.presheaf.germ ⊤ P.val (Opens.mem_top P.val) s
      have ha : a ≠ 0 := hg P.val
      have hnonunit : ¬ IsUnit a := fun hu => hPnot ((X.S.mem_basicOpen_top s P.val).mpr hu)
      have : IsDiscreteValuationRing A := primeStalkDVR hn P
      rw [ord, ← Scheme.algebraMap_germ_eq_germToFunctionField _ (Opens.mem_top P.val)]
      intro hz
      have heq := (Scheme.ord_eq_iff P.property (Scheme.algebraMap_functionField_ne_zero ha)).mp hz
      exact hnonunit ((Ring.isUnit_iff_ordFrac_one_of_isDiscreteValuationRing (R := A) (K := X.F)).mpr heq)
    exact Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨Finsupp.mem_support_iff.mpr
      (fun h => hordne (by exact_mod_cast ((hD.2 P).symm.trans h))), hxP⟩⟩

-- @supports bpf:positive
-- @proof bpf:fibreDivisor | 9830 | standard
/-- Over a positive-dimensional affine base each chosen closed fibre lies
in an effective principal Cartier divisor of the total space. -/
theorem fibreDivisor [IsAlgClosed k] (h : ReducedSetting π K Δ L)
    (hd : 0 < topologicalKrullDim U.S) (u : U.S) (hu : IsClosed ({u} : Set U.S)) :
    ∃ J : Divisor X, Cartier J ∧ 0 ≤ J ∧ LinEq J 0 ∧ π ⁻¹' {u} ⊆ support J := by
  have : IsAffine U.S := h.1
  have hne : genericPoint U.S ≠ u := by
    intro heq
    have hu' : ({u} : Set U.S) = Set.univ := by
      rw [← hu.closure_eq, ← heq, genericPoint_closure]
    have : Subsingleton U.S := ⟨fun a b =>
      (Set.mem_singleton_iff.mp (hu' ▸ Set.mem_univ a)).trans
        (Set.mem_singleton_iff.mp (hu' ▸ Set.mem_univ b)).symm⟩
    exact hd.not_ge (topologicalKrullDim_zero_of_discreteTopology U.S)
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hη, hr⟩ := (isBasis_basicOpen U.S).exists_subset_of_mem_open
    (show genericPoint U.S ∈ ({u} : Set U.S)ᶜ from hne) hu.isOpen_compl
  have hrne : r ≠ 0 := fun heq => by
    rw [heq, Scheme.basicOpen_zero] at hη
    exact hη
  have : IsIso π.appTop := h.2.1.2.2.2 ⊤
  let s : Γ(X.S, ⊤) := π.appTop r
  have hs : s ≠ 0 := fun hz => hrne ((ConcreteCategory.bijective_of_isIso π.appTop).injective
    (hz.trans (map_zero π.appTop.hom).symm))
  obtain ⟨J, hJ, _⟩ := principalExists (X.S.germToFunctionField ⊤ s)
    (fun hz => hs (X.S.germToFunctionField_injective ⊤ (hz.trans (map_zero _).symm)))
  obtain ⟨hpos, hsupport⟩ := principalSectionVanishing h.2.2.2.1.1.1 s hs hJ
  refine ⟨J, cartierPrincipal hJ, hpos, ⟨_, by simpa only [sub_zero] using hJ⟩, fun x hx => hsupport ?_⟩
  have hx' : π x = u := hx
  intro hmem
  apply (hr ((show x ∈ (π ⁻¹ᵁ U.S.basicOpen r) from Scheme.preimage_basicOpen_top π r ▸ hmem)))
  simp only [hx', Set.mem_singleton_iff]

-- @supports bpf:positive
-- @proof bpf:schemeFibre | 9833 | hard
/-- Semiampleness on a reduced support containing a closed fibre gives
semiampleness on the actual scheme fibre by killing nilpotents with a power. -/
theorem fibreGeneration [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (hπ : ProjectiveOver π) (u : U.S) (hu : IsClosed ({u} : Set U.S))
    (F : Set X.S) (hf : π ⁻¹' {u} ⊆ F) (hs : SemiOn π L F)
    (P : Line X.S) (m : ℕ) (hm : 0 < m) (hP : Presents P (m • L)) : Fibrewise π P u := by
  exact fibreGenerationProof hp hx hπ u hu F hf hs P m hm hP

-- @supports bpf:positive bpf:bigquotient
-- @proof bpf:bigDecomposition | 9827 | hard
/-- A big rational Cartier divisor over an affine base admits a rational
decomposition into an effective ample divisor and an effective remainder. -/
theorem bigDecomposition [IsAlgClosed k] (hx : IsNormal X.S)
    (hu : IsAffine U.S) (hπ : ProjectiveOver π) (hq : QCartier L) (hb : Big π L) :
    ∃ A E : Divisor X, 0 ≤ A ∧ QCartier A ∧ Ample π A ∧ 0 ≤ E ∧ QCartier E ∧ QLin L (A+E) := by
  exact bigDecompositionProof hu hq hb

private theorem modificationAppFunction (a : Modification W X) (O : X.S.Opens)
    [Nonempty O] [Nonempty (a.f ⁻¹ᵁ O)] (s : Γ(X.S,O)) :
    W.S.germToFunctionField _ (a.f.app O s) =
      a.pull (X.S.germToFunctionField O s) := by
  obtain ⟨x, hx⟩ := Classical.choice (show Nonempty (a.f ⁻¹ᵁ O) from inferInstance)
  rw [← W.S.algebraMap_germ_eq_germToFunctionField hx,
    ← Scheme.Hom.germ_stalkMap_apply a.f O x hx, a.pull_stalk,
    X.S.algebraMap_germ_eq_germToFunctionField (x := a.f x) (U := O) hx]

/-- The local equations of a twist over the base descend through a modification. -/
private theorem descendTwist (a : Modification W X) (hx : IsNormal X.S) (hw : IsNormal W.S)
    {D : Divisor W} (hD : BaseTwist (a.f ≫ π) D) :
    ∃ E : Divisor X, BaseTwist π E ∧ PullsTo a E D := by
  obtain ⟨_, I, V, t, htop, he, g, hg, hcompat⟩ := hD
  obtain ⟨E, hE⟩ := (pushforwardUnique a hx hw D).exists
  let s (i : I) := a.pull.symm (t i)
  have heq (i : I) : EquationOn E (π ⁻¹ᵁ V i) (s i) := by
    refine ⟨(map_ne_zero_iff _ a.pull.symm.injective).mpr (he i).1, fun P hP => ?_⟩
    obtain ⟨Q, hQ⟩ := (a.primeOver hx P).exists
    have hQ' : Q.val ∈ (a.f ≫ π) ⁻¹ᵁ V i := by
      change π (a.f Q.val) ∈ V i
      exact hQ.symm ▸ hP
    rw [← hE P Q hQ, (he i).2 Q hQ', ← a.ord_pull hx hw Q P hQ (s i)]
    simp [s]
  have hcover (x : X.S) : ∃ i, x ∈ π ⁻¹ᵁ V i := by
    have h : π x ∈ ⨆ i, V i := by rw [htop]; trivial
    change ∃ i, π x ∈ V i
    exact Opens.mem_iSup.mp h
  refine ⟨E, ⟨?_, I, V, s, htop, heq, g, hg, ?_⟩, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hcover x
    exact ⟨_, _, hi, heq i⟩
  · intro i j h
    have : Nonempty (a.f ⁻¹ᵁ (π ⁻¹ᵁ (V i ⊓ V j))) := by
      obtain ⟨x, hx⟩ := Classical.choice h
      obtain ⟨w, rfl⟩ := Resolution.surjective a x
      exact ⟨⟨w, hx⟩⟩
    apply a.pull.injective
    letI : Nonempty ((a.f ≫ π) ⁻¹ᵁ (V i ⊓ V j)) := ‹Nonempty (a.f ⁻¹ᵁ (π ⁻¹ᵁ (V i ⊓ V j)))›
    have hh := hcompat i j
    rw [map_div₀, show a.pull (s i) = t i from a.pull.apply_symm_apply _,
      show a.pull (s j) = t j from a.pull.apply_symm_apply _,
      ← modificationAppFunction a (π ⁻¹ᵁ (V i ⊓ V j))]
    exact hh
  · intro P
    obtain ⟨i, hi⟩ := hcover (a.f P.val)
    have ht : D P = (ord P (t i) : ℝ) := (he i).2 P hi
    rw [ht, ← a.pull.apply_symm_apply (t i)]
    exact EquationOn.pullCoeff (heq i) a P hi

private theorem cartierNat {D : Divisor X} (hD : Cartier D) (n : ℕ) :
    Cartier (n • D) := by
  intro x
  obtain ⟨V, f, hx, hf, he⟩ := hD x
  refine ⟨V, f^n, hx, pow_ne_zero n hf, fun P hP => ?_⟩
  simp [Finsupp.smul_apply, nsmul_eq_mul, he P hP, ord, Scheme.ord_pow, Int.cast_mul]

-- @supports bpf:bigquotient
-- @proof bpf:exactPush | 9859 | hard
/-- When the pullback of a weight differs from an effective divisor only
by principal and base terms, pushing it down and pulling it back returns
the same effective divisor in its given rational frame. -/
theorem exactPush (hx : IsNormal X.S) (hw : IsNormal W.S) (μ : Modification W X)
    (hq : QCartier L) (L' D : Divisor W) (hl : PullsTo μ L L') (he : 0 ≤ D)
    (hr : QRel (μ.f ≫ π) L' D) :
    ∃ J : Divisor X, 0 ≤ J ∧ QCartier J ∧ QRel π L J ∧ PushesTo μ D J ∧ PullsTo μ J D := by
  obtain ⟨m, E, hm, hE, f, hf⟩ := hr
  obtain ⟨A, hA, hA'⟩ := descendTwist μ hx hw hE
  obtain ⟨P, hP⟩ := (principalExists (μ.pull.symm f)
    ((map_ne_zero_iff _ μ.pull.symm.injective).mpr hf.1)).exists
  have hpullP : PullsTo μ P (m • L' - (m • D + E)) := by
    intro Q
    have hEq : EquationOn P ⊤ (μ.pull.symm f) := ⟨hP.1, fun R _ => hP.2 R⟩
    rw [hf.2 Q, ← μ.pull.apply_symm_apply f]
    exact EquationOn.pullCoeff hEq μ Q trivial
  let J := L - (m : ℝ)⁻¹ • (A + P)
  have hmn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmJ : m • J = m • L - (A + P) := by
    simp only [J, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hmn]
  have hpull : PullsTo μ J D := by
    have hpull1 := pullbackLinear μ _ _ _ _ hA' hpullP 1
    simp only [one_smul] at hpull1
    have hpull2 := Session4.pullsSmul μ hpull1 (m : ℝ)⁻¹
    have hpull3 := Session4.pullsSub μ hl hpull2
    have heq : E + (m • L' - (m • D + E)) = m • (L' - D) := by
      rw [smul_sub]
      abel
    rw [heq, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hmn, sub_sub_cancel] at hpull3
    exact hpull3
  have hpush := PullsTo.pushesTo hpull hx hw
  refine ⟨J, ?_, ?_, ?_, hpush, hpull⟩
  · intro Q
    obtain ⟨R, hR⟩ := (μ.primeOver hx Q).exists
    exact (hpush Q R hR) ▸ he R
  · obtain ⟨n, hn, hL⟩ := hq
    refine ⟨n*m, mul_pos hn hm, ?_⟩
    rw [mul_smul, hmJ, smul_sub, smul_comm n m L, sub_eq_add_neg]
    exact Session1.cartier_add (cartierNat hL _) (Session1.cartier_neg
      (cartierNat (Session1.cartier_add hA.1 (fun x => ⟨⊤, _, trivial, hP.1, fun Q _ => hP.2 Q⟩)) _))
  · refine ⟨m, A, hm, hA, μ.pull.symm f, ?_⟩
    convert hP using 1
    rw [hmJ]
    abel

/-! ## Scaling on the zero face -/

def NefOnZero (π : X.S ⟶ U.S) (M D : Divisor X) : Prop :=
  ∀ α ∈ Cone π, α M = 0 → 0 ≤ α D

def FaceConditions (π : X.S ⟶ U.S) (K Δ M C : Divisor X) : Prop :=
  ProjectiveOver π ∧ Dlt K Δ ∧ RationalDiv Δ ∧ QCartier (Floor Δ) ∧
    QCartier M ∧ Nef π M ∧ QCartier C ∧ 0 ≤ C ∧ support C = FloorLocus Δ ∧
    QRel π (K+Δ) (M-C) ∧ SemiOn π M (FloorLocus Δ)

structure FaceModel (U : Variety k) where
  s : BCHM.Stage U
  M : Divisor s.X
  C : Divisor s.X
  valid : FaceConditions s.π s.K s.B M C
  scaling : QCartier s.C ∧ 0 ≤ s.C

/-- The wall only needs to be nef on the face perpendicular to M.
A common pullback records the unchanged weight through a step. -/
structure FaceStep (S T : FaceModel U) (u : ℝ) where
  Z : Variety k
  q : Z.S ⟶ U.S
  proj : ProjectiveOver q
  f : Modification S.s.X Z
  g : Modification T.s.X Z
  «over» : f.f ≫ q = S.s.π ∧ g.f ≫ q = T.s.π
  contraction : Contraction f.f ∧ Contraction g.f ∧ RankOne f.f ∧ Small g
  type : (Small f ∧ RankOne g.f) ∨ (¬ Small f ∧ IsIso g.f)
  signs : Ample f.f (-S.s.D) ∧ Ample g.f T.s.D
  W : Variety k
  normal : IsNormal W.S
  a : Modification W S.s.X
  b : Modification W T.s.X
  comm : a.f ≫ f.f = b.f ≫ g.f
  frame : ∃ K, IsCanonical K ∧ PushesTo a K S.s.K ∧ PushesTo b K T.s.K
  transform : SameTransform a b S.s.B T.s.B ∧ SameTransform a b S.s.C T.s.C ∧
    SameTransform a b S.C T.C
  weight : ∃ P, QCartier P ∧ QPull f.f S.M P ∧ QPull g.f T.M P
  wall : ∃ P, Restricts f.f P (S.s.D + u • S.s.C) ∧ Restricts g.f P (T.s.D + u • T.s.C)
  nef : NefOnZero S.s.π S.M (S.s.D + u • S.s.C)

/-- A divisor with rational coefficients is Q-Cartier on a Q-factorial variety. -/
private theorem qCartierOfRational (hX : QFactorial X) {D : Divisor X} (hD : RationalDiv D) :
    QCartier D := by
  choose q hq using hD
  let m := ∏ P ∈ D.support, (q P).den
  have hm : 0 < m := Finset.prod_pos fun P _ => (q P).den_pos
  have hint : IntegralDiv (m • D) := by
    intro P
    simp only [← Nat.cast_smul_eq_nsmul ℝ, Finsupp.smul_apply, smul_eq_mul]
    by_cases hP : P ∈ D.support
    · obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun R => (q R).den) hP
      refine ⟨(e : ℤ) * (q P).num, ?_⟩
      rw [hq P, show m = (q P).den * e from he, Rat.cast_def]
      push_cast
      have hd : ((q P).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q P).den_nz
      field_simp
    · refine ⟨0, ?_⟩
      simp [Finsupp.notMem_support_iff.mp hP]
  obtain ⟨e, he, hE⟩ := hX (m • D) hint
  exact ⟨e*m, Nat.mul_pos he hm, by rwa [mul_smul]⟩

-- @supports bpf:face
-- @proof bpf:faceThreshold | 9533 | hard
/-- If the adjoint fails to be nef on the zero face, a negative extremal
curve of that face attains a positive scaling threshold. -/
theorem faceThreshold [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (S : FaceModel U) (hd : InScope p S.s.X) (a : ℝ) (ha : 0 < a)
    (h : NefOnZero S.s.π S.M (S.s.D + a • S.s.C))
    (hn : ¬ NefOnZero S.s.π S.M S.s.D) :
    ∃ (t : ℚ) (C : Curve S.s.X), 0 < t ∧ (t : ℝ) ≤ a ∧
      Ray S.s.π C ∧ degree C S.M = 0 ∧ degree C S.s.D < 0 ∧
      degree C (S.s.D + (t : ℝ) • S.s.C) = 0 ∧
      NefOnZero S.s.π S.M (S.s.D + (t : ℝ) • S.s.C) := by
  have hLC := S.s.pair.1
  have hx := hLC.2.1.1
  have hD := hLC.2.1.2.2
  have hC := realCartierOfQCartier S.scaling.1
  obtain ⟨_, _, hbRat, _, _, hM, _⟩ := S.valid
  obtain ⟨n, hdim, _, _, hK⟩ := hLC.2.1.2.1
  have hDRat : RationalDiv S.s.D := by
    intro P
    obtain ⟨z, hz, _⟩ := hK P
    obtain ⟨q, hq⟩ := hbRat P
    refine ⟨(z : ℚ) + q, ?_⟩
    change S.s.K P + S.s.B P = _
    rw [hz, hq, Rat.cast_add, Rat.cast_intCast]
  obtain ⟨mD, hmD, hcD⟩ := qCartierOfRational S.s.fac hDRat
  obtain ⟨mC, hmC, hcC⟩ := S.scaling.1
  obtain ⟨F, _, hF, _, hdecomp⟩ := coneDecomposition hp hd S.s.proj hdim S.s.K S.s.B hLC
  let G : Set (Curve S.s.X) := {C ∈ F | degree C S.M = 0}
  have hMcurve := (nefCurveCriterion S.s.π S.s.proj hx S.M hM.1).mp hM
  have hq (t : ℝ) : RCartier (S.s.D + t • S.s.C) :=
    Session1.realAdd hD (Session1.realSmul hC t)
  have htest (t : ℝ) (ht : 0 ≤ t) (hta : t ≤ a)
      (hneg : ∀ C ∈ G, 0 ≤ degree C (S.s.D + t • S.s.C)) :
      NefOnZero S.s.π S.M (S.s.D + t • S.s.C) := by
    intro α hα hαM
    obtain ⟨β, hβ, hβD, r, C, v, hCv, he⟩ := hdecomp α hα
    have hβM := Session1.cone_nonneg hM.1 hMcurve hβ
    have hterm (i : Fin r) : 0 ≤ v i * degree (C i) S.M :=
      mul_nonneg (hCv i).2 (hMcurve _ (hF _ (hCv i).1).1.1)
    have heM : β S.M + ∑ i, v i * degree (C i) S.M = 0 := by
      rw [he, Pi.add_apply, Finset.sum_apply] at hαM
      simpa only [Pi.smul_apply, smul_eq_mul, Curve.cls, ite_eq_left hM.1] using hαM
    have hsum : 0 ≤ ∑ i, v i * degree (C i) S.M :=
      Finset.sum_nonneg fun i _ => hterm i
    have hβzero : β S.M = 0 := by linarith
    have hterms (i : Fin r) : v i * degree (C i) S.M = 0 := by
      have hle := Finset.single_le_sum (f := fun i => v i * degree (C i) S.M)
        (fun j _ => hterm j) (Finset.mem_univ i)
      linarith [hterm i]
    have hbWall : 0 ≤ β S.s.D + a * β S.s.C := by
      simpa only [Session1.cone_linear hx hD hC a hβ] using h β hβ hβzero
    have hbWall' : 0 ≤ β S.s.D + t * β S.s.C := by
      have hi := mul_nonneg (sub_nonneg.mpr hta) hβD
      have hj := mul_nonneg ht hbWall
      apply nonneg_of_mul_nonneg_right _ ha
      nlinarith only [hi, hj]
    rw [he, Pi.add_apply, Finset.sum_apply, Session1.cone_linear hx hD hC t hβ]
    refine add_nonneg hbWall' (Finset.sum_nonneg fun i _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, Curve.cls, ite_eq_left (hq t)]
    rcases mul_eq_zero.mp (hterms i) with hi | hi
    · simp [hi]
    · exact mul_nonneg (hCv i).2 (hneg _ ⟨(hCv i).1, hi⟩)
  have hGn : G.Nonempty := by
    by_contra hg
    apply hn
    simpa using htest 0 le_rfl ha.le (fun C hC => (hg ⟨C, hC⟩).elim)
  have hwall (C : Curve S.s.X) (hG : C ∈ G) :
      0 ≤ degree C S.s.D + a * degree C S.s.C := by
    have hv := (hF C hG.1).1.1
    have hCM : C.cls S.M = 0 := by
      simpa only [Curve.cls, ite_eq_left hM.1] using hG.2
    simpa only [Curve.cls, ite_eq_left (hq a), linearDegree hx C _ _ _ hD hC] using
      h C.cls (Session1.curve_mem hv) hCM
  have hCpos (C : Curve S.s.X) (hG : C ∈ G) : 0 < degree C S.s.C := by
    have hneg := (hF C hG.1).2.2.1
    have hmul : 0 < a * degree C S.s.C := by linarith [hwall C hG]
    exact pos_of_mul_pos_right hmul ha.le
  choose zd hzd using fun C : Curve S.s.X => integralDegree hx C _ hcD
  choose zc hzc using fun C : Curve S.s.X => integralDegree hx C _ hcC
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ, Session1.degree_smul hx _ hD] at hzd
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ, Session1.degree_smul hx _ hC] at hzc
  have hr (C : Curve S.s.X) (hG : C ∈ G) :
      0 < -zd C ∧ -zd C ≤ (2 : ℤ) * n * mD := by
    obtain ⟨_, _, hpos, hbound⟩ := hF C hG.1
    have hm : (0 : ℝ) < mD := Nat.cast_pos.mpr hmD
    constructor
    · exact_mod_cast (show (0 : ℝ) < -(zd C : ℝ) by rw [← hzd]; simpa using mul_pos hm hpos)
    · have hh := mul_le_mul_of_nonneg_left hbound hm.le
      have hh' : -(zd C : ℝ) ≤ (2 : ℝ) * n * mD := by rw [← hzd]; linarith
      exact_mod_cast hh'
  have hs (C : Curve S.s.X) (hG : C ∈ G) : 0 < zc C := by
    exact_mod_cast (show (0 : ℝ) < (zc C : ℝ) by
      rw [← hzc]
      exact mul_pos (Nat.cast_pos.mpr hmC) (hCpos C hG))
  obtain ⟨C, hCG, hmax⟩ := exists_greatest_positive_ratio G hGn (fun C => -zd C) zc _ hr hs
  let t (C : Curve S.s.X) : ℚ := ((-zd C : ℤ) : ℚ) / zc C * ((mC : ℚ) / mD)
  have ht (C : Curve S.s.X) (hG : C ∈ G) :
      (t C : ℝ) = -degree C S.s.D / degree C S.s.C := by
    simp only [t, Rat.cast_mul, Rat.cast_div, Rat.cast_neg, Rat.cast_intCast,
      Rat.cast_natCast, Int.cast_neg]
    rw [← hzd C, ← hzc C]
    have hdc := (hCpos C hG).ne'
    have hmc : (mC : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmC.ne'
    have hmd : (mD : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmD.ne'
    field_simp [hdc, hmc, hmd]
  have ht_le (C : Curve S.s.X) (hG : C ∈ G) : (t C : ℝ) ≤ a :=
    (ht C hG).trans_le ((div_le_iff₀ (hCpos C hG)).mpr (by linarith [hwall C hG]))
  have hpos : 0 < (t C : ℝ) := by rw [ht C hCG]; exact div_pos (hF C hCG.1).2.2.1 (hCpos C hCG)
  refine ⟨t C, C, by exact_mod_cast hpos, ht_le C hCG, (hF C hCG.1).1, hCG.2,
    neg_pos.mp (hF C hCG.1).2.2.1, ?_, htest _ hpos.le (ht_le C hCG) ?_⟩
  · rw [linearDegree hx C _ _ _ hD hC, ht C hCG, div_mul_cancel₀ _ (hCpos C hCG).ne', add_neg_cancel]
  · intro C' hCG'
    have htmax : t C' ≤ t C :=
      mul_le_mul_of_nonneg_right (hmax C' hCG')
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have htmax' : (t C' : ℝ) ≤ t C := by exact_mod_cast htmax
    rw [ht C' hCG'] at htmax'
    rw [linearDegree hx C' _ _ _ hD hC]
    linarith [(div_le_iff₀ (hCpos C' hCG')).mp htmax']

-- @supports bpf:face
-- @proof bpf:flippedFloor | 9570 | standard
/-- A flipped curve has negative degree on the transformed effective
remainder and consequently lies in the floor of the new pair. -/
theorem flippedFloor [IsAlgClosed k] {S T : FaceModel U} {u : ℝ}
    (w : FaceStep S T u) (C : Curve T.s.X) (hc : C.Vertical w.g.f) :
    degree C T.C < 0 ∧ Set.range (⇑C.f) ⊆ FloorLocus T.s.B := by
  obtain ⟨_, hpair, _, _, hM, _, hC, he, hsupport, hrel, _⟩ := T.valid
  have hx : IsNormal T.s.X.S := hpair.1.2.1.1
  have hD : RCartier T.s.D := hpair.1.2.1.2.2
  have hrM := realCartierOfQCartier hM
  have hrC := realCartierOfQCartier hC
  have hv : C.Vertical T.s.π := by
    intro x y
    rw [← w.«over».2]
    exact congrArg w.q (hc x y)
  obtain ⟨P, _, _, hP⟩ := w.weight
  have hzero := degreeQPull hx w.contraction.2.1.2.1 hM hP C hc
  have heq := degreeEqQRel hx C hD (Session1.realSub hrM hrC) hrel hv
  rw [sub_eq_add_neg, ← neg_one_smul ℝ T.C, linearDegree hx C _ _ _ hrM hrC, hzero] at heq
  obtain ⟨d, hd, hdeg⟩ := Geography.positiveDegree hx T.s.D w.signs.2
  have hneg : degree C T.C < 0 := by linarith [hdeg C hc]
  refine ⟨hneg, ?_⟩
  rw [← hsupport]
  by_contra hn
  exact hneg.not_ge (degreeEffectiveOnCurve hx C hC he hn).1

open Session1 in
/-- The bounded lengths and the Cartier index turn nefness on the zero
face into nefness after adding a sufficiently large multiple of the weight. -/
theorem nefAdjointOfFace [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    {B M : Divisor X} (hd : InScope p X) (hπ : ProjectiveOver π) (h : LC K B)
    (hq : QCartier M) (hm : Nef π M) (hz : NefOnZero π M (K+B)) :
    ∃ c : ℕ, ∀ m ≥ c, Nef π (K+B+m • M) := by
  obtain ⟨n,hn,_⟩ := h.2.1.2.1
  obtain ⟨r,hr,hMr⟩ := hq
  have hx := h.2.1.1
  have hD := h.2.1.2.2
  have hfn := (nefCurveCriterion π hπ hx M hm.1).mp hm
  obtain ⟨F,_,hF,_,hdecomp⟩ := coneDecomposition hp hd hπ hn K B h
  let c := 2*n*r
  refine ⟨c,fun m hmc => ?_⟩
  have hRm : RCartier (K+B+m • M) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact realAdd hD (realSmul hm.1 _)
  have hcurve (C : Curve X) (hC : C ∈ F) : 0 ≤ degree C (K+B+m • M) := by
    have hv : C.Vertical π := (hF C hC).1.1
    have hlen := (hF C hC).2.2.2
    rw [← Nat.cast_smul_eq_nsmul ℝ, linearDegree hx C _ _ _ hD hm.1]
    by_cases hzero : degree C M = 0
    · have hzero' : C.cls M = 0 := by simpa [Curve.cls,hm.1] using hzero
      have hnon := hz C.cls (curve_mem hv) hzero'
      rw [hzero,mul_zero,add_zero]
      simpa [Curve.cls,hD] using hnon
    · have hpos := lt_of_le_of_ne (hfn C hv) (Ne.symm hzero)
      obtain ⟨d,he⟩ := integralDegree hx C _ hMr
      rw [← Nat.cast_smul_eq_nsmul ℝ,degree_smul hx C hm.1] at he
      have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
      have hd0 : (0 : ℤ) < d := by exact_mod_cast (he ▸ mul_pos hr0 hpos)
      have hd1 : (1 : ℝ) ≤ (r : ℝ) * degree C M := by
        rw [he]
        exact_mod_cast (show (1 : ℤ) ≤ d by omega)
      have hmc' : (2 : ℝ) * n * r ≤ m := by
        exact_mod_cast (show 2*n*r ≤ m from hmc)
      have hle : (2 : ℝ) * n ≤ m * degree C M := by
        have hn0 : 0 ≤ (2 : ℝ) * n := by positivity
        calc
          (2 : ℝ) * n ≤ ((2 : ℝ) * n) * ((r : ℝ) * degree C M) := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hd1 hn0
          _ = ((2 : ℝ) * n * r) * degree C M := by ring
          _ ≤ m * degree C M := mul_le_mul_of_nonneg_right hmc' hpos.le
      linarith
  apply (nefCurveCriterion π hπ hx _ hRm).mpr
  intro C hC
  obtain ⟨β,hβ,hβd,l,T,t,ht,he⟩ := hdecomp C.cls (curve_mem hC)
  have hβm := cone_nonneg hm.1 hfn hβ
  have hβd' : 0 ≤ β (K+B+m • M) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,cone_linear hx hD hm.1 _ hβ]
    exact add_nonneg hβd (mul_nonneg (Nat.cast_nonneg _) hβm)
  have hEval := congrFun he (K+B+m • M)
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Curve.cls,ite_eq_left hRm] at hEval
  rw [hEval]
  exact add_nonneg hβd' (Finset.sum_nonneg fun i _ =>
    mul_nonneg (ht i).2 (hcurve _ (ht i).1))

/-! ## The ordered threshold argument for restriction -/

/-- The discrepancy thresholds are computed once on a fixed resolution.
The index set includes all exceptional primes and the strict transforms of
the boundary and the prescribed effective divisor. -/
structure Thresholds (K Δ L J : Divisor X) (π : X.S ⟶ U.S) where
  W : Variety k
  w : Modification W X
  smooth : Regular W
  E : Finset (Prime W)
  total : ∀ P, P ∈ E ↔ Exceptional w P ∨ ∃ Q : Prime X, w.f P.val = Q.val ∧ (Δ+J) Q ≠ 0
  snc : ∀ y : W.S, SNCAt (∑ P ∈ E, P.divisor) y
  K' : Divisor W
  canonical : IsCanonical K' ∧ PushesTo w K' K
  v : Divisor W
  pull : PullsTo w J v
  a : Prime W → ℝ
  discrepancy : ∀ P ∈ E, LogDiscrepancy w K Δ P (a P)
  A : Divisor W
  margin : PullsTo w (L-(K+Δ)) A
  G : Divisor W
  small : RationalDiv G ∧ G.support = E ∧ ∀ P ∈ E, 0 < G P ∧ G P < a P
  ample : Ample (w.f ≫ π) (A-G)
  distinct : ∀ P ∈ E, ∀ Q ∈ E, 0 < v P → 0 < v Q →
    (a P - G P)/v P = (a Q - G Q)/v Q → P = Q

variable {J : Divisor X}
def Thresholds.level (T : Thresholds K Δ L J π) (P : Prime T.W) : ℝ :=
  (T.a P - T.G P)/T.v P

def Thresholds.before (T : Thresholds K Δ L J π) (t : ℝ) : Set X.S :=
  ⋃ P ∈ T.E, ⋃ (_ : 0 < T.v P), ⋃ (_ : T.level P < t), T.w.f '' P.locus

def RestrictionData (π : X.S ⟶ U.S) (K Δ L J : Divisor X) (m : ℚ) : Prop :=
  ReducedSetting π K Δ L ∧ QCartier J ∧ 0 ≤ J ∧ 0 ≤ m ∧
    ∃ A : Divisor X, QCartier A ∧ Nef π A ∧ QRel π J ((m : ℝ) • L - A)

private theorem normalOfRegular (h : Regular W) : IsNormal W.S := by
  apply isNormal_of_isRegular W.S
  intro x
  obtain ⟨V, hV, hx, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  refine ⟨⟨V, hV⟩, hx, ?_⟩
  change IsRegularRing Γ(W.S, V)
  have : IsNoetherianRing Γ(W.S, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  rw [isRegularRing_iff]
  intro p hp
  let q : Spec Γ(W.S, V) := ⟨p, hp⟩
  have hrange : hV.fromSpec.opensRange ≤ V := hV.opensRange_fromSpec.le
  have hpV : hV.fromSpec q ∈ V := hrange ⟨q, rfl⟩
  have := h (hV.fromSpec q)
  let : Algebra Γ(W.S, V) (W.S.presheaf.stalk (hV.fromSpec q)) :=
    W.S.presheaf.algebra_section_stalk ⟨_, hpV⟩
  have : IsLocalization.AtPrime (W.S.presheaf.stalk (hV.fromSpec q)) p :=
    hV.isLocalization_stalk' q hpV
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv p.primeCompl
    (W.S.presheaf.stalk (hV.fromSpec ⟨p, hp⟩)) (Localization.AtPrime p)).toRingEquiv

private theorem thresholdSupport (T : Thresholds K Δ L J π) (hx : IsNormal X.S)
    (hq : QCartier J) (he : 0 ≤ J) (hΔ : 0 ≤ Δ) :
    (⋃ E ∈ T.E.filter (fun E => 0 < T.v E), T.w.f '' E.locus) = support J := by
  have hw := normalOfRegular T.smooth
  have hr := realCartierOfQCartier hq
  obtain ⟨V, hv, _, hpush⟩ := pullbackExists hx hw T.w J hr
  have hV : V = T.v := by
    ext E
    obtain ⟨d, _, hu⟩ := pullbackCoeffUnique hx hw T.w E J hr
    exact (hu _ (hv E)).trans (hu _ (T.pull E)).symm
  subst V
  have hclosed : IsClosed (support J) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  apply Set.Subset.antisymm
  · refine Set.iUnion₂_subset fun E hE => ?_
    have hpos := (Finset.mem_filter.mp hE).2
    have hcent : T.w.f E.val ∈ support J := by
      by_contra hnot
      let O : X.S.Opens := ⟨(support J)ᶜ, hclosed.isOpen_compl⟩
      have hpull : PullbackCoeff T.w J E 0 := by
        refine ⟨O, 0, Fin.elim0, Fin.elim0, hnot, by intro i; exact i.elim0, fun P hP => ?_, by simp⟩
        have hP' : P ∉ J.support := fun hmem => hP <| Set.mem_iUnion₂.mpr
          ⟨P, hmem, subset_closure (Set.mem_singleton _)⟩
        simpa using Finsupp.notMem_support_iff.mp hP'
      obtain ⟨d, _, hu⟩ := pullbackCoeffUnique hx hw T.w E J hr
      exact hpos.ne' ((hu _ (T.pull E)).trans (hu _ hpull).symm)
    exact (image_closure_subset_closure_image T.w.f.continuous).trans
      (closure_minimal (by simpa using hcent) hclosed)
  · refine Set.iUnion₂_subset fun P hP => ?_
    obtain ⟨E, hE⟩ : ∃ E : Prime T.W, T.w.f E.val = P.val := by
      by_contra hnone
      obtain ⟨D, hD, huniq⟩ := pushforwardUnique T.w hx hw T.v
      have hD' : PushesTo T.w T.v (D + P.divisor) := by
        intro Q E hQ
        have hne : P ≠ Q := fun e => hnone ⟨E, e ▸ hQ⟩
        simpa [Prime.divisor, Finsupp.single_apply, hne] using hD Q E hQ
      have heq := congrArg (fun G : Divisor X => G P) (huniq _ hD')
      simp [Prime.divisor] at heq
    have hJP : 0 < J P := lt_of_le_of_ne (he P) (Finsupp.mem_support_iff.mp hP).symm
    have hpos : 0 < T.v E := (hpush P E hE).symm ▸ hJP
    have hETE : E ∈ T.E := (T.total E).mpr (Or.inr ⟨P, hE, by
      simpa only [Finsupp.add_apply, Finsupp.zero_apply] using (add_pos_of_nonneg_of_pos (hΔ P) hJP).ne'⟩)
    have : IsProper T.w.f := isProper_of_isProjectiveMorphism _ T.w.projective.1
    have himage : T.w.f '' E.locus = P.locus := by
      rw [Prime.locus, Prime.locus, ← T.w.f.isClosedMap.closure_image_eq_of_continuous T.w.f.continuous,
        Set.image_singleton, hE]
    intro x hxP
    exact Set.mem_iUnion₂.mpr ⟨E, Finset.mem_filter.mpr ⟨hETE, hpos⟩, himage.symm ▸ hxP⟩

-- @supports bpf:restriction
-- @proof bpf:visit | 9819 | standard
/-- When the boundary is effective, visiting the thresholds reaches the whole support of J. -/
theorem visitThresholds (T : Thresholds K Δ L J π)
    (hx : IsNormal X.S) (hq : QCartier J) (he : 0 ≤ J) (hΔ : 0 ≤ Δ)
    (hz : SemiOn π L ∅)
    (step : ∀ E ∈ T.E, 0 < T.v E → SemiOn π L (T.before (T.level E)) →
       SemiOn π L (T.before (T.level E) ∪ T.w.f '' E.locus)) :
    SemiOn π L (support J) := by
  let active := T.E.filter (fun E => 0 < T.v E)
  rw [← thresholdSupport T hx hq he hΔ]
  change SemiOn π L (⋃ E ∈ active, T.w.f '' E.locus)
  have traverse (s : Finset (Prime T.W)) (hs : s ⊆ active)
      (down : ∀ E ∈ s, ∀ F ∈ active, T.level F < T.level E → F ∈ s) :
      SemiOn π L (⋃ E ∈ s, T.w.f '' E.locus) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases hn : s.Nonempty
      · obtain ⟨E, hE, hmax⟩ := Finset.exists_max_image s T.level hn
        have hEa := Finset.mem_filter.mp (hs hE)
        have cut : ∀ F, F ∈ s.erase E ↔ F ∈ active ∧ T.level F < T.level E := by
          intro F
          rw [Finset.mem_erase]
          constructor
          · rintro ⟨hne, hF⟩
            have hFa := Finset.mem_filter.mp (hs hF)
            exact ⟨hs hF, lt_of_le_of_ne (hmax F hF) (fun e => hne
              (T.distinct F hFa.1 E hEa.1 hFa.2 hEa.2 e))⟩
          · rintro ⟨hF, hlt⟩
            exact ⟨fun e => by simp [e] at hlt, down E hE F hF hlt⟩
        have hbefore : (⋃ F ∈ s.erase E, T.w.f '' F.locus) = T.before (T.level E) := by
          ext x
          simp only [Thresholds.before, Set.mem_iUnion, cut, active, Finset.mem_filter]
          tauto
        have hp := ih (s.erase E) (Finset.erase_ssubset hE)
          (fun F hF => ((cut F).mp hF).1)
          (fun F hF G hG hlt => (cut G).mpr ⟨hG, hlt.trans ((cut F).mp hF).2⟩)
        rw [hbefore] at hp
        have hjoin : (⋃ F ∈ s, T.w.f '' F.locus) =
            T.before (T.level E) ∪ T.w.f '' E.locus := by
          rw [← hbefore]
          ext x
          simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_erase]
          constructor
          · rintro ⟨F, hF, hx⟩
            by_cases heq : F = E
            · exact Or.inr (heq ▸ hx)
            · exact Or.inl ⟨F, ⟨heq, hF⟩, hx⟩
          · rintro (⟨F, ⟨_, hF⟩, hx⟩ | hx)
            · exact ⟨F, hF, hx⟩
            · exact ⟨E, hE, hx⟩
        rw [hjoin]
        exact step E hEa.1 hEa.2 hp
      · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
        simpa using hz
  exact traverse active (fun _ hE => hE) (fun _ _ _ hF _ => hF)

/-! ## Flattening and the absolute quotient -/

/-- A normalized flattened graph before descending the weight. On the
proper open a very general point detects every curve of degree zero. -/
structure FlatReduction (π : X.S ⟶ U.S) (L : Divisor X) where
  Y : Variety k
  v : Y.S ⟶ U.S
  projective : ProjectiveOver v
  smooth : Regular Y
  positive : 0 < topologicalKrullDim Y.S
  W : Variety k
  normal : IsNormal W.S
  a : Modification W X
  b : W.S ⟶ Y.S
  contraction : Contraction b
  comm : a.f ≫ π = b ≫ v
  dimension : ∃ d : ℕ, topologicalKrullDim W.S = topologicalKrullDim Y.S + d ∧
    ∀ y : Y.S, topologicalKrullDim (b.fiber y) ≤ d
  O : Y.S.Opens
  V : X.S.Opens
  affine : IsAffineOpen O
  dense : (O : Set Y.S).Nonempty
  flat : Flat (b ∣_ O)
  openGraph : IsIso (a.f ∣_ V) ∧ a.f ⁻¹ᵁ V = b ⁻¹ᵁ O
  null : ∀ y ∈ O, ∀ C : Curve X, Set.range (⇑C.f) ⊆ a.f '' (b ⁻¹' {y}) → degree C L = 0
  detects : NV.VeryGeneral X (fun x => x ∈ V ∧ ∀ C : Curve X,
    x ∈ Set.range (⇑C.f) → degree C L = 0 → ∃ y ∈ O, Set.range (⇑C.f) ⊆ a.f '' (b ⁻¹' {y}))

-- @supports bpf:quotient
-- @proof bpf:descendedWeight | 9937 | hard
/-- The fibre dimension bound excludes exceptional images of primes.
Vertical descent gives a rational Cartier weight, nef by lifting curves. -/
theorem descendedWeight [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (hq : QCartier L) (hn : Nef π L)
    (R : FlatReduction π L) (M : Divisor R.W) (hm : PullsTo R.a L M)
    (ht : GenericTrivial R.b M) :
    ∃ P : Divisor R.Y, QCartier P ∧ Nef R.v P ∧ QPull R.b M P := by
  have hb := R.contraction
  have hY := hb.2.1
  have hProj : ProjectiveOver (R.b ≫ R.v) := ⟨IsProjectiveMorphism.comp hb.1.1 R.projective.1,
    by rw [Category.assoc, R.projective.2, hb.1.2]⟩
  have hProj' : ProjectiveOver (R.a.f ≫ π) := R.comm.symm ▸ hProj
  have hπ := projectiveAfterModification R.a hx hProj'
  have hqM := qCartierOfPull R.a hx R.normal hq hm
  have hM := NV.nefAlong R.a hx R.normal R.b hb.1 π hπ R.v R.comm.symm hn hm
  have hM' := NV.nefAlong R.a hx R.normal (R.a.f ≫ π) hProj' π hπ (𝟙 _) (by simp) hn hm
  have hM'' : Nef (R.b ≫ R.v) M := R.comm ▸ hM'
  have hYq : QFactorial R.Y := by
    intro D hD
    refine ⟨1, one_pos, ?_⟩
    simpa using Graphs.Regular.integralCartier (X := R.Y) R.smooth D hD
  obtain ⟨d, hd, hd'⟩ := R.dimension
  obtain ⟨P, hP, hPull⟩ :=
    verticalDescentOfGeneric R.b R.normal hb hYq (Session4.imageCodim hb.1 d hd hd') M hqM hM ht
  exact ⟨P, hP, nefOfQPull hY R.normal R.projective hb hP hProj hM'' hPull, hPull⟩

private theorem graphInj (R : FlatReduction π L) :
    Set.InjOn R.a.f (R.a.f ⁻¹' (R.V : Set X.S)) := by
  have := R.openGraph.1
  intro x hx y hy he
  let x' : R.a.f ⁻¹ᵁ R.V := ⟨x,hx⟩
  let y' : R.a.f ⁻¹ᵁ R.V := ⟨y,hy⟩
  have e : (R.a.f ∣_ R.V) x' = (R.a.f ∣_ R.V) y' := Subtype.ext
    ((morphismRestrict_base_coe R.a.f R.V x').trans
      (he.trans (morphismRestrict_base_coe R.a.f R.V y').symm))
  exact congrArg Subtype.val ((R.a.f ∣_ R.V).injective e)

-- @supports bpf:quotient
-- @proof bpf:quotientPositive | 9943 | research
/-- Through a very general point of the descended quotient every curve
has positive degree. A dominating family of trivial curves would lift to
trivial curves crossing distinct fibres on the original proper open. -/
theorem quotientPositive [IsAlgClosed k] [Uncountable k]
    (hx : IsNormal X.S) (hq : QCartier L) (hn : Nef π L) (hu : PointBase U)
    (R : FlatReduction π L) (M : Divisor R.W) (hm : PullsTo R.a L M)
    (P : Divisor R.Y) (hp : QCartier P) (h : QPull R.b M P) :
    NV.VeryGeneral R.Y (PositiveAt P) := by
  have hany : Subsingleton U.S := Session4.pointSubsingleton hu
  have hY := R.contraction.2.1
  have hW := R.normal
  have hb := R.contraction
  have hProj : ProjectiveOver (R.b ≫ R.v) := ⟨IsProjectiveMorphism.comp hb.1.1 R.projective.1,
    by rw [Category.assoc,R.projective.2,hb.1.2]⟩
  have hProj' : ProjectiveOver (R.a.f ≫ π) := R.comm.symm ▸ hProj
  have hπ := projectiveAfterModification R.a hx hProj'
  have hM' := NV.nefAlong R.a hx hW (R.a.f ≫ π) hProj' π hπ (𝟙 _) (by simp) hn hm
  have hMP : Nef (R.b ≫ R.v) M := R.comm ▸ hM'
  have hP := nefOfQPull hY hW R.projective hb hp hProj hMP h
  have hFlat := R.flat
  have hgen := R.detects.pull R.a.f R.a.projective.2 (Resolution.surjective R.a).denseRange
  have hvg := hgen.push R.b R.contraction.1.2 R.contraction.2.2.1.denseRange
  apply hvg.imp
  rintro y ⟨w,hw,hwY,hwV,htest⟩ C hc
  have hy : R.b w ∈ R.O := by
    change w ∈ R.b ⁻¹ᵁ R.O
    rw [← R.openGraph.2]
    exact hwV
  obtain ⟨A, g, hAw, hAhor, hgfin, hgSurj, hcomp⟩ := NV.liftThroughFlatPoint
    R.b R.contraction.1 R.O w hw hy C (hwY.symm ▸ hc)
  have hNCP : ∃ s t, (A.f ≫ R.b) s ≠ (A.f ≫ R.b) t := by
    by_contra! he
    exact hAhor he
  have hNC : ∃ s t, R.a.f (A.f s) ≠ R.a.f (A.f t) := by
    by_contra! he
    obtain ⟨r,hr⟩ := hAw
    have hAinside (x : A.T.S) : R.a.f (A.f x) ∈ R.V := by
      rw [he x r,hr]
      exact hwV
    obtain ⟨s,t,hst⟩ := A.nonconstant
    exact hst (graphInj R (hAinside s) (hAinside t) (he s t))
  let A₀ := Session4.curveImage R.a A hNC
  let A' : Curve R.Y := ⟨A.T,A.normal,A.dim,A.proper,A.f ≫ R.b,
    by rw [Category.assoc,R.contraction.1.2,A.overK],hNCP⟩
  have hnp := (nefCurveCriterion R.v R.projective hY P hP.1).mp hP C
    (fun _ _ => Subsingleton.elim _ _)
  by_contra! hnonpos
  have hz : degree C P = 0 := le_antisymm hnonpos hnp
  have := hgfin
  obtain ⟨d,e,_,hd,he⟩ := NV.coverDegree g hgSurj
  obtain ⟨m,G,hmp,hG,f,hf⟩ := h
  have hM : RCartier M := by
    obtain ⟨r,c,A,hA,hL⟩ := hn.1
    choose B hB hBR _ using fun i => pullbackExists hx hW R.a (A i) (Session1.realCartier (hA i))
    have hsum : PullsTo R.a L (∑ i, c i • B i) := by
      exact (congrArg (fun D : Divisor X => PullsTo R.a D (∑ i, c i • B i)) hL).mpr
        (Session4.pullsSum R.a Finset.univ c A B (fun i _ => hB i))
    rw [Session4.samePullback R.a hx hW hn.1 hm hsum]
    exact Session1.realSum _ _ (fun i => Session1.realSmul (hBR i) (c i))
  have hMscaled : RCartier (m • M) := by
    simpa only [Nat.cast_smul_eq_nsmul ℝ] using Session1.realSmul hM (m : ℝ)
  have hprincipal := degreePrincipal hW A hf
  have hadd := linearDegree hW A (m • M) G (-1) hMscaled (Session1.realCartier hG.2.1)
  rw [neg_one_smul,← sub_eq_add_neg,hprincipal] at hadd
  have heq : degree A (m • M) = degree A G := by linarith
  have hpull : Restricts R.b (m • P) G :=
    ⟨1,fun _ => 1,fun _ => m • P,fun _ => G,fun _ => hG,by simp,by simp⟩
  have hdeg : degree A G = degree A' (m • P) :=
    NV.mapDegRestriction hW hW hY A A.overK R.contraction.1.2 hpull
  have hcover := degreeCover hY C A' g hcomp d e hd he (m • P) (Session1.realCartier hG.1)
  rw [← Nat.cast_smul_eq_nsmul ℝ,Session1.degree_smul hY C hP.1,hz,mul_zero,mul_zero] at hcover
  have hcover₀ : degree A' (m • P) = 0 := by
    simpa only [Nat.cast_smul_eq_nsmul ℝ] using hcover
  rw [hdeg,hcover₀,← Nat.cast_smul_eq_nsmul ℝ,Session1.degree_smul hW A hM,mul_eq_zero] at heq
  have hMzero := heq.resolve_left (Nat.cast_ne_zero.mpr hmp.ne')
  have hzero : degree A₀ L = 0 :=
    (Session4.degreePullNonconstant R.a hx hW A hNC hn.1 hm).symm.trans hMzero
  have hAw₀ : R.a.f w ∈ Set.range A₀.f := by
    obtain ⟨r,hr⟩ := hAw
    exact ⟨r,congrArg R.a.f hr⟩
  obtain ⟨z,hzO,hcontain⟩ := htest A₀ hAw₀ hzero
  refine hAhor fun s t => ?_
  have lift (r : A.T.S) : R.b (A.f r) = z := by
    obtain ⟨v,hvz,hv⟩ := hcontain ⟨r,rfl⟩
    change R.a.f v = R.a.f (A.f r) at hv
    have hvV : R.a.f v ∈ R.V := by
      change v ∈ R.a.f ⁻¹ᵁ R.V
      rw [R.openGraph.2]
      change R.b v ∈ R.O
      rwa [hvz]
    have hrV : R.a.f (A.f r) ∈ R.V := hv ▸ hvV
    exact (congrArg R.b (graphInj R hrV hvV hv.symm)).trans hvz
  exact (lift s).trans (lift t).symm

-- @supports bpf:quotient
-- @proof bpf:closedFibre | 9973 | hard
/-- A closed fibre in the proper flat open is closed on the entire
source. Its scheme ideal and the point ideal have equal extensions on
the compactified graph. -/
theorem closedFibre (R : FlatReduction π L) (z : R.Y.S) (hz : z ∈ R.O)
    (hc : IsClosed ({z} : Set R.Y.S)) :
    ∃ I : X.S.IdealSheafData, (I.support : Set X.S) ⊆ R.V ∧
      I.comap R.a.f = (Scheme.IdealSheafData.vanishingIdeal ⟨{z},hc⟩).comap R.b := by
  let J := Scheme.IdealSheafData.vanishingIdeal ⟨{z}, hc⟩
  let I := J.comap R.b
  let D := R.a.f ⁻¹ᵁ R.V
  let j := I.subschemeι
  have hI : (I.support : Set R.W.S) ⊆ D := by
    change (I.support : Set R.W.S) ⊆ ↑(R.a.f ⁻¹ᵁ R.V)
    rw [R.openGraph.2]
    simp only [I, J, Scheme.IdealSheafData.support_comap, Closeds.coe_preimage,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact Set.preimage_mono (Set.singleton_subset_iff.mpr hz)
  have hj : Set.range j ⊆ Set.range D.ι := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Opens.range_ι]
    exact hI
  let i := IsOpenImmersion.lift D.ι j hj
  have hf : i ≫ D.ι = j := IsOpenImmersion.lift_fac _ _ _
  let b := R.a.f ∣_ R.V
  have : IsIso b := R.openGraph.1
  let a := j ≫ R.a.f
  have hcomp : (i ≫ b) ≫ R.V.ι = a := by
    have hcomm : b ≫ R.V.ι = D.ι ≫ R.a.f := morphismRestrict_ι _ _
    rw [Category.assoc, hcomm, ← Category.assoc, hf]
  have : IsPreimmersion (i ≫ D.ι) := by rw [hf]; infer_instance
  have : IsPreimmersion i := IsPreimmersion.of_comp i D.ι
  have pre : IsPreimmersion a := by rw [← hcomp]; infer_instance
  have : IsProper R.a.f := isProper_of_isProjectiveMorphism _ R.a.projective.1
  have ha : IsClosedImmersion a := IsClosedImmersion.of_isPreimmersion _ (by
    change IsClosed (Set.range (j ≫ R.a.f))
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.IdealSheafData.range_subschemeι]
    exact R.a.f.isClosedMap _ I.support.isClosed)
  have hpb : IsPullback j (𝟙 I.subscheme) R.a.f a := by
    have hleft : IsPullback i (𝟙 I.subscheme) b (i ≫ b) :=
      IsPullback.of_vert_isIso ⟨(Category.id_comp _).symm⟩
    have hright := (isPullback_morphismRestrict R.a.f R.V).flip
    simpa only [D, b, hf, hcomp] using hleft.paste_horiz hright
  refine ⟨a.ker, ?_, ?_⟩
  · rw [Scheme.Hom.support_ker, ha.isClosedEmbedding.isClosed_range.closure_eq, ← hcomp,
      Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, ← Scheme.Opens.range_ι]
    exact Set.image_subset_range _ _
  · change a.ker.comap R.a.f = I
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion a R.a.f,
      ← Scheme.Hom.ker_comp_of_isIso hpb.isoPullback.hom, hpb.isoPullback_hom_fst]
    exact Scheme.IdealSheafData.ker_subschemeι I

-- @supports bpf:baseJets bpf:jets
-- @proof bpf:positiveMixed | 10002 | hard
/-- On the normalization of a positive-dimensional subvariety through
the chosen point, the mixed degree with one descended weight and the
remaining ample factors is strictly positive. -/
theorem positiveMixed [IsAlgClosed k] (R : Quotient π L) (H : Divisor R.Y)
    (ha : AmpleCartier R.v H) (hz : IsNormal Z.S) (hp : IsHProjective Z.toSpec)
    (g : Z.S ⟶ R.Y.S) (hg : IsFinite g) (hk : g ≫ R.Y.toSpec = Z.toSpec)
    (ht : R.z ∈ Set.range (⇑g)) (P A : Divisor Z)
    (hP : Restricts g R.P P) (hH : Restricts g H A)
    {n : ℕ} (I : IntersectionForm Z (n+1)) :
    0 < I.value (Fin.cons P (fun _ => A)) := by
  exact positiveMixedProof R H ha hz hp g hg hk ht P A hP hH I

/-! ## The two effective programs and the local replacement -/

variable {R : Quotient π L}

/-- Resolution and perturbation chosen before the large multiple of L.
The minimum is taken only at components of the scheme fibre. -/
structure FibreResolution (K Δ : Divisor X) (R : Quotient π L) where
  W : Variety k
  a : Modification W X
  g : W.S ⟶ R.Y.S
  b : Modification W R.W
  comm : b.f ≫ R.a.f = a.f ∧ b.f ≫ R.b = g
  smooth : Regular W
  Z : Divisor W
  principalized : IdealDivisor (R.I.comap a.f) Z
  A : Divisor W
  margin : PullsTo a (L-(K+Δ)) A
  G : Divisor W
  small : 0 ≤ G ∧ QCartier G ∧ Ample (a.f ≫ π) (A-G)
  E : Prime W
  c : ℚ
  positive : 0 < c ∧ 0 < Z E
  minimum : ∀ F : Prime W, ∀ d : ℝ, LogDiscrepancy a K Δ F d →
    G F + (c : ℝ)*Z F ≤ d ∧ (G F + (c : ℝ)*Z F = d ↔ F = E)
  snc : ∃ B : Closeds W.S, (a.f ⁻¹' support Δ) ⊆ (B : Set W.S) ∧
    support G ∪ support Z ⊆ (B : Set W.S) ∧
    (∀ F, Exceptional a F → F.locus ⊆ (B : Set W.S)) ∧ ∀ y, StrictAt W.S B y

/-- The first local program starts after extracting the sole lc place
with coefficient lowered to one half. The base is an affine neighbourhood
of the chosen point, allowed to shrink around it. -/
structure LocalStart (R : Quotient π L) where
  U : Variety k
  j : U.S ⟶ R.Y.S
  openBase : IsOpenImmersion j ∧ j ≫ R.Y.toSpec = U.toSpec ∧ IsAffine U.S
  sub : Set.range (⇑j) ⊆ R.O
  z : U.S
  centre : j z = R.z
  X₀ : Variety k
  originalNormal : IsNormal X₀.S
  i : X₀.S ⟶ X.S
  openSource : IsOpenImmersion i ∧ i ≫ X.toSpec = X₀.toSpec
  image : Set.range (⇑i) = R.a.f '' (R.b ⁻¹' Set.range (⇑j))
  f : X₀.S ⟶ U.S
  original : Contraction f ∧ ∀ w x, R.a.f w = i x → R.b w = j (f x)
  X₁ : Variety k
  extract : Modification X₁ X₀
  factorial : QFactorial X₁
  S : Prime X₁
  exceptional : (∀ E, Exceptional extract E ↔ E = S) ∧ f (extract.f S.val) = z
  K : Divisor X₁
  Λ : Divisor X₁
  avoids : Λ S = 0 ∧ RationalDiv Λ
  pair : Plt K (S.divisor+Λ) ∧ KltPair K ((1/2 : ℝ) • S.divisor + Λ)
  big : Big (extract.f ≫ f) Λ
  trivial : QLin (K + S.divisor + Λ) 0

def LocalStart.adjoint (A : LocalStart R) : Divisor A.X₁ :=
  A.K + ((1/2 : ℝ) • A.S.divisor + A.Λ)

/-- The second local program gives a polarized replacement with a marked
identification away from the special fibre. -/
structure LocalReplacement (A : LocalStart R) where
  T : Variety k
  v : T.S ⟶ A.U.S
  proper : Contraction v
  S : Divisor T
  fibre : QCartier S ∧ 0 ≤ S ∧ support S = v ⁻¹' {A.z} ∧ Nef v (-S)
  K : Divisor T
  B : Divisor T
  pair : KltPair K B ∧ QLin (K+B) (-(1/2 : ℝ) • S)
  O : Variety k
  i : O.S ⟶ A.X₀.S
  j : O.S ⟶ T.S
  puncture : IsOpenImmersion i ∧ IsOpenImmersion j ∧ i ≫ A.f = j ≫ v ∧
    Set.range (⇑i) = (A.f ⁻¹' {A.z})ᶜ ∧ Set.range (⇑j) = (support S)ᶜ
  H : Divisor X
  H' : Divisor T
  pol : AmpleCartier π H ∧ QCartier H' ∧
    (∀ (P : Prime X) (Q : Prime T) (E : Prime O), A.i (i E.val) = P.val →
      j E.val = Q.val → H P = H' Q) ∧
    ∃ b₀ : ℕ, ∀ b ≥ b₀, Ample v (H' - b • S)

/-- The glued scheme before projectivity has been established. -/
structure Gluing {A : LocalStart R} (T : LocalReplacement A) where
  Y : Scheme.{u}
  v : Y ⟶ U.S
  O : Variety k
  i : O.S ⟶ X.S
  j : O.S ⟶ Y
  t : T.T.S ⟶ Y
  openMaps : IsOpenImmersion i ∧ IsOpenImmersion j ∧ IsOpenImmersion t
  maps : i ≫ π = j ≫ v ∧ t ≫ v = T.v ≫ A.j ≫ R.v
  cover : Set.range (⇑j) ∪ Set.range (⇑t) = Set.univ
  original : Set.range (⇑i) = (R.I.support : Set X.S)ᶜ
  overlap : ∃ u : T.O.S ⟶ O.S, u ≫ i = T.i ≫ A.i ∧ IsPullback u T.j j t

/-! ## Connectedness and gluing on reduced floors -/

-- @supports conn:ample bpf:faceConnected
-- @proof conn:scalingBoundary | 10429 | hard
/-- A small multiple of the floor can be made the negative adjoint
while reserving a scaling divisor in the fractional part and preserving
the original dlt floor up to the initial scaling parameter. -/
theorem negativeFloorBoundary [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (hx : QFactorial X) (hc : Contraction π) (hu : IsAffine U.S)
    (h : Dlt K Δ) (hq : RationalDiv Δ) (ha : Ample π (-(K+Δ))) :
    ∃ (B H : Divisor X) (ε β t : ℚ), 0 < ε ∧ 0 < β ∧ 0 < t ∧
      QCartier H ∧ Ample π H ∧ 0 ≤ H ∧ RationalDiv B ∧
      Δ + (β : ℝ) • H ≤ B ∧ Dlt K B ∧ Floor B = Floor Δ ∧
      Dlt K (B + (t : ℝ) • H) ∧ Floor (B + (t : ℝ) • H) = Floor Δ ∧
      QRel π (K+B) (-(ε : ℝ) • Floor Δ) ∧ Nef π (K+B+(t : ℝ) • H) := by
  exact negativeFloorBoundaryProof hp hx hc h hq ha

section SurvivingPrime
open Session1 Session4

theorem degreeEffectiveOffSupport [IsAlgClosed k] (hx : IsNormal X.S) (C : Curve X)
    {D : Divisor X} (hD : QCartier D) (h0 : 0 ≤ D)
    (h : Disjoint (Set.range (⇑C.f)) (support D)) : degree C D = 0 := by
  obtain ⟨m,hm,hmc⟩ := hD
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsup : support (m • D) = support D := by
    have he : (m • D).support = D.support := by
      ext P
      simp [← Nat.cast_smul_eq_nsmul ℝ, hm0]
    simp [support,he]
  have hη : C.f (genericPoint C.T.S) ∉ support (m • D) := by
    rw [hsup]
    exact fun hc => Set.disjoint_left.mp h (Set.mem_range_self _) hc
  obtain ⟨G,hG,_,hs⟩ := restrictEffectiveCartier C.normal hx hmc (nsmul_nonneg h0 m) hη
  have hG0 : G = 0 := by
    ext P
    apply Finsupp.notMem_support_iff.mp
    intro hmem
    have hP : P.val ∈ support G :=
      Set.mem_iUnion₂.mpr ⟨P,hmem,subset_closure (Set.mem_singleton _)⟩
    rw [hs,hsup] at hP
    exact Set.disjoint_left.mp h (Set.mem_range_self _) hP
  have hr : Restricts C.f (m • D) G :=
    ⟨1,fun _ => 1,fun _ => m • D,fun _ => G,fun _ => hG,by simp,by simp⟩
  have hd := (degreeRestriction C _ (realCartier hmc) hx).2 _ hr
  rw [hG0,Finsupp.sum_zero_index,← Nat.cast_smul_eq_nsmul ℝ] at hd
  rw [degree_smul hx C (Bounded.qCartierReal ⟨m,hm,hmc⟩) (m : ℝ)] at hd
  exact (mul_eq_zero.mp hd).resolve_left hm0

set_option backward.isDefEq.respectTransparency false in
private theorem isoAtOfFiniteFibre (g : X.S ⟶ Y.S) (hc : Contraction g)
    (y : Y.S) (h : (g ⁻¹' {y}).Finite) : IsoAt g y := by
  have := isProper_of_isProjectiveMorphism _ hc.1.1
  obtain ⟨O,ho,hh⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton g y h
  obtain ⟨V,hV,hy,hs⟩ := exists_isAffineOpen_mem_and_subset ho
  have hfin : AlgebraicGeometry.IsFinite (g ∣_ V) := by
    have hh' := IsZariskiLocalAtTarget.restrict (P := @AlgebraicGeometry.IsFinite)
      hh (O.ι ⁻¹ᵁ V)
    rw [MorphismProperty.arrow_mk_iso_iff (P := @AlgebraicGeometry.IsFinite)
      (morphismRestrictRestrict _ _ _), Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι,inf_eq_right.mpr (show V ≤ O from hs)] at hh'
    exact hh'
  let := hfin
  have : IsAffine V.toScheme := hV
  have hu := isAffine_of_isAffineHom (g ∣_ V)
  have hiff : IsIso (g ∣_ V) ↔ IsIso (g.app V) := by
    refine (HasAffineProperty.iff_of_isAffine (P := .isomorphisms _)).trans <|
      (and_iff_right hu).trans ?_
    rw [Scheme.Hom.app_eq_appLE]
    simp only [morphismRestrict_app', TopologicalSpace.Opens.map_top]
    congr! <;> simp [Scheme.Opens.toScheme_presheaf_obj]
  exact ⟨V,hy,hiff.mpr (hc.2.2.2 V)⟩

private theorem notIsoAboveExceptional {g : Modification X Y} {P : Prime X}
    (hp : Exceptional g P) {y : Y.S} (hy : y ∈ g.f '' P.locus) : ¬ IsoAt g.f y := by
  rintro ⟨V,hV,hiso⟩
  obtain ⟨w,hw,rfl⟩ := hy
  have hη : g.f P.val ∈ V :=
    ((specializes_iff_mem_closure.mpr hw).map g.f.continuous).mem_open V.isOpen hV
  let x : (g.f ⁻¹ᵁ V).toScheme := ⟨P.val,hη⟩
  let := hiso
  apply hp
  calc
    Order.coheight (g.f P.val) = Order.coheight ((g.f ∣_ V) x) := by
      have e : V.ι ((g.f ∣_ V) x) = g.f P.val := morphismRestrict_base_coe _ _ x
      rw [← e]
      exact coheight_eq_of_isOpenImmersion V.ι
    _ = Order.coheight x := coheight_eq_of_isOpenImmersion (g.f ∣_ V)
    _ = Order.coheight P.val := by
      change Order.coheight x = Order.coheight ((g.f ⁻¹ᵁ V).ι x)
      exact (coheight_eq_of_isOpenImmersion (g.f ⁻¹ᵁ V).ι).symm
    _ = 1 := P.property

-- @supports conn:ample conn:bir bpf:faceConnected
-- @proof conn:survivingPrime | 10479 | hard
/-- A contracted marked prime of negative degree must meet another
marked prime on the contracting curves when the weighted sum has positive
degree. Its image is contained in that of a surviving prime. -/
theorem survivingPrime [IsAlgClosed k] (hx : QFactorial X) (hn : IsNormal X.S)
    (g : Modification X Y) (hc : Contraction g.f) (hr : RankOne g.f)
    (P : Prime X) (hp : Exceptional g P) (hneg : Ample g.f (-P.divisor))
    (D : Divisor X) (he : 0 ≤ D) (hq : RationalDiv D)
    (ha : Ample g.f D) :
    ∃ Q ∈ D.support, ¬ Exceptional g Q ∧ g.f '' P.locus ⊆ g.f '' Q.locus ∧
      (P.locus ∩ Q.locus).Nonempty := by
  have := isProper_of_isProjectiveMorphism _ hc.1.1
  let z := g.f P.val
  let S := D.support.filter fun Q => ¬ Exceptional g Q ∧ (P.locus ∩ Q.locus).Nonempty
  let T := ⋃ Q ∈ S, g.f '' Q.locus
  have hT : IsClosed T := isClosed_biUnion_finset fun Q _ => g.f.isClosedMap _ isClosed_closure
  have hPimage : g.f '' P.locus = closure ({z} : Set Y.S) := by
    rw [Prime.locus, ← g.f.isClosedMap.closure_image_eq_of_continuous g.f.continuous, Set.image_singleton]
  suffices hz : z ∈ T by
    obtain ⟨Q,hQ,hm⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨hQD,hnQ,hm'⟩ := Finset.mem_filter.mp hQ
    exact ⟨Q,hQD,hnQ,hPimage.symm ▸ closure_minimal (Set.singleton_subset_iff.mpr hm)
      (g.f.isClosedMap _ isClosed_closure),hm'⟩
  by_contra hz
  have : LocallyOfFiniteType Y.toSpec := locallyOfFiniteTypeOfVariety Y
  have : JacobsonSpace Y.S := LocallyOfFiniteType.jacobsonSpace Y.toSpec
  have hne : ((g.f '' P.locus) \ T).Nonempty :=
    ⟨z,⟨P.val,subset_closure (Set.mem_singleton _),rfl⟩,hz⟩
  obtain ⟨y,⟨hyP,hyT⟩,hyc⟩ := nonempty_inter_closedPoints hne
    ((g.f.isClosedMap _ isClosed_closure).isLocallyClosed.inter hT.isOpen_compl.isLocallyClosed)
  have hex : ∃ C : Curve X, ∀ t : C.T.S, g.f (C.f t) = y := by
    by_contra! hno
    exact notIsoAboveExceptional hp hyP
      (isoAtOfFiniteFibre g.f hc y (NV.finiteFibreNoCurve hc.1 y hyc (fun C hC => by
        obtain ⟨t,ht⟩ := hno C
        exact ht (hC t))))
  obtain ⟨C,hcy⟩ := hex
  have hv : C.Vertical g.f := fun r s => (hcy r).trans (hcy s).symm
  have hqP : QCartier P.divisor := by
    apply hx
    intro Q
    by_cases heq : P = Q
    · exact ⟨1,by subst Q; simp [Prime.divisor]⟩
    · exact ⟨0,by simp [Prime.divisor,heq]⟩
  have heP : 0 ≤ P.divisor := by
    intro Q
    by_cases heq : P = Q <;> simp [Prime.divisor,heq]
  have hrP := Bounded.qCartierReal hqP
  obtain ⟨d,hd0,hdP⟩ := Geography.positiveDegree hn (-P.divisor) hneg
  have hnegP := hd0.trans_le (hdP C hv)
  rw [Session4.degreeNeg hn C hrP,neg_pos] at hnegP
  have hsP : support P.divisor = P.locus := by
    simp [support,Prime.divisor]
  have hCin : Set.range C.f ⊆ P.locus := by
    rw [← hsP]
    by_contra hnot
    exact hnegP.not_ge (degreeEffectiveOnCurve hn C hqP heP hnot).1
  let E := D - D P • P.divisor
  have hE (Q : Prime X) : E Q = if P = Q then 0 else D Q := by
    by_cases he : P = Q <;> simp [E,Prime.divisor,he]
  have he0 : 0 ≤ E := by
    intro Q
    rw [hE]
    split
    · exact le_rfl
    · exact he Q
  have hErat : RationalDiv E := by
    intro Q
    rw [hE]
    split
    · exact ⟨0,by simp⟩
    · exact hq Q
  have hEq : QCartier E := Session5.qcOfRat hx hErat
  have hEd : Disjoint (Set.range (⇑C.f)) (support E) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨t,rfl⟩ ht
    obtain ⟨Q,hQ,hQt⟩ := Set.mem_iUnion₂.mp ht
    have hne : P ≠ Q := fun e => Finsupp.mem_support_iff.mp hQ (by simp [hE,e])
    have hQD : Q ∈ D.support :=
      Finsupp.mem_support_iff.mpr (by simpa only [hE,ite_eq_right hne] using Finsupp.mem_support_iff.mp hQ)
    have hQne : ¬ Exceptional g Q := fun hnQ =>
      hne (uniqueExceptional hn hc.2.1 hx hr hp hnQ).symm
    have hQmeet : (P.locus ∩ Q.locus).Nonempty := ⟨_,hCin ⟨t,rfl⟩,hQt⟩
    exact hyT (Set.mem_iUnion₂.mpr ⟨Q,Finset.mem_filter.mpr ⟨hQD,hQne,hQmeet⟩,
      C.f t,hQt,hcy t⟩)
  have hdz := degreeEffectiveOffSupport hn C hEq he0 hEd
  have hDr := ampleReal ha
  have hlin := linearDegree hn C D P.divisor (-(D P)) hDr hrP
  rw [neg_smul, ← sub_eq_add_neg] at hlin
  change degree C E = _ at hlin
  obtain ⟨c,hc0,hcD⟩ := Geography.positiveDegree hn D ha
  have hposD := hc0.trans_le (hcD C hv)
  have hnon : 0 ≤ -(D P) * degree C P.divisor := mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr (he P)) hnegP.le
  linarith

/-- The effective floor meets every fibre at a negative fibre-type endpoint. -/
theorem faceMoriFloor [IsAlgClosed k] {U Z : Variety k}
    (S : FaceModel U) (g : S.s.X.S ⟶ Z.S) (q : Z.S ⟶ U.S)
    (hc : Contraction g) (h : g ≫ q = S.s.π)
    (hd : topologicalKrullDim Z.S < topologicalKrullDim S.s.X.S)
    (hneg : Ample g (-S.s.D)) (P : Divisor Z)
    (hm : QPull g S.M P) : g '' FloorLocus S.s.B = Set.univ := by
  obtain ⟨_,hpair,_,_,hM,_,hC,he,hS,hrel,_⟩ := S.valid
  have hx : IsNormal S.s.X.S := hpair.1.2.1.1
  have hD : RCartier S.s.D := hpair.1.2.1.2.2
  let : IsProper g := isProper_of_isProjectiveMorphism _ hc.1.1
  rw [← hS]
  by_contra! hne
  have hF : IsClosed (g '' support S.C) := g.isClosedMap _ (isClosedDivisorSupport S.C)
  have hne' : (g '' support S.C)ᶜ.Nonempty := Set.nonempty_compl.mpr hne
  have : LocallyOfFiniteType Z.toSpec := locallyOfFiniteTypeOfVariety Z
  have : JacobsonSpace Z.S := LocallyOfFiniteType.jacobsonSpace Z.toSpec
  obtain ⟨z,hz,hzc⟩ := nonempty_inter_closedPoints hne' hF.isOpen_compl.isLocallyClosed
  have hCurve : ∃ C : Curve S.s.X, ∀ t : C.T.S, g (C.f t) = z := by
    by_contra! hno
    have hfinite := NV.finiteFibreNoCurve hc.1 z hzc (fun C hC => by
      obtain ⟨t,ht⟩ := hno C
      exact ht (hC t))
    obtain ⟨b,_⟩ := NV.birationalOfFiniteFibre hc (𝟙 S.s.X.S)
      (NV.contractionOfModification (Modification.identity S.s.X) hx)
      hc.1 (Category.id_comp _) z hfinite
    exact hd.ne (Session4.dimensionOfModification b).symm
  obtain ⟨C,hCz⟩ := hCurve
  have hCv : C.Vertical g := fun s t => (hCz s).trans (hCz t).symm
  have hCp : C.Vertical S.s.π := by
    intro s t
    rw [← h]
    exact congrArg q (hCv s t)
  have hdis : Disjoint (Set.range (⇑C.f)) (support S.C) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨t,rfl⟩ ht
    exact hz ⟨C.f t,ht,hCz t⟩
  have hC0 := degreeEffectiveOffSupport hx C hC he hdis
  have hM0 := degreeQPull hx hc.2.1 hM hm C hCv
  have hMr := Bounded.qCartierReal hM
  have hCr := Bounded.qCartierReal hC
  have heq := degreeEqQRel hx C hD (realSub hMr hCr) hrel hCp
  rw [Session4.degreeSub hx C hMr hCr,hM0,hC0,sub_zero] at heq
  have hpos := NV.amplePositiveDegree hx C hneg hCv
  rw [Session4.degreeNeg hx C hD,heq,neg_zero] at hpos
  exact lt_irrefl _ hpos

end SurvivingPrime

-- @supports conn:bir
-- @proof conn:truncate | 10568 | hard
/-- Truncating the strict boundary and giving all exceptional divisors
coefficient one decomposes the adjoint into disjoint positive and negative
parts. The positive part is exceptional and the negative support is the
selected union of primes. -/
theorem truncateBoundary [IsAlgClosed k] (hx : QFactorial X) (hk : KltPair K 0)
    (B : Divisor X) (he : 0 ≤ B) (hq : RationalDiv B) (a : Modification W X)
    (hr : Resolves a B) (K' B' : Divisor W) (hK : IsCanonical K')
    (hpush : PushesTo a K' K) (h : PullsTo a (K+B) (K'+B')) (ht : ∀ E, B' E ≠ 1) :
    ∃ Λ P N : Divisor W, Dlt K' Λ ∧ RationalDiv Λ ∧
      (∀ E, Exceptional a E → Λ E = 1) ∧ QRel a.f (K'+Λ) (P-N) ∧
      0 ≤ P ∧ 0 ≤ N ∧ PushesTo a P 0 ∧ support N = NonKltSet B' ∧
      (∀ E, P E ≠ 0 → N E = 0) := by
  exact truncateBoundaryProof hx hk B he hq a hr K' B' hK hpush h ht

end BCHM.BPF
end
end
