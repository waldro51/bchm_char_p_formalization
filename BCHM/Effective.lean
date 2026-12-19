module

public import BCHM.Session4.InductionBound
public import BCHM.Directed
public import BCHM.Quotient
public import BCHM.ExceptionalSteps
public import BCHM.Types.Effective
import BCHM.Session4.ExRestartNumerical
import BCHM.Session4.ExGraph
import BCHM.Session4.ExAmpleAvoid
import BCHM.Session4.ExKltComparison
import BCHM.DropBase
import BCHM.Session4.Lengths
import BCHM.Session4.ExRationalLC
import BCHM.Session4.ExResolvedBoundary
import BCHM.Session4.ExThreshold
import BCHM.Session4.ExSupportedStart
import BCHM.Session4.ExFloorFlip
import BCHM.Session4.ExRaisedModel
import BCHM.Session4.ExReducedStart
import BCHM.Session4.ExRelativeBertini
import BCHM.Session3.GStepsNext
import BCHM.Session3.AmpleModels
import BCHM.Session5.DesDominant
import BCHM.Session1.ProjectiveAmple
import BCHM.Session2.DilutionRegular
import BCHM.Session5.Ample
import BCHM.Session5.DescendTwists
import BCHM.Session5.Rational
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

variable [alg : IsAlgClosed k] {π : X.S ⟶ U.S} (hπ : ProjectiveOver π)
include alg hπ

-- @proof eff:comparison | 8973 | hard
/-- On a contraction between Q-factorial models the actual divisor difference
on a fixed graph depends only on the numerical class of the input divisor. -/
theorem graphNumerical (hx : IsNormal X.S) (hf : QFactorial X)
    (φ : BirationalContraction π) (hy : QFactorial φ.Y) (D G : Divisor X) (h : NumEq π D G)
    (E : Divisor φ.W) (he : GraphDifference φ D E) : GraphDifference φ G E := by
  exact Session4.graphNumerical hx φ hy D G (realCartierOfFactorial hf G) h E he

-- @proof eff:negativity | 8982 | hard
/-- A graph difference with nef transform and effective pushforward to the
source is effective everywhere. -/
theorem graphEffective (hx : IsNormal X.S) (hf : QFactorial X)
    (φ : BirationalContraction π) (hy : QFactorial φ.Y)
    (D : Divisor X) (E : Divisor φ.W) (he : GraphDifference φ D E)
    (hn : NefOn φ D) (hs : ∀ P, ¬ Exceptional φ.a P → 0 ≤ E P) : 0 ≤ E :=
  Session4.graphEffective hx hf φ hy D E he hn hs

-- @proof eff:interpolate | 9253 | standard
/-- If small ample perturbations of two classes have effective representatives
avoiding a prime, so do the same perturbations of every convex combination. -/
theorem avoidingSegment (D G H : Divisor X) (P : Prime X) (t : ℝ)
    (ht : 0 ≤ t) (hu : t ≤ 1) (hd : Avoidable π D H P) (hg : Avoidable π G H P) :
    Avoidable π ((1-t) • D+t • G) H P := by
  exact ExceptionalSteps.avoidingSegment D G H P t ht hu hd hg

-- @proof eff:restoration | 9222 | research
/-- A source prime can be avoided by arbitrarily small ample perturbations
exactly when its coefficient in a nonnegative graph difference with nef
transform is zero. This rules out repeated restorations across a strict wall. -/
theorem restorationTest (hx : IsNormal X.S) (hf : QFactorial X)
    (φ : BirationalContraction π) (hy : QFactorial φ.Y) (D H : Divisor X) (ha : Ample π H)
    (G : Divisor φ.W) (hg : GraphDifference φ D G) (he : 0 ≤ G) (hn : NefOn φ D)
    (P : Prime X) (E : Prime φ.W) (hp : φ.a.f E.val = P.val) :
    Avoidable π D H P ↔ G E = 0 := by
  exact ⟨Session4.avoidableCoefficient hπ hx hf φ hy D H G hg he P E hp,
    Session4.avoidsOfZeroCoefficient hπ hx hf φ hy D H ha G hg he hn P E hp⟩

variable {p : ℕ} [InductionBound.{u} p] [ch : CharP k p] (hp : p.Prime) (hr : InScope p X)
include ch hp hr

-- @proof eff:threshold | 9009 | research
/-- For dlt lower and lc upper endpoints with nef upper adjoint and non-nef
lower adjoint, if every negative ray is negative on the floor, the positive
nef threshold is attained by such a ray. -/
theorem scalingThreshold (hf : QFactorial X) (K B C : Divisor X)
    (v : ℝ) (hv : 0 < v) (h : Dlt K B) (hu : LC K (B+v • C))
    (hn : Nef π (K+B+v • C)) (hneg : ¬ Nef π (K+B))
    (hs : ∀ α, Extremal π α → α (K+B) < 0 → ∃ P, B P = 1 ∧ α P.divisor < 0) :
    ∃ (u : ℝ) (α : CurveClass X), 0 < u ∧ u ≤ v ∧
      IsLeast {t : ℝ | 0 ≤ t ∧ Nef π (K+B+t • C)} u ∧
      Extremal π α ∧ α (K+B) < 0 ∧ α (K+B+u • C) = 0 ∧
      ∃ P, B P = 1 ∧ α P.divisor < 0 := by
  obtain ⟨u, α, huPos, hle, hleast, he, hαneg, hwall⟩ :=
    Session4.lcScalingThreshold hp hr hπ K B C v hv h.1 hu hn hneg
  exact ⟨u, α, huPos, hle, hleast, he, hαneg, hwall, hs α he hαneg⟩

omit alg hπ ch hp hr in
private theorem eq_of_mem_primeLocus {P Q : Prime X} (h : P.val ∈ Q.locus) : P = Q := by
  have hpq : P.val ≤ Q.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr h)
  apply Subtype.ext
  by_contra hne
  have hnqp : ¬ Q.val ≤ P.val := fun hqp => hne
    (inseparable_iff_eq.mp ((Scheme.le_iff_specializes.mp hqp).antisymm (Scheme.le_iff_specializes.mp hpq)))
  have hh := Order.coheight_strictAnti (lt_of_le_not_ge hpq hnqp)
    (show Order.coheight Q.val < ⊤ by rw [Q.property]; exact WithTop.coe_lt_top 1)
  rw [P.property, Q.property] at hh
  exact (lt_irrefl _ hh)

omit alg hπ ch hp hr in
private theorem mem_support_at_prime (D : Divisor X) (P : Prime X) :
    P.val ∈ support D ↔ D P ≠ 0 := by
  simp only [support, Set.mem_iUnion]
  constructor
  · rintro ⟨Q, hQ, hPQ⟩
    rw [eq_of_mem_primeLocus hPQ]
    exact Finsupp.mem_support_iff.mp hQ
  · exact fun hP => ⟨P, Finsupp.mem_support_iff.mpr hP, subset_closure (Set.mem_singleton P.val)⟩

omit alg hπ ch hp hr in
private theorem primeCartier_of_snc (B : Divisor X) (h : ∀ x, SNCAt B x)
    (P : Prime X) (hP : B P ≠ 0) : Cartier P.divisor := by
  intro x
  by_cases hx : x ∈ P.locus
  · obtain ⟨_, _, _, _, _, j, _, hj⟩ := h x
    obtain ⟨V, hxV, hneq, hv⟩ := hj ⟨P, hP, hx⟩
    exact ⟨V, _, hxV, hneq, hv⟩
  · refine ⟨⟨P.locusᶜ, isClosed_closure.isOpen_compl⟩, 1, hx, one_ne_zero, ?_⟩
    intro Q hQ
    have hQP : Q ≠ P := by
      intro he
      subst Q
      exact hQ (subset_closure (Set.mem_singleton P.val))
    simp [Prime.divisor, hQP, ord, Scheme.ord_one]

omit alg hπ ch hp hr in
private theorem realCartier_of_snc_support (B E : Divisor X) (h : ∀ x, SNCAt B x)
    (he : ∀ P, E P ≠ 0 → B P ≠ 0) : RCartier E := by
  let F := E.support
  let e := F.equivFin
  let P (i : Fin F.card) : Prime X := (e.symm i).val
  refine ⟨F.card, fun i => E (P i), fun i => (P i).divisor, ?_, ?_⟩
  · intro i
    exact primeCartier_of_snc B h _ (he _ (Finsupp.mem_support_iff.mp (e.symm i).property))
  · calc
      E = ∑ Q ∈ F, Finsupp.single Q (E Q) := (Finsupp.sum_single E).symm
      _ = ∑ Q : F, E Q.val • Q.val.divisor := by
        simp only [Prime.divisor, Finsupp.smul_single_one]
        exact (Finset.sum_finset_coe _ _).symm
      _ = _ := Fintype.sum_equiv e _ _ fun Q => by simp [P]

omit alg hπ ch hp hr in
private theorem snc_same_support (B B' : Divisor X) (hs : ∀ P, B P ≠ 0 ↔ B' P ≠ 0)
    (x : X.S) (h : SNCAt B x) : SNCAt B' x := by
  obtain ⟨hreg, n, t, hdim, ht, j, hj, hj'⟩ := h
  let f : {P : Prime X // B' P ≠ 0 ∧ x ∈ P.locus} →
      {P : Prime X // B P ≠ 0 ∧ x ∈ P.locus} :=
    fun P => ⟨P.val, (hs P.val).mpr P.property.1, P.property.2⟩
  have hf : Function.Injective f := fun _ _ hh => Subtype.ext (congrArg (fun R => R.val) hh)
  exact ⟨hreg, n, t, hdim, ht, j ∘ f, hj.comp hf, fun P => hj' (f P)⟩

-- @proof eff:floor | 9090 | research
/-- The log smooth construction terminates directly if the numerical
representative is supported on the floor. Only its components can be lost. -/
theorem floorSupported (K B N : Divisor X) (h : SmoothInput π K B N)
    (hf : support N ⊆ FloorLocus B) :
    ∃ φ : BirationalContraction π, StrictDlt φ K B N := by
  obtain ⟨hdlt, hsnc, hn, hnum, _, _, A, G, γ, hA, hGA, _, hγ, hγ', hBG, hamp⟩ := h
  have hUnit (P : Prime X) (hP : N P ≠ 0) : B P = 1 := by
    have hMem := hf ((mem_support_at_prime N P).mpr hP)
    simp only [FloorLocus, Set.mem_iUnion] at hMem
    obtain ⟨Q, hQ, hPQ⟩ := hMem
    rwa [eq_of_mem_primeLocus hPQ]
  have hG (P : Prime X) (hP : P ≠ A) : G P = B P := by
    simp [hBG, Prime.divisor, Ne.symm hP]
  have hGb : IsBoundary G := by
    constructor
    · intro P
      by_cases hP : P = A
      · simp [hP, hGA]
      · simpa only [Finsupp.zero_apply, ← hG P hP] using hdlt.1.1 P
    · intro P
      by_cases hP : P = A
      · simp [hP, hGA]
      · simpa only [← hG P hP] using hdlt.1.2.bound P
  exact Session4.floorSupportedWithRelativePrime hp hr hπ (Session4.primeFloorFlipInput hp U)
    K B N hdlt hsnc hn hnum hUnit A G γ (hA.relative π) hGA hγ hγ' hBG
    (hamp G hGb (fun _ h => h))

omit alg hπ ch hp hr in
private def SmoothInputWith (π : X.S ⟶ U.S) (AProp : Prime X → Prop) (K B N : Divisor X) : Prop :=
  Dlt K B ∧ (∀ x, SNCAt B x) ∧ 0 ≤ N ∧ NumEq π (K+B) N ∧
    FloorLocus B ⊆ support N ∧ support N ⊆ support B ∧
    ∃ (A : Prime X) (G : Divisor X) (γ : ℝ),
      AProp A ∧ G A = 0 ∧ N A = 0 ∧ 0 < γ ∧ γ < 1/2 ∧
      B = G + γ • A.divisor ∧
      ∀ T, IsBoundary T → T.support ⊆ G.support → Ample π (K+T+(1/2 : ℝ) • A.divisor)

private theorem raiseFloorWith (AProp : Prime X → Prop) (K B N : Divisor X)
    (h : SmoothInputWith π AProp K B N)
    (hf : ¬ support N ⊆ FloorLocus B) :
    ∃ (α δ : ℝ) (C F : Divisor X), 0 < α ∧ 0 < δ ∧ 0 ≤ C ∧ 0 ≤ F ∧
      α • N = C+F ∧ support F ⊆ FloorLocus B ∧ δ • C ≤ Fraction B ∧
      SmoothInputWith π AProp K (B+C) (N+C) ∧
      ((N+C).support.filter (fun P => (B+C) P < 1)).card <
        (N.support.filter (fun P => B P < 1)).card := by
  obtain ⟨hdlt, hsnc, hn, hnum, hfloor, hsupport, A, G, γ, hA, hGA, hNA, hγ, hγ', hBG, hamp⟩ := h
  have hb0 := hdlt.1.1
  have hb1 := (sncSubLC K B hdlt.1.2.1 hsnc).mp hdlt.1.2
  have hNB (P : Prime X) (hP : N P ≠ 0) : B P ≠ 0 :=
    (mem_support_at_prime B P).mp (hsupport ((mem_support_at_prime N P).mpr hP))
  let J := N.support.filter (fun P => B P < 1)
  have hJ : J.Nonempty := by
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hf
    simp only [support, Set.mem_iUnion] at hx
    obtain ⟨P, hP, hPx⟩ := hx
    refine ⟨P, Finset.mem_filter.mpr ⟨hP, lt_of_le_of_ne (hb1 P) ?_⟩⟩
    intro he
    exact hx' (Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨he, hPx⟩⟩)
  let q (P : Prime X) := (1-B P)/(N P)
  have hNj (P : Prime X) (hP : P ∈ J) : 0 < N P :=
    lt_of_le_of_ne (hn P) (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hP).1).symm
  let α := J.inf' hJ q
  have hα : 0 < α :=
    (Finset.lt_inf'_iff hJ).mpr fun P hP =>
      div_pos (sub_pos.mpr (Finset.mem_filter.mp hP).2) (hNj P hP)
  obtain ⟨P₀, hP₀, hα₀⟩ := Finset.exists_mem_eq_inf' hJ q
  let C := α • N.filter (fun P => B P ≠ 1)
  let F := α • N.filter (fun P => B P = 1)
  have hC (P : Prime X) : C P = if B P = 1 then 0 else α*N P := by
    by_cases h : B P = 1 <;> simp [C, h]
  have hF (P : Prime X) : F P = if B P = 1 then α*N P else 0 := by
    by_cases h : B P = 1 <;> simp [F, h]
  have hc₀ : 0 ≤ C := fun P => by
    rw [hC]; split_ifs <;> first | exact le_rfl | exact mul_nonneg hα.le (hn P)
  have hf₀ : 0 ≤ F := fun P => by
    rw [hF]; split_ifs <;> first | exact le_rfl | exact mul_nonneg hα.le (hn P)
  have hsum : α • N = C+F := by
    ext P
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hC, hF]
    split_ifs <;> simp
  have hB'C (P : Prime X) : (B+C) P ≤ 1 := by
    simp only [Finsupp.add_apply, hC]
    split_ifs with hP
    · simp [hP]
    · by_cases hNP : N P = 0
      · simpa [hNP] using hb1 P
      · have hPJ : P ∈ J :=
          Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hNP, lt_of_le_of_ne (hb1 P) hP⟩
        have hαq : α ≤ q P := Finset.inf'_le q hPJ
        have hm : α * N P ≤ 1-B P := (le_div_iff₀ (hNj P hPJ)).mp hαq
        linarith
  have hunit (P : Prime X) : (B+C) P = 1 → N P ≠ 0 := by
    intro he hNP
    have hcP : C P = 0 := by rw [hC, hNP]; split_ifs <;> simp
    have hbP : B P = 1 := by simpa [hcP] using he
    exact ((mem_support_at_prime N P).mp
      (hfloor (Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨hbP, subset_closure (Set.mem_singleton P.val)⟩⟩))) hNP
  have hcN (P : Prime X) : N P = 0 → C P = 0 := by
    intro hNP
    rw [hC,hNP]
    split_ifs <;> simp
  have hNC₀ : 0 ≤ N+C := add_nonneg hn hc₀
  have hBC₀ : 0 ≤ B+C := add_nonneg hb0 hc₀
  have hNs (P : Prime X) : N P ≠ 0 ↔ (N+C) P ≠ 0 := by
    constructor
    · intro hP hP'
      have h0 : 0 < N P := lt_of_le_of_ne (hn P) hP.symm
      simp only [Finsupp.add_apply] at hP'
      have hcP : 0 ≤ C P := hc₀ P
      linarith
    · intro hP hNP
      exact hP (by simp [hNP, hcN P hNP])
  have hBs (P : Prime X) : B P ≠ 0 ↔ (B+C) P ≠ 0 := by
    constructor
    · intro hP hP'
      have h0 : 0 < B P := lt_of_le_of_ne (hb0 P) hP.symm
      simp only [Finsupp.add_apply] at hP'
      have hcP : 0 ≤ C P := hc₀ P
      linarith
    · intro hP hBP
      exact hP (by simp [hBP, hcN P (not_not.mp (mt (hNB P) (not_not.mpr hBP)))])
  have hC' : RCartier C := realCartier_of_snc_support B C hsnc
    fun P hP => hNB P (fun hNP => hP (hcN P hNP))
  have hSNC x : SNCAt (B+C) x := snc_same_support B (B+C) hBs x (hsnc x)
  have hSub : SubPair K (B+C) := by
    refine ⟨hdlt.1.2.1.1, hdlt.1.2.1.2.1, ?_⟩
    rw [← add_assoc]
    exact Session1.realAdd hdlt.1.2.1.2.2 hC'
  have hdlt' : Dlt K (B+C) :=
    ⟨⟨hBC₀, (sncSubLC K (B+C) hSub hSNC).mpr hB'C⟩, ⊤, fun x _ => hSNC x, by simp⟩
  let I := C.support
  have hposC (P : I) : 0 < C P.val :=
    lt_of_le_of_ne (hc₀ _) (Finsupp.mem_support_iff.mp P.property).symm
  obtain ⟨δ, hδ, hδ'⟩ := ExceptionalSteps.reserve (ι := I) (fun P => B P.val)
    (fun P => C P.val) hposC
  have hδC : δ • C ≤ Fraction B := by
    intro P
    have hfrac₀ : 0 ≤ Fraction B P := by
      rw [Fraction, Finsupp.filter_apply]
      split_ifs <;> first | exact (hb0 P) | exact le_rfl
    by_cases hP : C P = 0
    · simpa [hP] using hfrac₀
    · have hNP : N P ≠ 0 := fun h => hP (hcN P h)
      have hBpos : 0 < B P := lt_of_le_of_ne (hb0 P) (hNB P hNP).symm
      let Q : I := ⟨P, Finsupp.mem_support_iff.mpr hP⟩
      have hQ : δ < B P / C P := hδ' {Q} _ ⟨Q, Set.mem_singleton _, hBpos⟩ <| by
        intro R hR
        rw [Set.mem_singleton_iff] at hR
        subst R
        change B P - (B P / C P)*C P ≤ 0
        rw [div_mul_cancel₀ _ hP, sub_self]
      have hBP : B P ≠ 1 := fun he => hP (by simp [hC, he])
      simpa [Fraction, Finsupp.filter_apply, hBP] using ((lt_div_iff₀ (hposC Q)).mp hQ).le
  refine ⟨α, δ, C, F, hα, hδ, hc₀, hf₀, hsum, ?_, hδC, ?_, ?_⟩
  · simp only [support, Set.iUnion_subset_iff]
    intro P hP x hx
    have hu : B P = 1 := by
      by_contra hu
      exact (Finsupp.mem_support_iff.mp hP) (by simp [hF, hu])
    exact Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨hu, hx⟩⟩
  · refine ⟨hdlt', hSNC, hNC₀, ?_, ?_, ?_, A, G+C, γ, hA, ?_, ?_, hγ, hγ', ?_, ?_⟩
    · have he : K+(B+C)-(N+C) = K+B-N := by abel
      simpa only [NumEq, he] using hnum
    · simp only [FloorLocus, Set.iUnion_subset_iff]
      intro P hP x hx
      exact Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr
        ⟨Finsupp.mem_support_iff.mpr ((hNs P).mp (hunit P hP)), hx⟩⟩
    · simp only [support, Set.iUnion_subset_iff]
      intro P hP x hx
      exact Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr
        ⟨Finsupp.mem_support_iff.mpr ((hBs P).mp (hNB P ((hNs P).mpr
          (Finsupp.mem_support_iff.mp hP)))), hx⟩⟩
    · simp [hGA, hcN A hNA]
    · simp [hNA, hcN A hNA]
    · rw [hBG]
      abel
    · intro T hT hTs
      apply hamp T hT
      intro P hPin
      have hP := hTs hPin
      have hPA : P ≠ A := by
        intro he
        subst P
        exact (Finsupp.mem_support_iff.mp hP) (by simp [hGA, hcN A hNA])
      apply Finsupp.mem_support_iff.mpr
      intro hgP
      have hbP : B P = 0 := by simp [hBG, hgP, Prime.divisor, Ne.symm hPA]
      exact (Finsupp.mem_support_iff.mp hP) (by simp [hgP, hcN P (not_not.mp (mt (hNB P) (not_not.mpr hbP)))])
  · apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro P hP
      obtain ⟨hPN, hPB⟩ := Finset.mem_filter.mp hP
      have hold : B P < 1 :=
        lt_of_le_of_lt (le_add_of_nonneg_right (hc₀ P))
          (by simpa only [Finsupp.add_apply] using hPB)
      exact Finset.mem_filter.mpr
        ⟨Finsupp.mem_support_iff.mpr ((hNs P).mpr (Finsupp.mem_support_iff.mp hPN)), hold⟩
    · intro he
      have hP₀' := Finset.mem_filter.mp (show P₀ ∈ (N+C).support.filter
        (fun P => (B+C) P < 1) from he.symm ▸ hP₀)
      have hB₀ := (Finset.mem_filter.mp hP₀).2
      have hmul : α * N P₀ = 1 - B P₀ :=
        (eq_div_iff (hNj P₀ hP₀).ne').mp hα₀
      simp only [Finsupp.add_apply, hC, ite_eq_right hB₀.ne, hmul] at hP₀'
      linarith [hP₀'.2]

-- @proof eff:raise | 9104 | standard
/-- When some component is off the floor, raising the fractional part in
the given effective direction reaches a new unit prime while preserving
the log smooth input with a strictly smaller number of off-floor terms. -/
theorem raiseFloor (K B N : Divisor X) (h : SmoothInput π K B N)
    (hf : ¬ support N ⊆ FloorLocus B) :
    ∃ (α δ : ℝ) (C F : Divisor X), 0 < α ∧ 0 < δ ∧ 0 ≤ C ∧ 0 ≤ F ∧
      α • N = C+F ∧ support F ⊆ FloorLocus B ∧ δ • C ≤ Fraction B ∧
      SmoothInput π K (B+C) (N+C) ∧
      ((N+C).support.filter (fun P => (B+C) P < 1)).card <
        (N.support.filter (fun P => B P < 1)).card :=
  raiseFloorWith hπ hp hr (fun A => NV.VeryAmple A.divisor) K B N h hf

-- @proof eff:smooth | 9065 | frontier
/-- A log smooth dlt adjoint numerically represented by an effective divisor
between the floor and boundary supports, with the specified very ample
prime and uniform ampleness, has a strict nef dlt model losing only primes
of that representative. -/
theorem smoothEffective (K B N : Divisor X) (h : SmoothInput π K B N) :
    ∃ φ : BirationalContraction π, StrictDlt φ K B N := by
  have build (n : ℕ) (B N : Divisor X) (h : SmoothInput π K B N)
      (hn : (N.support.filter (fun P => B P < 1)).card = n) :
      ∃ φ : BirationalContraction π, StrictDlt φ K B N := by
    induction n using Nat.strong_induction_on generalizing B N with
    | ind n ih =>
      by_cases hs : support N ⊆ FloorLocus B
      · exact floorSupported hπ hp hr K B N h hs
      obtain ⟨α, δ, C, F, hα, hδ, hC, hF, heq, hFl, hres, hu, hlt⟩ :=
        raiseFloor hπ hp hr K B N h hs
      rw [hn] at hlt
      obtain ⟨φ, hφ⟩ := ih _ hlt (B+C) (N+C) hu rfl
      obtain ⟨hdlt,hsnc,hN,hNum,_,_,A,G,γ,hA,hGA,hNA,hγ,hγ',hBG,hAmp⟩ := h
      have hOrig := hdlt.1.2.1
      have hx := hOrig.1
      have hreal := Dilution.realCartierOnRegular hx (fun x => (hsnc x).1)
      have hFac : QFactorial X := fun D hD => Session4.rationalCartierOfReal (hreal D) <| by
        intro P
        obtain ⟨m,hm⟩ := hD P
        exact ⟨m,by exact_mod_cast hm⟩
      let start : Stage U := ⟨X,π,hπ,hFac,K,B,C,hdlt⟩
      have hRel : NumEq π (α • start.D) (start.C+F) :=
        Session4.numericalRelationOfRaise hx hFac α hNum heq
      have hFloor (P : Prime X) (hP : F P ≠ 0) : B P = 1 := by
        have hMem := hFl ((mem_support_at_prime F P).mpr hP)
        simp only [FloorLocus,Set.mem_iUnion] at hMem
        obtain ⟨Q,hQ,hPQ⟩ := hMem
        rwa [eq_of_mem_primeLocus hPQ]
      have hDlt₁ : Dlt K (B+C) := hu.1
      have hDlt (t : ℝ) (ht : t ∈ Set.Icc 0 1) : Dlt K (B+t • C) :=
        Directed.dlt_lower hDlt₁ (hreal _) (add_nonneg hdlt.1.1 (smul_nonneg ht.1 hC))
          (add_le_add_right (by simpa only [one_smul] using smul_le_smul_of_nonneg_right ht.2 hC) B)
      have hCoeff (t : ℝ) (ht : t ∈ Set.Ico 0 1) (P : Prime X) (hP : C P ≠ 0) :
          0 < (B+t • C) P ∧ (B+t • C) P < 1 := by
        have hCpos := (hC P).lt_of_ne hP.symm
        have hFrac : 0 < Fraction B P := (mul_pos hδ hCpos).trans_le (hres P)
        have hBpos : 0 < B P := by
          rw [Fraction,Finsupp.filter_apply] at hFrac
          split_ifs at hFrac <;> linarith
        have hTop := hDlt₁.1.2.bound P
        simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hTop ⊢
        exact ⟨hBpos.trans_le (le_add_of_nonneg_right (mul_nonneg ht.1 hCpos.le)),
          (add_lt_add_right (mul_lt_mul_of_pos_right ht.2 hCpos) _).trans_le (by simpa using hTop)⟩
      have hCA : C A = 0 := by
        have h := congrArg (fun D : Divisor X => D A) heq
        simp only [Finsupp.smul_apply,smul_eq_mul,hNA,mul_zero,Finsupp.add_apply] at h
        have hC₀ : 0 ≤ C A := hC A
        have hF₀ : 0 ≤ F A := hF A
        linarith only [h,hC₀,hF₀]
      have hBA : B A = γ := by simp [hBG,hGA,Prime.divisor]
      obtain ⟨q,hq,hqγ⟩ := exists_rat_btwn hγ
      let H := (q:ℝ) • A.divisor
      have hH₀ : 0 ≤ H := smul_nonneg hq.le (fun P => by
        simp only [Finsupp.zero_apply,Prime.divisor,Finsupp.single_apply]; split_ifs <;> norm_num)
      have hHq : QCartier H := Session4.rationalCartierOfReal (hreal H) (fun P => by
        by_cases hP : P = A
        · exact ⟨q,by simp [H,hP,Prime.divisor]⟩
        · exact ⟨0,by simp [H,Prime.divisor,Ne.symm hP]⟩)
      have hHa : Ample π H := Session4.ampleScale (hA.relative π) hq
      have hHF (t : ℝ) (ht : t ∈ Set.Icc 0 1) : H ≤ Fraction (B+t • C) := by
        intro P
        have hEff : 0 ≤ B+t • C := (hDlt t ht).1.1
        have hBa : (B+t • C) A = γ := by
          simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hBA,hCA,mul_zero,add_zero]
        by_cases hP : P = A
        · subst P
          have hγ₁ : γ ≠ 1 := by linarith only [hγ']
          rw [Fraction,Finsupp.filter_apply,hBa,ite_eq_left hγ₁]
          simpa [H,Prime.divisor] using hqγ.le
        · have hFrac : 0 ≤ Fraction (B+t • C) P := by
            rw [Fraction,Finsupp.filter_apply]
            split_ifs <;> first | exact hEff P | exact le_rfl
          simpa [H,Prime.divisor,Ne.symm hP] using hFrac
      obtain ⟨hFac',L,D,hDlt',hL,hD,hNef,hNeg,hLoss⟩ := hφ
      have hLoss₀ (E : Prime φ.W) (P : Prime X) (hP : φ.a.f E.val = P.val)
          (hE : Exceptional φ.b E) : 0 < N P := by
        have hpos := hLoss E P hP hE
        by_contra! hzero
        have hNP : N P = 0 := hzero.antisymm (hN P)
        have h := congrArg (fun D : Divisor X => D P) heq
        simp only [Finsupp.smul_apply,smul_eq_mul,hNP,mul_zero,Finsupp.add_apply] at h hpos
        have hF₀ : 0 ≤ F P := hF P
        linarith only [h,hpos,hF₀]
      let initial : Session4.RaisedModel start N :=
        ⟨1,zero_le_one,le_rfl,φ,hFac',L,D,hDlt',hL,
          by simpa only [one_smul] using hD,hNef,
          by simpa only [Stage.D,one_smul,add_assoc] using hNeg,hLoss₀⟩
      exact Session4.finishRaisedModels hp (start := start) hr N F H α hα hN hNum hF hRel hFloor hC
        ⟨δ,hδ,hres⟩ hH₀ hHq hHa
        (fun t ht => by change H ≤ Fraction (B+t • C); exact hHF t ht)
        (fun t ht => by change Dlt K (B+t • C); exact hDlt t ht)
        (fun t ht P hP => by
          change C P ≠ 0 at hP
          change 0 < (B+t • C) P ∧ (B+t • C) P < 1
          exact hCoeff t ht P hP)
        (Session4.primeFloorFlipInput hp U) initial
  exact build _ B N h rfl

private theorem recoverModelOfDlt (hf : QFactorial X) (K B : Divisor X) (h : KltPair K B)
    (a : Modification W X) (L G N E P : Divisor W) (c : ℝ)
    (hs : Dlt L G) (hl : PushesTo a L K) (hpull : PullsTo a (K+B) P)
    (hc : 0 < c) (he : NumEq (a.f ≫ π) (L+G) (c • (P+E)))
    (hE : 0 ≤ E) (hexc : ∀ Q, 0 < E Q ↔ Exceptional a Q)
    (φ : BirationalContraction (a.f ≫ π)) (hm : StrictDlt φ L G N) :
    ∃ ψ : BirationalContraction π, LogTerminalModel ψ K B := by
  let πW := a.f ≫ π
  have hx := h.1.1
  have hk := h.1.2.2
  have hw := hs.1.2.1.1
  obtain ⟨hy, L', G', hdlt, hL', hG', hnef, hneg, _⟩ := hm
  have hLG := hs.1.2.1.2.2
  have hPrc := Session4.pullRCartier a hx hw hk hpull
  have hcPE : RCartier (c • (P+E)) := by
    have h' := Session1.realSub hLG he.1
    simpa using h'
  have hPE : RCartier (P+E) := by
    simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using Session1.realSmul hcPE c⁻¹
  have hErc : RCartier E := by
    simpa using Session1.realSub hPE hPrc
  obtain ⟨S, hS, hSR, _⟩ := pullbackExists hw φ.normalW φ.a (L+G) hLG
  obtain ⟨T, hT, hTR, _⟩ := pullbackExists φ.normal φ.normalW φ.b (L'+G') hnef.1
  have heff : 0 ≤ S-T := by
    intro Q
    obtain ⟨d, e, hd, he, hle, _⟩ := hneg.1.2 Q
    obtain ⟨z, _, hz⟩ := pullbackCoeffUnique hw φ.normalW φ.a Q (L+G) hLG
    obtain ⟨z', _, hz'⟩ := pullbackCoeffUnique φ.normal φ.normalW φ.b Q (L'+G') hnef.1
    have hS' := (hz _ (hS Q)).trans (hz _ hd).symm
    have hT' := (hz' _ (hT Q)).trans (hz' _ he).symm
    simp only [Finsupp.zero_apply, Finsupp.sub_apply]
    rw [hS', hT']
    exact sub_nonneg.mpr hle
  have htadd : TransformsTo φ (L+G) (L'+G') := by
    intro Q R P hR hP
    simp only [Finsupp.add_apply, hL' Q R P hR hP, hG' Q R P hR hP]
  have hdiff : GraphDifference φ (L+G) (S-T) := ⟨L'+G', S, T, htadd, hS, hT, rfl⟩
  have hpushDiff := Session4.graphDifferencePush hw φ hy hLG hdiff
  obtain ⟨D', S', T', ht', hS', hT', hEq⟩ :=
    Session4.graphNumerical hw φ hy (L+G) (c • (P+E)) hcPE he (S-T) hdiff
  have hD' := realCartierOfFactorial hy D'
  have hS'R := Session4.pullRCartier φ.a hw φ.normalW hcPE hS'
  have hT'R := Session4.pullRCartier φ.b φ.normal φ.normalW hD' hT'
  have hnumS : NumEq (φ.a.f ≫ πW) S S' :=
    ⟨Session1.realSub hSR hS'R,
      Session4.degreePullOfVertical φ.a hw φ.normalW he.1
        (Session4.pullsSub φ.a hS hS') (· = 0) rfl he.2⟩
  have hswap : T-T' = S-S' := by
    calc
      _ = S-S' - ((S-T)-(S'-T')) := by abel
      _ = _ := by rw [hEq, sub_self, sub_zero]
  have hnumT : NumEq (φ.b.f ≫ φ.ρ) T T' := by
    rw [← φ.overBase, NumEq, hswap]
    exact hnumS
  have hnumD :=
    NV.pushNumerical φ.b φ.projective φ.normal φ.normalW hy T T' (L'+G') D'
      (Session4.pullPush φ.b φ.normal φ.normalW hnef.1 hT)
      (Session4.pullPush φ.b φ.normal φ.normalW hD' hT') hnumT
  let V := c⁻¹ • D'
  have hV : RCartier V := Session1.realSmul hD' _
  have hnefV : Nef φ.ρ V := (nefCurveCriterion φ.ρ φ.projective φ.normal _ hV).mpr <| by
    intro C hC
    have hdpos := (nefCurveCriterion φ.ρ φ.projective φ.normal _ hnef.1).mp hnef C hC
    have heq := Session1.degree_eq φ.normal hnef.1 hD' hnumD hC
    rw [show V = c⁻¹ • D' by rfl, Session1.degree_smul φ.normal C hD']
    exact mul_nonneg (inv_pos.mpr hc).le (heq ▸ hdpos)
  let b := Session4.composeModification φ.a a
  obtain ⟨M, hM, hMR, _⟩ := pullbackExists hw φ.normalW φ.a P hPrc
  obtain ⟨F, hF, _, _⟩ := pullbackExists hw φ.normalW φ.a E hErc
  let R := c⁻¹ • T'
  have hR : PullsTo φ.b V R := Session4.pullsSmul φ.b hT' c⁻¹
  have hRR : RCartier R := Session1.realSmul hT'R _
  have hMX : PullsTo b (K+B) M := pullbackComposite a φ.a b rfl hx hw φ.normalW _ _ _ hk hpull hM
  have hS'eq : S' = c • (M+F) := by
    apply Session4.samePullback φ.a hw φ.normalW hcPE hS'
    exact Session4.pullsSmul φ.a
      (by simpa only [one_smul] using pullbackLinear φ.a P E M F hM hF 1) c
  have hdiff' : M-R = c⁻¹ • (S-T)-F := by
    rw [hEq, hS'eq, smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    dsimp only [R]
    abel
  have hanti : Nef b.f (-(M-R)) := by
    rw [neg_sub]
    refine (nefCurveCriterion b.f b.projective φ.normalW _ (Session1.realSub hRR hMR)).mpr ?_
    intro C hC
    have hC' : C.Vertical (φ.b.f ≫ φ.ρ) := by
      rw [← φ.overBase, ← Category.assoc]
      exact fun x y => congrArg π (hC x y)
    have hRdegree := Session4.degreePullOfVertical φ.b φ.normal φ.normalW hV hR
      (0 ≤ ·) le_rfl ((nefCurveCriterion φ.ρ φ.projective φ.normal _ hV).mp hnefV) C hC'
    rwa [Session4.degreeSub φ.normalW C hRR hMR,
      Session4.degreePullConstant b hx φ.normalW C hC hk hMX, sub_zero]
  have hFp := Session4.pullPush φ.a hw φ.normalW hErc hF
  have hFover (Q : Prime φ.W) (hQ : Order.coheight (b.f Q.val) = 1) :
      ∃ (S₀ : Prime W), φ.a.f Q.val = S₀.val ∧ F Q = 0 := by
    let S₀ : Prime W := ⟨φ.a.f Q.val, Resolution.coheight_one a hx _ hQ⟩
    have hEzero : E S₀ = 0 := le_antisymm (le_of_not_gt (fun hpos => (hexc S₀).mp hpos hQ)) (hE S₀)
    exact ⟨S₀, rfl, (hFp S₀ Q rfl).trans hEzero⟩
  obtain ⟨U₀, hU₀, _⟩ := pushforwardUnique b hx φ.normalW (M-R)
  have hU₀' : 0 ≤ U₀ := by
    intro P
    obtain ⟨Q, hQ⟩ := (b.primeOver hx P).exists
    obtain ⟨_, _, hzero⟩ := hFover Q (by rw [hQ]; exact P.property)
    rw [← hU₀ P Q hQ, hdiff', Finsupp.sub_apply, hzero, sub_zero]
    exact smul_nonneg (inv_pos.mpr hc).le heff Q
  have hposDiff := negativity b hx φ.normalW (M-R) U₀ hanti hU₀ hU₀'
  have hno (Q : Prime φ.W) (hQ : Order.coheight (φ.b.f Q.val) = 1) :
      Order.coheight (b.f Q.val) = 1 := by
    let S₀ : Prime W := ⟨φ.a.f Q.val, φ.noExtraction Q hQ⟩
    let T₀ : Prime φ.Y := ⟨φ.b.f Q.val, hQ⟩
    have hzero := hpushDiff T₀ Q rfl
    have hFneg : F Q ≤ 0 := by
      have hp := hposDiff Q
      simpa only [hdiff', Finsupp.sub_apply, Finsupp.smul_apply, hzero, Finsupp.zero_apply,
        smul_zero, zero_sub, neg_nonneg] using hp
    exact Classical.not_not.mp fun hex => (not_lt_of_ge hFneg)
      ((hFp S₀ Q rfl).symm ▸ (hexc S₀).mpr hex)
  let ψ : BirationalContraction π :=
    ⟨φ.Y, φ.normal, φ.ρ, φ.projective, φ.W, φ.normalW, b, φ.b,
      by simpa only [b, Session4.composeModification, Category.assoc, πW] using φ.overBase, hno⟩
  have hK : TransformsTo ψ K L' := by
    intro Q P T₀ hQ hT₀
    let S₀ : Prime W := ⟨φ.a.f Q.val, φ.noExtraction Q (by rw [hT₀]; exact T₀.property)⟩
    exact (hL' Q S₀ T₀ rfl hT₀).trans (hl P S₀ hQ)
  obtain ⟨B', hB', _⟩ := transformUnique hx ψ B
  have hB'₀ : 0 ≤ B' := by
    intro T₀
    obtain ⟨Q, hQ⟩ := (φ.b.primeOver φ.normal T₀).exists
    let P₀ : Prime X := ⟨b.f Q.val, hno Q (by rw [hQ]; exact T₀.property)⟩
    exact (hB' Q P₀ T₀ rfl hQ).symm ▸ h.2.1 P₀
  have hbR := Session4.pullPush φ.b φ.normal φ.normalW hV hR
  have haM := Session4.pullPush b hx φ.normalW hk hMX
  have hVeq : V = L'+B' := by
    ext T₀
    obtain ⟨Q, hQ⟩ := (φ.b.primeOver φ.normal T₀).exists
    have hQ' := hno Q (by rw [hQ]; exact T₀.property)
    let P₀ : Prime X := ⟨b.f Q.val, hQ'⟩
    obtain ⟨_, _, hFzero⟩ := hFover Q hQ'
    have hzero := congrArg (fun A : Divisor φ.W => A Q) hdiff'
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, hpushDiff T₀ Q hQ,
      Finsupp.zero_apply, smul_zero, hFzero, sub_zero] at hzero
    have heq := sub_eq_zero.mp hzero
    simp only [← hbR T₀ Q hQ, ← heq, haM P₀ Q rfl, Finsupp.add_apply,
      hK Q P₀ T₀ rfl hQ, hB' Q P₀ T₀ rfl hQ]
  rw [hVeq] at hV hR hnefV
  have hle : R ≤ M := sub_nonneg.mp hposDiff
  have hstep : Negative ψ (K+B) (L'+B') := by
    constructor
    · refine ⟨hV, fun Q => ⟨M Q, R Q, hMX Q, hR Q, hle Q, fun hQ => ?_⟩⟩
      let P₀ : Prime φ.Y := ⟨φ.b.f Q.val, hQ⟩
      have hQ' := hno Q hQ
      obtain ⟨_, _, hFzero⟩ := hFover Q hQ'
      have hzero := congrArg (fun A : Divisor φ.W => A Q) hdiff'
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, hpushDiff P₀ Q rfl,
        Finsupp.zero_apply, smul_zero, hFzero, sub_zero] at hzero
      exact (sub_eq_zero.mp hzero).symm
    · intro Q hQa hQb
      obtain ⟨P₀, hP₀, hFzero⟩ := hFover Q hQa
      obtain ⟨d, e, hd, he, hlt⟩ := hneg.2 Q (by rw [hP₀]; exact P₀.property) hQb
      obtain ⟨z, _, hz⟩ := pullbackCoeffUnique hw φ.normalW φ.a Q (L+G) hLG
      obtain ⟨z', _, hz'⟩ := pullbackCoeffUnique φ.normal φ.normalW φ.b Q (L'+G') hnef.1
      have hS' := (hz _ (hS Q)).trans (hz _ hd).symm
      have hT' := (hz' _ (hT Q)).trans (hz' _ he).symm
      refine ⟨M Q, R Q, hMX Q, hR Q, sub_pos.mp ?_⟩
      have hzero := congrArg (fun A : Divisor φ.W => A Q) hdiff'
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, hFzero, sub_zero, hS', hT'] at hzero
      rw [hzero]
      exact mul_pos (inv_pos.mpr hc) (sub_pos.mpr hlt)
  have hcan := hdlt.1.2.1.2.1
  exact ⟨ψ, hy, L', B', hcan, hK, hB', hB'₀,
    Session4.kltFromComparison ψ K B h L' B' hcan hK hV M R hMX hR hle, hstep, hnefV⟩

-- @proof eff:recover | 9318 | research
/-- A strict nef model of a positive multiple of the pulled-back class plus
a positive exceptional error loses every exceptional prime and induces a
strict log terminal model for the original klt pair. -/
theorem recoverModel (hf : QFactorial X) (K B : Divisor X) (h : KltPair K B)
    (a : Modification W X) (L G N E P : Divisor W) (c : ℝ)
    (hs : SmoothInput (a.f ≫ π) L G N) (hl : PushesTo a L K) (hpull : PullsTo a (K+B) P)
    (hc : 0 < c) (he : NumEq (a.f ≫ π) (L+G) (c • (P+E)))
    (hE : 0 ≤ E) (hexc : ∀ Q, 0 < E Q ↔ Exceptional a Q)
    (φ : BirationalContraction (a.f ≫ π)) (hm : StrictDlt φ L G N) :
    ∃ ψ : BirationalContraction π, LogTerminalModel ψ K B :=
  recoverModelOfDlt hπ hp hr hf K B h a L G N E P c hs.1 hl hpull hc he hE hexc φ hm

omit alg hπ ch hp hr in
private theorem identityLogTerminal (hπ : ProjectiveOver π) (hf : QFactorial X)
    (K B : Divisor X) (h : KltPair K B) (hn : Nef π (K+B)) :
    ∃ φ : BirationalContraction π, LogTerminalModel φ K B := by
  let a := Modification.identity X
  let φ : BirationalContraction π :=
    ⟨X, h.1.1, π, hπ, X, h.1.1, a, a, rfl, fun _ h => h⟩
  have ht (D : Divisor X) : TransformsTo φ D D := by
    intro E P Q hP hQ
    have hp : E.val = P.val := by simpa [φ, a, Modification.identity] using hP
    have hq : E.val = Q.val := by simpa [φ, a, Modification.identity] using hQ
    exact congrArg D (Subtype.ext (hq.symm.trans hp))
  obtain ⟨J, hJ, _, _⟩ := pullbackExists h.1.1 h.1.1 a (K+B) hn.1
  exact ⟨φ, hf, K, B, h.1.2.1, ht K, ht B, h.2.1, h.2.2,
    ⟨⟨hn.1, fun E => ⟨J E, J E, hJ E, hJ E, le_rfl, fun _ => rfl⟩⟩,
      fun E hEa hEb => (hEb hEa).elim⟩, hn⟩

/-- A compatible smooth preparation reduces the original pair to
the strict dlt model constructed for its numerical representative. -/
private theorem effectiveModelOfSmoothInput (hf : QFactorial X)
    (K B : Divisor X) (h : KltPair K B)
    (a : Modification W X) (L G N E P : Divisor W) (c : ℝ)
    (hs : SmoothInput (a.f ≫ π) L G N)
    (hL : PushesTo a L K) (hP : PullsTo a (K+B) P) (hc : 0 < c)
    (hnum : NumEq (a.f ≫ π) (L+G) (c • (P+E)))
    (hE : 0 ≤ E) (hexc : ∀ Q, 0 < E Q ↔ Exceptional a Q) :
    ∃ φ : BirationalContraction π, LogTerminalModel φ K B := by
  have hcomp : ProjectiveOver (a.f ≫ π) :=
    ⟨IsProjectiveMorphism.comp a.projective.1 hπ.1, by rw [Category.assoc, hπ.2, a.projective.2]⟩
  have hW : InScope p W := ⟨hr.1, by rw [Session4.dimensionOfModification a]; exact hr.2⟩
  obtain ⟨φ, hφ⟩ := smoothEffective hcomp hp hW L G N hs
  exact recoverModel hπ hp hr hf K B h a L G N E P c hs hL hP hc hnum hE hexc φ hφ

/-! ## The relative smooth program

On a quasi-projective base a transverse ample cut may be reduced
with several components. Its common fractional coefficient can
be kept throughout the induction on components outside the floor.
The program below uses no absolute projective embedding of the
resolved variety. -/

/-- Smooth preparation with a reduced, relatively ample transverse cut. -/
def SmoothReducedInput (π : X.S ⟶ U.S) (K B N : Divisor X) : Prop :=
  Dlt K B ∧ (∀ x, SNCAt B x) ∧ 0 ≤ N ∧ NumEq π (K+B) N ∧
    FloorLocus B ⊆ support N ∧ support N ⊆ support B ∧
    ∃ (H G : Divisor X) (γ : ℝ), Ample π H ∧ (∀ P, H P = 0 ∨ H P = 1) ∧
      (∀ P, H P ≠ 0 → G P = 0) ∧ (∀ P, H P ≠ 0 → N P = 0) ∧
      0 < γ ∧ γ < 1/2 ∧ B = G + γ • H ∧
      ∀ T, IsBoundary T → T.support ⊆ G.support → Ample π (K+T+(1/2 : ℝ) • H)

private theorem floorSupportedReduced (K B N : Divisor X) (h : SmoothReducedInput π K B N)
    (hf : support N ⊆ FloorLocus B) :
    ∃ φ : BirationalContraction π, StrictDlt φ K B N := by
  obtain ⟨hdlt,hsnc,hn,hnum,_,_,H,G,γ,hH,hred,hHG,_,hγ,hγ',hBG,hamp⟩ := h
  have hUnit (P : Prime X) (hP : N P ≠ 0) : B P = 1 := by
    have hMem := hf ((mem_support_at_prime N P).mpr hP)
    simp only [FloorLocus,Set.mem_iUnion] at hMem
    obtain ⟨Q,hQ,hPQ⟩ := hMem
    rwa [eq_of_mem_primeLocus hPQ]
  have hGb : IsBoundary G := by
    constructor
    · intro P
      by_cases hP : H P = 0
      · have hb : B P = G P := by simp [hBG,hP]
        change 0 ≤ G P
        rw [← hb]
        exact hdlt.1.1 P
      · simpa [hHG P hP]
    · intro P
      by_cases hP : H P = 0
      · have hb : B P = G P := by simp [hBG,hP]
        rw [← hb]
        exact hdlt.1.2.bound P
      · simp [hHG P hP]
  exact Session4.floorSupportedWithReducedDivisor hp hr hπ (Session4.primeFloorFlipInput hp U)
    K B N H G hdlt hsnc hn hnum hUnit γ hH hred hHG hγ hγ' hBG
    (hamp G hGb (fun _ h => h))

private theorem raiseFloorReduced (K B N : Divisor X)
    (h : SmoothReducedInput π K B N)
    (hf : ¬ support N ⊆ FloorLocus B) :
    ∃ (α δ : ℝ) (C F : Divisor X), 0 < α ∧ 0 < δ ∧ 0 ≤ C ∧ 0 ≤ F ∧
      α • N = C+F ∧ support F ⊆ FloorLocus B ∧ δ • C ≤ Fraction B ∧
      SmoothReducedInput π K (B+C) (N+C) ∧
      ((N+C).support.filter (fun P => (B+C) P < 1)).card <
        (N.support.filter (fun P => B P < 1)).card := by
  obtain ⟨hdlt, hsnc, hn, hnum, hfloor, hsupport, H, G, γ, hH, hred, hHG, hHN, hγ, hγ', hBG, hamp⟩ := h
  have hb0 := hdlt.1.1
  have hb1 := (sncSubLC K B hdlt.1.2.1 hsnc).mp hdlt.1.2
  have hNB (P : Prime X) (hP : N P ≠ 0) : B P ≠ 0 :=
    (mem_support_at_prime B P).mp (hsupport ((mem_support_at_prime N P).mpr hP))
  let J := N.support.filter (fun P => B P < 1)
  have hJ : J.Nonempty := by
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hf
    simp only [support, Set.mem_iUnion] at hx
    obtain ⟨P, hP, hPx⟩ := hx
    refine ⟨P, Finset.mem_filter.mpr ⟨hP, lt_of_le_of_ne (hb1 P) ?_⟩⟩
    intro he
    exact hx' (Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨he, hPx⟩⟩)
  let q (P : Prime X) := (1-B P)/(N P)
  have hNj (P : Prime X) (hP : P ∈ J) : 0 < N P :=
    lt_of_le_of_ne (hn P) (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hP).1).symm
  let α := J.inf' hJ q
  have hα : 0 < α :=
    (Finset.lt_inf'_iff hJ).mpr fun P hP =>
      div_pos (sub_pos.mpr (Finset.mem_filter.mp hP).2) (hNj P hP)
  obtain ⟨P₀, hP₀, hα₀⟩ := Finset.exists_mem_eq_inf' hJ q
  let C := α • N.filter (fun P => B P ≠ 1)
  let F := α • N.filter (fun P => B P = 1)
  have hC (P : Prime X) : C P = if B P = 1 then 0 else α*N P := by
    by_cases h : B P = 1 <;> simp [C, h]
  have hF (P : Prime X) : F P = if B P = 1 then α*N P else 0 := by
    by_cases h : B P = 1 <;> simp [F, h]
  have hc₀ : 0 ≤ C := fun P => by
    rw [hC]; split_ifs <;> first | exact le_rfl | exact mul_nonneg hα.le (hn P)
  have hf₀ : 0 ≤ F := fun P => by
    rw [hF]; split_ifs <;> first | exact le_rfl | exact mul_nonneg hα.le (hn P)
  have hsum : α • N = C+F := by
    ext P
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hC, hF]
    split_ifs <;> simp
  have hB'C (P : Prime X) : (B+C) P ≤ 1 := by
    simp only [Finsupp.add_apply, hC]
    split_ifs with hP
    · simp [hP]
    · by_cases hNP : N P = 0
      · simpa [hNP] using hb1 P
      · have hPJ : P ∈ J :=
          Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hNP, lt_of_le_of_ne (hb1 P) hP⟩
        have hαq : α ≤ q P := Finset.inf'_le q hPJ
        have hm : α * N P ≤ 1-B P := (le_div_iff₀ (hNj P hPJ)).mp hαq
        linarith
  have hunit (P : Prime X) : (B+C) P = 1 → N P ≠ 0 := by
    intro he hNP
    have hcP : C P = 0 := by rw [hC, hNP]; split_ifs <;> simp
    have hbP : B P = 1 := by simpa [hcP] using he
    exact ((mem_support_at_prime N P).mp
      (hfloor (Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨hbP, subset_closure (Set.mem_singleton P.val)⟩⟩))) hNP
  have hcN (P : Prime X) : N P = 0 → C P = 0 := by
    intro hNP
    rw [hC,hNP]
    split_ifs <;> simp
  have hNC₀ : 0 ≤ N+C := add_nonneg hn hc₀
  have hBC₀ : 0 ≤ B+C := add_nonneg hb0 hc₀
  have hNs (P : Prime X) : N P ≠ 0 ↔ (N+C) P ≠ 0 := by
    constructor
    · intro hP hP'
      have h0 : 0 < N P := lt_of_le_of_ne (hn P) hP.symm
      simp only [Finsupp.add_apply] at hP'
      have hcP : 0 ≤ C P := hc₀ P
      linarith
    · intro hP hNP
      exact hP (by simp [hNP, hcN P hNP])
  have hBs (P : Prime X) : B P ≠ 0 ↔ (B+C) P ≠ 0 := by
    constructor
    · intro hP hP'
      have h0 : 0 < B P := lt_of_le_of_ne (hb0 P) hP.symm
      simp only [Finsupp.add_apply] at hP'
      have hcP : 0 ≤ C P := hc₀ P
      linarith
    · intro hP hBP
      exact hP (by simp [hBP, hcN P (not_not.mp (mt (hNB P) (not_not.mpr hBP)))])
  have hC' : RCartier C := realCartier_of_snc_support B C hsnc
    fun P hP => hNB P (fun hNP => hP (hcN P hNP))
  have hSNC x : SNCAt (B+C) x := snc_same_support B (B+C) hBs x (hsnc x)
  have hSub : SubPair K (B+C) := by
    refine ⟨hdlt.1.2.1.1, hdlt.1.2.1.2.1, ?_⟩
    rw [← add_assoc]
    exact Session1.realAdd hdlt.1.2.1.2.2 hC'
  have hdlt' : Dlt K (B+C) :=
    ⟨⟨hBC₀, (sncSubLC K (B+C) hSub hSNC).mpr hB'C⟩, ⊤, fun x _ => hSNC x, by simp⟩
  let I := C.support
  have hposC (P : I) : 0 < C P.val :=
    lt_of_le_of_ne (hc₀ _) (Finsupp.mem_support_iff.mp P.property).symm
  obtain ⟨δ, hδ, hδ'⟩ := ExceptionalSteps.reserve (ι := I) (fun P => B P.val)
    (fun P => C P.val) hposC
  have hδC : δ • C ≤ Fraction B := by
    intro P
    have hfrac₀ : 0 ≤ Fraction B P := by
      rw [Fraction, Finsupp.filter_apply]
      split_ifs <;> first | exact (hb0 P) | exact le_rfl
    by_cases hP : C P = 0
    · simpa [hP] using hfrac₀
    · have hNP : N P ≠ 0 := fun h => hP (hcN P h)
      have hBpos : 0 < B P := lt_of_le_of_ne (hb0 P) (hNB P hNP).symm
      let Q : I := ⟨P, Finsupp.mem_support_iff.mpr hP⟩
      have hQ : δ < B P / C P := hδ' {Q} _ ⟨Q, Set.mem_singleton _, hBpos⟩ <| by
        intro R hR
        rw [Set.mem_singleton_iff] at hR
        subst R
        change B P - (B P / C P)*C P ≤ 0
        rw [div_mul_cancel₀ _ hP, sub_self]
      have hBP : B P ≠ 1 := fun he => hP (by simp [hC, he])
      simpa [Fraction, Finsupp.filter_apply, hBP] using ((lt_div_iff₀ (hposC Q)).mp hQ).le
  refine ⟨α, δ, C, F, hα, hδ, hc₀, hf₀, hsum, ?_, hδC, ?_, ?_⟩
  · simp only [support, Set.iUnion_subset_iff]
    intro P hP x hx
    have hu : B P = 1 := by
      by_contra hu
      exact (Finsupp.mem_support_iff.mp hP) (by simp [hF, hu])
    exact Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨hu, hx⟩⟩
  · refine ⟨hdlt', hSNC, hNC₀, ?_, ?_, ?_, H, G+C, γ, hH, hred, ?_, ?_, hγ, hγ', ?_, ?_⟩
    · have he : K+(B+C)-(N+C) = K+B-N := by abel
      simpa only [NumEq, he] using hnum
    · simp only [FloorLocus, Set.iUnion_subset_iff]
      intro P hP x hx
      exact Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr
        ⟨Finsupp.mem_support_iff.mpr ((hNs P).mp (hunit P hP)), hx⟩⟩
    · simp only [support, Set.iUnion_subset_iff]
      intro P hP x hx
      exact Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr
        ⟨Finsupp.mem_support_iff.mpr ((hBs P).mp (hNB P ((hNs P).mpr
          (Finsupp.mem_support_iff.mp hP)))), hx⟩⟩
    · intro P hP
      simp [hHG P hP,hcN P (hHN P hP)]
    · intro P hP
      simp [hHN P hP,hcN P (hHN P hP)]
    · rw [hBG]
      abel
    · intro T hT hTs
      apply hamp T hT
      intro P hPin
      have hP := hTs hPin
      have hP₀ : H P = 0 := by
        by_contra hh
        exact (Finsupp.mem_support_iff.mp hP) (by simp [hHG P hh,hcN P (hHN P hh)])
      apply Finsupp.mem_support_iff.mpr
      intro hgP
      have hbP : B P = 0 := by simp [hBG,hgP,hP₀]
      exact (Finsupp.mem_support_iff.mp hP)
        (by simp [hgP,hcN P (not_not.mp (mt (hNB P) (not_not.mpr hbP)))])
  · apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro P hP
      obtain ⟨hPN, hPB⟩ := Finset.mem_filter.mp hP
      have hold : B P < 1 :=
        lt_of_le_of_lt (le_add_of_nonneg_right (hc₀ P))
          (by simpa only [Finsupp.add_apply] using hPB)
      exact Finset.mem_filter.mpr
        ⟨Finsupp.mem_support_iff.mpr ((hNs P).mpr (Finsupp.mem_support_iff.mp hPN)), hold⟩
    · intro he
      have hP₀' := Finset.mem_filter.mp (show P₀ ∈ (N+C).support.filter
        (fun P => (B+C) P < 1) from he.symm ▸ hP₀)
      have hB₀ := (Finset.mem_filter.mp hP₀).2
      have hmul : α * N P₀ = 1 - B P₀ :=
        (eq_div_iff (hNj P₀ hP₀).ne').mp hα₀
      simp only [Finsupp.add_apply, hC, ite_eq_right hB₀.ne, hmul] at hP₀'
      linarith [hP₀'.2]

theorem smoothEffectiveReduced (K B N : Divisor X) (h : SmoothReducedInput π K B N) :
    ∃ φ : BirationalContraction π, StrictDlt φ K B N := by
  have build (n : ℕ) (B N : Divisor X) (h : SmoothReducedInput π K B N)
      (hn : (N.support.filter (fun P => B P < 1)).card = n) :
      ∃ φ : BirationalContraction π, StrictDlt φ K B N := by
    induction n using Nat.strong_induction_on generalizing B N with
    | ind n ih =>
      by_cases hs : support N ⊆ FloorLocus B
      · exact floorSupportedReduced hπ hp hr K B N h hs
      obtain ⟨α, δ, C, F, hα, hδ, hC, hF, heq, hFl, hres, hu, hlt⟩ :=
        raiseFloorReduced hπ hp hr K B N h hs
      rw [hn] at hlt
      obtain ⟨φ, hφ⟩ := ih _ hlt (B+C) (N+C) hu rfl
      obtain ⟨hdlt,hsnc,hN,hNum,_,_,A,G,γ,hA,hred,hHG,hHN,hγ,hγ',hBG,hAmp⟩ := h
      have hOrig := hdlt.1.2.1
      have hx := hOrig.1
      have hreal := Dilution.realCartierOnRegular hx (fun x => (hsnc x).1)
      have hFac : QFactorial X := fun D hD => Session4.rationalCartierOfReal (hreal D) <| by
        intro P
        obtain ⟨m,hm⟩ := hD P
        exact ⟨m,by exact_mod_cast hm⟩
      let start : Stage U := ⟨X,π,hπ,hFac,K,B,C,hdlt⟩
      have hRel : NumEq π (α • start.D) (start.C+F) :=
        Session4.numericalRelationOfRaise hx hFac α hNum heq
      have hFloor (P : Prime X) (hP : F P ≠ 0) : B P = 1 := by
        have hMem := hFl ((mem_support_at_prime F P).mpr hP)
        simp only [FloorLocus,Set.mem_iUnion] at hMem
        obtain ⟨Q,hQ,hPQ⟩ := hMem
        rwa [eq_of_mem_primeLocus hPQ]
      have hDlt₁ : Dlt K (B+C) := hu.1
      have hDlt (t : ℝ) (ht : t ∈ Set.Icc 0 1) : Dlt K (B+t • C) :=
        Directed.dlt_lower hDlt₁ (hreal _) (add_nonneg hdlt.1.1 (smul_nonneg ht.1 hC))
          (add_le_add_right (by simpa only [one_smul] using smul_le_smul_of_nonneg_right ht.2 hC) B)
      have hCoeff (t : ℝ) (ht : t ∈ Set.Ico 0 1) (P : Prime X) (hP : C P ≠ 0) :
          0 < (B+t • C) P ∧ (B+t • C) P < 1 := by
        have hCpos := (hC P).lt_of_ne hP.symm
        have hFrac : 0 < Fraction B P := (mul_pos hδ hCpos).trans_le (hres P)
        have hBpos : 0 < B P := by
          rw [Fraction,Finsupp.filter_apply] at hFrac
          split_ifs at hFrac <;> linarith
        have hTop := hDlt₁.1.2.bound P
        simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hTop ⊢
        exact ⟨hBpos.trans_le (le_add_of_nonneg_right (mul_nonneg ht.1 hCpos.le)),
          (add_lt_add_right (mul_lt_mul_of_pos_right ht.2 hCpos) _).trans_le (by simpa using hTop)⟩
      have hCA (P : Prime X) (hP : A P ≠ 0) : C P = 0 := by
        have h := congrArg (fun D : Divisor X => D P) heq
        simp only [Finsupp.smul_apply,smul_eq_mul,hHN P hP,mul_zero,Finsupp.add_apply] at h
        have hC₀ : 0 ≤ C P := hC P
        have hF₀ : 0 ≤ F P := hF P
        linarith only [h,hC₀,hF₀]
      obtain ⟨q,hq,hqγ⟩ := exists_rat_btwn hγ
      let H := (q:ℝ) • A
      have hA₀ : 0 ≤ A := fun P => by rcases hred P with hp|hp <;> simp [hp]
      have hH₀ : 0 ≤ H := smul_nonneg hq.le hA₀
      have hHq : QCartier H := Session4.rationalCartierOfReal (hreal H) (fun P => by
        rcases hred P with hp|hp
        · exact ⟨0,by simp [H,hp]⟩
        · exact ⟨q,by simp [H,hp]⟩)
      have hHa : Ample π H := Session4.ampleScale hA hq
      have hHF (t : ℝ) (ht : t ∈ Set.Icc 0 1) : H ≤ Fraction (B+t • C) := by
        intro P
        have hEff : 0 ≤ B+t • C := (hDlt t ht).1.1
        rcases hred P with hp|hp
        · have hFrac : 0 ≤ Fraction (B+t • C) P := by
            rw [Fraction,Finsupp.filter_apply]
            split_ifs <;> first | exact hEff P | exact le_rfl
          simpa [H,hp] using hFrac
        · have hP : A P ≠ 0 := hp.trans_ne one_ne_zero
          have he : (B+t • C) P = γ := by
            simp [hBG,hHG P hP,hp,hCA P hP]
          have hγ₁ : γ ≠ 1 := by linarith only [hγ']
          rw [Fraction,Finsupp.filter_apply,he,ite_eq_left hγ₁]
          simpa [H,hp] using hqγ.le
      obtain ⟨hFac',L,D,hDlt',hL,hD,hNef,hNeg,hLoss⟩ := hφ
      have hLoss₀ (E : Prime φ.W) (P : Prime X) (hP : φ.a.f E.val = P.val)
          (hE : Exceptional φ.b E) : 0 < N P := by
        have hpos := hLoss E P hP hE
        by_contra! hzero
        have hNP : N P = 0 := hzero.antisymm (hN P)
        have h := congrArg (fun D : Divisor X => D P) heq
        simp only [Finsupp.smul_apply,smul_eq_mul,hNP,mul_zero,Finsupp.add_apply] at h hpos
        have hF₀ : 0 ≤ F P := hF P
        linarith only [h,hpos,hF₀]
      let initial : Session4.RaisedModel start N :=
        ⟨1,zero_le_one,le_rfl,φ,hFac',L,D,hDlt',hL,
          by simpa only [one_smul] using hD,hNef,
          by simpa only [Stage.D,one_smul,add_assoc] using hNeg,hLoss₀⟩
      exact Session4.finishRaisedModels hp (start := start) hr N F H α hα hN hNum hF hRel hFloor hC
        ⟨δ,hδ,hres⟩ hH₀ hHq hHa
        (fun t ht => by change H ≤ Fraction (B+t • C); exact hHF t ht)
        (fun t ht => by change Dlt K (B+t • C); exact hDlt t ht)
        (fun t ht P hP => by
          change C P ≠ 0 at hP
          change 0 < (B+t • C) P ∧ (B+t • C) P < 1
          exact hCoeff t ht P hP)
        (Session4.primeFloorFlipInput hp U) initial
  exact build _ B N h rfl

/-- Prepare the relative smooth program once the common transverse
Bertini cut is available for the chosen relative Cartier polarization. -/
private theorem prepareSmoothWithReducedCut (hf : QFactorial X)
    (K B : Divisor X) (h : KltPair K B) (hb : Big π B) (he : EffectiveClass π (K+B))
    (cut : ∀ (W : Variety k) (a : Modification W X) (hw : IsNormal W.S)
      (T : Closeds W.S), (∀ x, StrictAt W.S T x) → ∀ (G A : Divisor W),
      support G ⊆ T → AmpleCartier (a.f ≫ π) A →
      ∀ n₀ : ℕ, ∃ (m : ℕ) (H : Divisor W), n₀ ≤ m ∧
        (∀ P, H P = 0 ∨ H P = 1) ∧ (∀ P, H P ≠ 0 → G P = 0) ∧
        (∀ x, SNCAt (G+H) x) ∧ NumEq (a.f ≫ π) H (m • A)) :
    ∃ (W : Variety k) (a : Modification W X) (L G N E P : Divisor W) (c : ℝ),
      SmoothReducedInput (a.f ≫ π) L G N ∧ KltPair L G ∧ PushesTo a L K ∧
      PullsTo a (K+B) P ∧ 0 < c ∧ NumEq (a.f ≫ π) (L+G) (c • (P+E)) ∧
      0 ≤ E ∧ ∀ Q, 0 < E Q ↔ Exceptional a Q := by
  obtain ⟨M, hM, hMr, hMnum⟩ := he
  obtain ⟨A, hA, hAle⟩ := hb
  let G := B-A
  have hG : 0 ≤ G := sub_nonneg.mpr hAle
  let Z : Closeds X.S :=
    ⟨support B ∪ support G ∪ support M, ((Session4.supportClosed B).union
      (Session4.supportClosed G)).union (Session4.supportClosed M)⟩
  have hZ : Z ≠ ⊤ := by
    intro ht
    have hmem : genericPoint X.S ∈ Z := by rw [ht]; trivial
    change genericPoint X.S ∈ support B ∪ support G ∪ support M at hmem
    rcases hmem with (hB | hG') | hM'
    · exact Session4.genericNotMemSupport B hB
    · exact Session4.genericNotMemSupport G hG'
    · exact Session4.genericNotMemSupport M hM'
  let marks : Markings X :=
    ⟨{Z}, fun T hT => (Finset.mem_singleton.mp hT).symm ▸ hZ, ∅, by simp, ∅, ∅, by simp⟩
  letI : Fact p.Prime := ⟨hp⟩
  have hFrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  obtain ⟨W, a, _, hw, _, _, _, ⟨T, hT, hTex, hStrict⟩, ⟨J, hJ, hJe, hJa, hJSupp⟩⟩ :=
    simultaneousResolution hFrob h.1.1 marks ⊥ (by simp [Markings.GoodOn, marks])
  obtain ⟨L, ⟨hL, hLpush⟩, _⟩ := canonicalLift a h.1.1 hw K h.1.2.1
  obtain ⟨P, hP, hPr, _⟩ := pullbackExists h.1.1 hw a (K+B) h.1.2.2
  obtain ⟨M', hM', hM'r, hM'p⟩ := pullbackExists h.1.1 hw a M hMr
  have hM'e := effectivePullback a h.1.1 hw M M' hMr hM hM'
  have hM'num : NumEq (a.f ≫ π) P M' :=
    ⟨Session1.realSub hPr hM'r, fun C hC =>
      Session4.degreePullOfVertical a h.1.1 hw hMnum.1 (Session4.pullsSub a hP hM')
        (· = 0) rfl hMnum.2 C hC⟩
  have hMZ : marks.closedUnion = Z := by simp [marks, Markings.closedUnion]
  have hBT (x : W.S) (hx : a.f x ∈ support B) : x ∈ T := by
    apply hT
    rw [hMZ]
    exact Or.inl (Or.inl hx)
  obtain ⟨G₀, E, hKlt₀, hSNC₀, hAdj, hG₀p, hE, hEpos⟩ :=
    Session4.adjustedKltBoundary a hw h hL hLpush hP hJSupp T hBT hTex hStrict
  let N₀ : Divisor W := M'+E
  have hN₀ : 0 ≤ N₀ := add_nonneg hM'e hE
  have hN₀num : NumEq (a.f ≫ π) (L+G₀) N₀ := by
    rw [hAdj]
    simpa only [N₀, NumEq, add_sub_add_right_eq_sub] using hM'num
  have hN₀p : PushesTo a N₀ M := by
    intro Q F hF
    have hEx : ¬ Exceptional a F := by simp [Exceptional, hF, Q.property]
    have hEz : E F = 0 := (le_of_not_gt fun hh => hEx ((hEpos F).mp hh)).antisymm (hE F)
    simp [N₀, hM'p Q F hF, hEz]
  have hMT (x : W.S) (hx : a.f x ∈ support M) : x ∈ T := by
    apply hT
    rw [hMZ]
    exact Or.inr hx
  have hG₀sub := Session4.resolvedSupportOfPush a hG₀p T hBT hTex
  have hN₀sub := Session4.resolvedSupportOfPush a hN₀p T hMT hTex
  have hN₀rc := Dilution.realCartierOnRegular hw (fun x => (hSNC₀ x).1) N₀
  obtain ⟨ε, hε, hKlt₀'⟩ := kltSmallAddition hp L G₀ N₀ hKlt₀ hN₀rc hN₀
  let σ := ε/2
  have hσ : 0 < σ := half_pos hε
  let G₁ := G₀+σ • N₀
  have hKlt₁ : KltPair L G₁ := hKlt₀' σ hσ.le (half_le_self hε.le)
  have hSNC₁ (x : W.S) : SNCAt G₁ x :=
    Session4.sncAtOfStrictAt hw T G₁
      ((Session4.supportAddSmulSubset G₀ N₀ σ).trans (Set.union_subset hG₀sub hN₀sub))
      x (hStrict x)
  let N₁ := (1+σ) • N₀
  have hN₁ : 0 ≤ N₁ := smul_nonneg (add_pos one_pos hσ).le hN₀
  have hN₁sub : support N₁ ⊆ support G₁ := by
    simp only [support, Set.iUnion_subset_iff]
    intro Q hQ y hy
    have hne : N₀ Q ≠ 0 := by
      intro hz
      exact (Finsupp.mem_support_iff.mp hQ) (by simp [N₁, hz])
    have hp : 0 < N₀ Q := (hN₀ Q).lt_of_ne (Ne.symm hne)
    have hG₁ : 0 < G₁ Q := by
      change 0 < (G₀+σ • N₀) Q
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (hKlt₀.2.1 Q) (mul_pos hσ hp)
    exact Set.mem_iUnion.mpr
      ⟨Q, Set.mem_iUnion.mpr ⟨Finsupp.mem_support_iff.mpr hG₁.ne', hy⟩⟩
  have hN₁num : NumEq (a.f ≫ π) (L+G₁) N₁ := by
    have heq : L+G₁-N₁ = L+G₀-N₀ := by
      simp only [G₁, N₁, add_smul, one_smul]
      abel
    simpa only [NumEq, heq] using hN₀num
  have hScaled : NumEq (a.f ≫ π) (L+G₁) ((1+σ) • (P+E)) := by
    have hnumPE : NumEq (a.f ≫ π) (P+E) N₀ := hAdj ▸ hN₀num
    have heq : L+G₁-(1+σ) • (P+E) = σ • (-(P+E-N₀)) := by
      rw [show L+G₁ = (L+G₀)+σ • N₀ by dsimp [G₁]; abel, hAdj,
        add_smul, one_smul, neg_sub, smul_sub]
      abel
    have hr : RCartier (-(P+E-N₀)) := by
      simpa only [neg_one_smul] using Session1.realSmul hnumPE.1 (-1)
    rw [NumEq, heq]
    exact ⟨Session1.realSmul hr _, fun C hC => by
      rw [Session1.degree_smul hw C hr, Session4.degreeNeg hw C hnumPE.1,
        hnumPE.2 C hC, neg_zero, mul_zero]⟩
  let q := a.f ≫ π
  have hq : ProjectiveOver q :=
    ⟨IsProjectiveMorphism.comp a.projective.1 hπ.1,by rw [Category.assoc,hπ.2,a.projective.2]⟩
  have hReal := Dilution.realCartierOnRegular hw (fun x => (hSNC₁ x).1)
  have hFac : QFactorial W := fun D hD => Session4.rationalCartierOfReal (hReal D) <| by
    intro Q
    obtain ⟨m,hm⟩ := hD Q
    exact ⟨m,by exact_mod_cast hm⟩
  have hAr := Session1.ampleReal hA
  obtain ⟨A',hAP,hAPr,hAPush⟩ := pullbackExists h.1.1 hw a A hAr
  obtain ⟨t,ht,hVample⟩ := Graphs.composite_ample hw h.1.1 hq hJa hA
    (Session4.restrictsOfPull a h.1.1 hw hAr hAP) hAPr
  let V := -J+t • A'
  have hVpush : PushesTo a V (t • A) := by
    intro D Q hQ
    have hEx : ¬ Exceptional a Q := by simp [Exceptional,hQ,D.property]
    have hz : J Q = 0 := by
      by_contra he
      exact hEx ((hJSupp Q).mp he)
    simp [V,hz,hAPush D Q hQ]
  have hAsub : support (t • A) ⊆ support B ∪ support G := by
    simp only [support,Set.iUnion_subset_iff]
    intro Q hQ x hx
    have hAn : A Q ≠ 0 := by
      intro hz
      exact Finsupp.mem_support_iff.mp hQ (by simp [hz])
    by_cases hbQ : B Q = 0
    · have hGQ : G Q ≠ 0 := by simpa [G,hbQ] using hAn
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨Q,Finsupp.mem_support_iff.mpr hGQ,hx⟩)
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨Q,Finsupp.mem_support_iff.mpr hbQ,hx⟩)
  have hVT : support V ⊆ T := by
    refine Session4.resolvedSupportOfPush a hVpush T ?_ hTex
    intro x hx
    apply hT
    rw [hMZ]
    exact Or.inl (hAsub hx)
  have hVpos (Q : Prime W) (hQ : 0 < V Q) : 0 < G₁ Q := by
    by_cases hEx : Exceptional a Q
    · have hN : 0 < N₀ Q := add_pos_of_nonneg_of_pos (hM'e Q) ((hEpos Q).mpr hEx)
      simpa [G₁,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] using
        add_pos_of_nonneg_of_pos (hKlt₀.2.1 Q) (mul_pos hσ hN)
    · have hAPos : 0 < A' Q := by
        by_contra! hNo
        have hh : V Q ≤ 0 := by
          simpa [V,Finsupp.add_apply,Finsupp.neg_apply,Finsupp.smul_apply,smul_eq_mul] using
            add_nonpos (neg_nonpos.mpr (hJe Q)) (mul_nonpos_of_nonneg_of_nonpos ht.le hNo)
        exact hQ.not_ge hh
      let S : Prime X := ⟨a.f Q.val,by simpa [Exceptional] using hEx⟩
      have hbQ : A' Q ≤ G₀ Q := by
        rw [hAPush S Q rfl,hG₀p S Q rfl]
        exact hAle S
      simpa [G₁,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] using
        (hAPos.trans_le hbQ).trans_le (le_add_of_nonneg_right (mul_nonneg hσ.le (hN₀ Q)))
  obtain ⟨D,hDr,hDa,hSign⟩ := Session4.rationalAmpleSameSigns hq hw hFac V hVample
  obtain ⟨j,hj,hDj⟩ := Session3.Models.ampleMultiple hDr hDa
  let H := j • D
  have hH : Ample q H := Session1.ampleOfCartier hDj
  have hHpos (Q : Prime W) (hQ : 0 < H Q) : 0 < G₁ Q := by
    apply hVpos Q
    apply (hSign Q).2.mp
    have he : H Q = (j : ℝ) * D Q := by simp [H,Finsupp.smul_apply,nsmul_eq_mul]
    rw [he] at hQ
    by_contra! hh
    exact hQ.not_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hh)
  have hHT : support H ⊆ T := by
    apply Set.Subset.trans _ hVT
    simp only [support,Set.iUnion_subset_iff]
    intro Q hQ x hx
    have hvn : V Q ≠ 0 := by
      intro he
      have hD₀ := (hSign Q).1.mpr he
      exact Finsupp.mem_support_iff.mp hQ (by simp [H,hD₀])
    exact Set.mem_iUnion₂.mpr ⟨Q,Finsupp.mem_support_iff.mpr hvn,hx⟩
  have hG₁T : support G₁ ⊆ T :=
    (Session4.supportAddSmulSubset G₀ N₀ σ).trans (Set.union_subset hG₀sub hN₀sub)
  have hNF (Q : Prime W) (hQ : N₁ Q ≠ 0) : 0 < G₁ Q := by
    have hNZ : N₀ Q ≠ 0 := fun he => hQ (by simp [N₁,he])
    simpa [G₁,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] using
      add_pos_of_nonneg_of_pos (hKlt₀.2.1 Q) (mul_pos hσ ((hN₀ Q).lt_of_ne hNZ.symm))
  have hLt {D : Divisor W} (hk : KltPair L D) (hs : ∀ x, SNCAt D x) (Q : Prime W) : D Q < 1 := by
    obtain ⟨E,hE,_,hEPush⟩ := pullbackExists hw hw (Modification.identity W) _ hk.1.2.2
    rw [show E = L+D from Finsupp.ext fun P => hEPush P P rfl] at hE
    exact (kltOnResolution _ _ hk.1 _ hw L D hL
      (fun _ _ h => congrArg L (Subtype.ext h)) hE hs).mp hk.2.2 Q
  obtain ⟨B',G',H',γ,hKlt,hSNC,hNum,hNS,hAmp,hRed,hSep,hSepN,hγ,hγ',hEq,hBound⟩ :=
    Session4.smoothPreparedByCut hq hw hFac L G₁ N₁ H hL hKlt₁.2.1 (hLt hKlt₁ hSNC₁)
      hN₁ hNF hN₁num hH hHpos (fun G t ht hEq n₀ => by
        refine cut W a hw T hStrict G H ?_ hDj n₀
        rw [hEq,sub_eq_add_neg,← neg_smul]
        exact (Session4.supportAddSmulSubset G₁ H (-t)).trans (Set.union_subset hG₁T hHT))
  have hDegree (D₁ D₂ : Divisor W) (hh : NumEq q D₁ D₂) (C : Curve W) (hC : C.Vertical q) :
      degree C D₁ = degree C D₂ :=
    Session1.degree_eq hw (hReal D₁) (hReal D₂) hh hC
  have hScaled' : NumEq q (L+B') ((1+σ) • (P+E)) := by
    refine ⟨hReal _,fun C hC => ?_⟩
    rw [Session4.degreeSub hw C (hReal (L+B')) (hReal _),
      hDegree _ _ hNum C hC,← hDegree _ _ hN₁num C hC,
      hDegree _ _ hScaled C hC,sub_self]
  have hNoFloor (x : W.S) (hx : x ∈ FloorLocus B') : False := by
    obtain ⟨Q,hQ,_⟩ := Set.mem_iUnion₂.mp hx
    exact (hLt hKlt hSNC Q).ne hQ
  exact ⟨W,a,L,B',N₁,E,P,1+σ,
    ⟨⟨Session4.lcOfKlt hKlt,⊤,fun x _ => hSNC x,by intros; trivial⟩,
      hSNC,hN₁,hNum,fun x hx => (hNoFloor x hx).elim,hNS,H',G',γ,
      hAmp,hRed,hSep,hSepN,hγ,hγ',hEq,hBound⟩,hKlt,hLpush,hP,
    add_pos one_pos hσ,hScaled',hE,hEpos⟩

-- @proof eff:prepare | 9265 | research
/-- Resolve the klt pair and take a transverse relatively ample cut.
The adjoint becomes a positive multiple of the pullback plus an error
positive exactly on the exceptional primes. -/
theorem prepareSmooth (hf : QFactorial X)
    (K B : Divisor X) (h : KltPair K B) (hb : Big π B) (he : EffectiveClass π (K+B)) :
    ∃ (W : Variety k) (a : Modification W X) (L G N E P : Divisor W) (c : ℝ),
      SmoothReducedInput (a.f ≫ π) L G N ∧ KltPair L G ∧ PushesTo a L K ∧
      PullsTo a (K+B) P ∧ 0 < c ∧ NumEq (a.f ≫ π) (L+G) (c • (P+E)) ∧
      0 ≤ E ∧ ∀ Q, 0 < E Q ↔ Exceptional a Q := by
  refine prepareSmoothWithReducedCut hπ hp hr hf K B h hb he ?_
  intro W a hw T hStrict G A hGT hA n₀
  have hq : ProjectiveOver (a.f ≫ π) :=
    ⟨IsProjectiveMorphism.comp a.projective.1 hπ.1,
      by rw [Category.assoc,hπ.2,a.projective.2]⟩
  exact Session4.relativeCrossingCut _ hq hw G A
    (fun x => Session4.sncAtOfStrictAt hw T G hGT x (hStrict x)) hA n₀

-- @proof eff:theorem | 8909 | research
/-- A Q-factorial klt pair with big boundary and effective numerical adjoint
class has a strict log terminal model over the base. -/
theorem effectiveModel (hf : QFactorial X) (K B : Divisor X)
    (h : KltPair K B) (hb : Big π B) (he : EffectiveClass π (K+B)) :
    ∃ φ : BirationalContraction π, LogTerminalModel φ K B := by
  by_cases hd : 2 ≤ topologicalKrullDim X.S
  · by_cases hn : Nef π (K+B)
    · exact identityLogTerminal hπ hf K B h hn
    · obtain ⟨W,a,L,G,N,E,P,c,hs,_,hL,hP,hc,hNum,hE,hExc⟩ :=
        prepareSmooth hπ hp hr hf K B h hb he
      have hq : ProjectiveOver (a.f ≫ π) :=
        ⟨IsProjectiveMorphism.comp a.projective.1 hπ.1,
          by rw [Category.assoc,hπ.2,a.projective.2]⟩
      have hW : InScope p W :=
        ⟨hr.1,by rw [Session4.dimensionOfModification a]; exact hr.2⟩
      obtain ⟨φ,hφ⟩ := smoothEffectiveReduced hq hp hW L G N hs
      exact recoverModelOfDlt hπ hp hr hf K B h a L G N E P c hs.1 hL hP hc hNum hE hExc φ hφ
  · have hnonempty : Nonempty (IrreducibleCloseds X.S) := ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ X.S, isClosed_univ⟩⟩
    obtain ⟨q, hq⟩ := WithBot.ne_bot_iff_exists.mp (Order.krullDim_ne_bot_iff.mpr hnonempty)
    change (q : WithBot ℕ∞) = topologicalKrullDim X.S at hq
    have hq' : q < 2 := by
      rw [← hq] at hd
      exact WithBot.coe_lt_coe.mp (lt_of_not_ge hd)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hq'.ne_top
    have hd' : topologicalKrullDim X.S = n := by exact_mod_cast hq.symm.trans (congrArg WithBot.some hn.symm)
    have hn' : n ≤ 1 := by
      rw [← hn] at hq'
      exact Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp hq')
    have hD := h.1.2.2
    obtain ⟨M, hm, hm', hnum⟩ := he
    have hαnum {α : CurveClass X} (hα : α ∈ Cone π) : α (K+B) = α M :=
      Session1.cone_eq hD hm' (fun C hC => Session1.degree_eq h.1.1 hD hm' hnum hC) hα
    have hno (α : CurveClass X) (hα : Extremal π α) : 0 ≤ α (K+B) := by
      by_contra! hneg
      have hmneg : α M < 0 := hαnum hα.1 ▸ hneg
      obtain ⟨C, _, _, _, hpos, hle⟩ :=
        (realLength hp hr hπ hd' K B (Session4.lcOfKlt h) α hα hneg).2 ⟨M, hm, hm', hmneg⟩
      have hzero : n-1 = 0 := Nat.sub_eq_zero_of_le hn'
      rw [hzero] at hle
      norm_num at hle
      exact (not_lt_of_ge hle (neg_pos.mp hpos))
    have hnef : Nef π (K+B) := by
      refine (nefCurveCriterion π hπ h.1.1 _ hD).mpr ?_
      obtain ⟨S, _, hS, _, hdecomp⟩ := coneDecomposition hp hr hπ hd' K B (Session4.lcOfKlt h)
      have hS' : ∀ C, C ∉ S := by
        intro C hCS
        obtain ⟨⟨_, he⟩, _, hp, _⟩ := hS C hCS
        have he' := hno C.cls he
        simp [Curve.cls, hD] at he'
        linarith
      intro C hc
      obtain ⟨β, _, hβ, r, F, t, hF, ht⟩ := hdecomp C.cls (Session1.curve_mem hc)
      have hr0 : r = 0 := by
        by_contra hne
        let j : Fin r := ⟨0, Nat.pos_of_ne_zero hne⟩
        exact hS' (F j) (hF j).1
      subst r
      have hEq : C.cls = β := by simpa using ht
      rw [← hEq] at hβ
      simpa [Curve.cls, hD] using hβ
    exact identityLogTerminal hπ hf K B h hnef

-- @proof eff:good | 9343 | hard
/-- Once relative base point freeness holds, every strict model of a klt
pair with big boundary is good, including for real coefficients. -/
theorem effectiveGood (K B : Divisor X) (h : KltPair K B) (hb : Big π B)
    (n : ℕ) (hd : topologicalKrullDim X.S = n) (hfree : FreedomIn k n false)
    (φ : BirationalContraction π) (hm : LogTerminalModel φ K B) : GoodModel φ K B := by
  obtain ⟨hfac, L, G, hL, htL, htG, hG, hk, hneg, hn⟩ := hm
  have hkg : KltPair L G := ⟨⟨φ.normal, hL, hn.1⟩, hG, hk⟩
  have hbig := bigTransform hπ h.1.1 φ B G hb htG
  have hdim : topologicalKrullDim φ.Y.S = n :=
    (Session4.dimensionOfModification φ.b).symm.trans ((Session4.dimensionOfModification φ.a).trans hd)
  have hr' : InScope p φ.Y := ⟨hr.1, by rw [hdim, ← hd]; exact hr.2⟩
  have hlen : LengthIn k n := by
    intro T V f hj hπ' hq K' B' hpair α he hneg
    have hT : InScope p T := ⟨hr.1, by rw [hπ', ← hd]; exact hr.2⟩
    obtain ⟨C, hv, hrat, hOn, hlt, hle⟩ :=
      (realLength hp hT hj hπ' K' B' (Session4.lcOfKlt hpair) α he hneg).1
    exact ⟨C, hv, hOn, hlt, hle⟩
  obtain ⟨r, w, A, B', heq, hA⟩ :=
    nefVertices n hdim φ.projective hp hr'.inRange hlen hfac L G hkg hbig hn
  refine ⟨⟨hfac, L, G, hL, htL, htG, hG, hk, hneg, hn⟩, L+G, ?_, r+1, w, A, ?_, heq⟩
  · intro E P Q hp hq
    simp only [Finsupp.add_apply, htL E P Q hp hq, htG E P Q hp hq]
  · intro i
    obtain ⟨hw, hk', hr', hq, hn', ha, _⟩ := hA i
    exact ⟨hw, hfree φ.ρ φ.projective hdim hfac L (B' i) (A i) hk' hr' hq hn'
      (fun h => Bool.noConfusion h) ha⟩

end BCHM
end
end
