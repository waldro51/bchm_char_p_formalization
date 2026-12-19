module

public import BCHM.Types.Nonvanishing
import BCHM.Session5.DesTwist
import BCHM.Session5.DesTrace
import BCHM.Session5.DesSplitting
import BCHM.Session5.DesMargin
import BCHM.Session5.DesParts
import BCHM.Session5.DesGenerator
import BCHM.Session5.DesSource
import Mathlib.Tactic.Abel
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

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

/-- A rational divisor has a finite list of rational decompositions into a
free part and an effective Cartier remainder, with prescribed real barycentre. -/
def FreeSplitting (π : W.S ⟶ U.S) (D E : Divisor W) (m : ℕ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℝ) (R : Fin n → Divisor W), 0 < m ∧
    ∑ i, c i = 1 ∧ (∀ i, 0 ≤ c i ∧ 0 ≤ R i ∧ Cartier (R i) ∧ Generated π (m • D - R i)) ∧
    m • E = ∑ i, c i • R i

private lemma weightHead {n : ℕ} (d : ℕ) (a : Fin (n+1) → ℕ) :
    ∑ i, a i * (d+2)^(n+1-1-i.val) =
      a 0 * (d+2)^n + ∑ i : Fin n, a i.succ * (d+2)^(n-1-i.val) := by
  rw [Fin.sum_univ_succ]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun e => a i.succ * (d+2)^e)
        (show n+1-1-i.succ.val = n-1-i.val by simp only [Fin.val_succ]; omega)

private lemma weightBound {n : ℕ} (d : ℕ) (a : Fin n → ℕ) (ha : ∀ i, a i ≤ d) :
    ∑ i, a i * (d+2)^(n-1-i.val) < (d+2)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [weightHead, pow_succ']
    calc
      _ < a 0 * (d+2)^n + (d+2)^n :=
        Nat.add_lt_add_left (ih (fun i => a i.succ) fun i => ha i.succ) _
      _ = (a 0 + 1) * (d+2)^n := (Nat.succ_mul _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.le_succ_of_le (ha 0)))

-- @supports grob:polar
-- @proof grob:weights | 11566 | standard
/-- For monomials with bounded exponents, comparison at the first differing
exponent agrees with comparison of weighted degrees using descending powers. -/
theorem lexWeights {n : ℕ} (d : ℕ) (a b : Fin n → ℕ)
    (ha : ∀ i, a i ≤ d) (hb : ∀ i, b i ≤ d) (j : Fin n)
    (he : ∀ i < j, a i = b i) (hlt : a j < b j) :
    ∑ i, a i * (d+2)^(n-1-i.val) < ∑ i, b i * (d+2)^(n-1-i.val) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [weightHead, weightHead]
    cases j using Fin.cases with
    | zero =>
      calc
        _ < a 0 * (d+2)^n + (d+2)^n :=
          Nat.add_lt_add_left (weightBound d (fun i : Fin n => a i.succ) fun i => ha i.succ) _
        _ = (a 0 + 1) * (d+2)^n := (Nat.succ_mul _ _).symm
        _ ≤ b 0 * (d+2)^n := Nat.mul_le_mul_right _ hlt
        _ ≤ _ := Nat.le_add_right _ _
    | succ j =>
      rw [he 0 (Fin.succ_pos j)]
      exact Nat.add_lt_add_left
        (ih (fun i => a i.succ) (fun i => b i.succ)
          (fun i => ha i.succ) (fun i => hb i.succ) j
          (fun i hi => he i.succ (Fin.succ_lt_succ_iff.mpr hi)) hlt) _

private lemma sectionTest (D : Divisor V) (m : ℕ) (s : V.F) (hs : s ≠ 0) :
    IsSection D ⊤ m s ↔ ∀ P, -((ord P s : ℤ) : ℝ) ≤ m * D P := by
  simp only [IsSection, hs, false_or, Opens.mem_top, forall_const,
    ← neg_le_iff_add_nonneg', Int.le_floor, Int.cast_neg]

-- @supports nv:lem:grob
-- @proof grob:polar | 11573 | standard
/-- A sum of products of at most a times d coefficients has poles bounded by
d times G if G dominates a times each individual pole divisor. -/
theorem monomialPoles (hv : IsNormal V.S) (a d : ℕ) (ha : 0 < a) (G : Divisor V)
    (hg : 0 ≤ G) (hc : Cartier G) (S : Set V.F)
    (h : ∀ z ∈ S, IsSection G ⊤ 1 (z^a)) (r : ℕ) (l : Fin r → ℕ)
    (hl : ∀ i, l i ≤ a*d) (c : ∀ i, Fin (l i) → V.F) (hs : ∀ i j, c i j ∈ S) :
    IsSection G ⊤ d (∑ i, ∏ j, c i j) := by
  let u (i : Fin r) := ∏ j, c i j
  by_cases hz : ∑ i, u i = 0
  · exact Or.inl hz
  apply (sectionTest G d _ hz).mpr
  intro P
  have := primeStalkDVR hv P
  have hG : 0 ≤ G P := hg P
  have hbound (i : Fin r) : -((ord P (u i) : ℤ) : ℝ) ≤ d * G P := by
    by_cases hi : u i = 0
    · simp only [hi, ord, Scheme.ord_zero, Pi.zero_apply, Int.cast_zero, neg_zero]
      exact mul_nonneg (Nat.cast_nonneg d) hG
    have hn := Finset.prod_ne_zero_iff.mp (show ∏ j, c i j ≠ 0 from hi)
    have hc' (j : Fin (l i)) :
        (a : ℝ) * -((ord P (c i j) : ℤ) : ℝ) ≤ G P := by
      have ht := (sectionTest G 1 _ (pow_ne_zero a (hn j (Finset.mem_univ j)))).mp
        (h _ (hs i j)) P
      simpa [ord, Scheme.ord_pow] using ht
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < a by exact_mod_cast ha)
    calc
      _ = ∑ j, (a : ℝ) * -((ord P (c i j) : ℤ) : ℝ) := by
        simp only [u, ord, Scheme.ord_prod _ _ _ hn, Int.cast_sum, Finset.sum_neg_distrib,
          ← Finset.mul_sum]
      _ ≤ ∑ _j : Fin (l i), G P := Finset.sum_le_sum fun j _ => hc' j
      _ = (l i : ℝ) * G P := by simp
      _ ≤ ((a*d : ℕ) : ℝ) * G P :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hl i) hG
      _ = _ := by rw [Nat.cast_mul, mul_assoc]
  suffices ∀ I : Finset (Fin r), -((ord P (∑ i ∈ I, u i) : ℤ) : ℝ) ≤ d * G P from
    this Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, ord, Scheme.ord_zero, Pi.zero_apply, Int.cast_zero, neg_zero]
    exact mul_nonneg (Nat.cast_nonneg d) hG
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    by_cases hsum : u i + ∑ j ∈ t, u j = 0
    · simp only [hsum, ord, Scheme.ord_zero, Pi.zero_apply, Int.cast_zero, neg_zero]
      exact mul_nonneg (Nat.cast_nonneg d) hG
    have hmin := Scheme.ord_add (x := P.val) hsum
    rcases inf_le_iff.mp hmin with hle | hle
    · exact le_trans (neg_le_neg (Int.cast_le.mpr hle)) (hbound i)
    · exact le_trans (neg_le_neg (Int.cast_le.mpr hle)) ih

-- @supports nv:lem:grob
-- @proof grob:expand | 11580 | research
/-- After bounding the poles of the generic standard monomials one can
expand each twisted section using base sections with the same uniform twist.
Only the source degree needs a lower bound. -/
theorem twistedExpansion (f : W.S ⟶ V.S) (β : V.S ⟶ U.S) (hu : IsAffine U.S)
    (hf : ProjectiveOver f) (hz : ProjectiveOver β) (hs : Function.Surjective f)
    (hw : IsNormal W.S) (hv : IsNormal V.S) (A : Divisor W) (H : Divisor V)
    (ha : VeryAmple A) (hh : VeryAmple H) :
    ∃ (c d₀ : ℕ) (G : Divisor V), 0 < c ∧ Cartier G ∧ 0 ≤ G ∧ LinEq G (c • H) ∧
      ∀ (L : Divisor V) (D : Divisor W), Cartier L → ProperRestriction f L D →
        ∀ d ≥ d₀, ∀ s, IsSection (D+d • A) ⊤ 1 s →
          ∃ (n : ℕ) (u : Fin n → W.F) (b : Fin n → V.F) (v : Fin n → W.F),
            (∀ i, IsSection A ⊤ d (u i) ∧ IsSection (L+d • G) ⊤ 1 (b i) ∧
              RestrictsFunction f (b i) (v i)) ∧ s = ∑ i, v i * u i := by
  obtain ⟨φ,hφ,h⟩ := surjectiveFieldMap hs
  letI := φ.toAlgebra
  obtain ⟨_,n,s,hA⟩ := ha
  apply Standard.twist (f := f) h hφ hf hs hw hv (s := s) (A := A) hA hh
  intro a e g he hg hlt
  obtain ⟨j,hj,hle⟩ := hlt
  exact lexWeights a e g he hg j hj hle

private lemma generatorOrder (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) {D : Divisor X} {G : Divisor Y} (hd : Cartier D)
    (hp : PullsTo a D G) (F : Prime Y) (s : X.F) (hs : GeneratesAt D 1 s (a.f F.val)) :
    G F = -(ord F (a.pull s) : ℝ) := by
  obtain ⟨hs, O, ho, h⟩ := hs
  refine (pullbackCoeffUnique hx hy a F _ (realOfCartier hd)).unique (hp F) ?_
  refine ⟨O, 1, fun _ => -1, fun _ => s, ho, fun _ => hs, ?_, by simp⟩
  intro P hP
  have h' := h P hP
  simp only [Nat.cast_one, one_mul, Fin.sum_univ_one, neg_mul] at h' ⊢
  linarith

variable [alg : IsAlgClosed k]
include alg

-- @supports grob:bounds
-- @proof grob:split | 11637 | hard
/-- On a normal projective source over an affine base, a rational Cartier
sum of a semiample real class and an effective real Cartier remainder admits
free rational splittings in a common degree divisible by any chosen integer. -/
theorem splitRemainder (hπ : ProjectiveOver π) (hu : IsAffine U.S)
    (hx : IsNormal X.S) (D E : Divisor X) (hd : QCartier D)
    (he : RCartier E) (hp : 0 ≤ E) (hs : Semiample π (D-E)) (r : ℕ) (hr : 0 < r) :
    ∃ m : ℕ, r ∣ m ∧ FreeSplitting π D E m := by
  exact existsFreeFamily hx hd hp hs r hr

omit alg in
private theorem boundSectionsOverField (hπ : ProjectiveOver π) (hu : IsAffine U.S)
    (hx : IsNormal X.S) (D E : Divisor X) (m : ℕ) (hs : FreeSplitting π D E m)
    (a : Modification Y X) (hy : IsNormal Y.S) (P Q : Divisor Y)
    (hd : PullsTo a D P) (he : PullsTo a E Q) (F : Prime Y) :
    ∃ s, s ≠ 0 ∧ IsSection D ⊤ m s ∧
      (ord F (a.pull s) : ℝ) + m * P F ≤ m * Q F := by
  obtain ⟨n, c, R, _, hc, hR, hE⟩ := hs
  choose G hG _ _ using fun i => pullbackExists hx hy a (R i) (realOfCartier (hR i).2.2.1)
  have hsum : m • Q = ∑ i, c i • G i := by
    have hrc : RCartier (m • E) := ⟨n, c, R, fun i => (hR i).2.2.1, hE⟩
    have hg := pullsSum a hG c Finset.univ
    rw [← hE] at hg
    exact Finsupp.ext fun E' => (pullbackCoeffUnique hx hy a E' _ hrc).unique
      (pullsMultiple a he m E') (hg E')
  obtain ⟨j, hj, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hc.trans_ne one_ne_zero)
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i => G i F) ⟨j, hj⟩
  have hle : G i F ≤ (m : ℝ) * Q F := by
    calc
      G i F = ∑ j, c j * G i F := by rw [← Finset.sum_mul, hc, one_mul]
      _ ≤ ∑ j, c j * G j F :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmin j hj) (hR j).1
      _ = (m : ℝ) * Q F := by
        simpa only [Finsupp.finsetSum_apply, Finsupp.smul_apply, nsmul_eq_mul,
          smul_eq_mul] using (congrArg (fun D : Divisor Y => D F) hsum).symm
  have hfree := (hR i).2.2.2
  obtain ⟨s, hs, hgen⟩ := hfree.2 ⟨⊤, isAffineOpen_top _⟩ (a.f F.val) trivial
  have hz := hgen.1
  have hp : PullsTo a (m • D - R i) (m • P - G i) := by
    simpa only [neg_one_smul, sub_eq_add_neg] using
      pullbackLinear a _ _ _ _ (pullsMultiple a hd m) (hG i) (-1)
  have ho := generatorOrder a hx hy hfree.1 hp F s hgen
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul] at ho
  refine ⟨s, hz, (sectionTest D m _ hz).mpr ?_, by linarith⟩
  intro T
  have htop : IsSection (m • D - R i) ⊤ 1 s := hs
  have ht := (sectionTest _ _ _ hz).mp htop T
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_one, one_mul] at ht
  exact ht.trans (sub_le_self _ (show (0 : ℝ) ≤ R i T from (hR i).2.1 T))

-- @supports grob:fixed
-- @proof grob:bounds | 11634 | hard
/-- A free splitting bounds the order of a complete multiple on every normal
higher model. For each prime a nonzero section achieves the bound. -/
theorem boundSections (hπ : ProjectiveOver π) (hu : IsAffine U.S)
    (hx : IsNormal X.S) (D E : Divisor X) (m : ℕ) (hs : FreeSplitting π D E m)
    (a : Modification Y X) (hy : IsNormal Y.S) (P Q : Divisor Y)
    (hd : PullsTo a D P) (he : PullsTo a E Q) (F : Prime Y) :
    ∃ s, s ≠ 0 ∧ IsSection D ⊤ m s ∧
      (ord F (a.pull s) : ℝ) + m * P F ≤ m * Q F := by
  exact boundSectionsOverField hπ hu hx D E m hs a hy P Q hd he F

-- @supports nv:prop:grob
-- @proof grob:free | 11653 | hard
/-- The normalized blowup of the base ideal realizes the free and fixed parts
of the given complete Cartier multiple. -/
theorem principalizeSystem (hπ : ProjectiveOver π) (hu : IsAffine U.S)
    (hx : IsNormal X.S) (D : Divisor X) (m : ℕ) (hm : 0 < m) (hc : Cartier (m • D))
    (hs : ∃ s, s ≠ 0 ∧ IsSection D ⊤ m s) : ∃ R : Parts D, R.m = m := by
  exact buildParts hx D m hm hc hs

-- @supports nv:prop:grob
-- @proof grob:trace | 11625 | hard
/-- The pullback of a semiample system's trace on a regular model dominates
the system. The difference is supported on exceptional primes. -/
theorem traceError (hπ : ProjectiveOver π) (hx : Regular X) (T : TraceSystem π)
    (G : Divisor T.Y) (h : PullsTo T.a T.T G) :
    T.P ≤ G ∧ ∀ E ∈ (G-T.P).support, Exceptional T.a E := by
  have hn := normalOfRegular hx
  refine ⟨semiampleTrace hn T.free T.trace G h, ?_⟩
  intro E hE he
  let P : Prime X := ⟨_, he⟩
  exact Finsupp.mem_support_iff.mp hE
    (sub_eq_zero.mpr ((pullPush T.a hn h P E rfl).trans (T.trace P E rfl).symm))

-- @supports nv:prop:grob
-- @proof grob:margin | 11624 | hard
/-- A base approximation with error little-o of the ample weight and an
independently converging trace leave an ample remainder, first taking the
base index large and then taking the trace index large. -/
theorem ampleRemainder (f : W.S ⟶ V.S) (β : V.S ⟶ U.S)
    (hf : ProjectiveOver f) (hz : ProjectiveOver β) (hs : Function.Surjective f)
    (hw : Regular W) (hv : IsNormal V.S) (A E L : Divisor W) (B : Divisor V)
    (ha : VeryAmple A) (hl : ProperRestriction f B L)
    (C : CartierCoordinates (f ≫ β)) (T : ℕ → Divisor W)
    (hc : Tendsto (fun s => C.coord (T s - (L-E))) atTop (𝓝 0))
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0)) (htp : ∀ i, 0 < t i)
    (D : ℕ → Divisor V) (hd : Approximates t B D) :
    ∀ᶠ i in atTop, ∃ M, ProperRestriction f (D i) M ∧
      ∀ᶠ s in atTop, Ample (f ≫ β) (M + t i • A - T s - E) := by
  have hπ : ProjectiveOver (f ≫ β) :=
    ⟨IsProjectiveMorphism.comp hf.1 hz.1, by rw [Category.assoc, hz.2, hf.2]⟩
  filter_upwards [ampleBaseApproximation f β hπ hs (normalOfRegular hw) hv
    (ha.relative _) hl t htp D hd] with i hi
  obtain ⟨M, hm, hamp⟩ := hi
  refine ⟨M, hm, ?_⟩
  filter_upwards [ampleCoordPerturb hπ hw C _ hamp (fun s => T s - (L-E)) hc] with s hs
  rwa [show M + t i • A - T s - E = M + t i • A - L - (T s - (L-E)) by abel]

omit alg in
private lemma hasSectionFromSplitting (hu : IsAffine U.S)
    {D I : Divisor X} {m : ℕ} (h : FreeSplitting π D I m) :
    ∃ s, s ≠ 0 ∧ IsSection D ⊤ m s := by
  obtain ⟨n, c, R, _, hc, hR, _⟩ := h
  obtain ⟨j,_,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hc.trans_ne one_ne_zero)
  obtain ⟨s,hs,hs0,_⟩ := (hR j).2.2.2.2 ⟨⊤,isAffineOpen_top _⟩ (genericPoint X.S) trivial
  refine ⟨s,hs0,(sectionTest _ _ _ hs0).mpr ?_⟩
  intro P
  have htop : IsSection (m • D - R j) ⊤ 1 s := hs
  have ht := (sectionTest _ _ _ hs0).mp htop P
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_one, one_mul] at ht
  exact ht.trans (sub_le_self _ (show (0 : ℝ) ≤ R j P from (hR j).2.1 P))

omit alg in
/-- The fixed part estimate uses only the actual ample remainder.
It works without any hypothesis on the ground field. -/
theorem fixedOnGraphOverField (f : W.S ⟶ V.S) (β : V.S ⟶ U.S) (hu : IsAffine U.S)
    (hf : ProjectiveOver f) (hz : ProjectiveOver β) (hs : Function.Surjective f)
    (hw : Regular W) (hv : IsNormal V.S) (A E L M : Divisor W) (B G : Divisor V)
    (ha : VeryAmple A) (he : 0 ≤ E) (hb : QCartier B) (hg : Cartier G) (hp : 0 ≤ G)
    (hl : ProperRestriction f B L) (hm : ProperRestriction f G M)
    (hi : ∃ d₀ : ℕ, IdealComparison f A G d₀)
    (T : TraceSystem (f ≫ β)) (t : ℚ) (ht : 0 < t)
    (hr : Ample (f ≫ β) (L + (t : ℝ) • A - T.T - E)) :
    ∃ R : Parts (B + (t : ℝ) • G), ∀ (Y : Variety k) (a : Modification Y T.Y)
      (g : Y.S ⟶ R.Y.S), IsNormal Y.S → g ≫ R.a.f = a.f ≫ T.a.f ≫ f →
      ∀ P F N, PullsTo a T.P P → ProperRestriction g R.F F →
        ProperRestriction (a.f ≫ T.a.f) (E + T.T + (t : ℝ) • M) N → F ≤ N - P := by
  obtain ⟨d₀,hi⟩ := hi
  have hn := normalOfRegular hw
  have hπ : ProjectiveOver (f ≫ β) :=
    ⟨IsProjectiveMorphism.comp hf.1 hz.1, by rw [Category.assoc, hz.2, hf.2]⟩
  have hπ' : ProjectiveOver (T.a.f ≫ f ≫ β) :=
    ⟨IsProjectiveMorphism.comp T.a.projective.1 hπ.1, by
      rw [Category.assoc, hπ.2, T.a.projective.2]⟩
  let D := L + (t : ℝ) • A
  let J := B + (t : ℝ) • G
  obtain ⟨r,hr',hindex⟩ := clearIndex hb t ht d₀
  have hqD : QCartier D := by
    obtain ⟨hB,d,_,hd⟩ := hindex r hr' dvd_rfl
    exact ⟨r,hr',indexFromPull hs hv hl ha.1 hB hd⟩
  obtain ⟨H,I,hH,hI,hqH,hcI,hpI,hfree⟩ := sourceData hπ hw T D E hqD he hr
  obtain ⟨m,hdiv,hsp⟩ := existsFreeFamily T.normal hqH hpI hfree r hr'
  have hm' : 0 < m := by obtain ⟨_,_,_,h,_⟩ := hsp; exact h
  obtain ⟨hB,d,hd,heq⟩ := hindex m hm' hdiv
  have hD : m • D = m • L + d • A := scaleIndex _ _ heq
  have hJ : m • J = m • B + d • G := scaleIndex _ _ heq
  have hcD : Cartier (m • D) := indexFromPull hs hv hl ha.1 hB heq
  have hcJ : Cartier (m • J) := hJ.symm ▸ Session1.cartier_add hB (cartierNat hg d)
  have hex : ∃ s, s ≠ 0 ∧ IsSection J ⊤ m s := by
    obtain ⟨s,hs0,hsec⟩ := hasSectionFromSplitting hu hsp
    have hs' := sectionScale.mpr (pushesSection hn T.a hH hsec)
    obtain ⟨u,v,z,hu',hv',hz,hmem⟩ := transferGenerator hi hd hs hn hv hg hp hm hB
      (properNat hl m) hcD hD hJ (genericPoint W.S) _ hs'
    have h0 : z ≠ 0 := by
      intro hz'
      exact mul_ne_zero (pow_ne_zero d (equationNonzero hu'))
        (mul_ne_zero (equationNonzero hv') ((map_ne_zero T.a.pull.symm).mpr hs0))
        (hz.symm.trans (by rw [hz',map_zero]))
    obtain ⟨w,hw0,hws⟩ := transferNonzero (f := f) (J := m • J) _ h0 hmem
    exact ⟨w,hw0,sectionScale.mp hws⟩
  obtain ⟨R,hmR⟩ := buildParts hv J m hm' hcJ hex
  refine ⟨R,fun Y a g hy h P F N hP hF hN Q => ?_⟩
  let q := chainMod a T.a
  have hcomm : g ≫ R.a.f = q.f ≫ f := h.trans (Category.assoc _ _ _).symm
  have hsur := surjectiveLift R.a g q f hf hs hcomm
  obtain ⟨H', hH', _, _⟩ := pullbackExists T.normal hy a H
    (by obtain ⟨l,hl,hc⟩ := hqH
        have h' := Session1.realSmul (Session1.realCartier hc) (l : ℝ)⁻¹
        rwa [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by exact_mod_cast hl.ne')] at h')
  obtain ⟨I', hI', _, _⟩ := pullbackExists T.normal hy a I hcI
  obtain ⟨s,hs0,hsec,hbound⟩ := boundSectionsOverField hπ' hu T.normal H I m hsp a hy H' I' hH' hI' Q
  have hs' := sectionScale.mpr (pushesSection hn T.a hH hsec)
  obtain ⟨u,v,z,hu',hv',hz,hmem⟩ := transferGenerator hi hd hs hn hv hg hp hm hB
    (properNat hl m) hcD hD hJ (q.f Q.val) _ hs'
  have h0 := mul_ne_zero (pow_ne_zero d (equationNonzero hu'))
    (mul_ne_zero (equationNonzero hv') ((map_ne_zero T.a.pull.symm).mpr hs0))
  have hlow := transferBound hv R g hsur q f hcomm hF Q z _ hz h0 (by rw [hmR]; exact hmem)
  rw [hmR] at hlow
  have hupp := sourceUpper hw T hH hI hcD heq a hy hP hN hH' hI' Q hs0 hbound hu' hv'
  exact le_of_mul_le_mul_left (hlow.trans hupp) (show (0 : ℝ) < m by exact_mod_cast hm')

-- @supports nv:prop:grob
-- @proof grob:fixed | 11649 | research
/-- Transfer the upper bound on source vanishing orders through the uniform
base ideal inclusion. The fixed part on the base is bounded after pullback to
every common model, in a single sufficiently divisible degree. -/
theorem fixedOnGraph (f : W.S ⟶ V.S) (β : V.S ⟶ U.S) (hu : IsAffine U.S)
    (hf : ProjectiveOver f) (hz : ProjectiveOver β) (hs : Function.Surjective f)
    (hw : Regular W) (hv : IsNormal V.S) (A E L M : Divisor W) (B G : Divisor V)
    (ha : VeryAmple A) (he : 0 ≤ E) (hb : QCartier B) (hg : Cartier G) (hp : 0 ≤ G)
    (hl : ProperRestriction f B L) (hm : ProperRestriction f G M)
    (hi : ∃ d₀ : ℕ, IdealComparison f A G d₀)
    (T : TraceSystem (f ≫ β)) (t : ℚ) (ht : 0 < t)
    (hr : Ample (f ≫ β) (L + (t : ℝ) • A - T.T - E)) :
    ∃ R : Parts (B + (t : ℝ) • G), ∀ (Y : Variety k) (a : Modification Y T.Y)
      (g : Y.S ⟶ R.Y.S), IsNormal Y.S → g ≫ R.a.f = a.f ≫ T.a.f ≫ f →
      ∀ P F N, PullsTo a T.P P → ProperRestriction g R.F F →
        ProperRestriction (a.f ≫ T.a.f) (E + T.T + (t : ℝ) • M) N → F ≤ N - P := by
  exact fixedOnGraphOverField f β hu hf hz hs hw hv A E L M B G ha he hb hg hp hl hm hi T t ht hr

omit alg in
-- @supports nv:prop:grob
-- @proof grob:subtract | 11655 | routine
/-- Subtract the fixed-part inequality from the total system to obtain
the lower bound for its moving part on the same graph. -/
theorem subtractFixed (P F Q A R N : Divisor W) (t : ℝ)
    (h : F ≤ N - P) (he : Q + F + t • A = N + R) : P + R ≤ Q + t • A := by
  apply le_of_add_le_add_right (a := F)
  calc
    P + R + F = F + P + R := by ac_rfl
    _ ≤ N + R := add_le_add_left (le_sub_iff_add_le.mp h) _
    _ = Q + t • A + F := he.symm.trans (add_right_comm _ _ _)

end BCHM.NV
end
end

