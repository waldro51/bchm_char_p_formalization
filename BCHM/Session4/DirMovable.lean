module

public import BCHM.Types.Directed
import BCHM.Session1.Linear
import BCHM.Session2.ResolutionStalk
import BCHM.Session5.DesRestriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Testing the pullback difference on divisors movable over the base. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1

variable {k : Type u} [Field k] {X W U : Variety k} {π : X.S ⟶ U.S}
    {φ : BirationalContraction π}

private theorem pull_over_prime (a : Modification W X) (hx : IsNormal X.S)
    {D : Divisor X} {G : Divisor W} (h : PullsTo a D G)
    (P : Prime X) (E : Prime W) (he : a.f E.val = P.val) : G E = D P := by
  obtain ⟨O, n, c, f, ho, _, hd, hg⟩ := h E
  have hc : Order.coheight (a.f E.val) = 1 := by rw [he, P.property]
  rw [hg, hd P (he ▸ ho)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ord, Resolution.ord_pull a hx _ hc, he]; rfl

/-- Record both morphism pullbacks and their common strict transform. -/
private structure Comparison (φ : BirationalContraction π) (D : Divisor X)
    (G : Divisor φ.Y) (L M : Divisor φ.W) : Prop where
  transform : TransformsTo φ D G
  left : PullsTo φ.a D L
  right : PullsTo φ.b G M

private theorem comparison_exists (hx : IsNormal X.S) (hf : QFactorial X)
    (hy : QFactorial φ.Y) (D : Divisor X) : ∃ G L M, Comparison φ D G L M := by
  obtain ⟨G, hg, _⟩ := transformUnique hx φ D
  obtain ⟨L, hl, _⟩ := pullbackExists hx φ.normalW φ.a D (realCartierOfFactorial hf _)
  obtain ⟨M, hm, _⟩ := pullbackExists φ.normal φ.normalW φ.b G (realCartierOfFactorial hy _)
  exact ⟨G, L, M, hg, hl, hm⟩

private theorem comparison_add {D D' : Divisor X} {G G' : Divisor φ.Y} {L M L' M' : Divisor φ.W}
    (h : Comparison φ D G L M) (h' : Comparison φ D' G' L' M') (c : ℝ) :
    Comparison φ (D+c • D') (G+c • G') (L+c • L') (M+c • M') where
  transform E P Q hp hq := by
    simp only [Finsupp.add_apply, Finsupp.smul_apply, h.transform E P Q hp hq,
      h'.transform E P Q hp hq]
  left := pullbackLinear _ _ _ _ _ h.left h'.left c
  right := pullbackLinear _ _ _ _ _ h.right h'.right c

private theorem comparison_sum {n : ℕ} {D : Fin n → Divisor X} {G : Fin n → Divisor φ.Y}
    {L M : Fin n → Divisor φ.W} (h : ∀ i, Comparison φ (D i) (G i) (L i) (M i))
    (r : Fin n → ℝ) : Comparison φ (∑ i, r i • D i) (∑ i, r i • G i)
      (∑ i, r i • L i) (∑ i, r i • M i) where
  transform E P Q hp hq := by
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [(h i).transform E P Q hp hq]
  left := NV.pullsSum _ (fun i => (h i).left) r _
  right := NV.pullsSum _ (fun i => (h i).right) r _

private theorem pull_cartier_real (a : Modification W X) (hx : IsNormal X.S)
    (hw : IsNormal W.S) {D : Divisor X} {L : Divisor W}
    (hd : RCartier D) (hl : PullsTo a D L) : RCartier L := by
  obtain ⟨L', hl', hc, _⟩ := pullbackExists hx hw a D hd
  exact NV.equalPulls hx hw hd hl' hl ▸ hc

private theorem pull_trivial [IsAlgClosed k] (a : Modification W X) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (C : Curve W) {D : Divisor X} {L : Divisor W} (hd : RCartier D)
    (hl : PullsTo a D L) (h : ∀ C' : Curve X,
      Set.range C'.f = Set.range (C.f ≫ a.f) → degree C' D = 0) :
    degree C L = 0 := by
  have hc := pull_cartier_real a hx hw hd hl
  by_cases he : ∃ x y, a.f (C.f x) ≠ a.f (C.f y)
  · let C' : Curve X := ⟨C.T, C.normal, C.dim, C.proper, C.f ≫ a.f,
      by rw [Category.assoc, a.projective.2, C.overK], he⟩
    obtain ⟨G, hg⟩ := (degreeRestriction C' D hd hx).1
    rw [(degreeRestriction C L hc hw).2 G (NV.pullRestricts hx hw hl C.f hg),
        ← (degreeRestriction C' D hd hx).2 G hg]
    exact h C' rfl
  · have ht : ∀ x y, (C.f ≫ a.f) x = (C.f ≫ a.f) y :=
      fun x y => by_contra fun hxy => he ⟨x, y, hxy⟩
    simpa using (degreeRestriction C L hc hw).2 0
      (NV.pullRestricts hx hw hl C.f (NV.restrictsConstant ht hd))

/-- Negativity holds for either sign of the difference over a numerically
trivial source class. Only one sign is needed below. -/
private theorem comparison_trivial [IsAlgClosed k] (hx : IsNormal X.S) (hy : QFactorial φ.Y)
    {D : Divisor X} {G : Divisor φ.Y} {L M : Divisor φ.W}
    (h : Comparison φ D G L M) (hc : RCartier D)
    (ht : ∀ C : Curve X, C.Vertical π → degree C D = 0) : L ≤ M := by
  have hL := pull_cartier_real φ.a hx φ.normalW hc h.left
  have hg := realCartierOfFactorial hy G
  have hM := pull_cartier_real φ.b φ.normal φ.normalW hg h.right
  apply sub_nonneg.mp
  refine negativity φ.b φ.normal φ.normalW (M-L) 0 ?_ ?_ le_rfl
  · rw [neg_sub]
    apply (nefCurveCriterion _ φ.b.projective φ.normalW _ (realSub hL hM)).mpr
    intro C hv
    have h₁ : degree C L = 0 := by
      apply pull_trivial φ.a hx φ.normalW C hc h.left
      intro C' he
      apply ht
      intro x y
      obtain ⟨u, hu⟩ := he ▸ Set.mem_range_self (f := C'.f) x
      obtain ⟨v, hv'⟩ := he ▸ Set.mem_range_self (f := C'.f) y
      rw [← hu, ← hv', Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
        ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply φ.a.f π, φ.overBase]
      exact congrArg φ.ρ (hv u v)
    have h₂ : degree C M = 0 := by
      apply pull_trivial φ.b φ.normal φ.normalW C hg h.right
      intro C' he
      obtain ⟨x, y, hxy⟩ := C'.nonconstant
      obtain ⟨u, hu⟩ := he ▸ Set.mem_range_self (f := C'.f) x
      obtain ⟨v, hv'⟩ := he ▸ Set.mem_range_self (f := C'.f) y
      exact (hxy (hu.symm.trans ((hv u v).trans hv'))).elim
    simpa [h₁, h₂, sub_eq_add_neg] using
      (linearDegree φ.normalW C L M (-1) hL hM).ge
  · intro Q E he
    let P : Prime X := ⟨φ.a.f E.val, φ.noExtraction E (by rw [he, Q.property])⟩
    rw [Finsupp.sub_apply, pull_over_prime _ φ.normal h.right Q E he,
      pull_over_prime _ hx h.left P E rfl, h.transform E P Q rfl he, sub_self, Finsupp.zero_apply]

/-- The image of a multiple which is Cartier on the source is integral.
Factoriality up to multiples therefore supplies equations on the target. -/
theorem transform_multiple (hy : QFactorial φ.Y) {D : Divisor X} {G : Divisor φ.Y}
    {m : ℕ} (h : TransformsTo φ D G) (hd : Cartier (m • D)) :
    QCartier (m • G) := by
  apply hy
  intro Q
  obtain ⟨E, he, _⟩ := φ.b.primeOver φ.normal Q
  let P : Prime X := ⟨φ.a.f E.val, φ.noExtraction E (by rw [he, Q.property])⟩
  obtain ⟨_, u, hp, _, hu⟩ := hd P.val
  refine ⟨ord P u, ?_⟩
  rw [Finsupp.smul_apply, h E P Q rfl he, ← Finsupp.smul_apply, hu P hp]

/-- Pull the equation of a transformed divisor back along a graph, and
compare it with a local moving section that has no zero along the given
prime of the source. -/
private theorem comparison_mobile (hx : IsNormal X.S) (hy : QFactorial φ.Y)
    {D : Divisor X} {G : Divisor φ.Y} {L M : Divisor φ.W}
    (h : Comparison φ D G L M) (hm : IsMobile π D)
    (E : Prime φ.W) (hE : Order.coheight (φ.a.f E.val) = 1) : L E ≤ M E := by
  let P : Prime X := ⟨φ.a.f E.val, hE⟩
  obtain ⟨_, m, hm, hc, hv⟩ := hm
  obtain ⟨V, hv, t, hs, ht, O, ho, he⟩ := hv P
  let u := φ.b.pull.symm (φ.a.pull t)
  have hu : u ≠ 0 := by simp [u, ht]
  have htu : φ.b.pull u = φ.a.pull t := φ.b.pull.apply_symm_apply _
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hL : (ord E (φ.b.pull u) : ℝ) + m * L E = 0 := by
    rw [htu, pull_over_prime _ hx h.left P E rfl, ord, Resolution.ord_pull φ.a hx _ hE]
    exact he P ho
  have ht' (Q : Prime φ.Y) (hq : φ.ρ Q.val ∈ V.1) :
      0 ≤ (ord Q u : ℝ) + m * G Q := by
    obtain ⟨F, hf, _⟩ := φ.b.primeOver φ.normal Q
    have hb : Order.coheight (φ.b.f F.val) = 1 := by rw [hf, Q.property]
    have ha := φ.noExtraction F hb
    let R : Prime X := ⟨φ.a.f F.val, ha⟩
    have hR : π R.val ∈ V.1 := by
      change (φ.a.f ≫ π) F.val ∈ V.1
      rwa [φ.overBase, Scheme.Hom.comp_apply, hf]
    have ho : ord Q u = ord R t := by
      have e := congrArg (fun z => ord F z) htu
      dsimp only [ord] at e
      rw [Resolution.ord_pull φ.b φ.normal _ hb, hf, Resolution.ord_pull φ.a hx _ ha] at e
      exact e
    rw [h.transform F R Q rfl hf, ho]
    exact (unroundedSectionTest _ _ _ _ ht).mp hs R hR
  obtain ⟨n, hn, hcart⟩ := transform_multiple hy h.transform hc
  obtain ⟨A, f, ha, hfn, heq⟩ := hcart (φ.b.f E.val)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM : (n : ℝ) * (m * M E) = (ord E (φ.b.pull f) : ℝ) := by
    have hpb := NV.pullsMultiple φ.b (NV.pullsMultiple φ.b h.right m) n
    obtain ⟨B, hb, _, hb'⟩ := NV.pullEquation φ.normal φ.normalW hcart hpb
      (y := E.val) (f := f) ⟨A, ha, hfn, heq⟩
    simpa only [Finsupp.smul_apply, nsmul_eq_mul] using hb' E hb
  have hmV : φ.ρ (φ.b.f E.val) ∈ V.1 := by
    change (φ.b.f ≫ φ.ρ) E.val ∈ V.1
    rw [← φ.overBase]
    exact hv
  have hpos (Q : Prime φ.Y) (hq : Q.val ∈ A ⊓ (φ.ρ ⁻¹ᵁ V.1)) :
      0 ≤ ord Q (f * u ^ n) := by
    have eq := heq Q hq.1
    simp only [Finsupp.smul_apply, nsmul_eq_mul] at eq
    have aux := mul_nonneg hn'.le (ht' Q hq.2)
    rw [mul_add, add_comm, eq, ← Int.cast_natCast (R := ℝ) n,
      ← Int.cast_mul, ← Int.cast_add] at aux
    rw [ord, Scheme.ord_mul hfn (pow_ne_zero n hu), Scheme.ord_pow]
    exact_mod_cast aux
  obtain ⟨z, hz⟩ := pullRegularGerm φ.b φ.normal (A ⊓ (φ.ρ ⁻¹ᵁ V.1)) E.val ⟨ha, hmV⟩ _ hpos
  have hne : z ≠ 0 := by
    intro e
    rw [e, map_zero] at hz
    exact (map_ne_zero _).mpr (mul_ne_zero hfn (pow_ne_zero n hu)) hz.symm
  have hz' : (0 : ℝ) ≤ (ord E (φ.b.pull (f * u ^ n)) : ℝ) := by
    rw [ord, ← hz]
    exact_mod_cast Scheme.ord_algebraMap_nonneg hne
  rw [map_mul, map_pow, ord, Scheme.ord_mul ((map_ne_zero _).mpr hfn)
    (pow_ne_zero n ((map_ne_zero _).mpr hu)), Scheme.ord_pow, Int.cast_add, Int.cast_mul,
    Int.cast_natCast] at hz'
  unfold ord at hL hM
  apply le_of_mul_le_mul_left _ (mul_pos hn' hm')
  linarith only [hz', hM, congrArg (fun t : ℝ => (n : ℝ) * t) hL]

/-- The two numerical criteria already imply the existence of an ample
class. If there were none, every Cartier class and its negative would
be nef, forcing the entire curve cone to vanish. -/
theorem ample_exists [IsAlgClosed k] (hπ : ProjectiveOver π) (hx : IsNormal X.S) :
    ∃ A, Ample π A := by
  by_contra! h
  apply h 0
  apply (ampleConeCriterion π hπ hx _ realZero).mpr
  intro α hα hne
  apply False.elim
  apply hne
  have hz (D : Divisor X) (hd : RCartier D) (C : Curve X) (hv : C.Vertical π) :
      degree C D = 0 := by
    have hn (A : Divisor X) (ha : RCartier A) :=
      (nefCurveCriterion _ hπ hx A ha).mp ⟨ha, fun B hb => (h B hb).elim⟩ C hv
    have hzero := linearDegree hx C 0 0 1 realZero realZero
    have hzero' : degree C 0 = 0 := by simpa using hzero.symm
    have hl := linearDegree hx C 0 D (-1) realZero hd
    have hp := hn _ (realSmul hd (-1))
    simp [hzero'] at hl hp
    linarith [hn _ hd]
  refine closure_minimal ?_ isClosed_singleton hα
  rintro _ ⟨n, C, c, hv, rfl⟩
  exact Finset.sum_eq_zero fun i _ => by
    have hc : (C i).cls = 0 := by
      funext D
      by_cases hd : RCartier D
      · simp [Curve.cls, hd, hz _ hd _ (hv i).1]
      · simp [Curve.cls, hd]
    rw [hc, smul_zero]

private theorem comparison_movable [IsAlgClosed k] (hx : IsNormal X.S) (hf : QFactorial X)
    (hy : QFactorial φ.Y) {D : Divisor X} {G : Divisor φ.Y} {L M : Divisor φ.W}
    (h : Comparison φ D G L M) (hπ : ProjectiveOver π) (hm : Movable π D)
    (E : Prime φ.W) (hE : Order.coheight (φ.a.f E.val) = 1) : L E ≤ M E := by
  by_contra! he
  obtain ⟨A, ha⟩ := ample_exists hπ hx
  obtain ⟨B, R, S, hA⟩ := comparison_exists hx hf hy A
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_mul_lt (sub_pos.mpr he) (S E - R E)
  have heA : Ample π (ε • A) := by
    obtain ⟨n, c, H, hH, rfl⟩ := ha
    exact ⟨n, fun i => ε * c i, H, fun i => ⟨mul_pos hε (hH i).1, (hH i).2⟩,
      by simp only [Finset.smul_sum, mul_smul]⟩
  obtain ⟨n, r, F, hF, hnum⟩ := hm.2 _ heA
  choose T L' M' h' using fun i => comparison_exists hx hf hy (F i)
  have hsum : (∑ i, r i • L' i) E ≤ (∑ i, r i • M' i) E := by
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (comparison_mobile hx hy (h' i) (hF i).2 E hE) (hF i).1
  have ht := comparison_add (comparison_add h hA ε) (comparison_sum h' r) (-1)
  simp only [neg_one_smul, ← sub_eq_add_neg] at ht
  have hle := Finsupp.le_def.mp (comparison_trivial hx hy ht hnum.1 hnum.2) E
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hle
  linarith only [hsmall, hsum, hle]

theorem small_of_movable [IsAlgClosed k] (hπ : ProjectiveOver π) (hf : QFactorial X)
    (K B : Divisor X) (h : KltPair K B) (hm : Movable π (K+B))
    (φ : BirationalContraction π) (hs : LogTerminalModel φ K B) : SmallMap φ := by
  obtain ⟨hy, J, G, _, hj, hg, _, _, hneg, _⟩ := hs
  obtain ⟨L, hl, _⟩ := pullbackExists h.1.1 φ.normalW φ.a _ hm.1
  obtain ⟨M, hm', _⟩ := pullbackExists φ.normal φ.normalW φ.b _ hneg.1.1
  have hc : Comparison φ (K+B) (J+G) L M := by
    refine ⟨?_, hl, hm'⟩
    intro E P Q hp hq
    rw [Finsupp.add_apply, Finsupp.add_apply, hj E P Q hp hq, hg E P Q hp hq]
  intro E he
  by_contra hbad
  obtain ⟨d, e, hd, he', hlt⟩ := hneg.2 E he hbad
  rw [(pullbackCoeffUnique h.1.1 φ.normalW φ.a E _ hm.1).unique hd (hl E),
    (pullbackCoeffUnique φ.normal φ.normalW φ.b E _ hneg.1.1).unique he' (hm' E)] at hlt
  exact hlt.not_ge (comparison_movable h.1.1 hf hy hc hπ hm E he)

end BCHM.Directed
end
end
