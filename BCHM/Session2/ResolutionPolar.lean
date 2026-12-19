module

public import BCHM.Session2.ResolutionLocus
public import BCHM.Session3.Projective
public import BCHM.Session3.ValRegular
public import BCHM.Session2.Sections
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A relatively ample divisor admits a relatively equivalent representative
whose negative is effective and supported over codimension at least two.

The proof uses generation at each prime separately. There is no need to
choose one hyperplane avoiding all exceptional primes at once. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Resolution
variable {k : Type u} [Field k] {X Y T W : Variety k}

theorem section_iff (D : Divisor W) (U : W.S.Opens) (m : ℕ) (s : W.F) (hs : s ≠ 0) :
    IsSection D U m s ↔
      ∀ P : Prime W, P.val ∈ U → 0 ≤ (ord P s : ℝ) + (m : ℝ) * D P := by
  simp only [IsSection, hs, false_or, ← neg_le_iff_add_nonneg', Int.le_floor, Int.cast_neg]

theorem bound_orders (s : W.F) (D : Divisor W) (m : ℕ) :
    ∃ N : ℕ, ∀ P : Prime W, -((ord P s : ℝ) + m * D P) < N := by
  let v (P : Prime W) := -((ord P s : ℝ) + m * D P)
  have hv : (Set.range v).Finite := by
    have hf := ((finiteOrderSupport s).union D.support.finite_toSet).image v
    apply (hf.insert 0).subset
    rintro _ ⟨P, rfl⟩
    by_cases h : ord P s = 0 ∧ D P = 0
    · exact Or.inl (by simp [v, h.1, h.2])
    · refine Or.inr ⟨P, ?_, rfl⟩
      rw [not_and_or] at h
      exact h.imp id (fun h => Finsupp.mem_support_iff.mpr h)
  obtain ⟨b, hb⟩ := hv.bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt b
  exact ⟨N, fun P => lt_of_le_of_lt (hb (Set.mem_range_self P)) hN⟩

/-- Extend a section across the complement of a basic open by multiplying
by a large power of its equation. The power is large enough for its
generation locus to stay inside the basic open. -/
theorem extend_basic (hw : IsNormal W.S) (D A : Divisor W) (U : W.S.Opens)
    [Nonempty U] (g : Γ(W.S, U)) (hg : g ≠ 0) (m : ℕ)
    (s f : W.F) (hs : s ≠ 0) (hf : f ≠ 0)
    (hsec : IsSection D (W.S.basicOpen g) m s)
    (he : ∀ P : Prime W, P.val ∈ W.S.basicOpen g →
      (ord P f : ℝ) + m * A P = (ord P s : ℝ) + m * D P) :
    ∃ t : W.F, IsSection A U m t ∧ ∀ y ∈ U,
      GeneratesAt A m t y ↔ y ∈ W.S.basicOpen g ∧ GeneratesAt D m s y := by
  let q : W.F := W.S.germToFunctionField U g
  have hq : q ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective
    Γ(W.S, U) W.S.functionField)).mpr hg
  have hzero (P : Prime W) (hp : P.val ∈ W.S.basicOpen g) : ord P q = 0 := by
    have hu := W.S.basicOpen_le g hp
    have h := (W.S.mem_basicOpen g _ hu).mp hp
    unfold q ord
    rw [← W.S.algebraMap_germ_eq_germToFunctionField hu]
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit h
  have hpos (P : Prime W) (hp : P.val ∈ U) (hn : P.val ∉ W.S.basicOpen g) :
      1 ≤ ord P q := by
    have := primeStalkDVR hw P
    have h : W.S.presheaf.germ U P.val hp g ≠ 0 := fun h =>
      hq ((W.S.algebraMap_germ_eq_germToFunctionField hp g).symm.trans (by rw [h, map_zero]))
    unfold q ord
    rw [← W.S.algebraMap_germ_eq_germToFunctionField hp]
    exact (Scheme.mem_maximalIdeal_iff_one_le_ord h).mp
      (fun hu => hn ((W.S.mem_basicOpen g _ hp).mpr hu))
  obtain ⟨N, hN⟩ := bound_orders f A m
  let t := f * q^N
  have ht := mul_ne_zero hf (pow_ne_zero N hq)
  have htin (P : Prime W) (hp : P.val ∈ W.S.basicOpen g) :
      (ord P t : ℝ) + m * A P = (ord P s : ℝ) + m * D P := by
    rw [← he P hp]
    simp only [t, ord, Scheme.ord_mul hf (pow_ne_zero _ hq), Scheme.ord_pow,
      show W.S.ord q P.val = 0 from hzero P hp, mul_zero, add_zero]
  have htout (P : Prime W) (hp : P.val ∈ U) (hn : P.val ∉ W.S.basicOpen g) :
      0 < (ord P t : ℝ) + m * A P := by
    have h : (1 : ℝ) ≤ ord P q := by exact_mod_cast hpos P hp hn
    have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) N)
    have h'' := hN P
    unfold ord at h' h'' ⊢
    rw [show t = f * q ^ N from rfl, Scheme.ord_mul hf (pow_ne_zero N hq), Scheme.ord_pow]
    push_cast
    linarith
  refine ⟨t, (section_iff A U m t ht).mpr ?_, fun y hy => ?_⟩
  · intro P hp
    by_cases hm : P.val ∈ W.S.basicOpen g
    · rw [htin P hm]
      exact (section_iff _ _ _ _ hs).mp hsec P hm
    exact (htout P hp hm).le
  constructor
  · rintro ⟨_, V, hv, hV⟩
    have hmem (P : Prime W) (hp : P.val ∈ V ⊓ U) : P.val ∈ W.S.basicOpen g :=
      Classical.byContradiction fun hn => (htout P hp.2 hn).ne' (hV P hp.1)
    obtain ⟨u, hu, heu⟩ := Session3.ChartDivisor.germ_unit_of_order_zero hw
      (show y ∈ V ⊓ U from ⟨hv, hy⟩) q hq (fun P hp => hzero P (hmem P hp))
    have heq := (FaithfulSMul.algebraMap_injective (W.S.presheaf.stalk y) W.S.functionField)
      ((W.S.algebraMap_germ_eq_germToFunctionField hy g).trans heu.symm)
    refine ⟨(W.S.mem_basicOpen g y hy).mpr (heq.symm ▸ hu), hs, V ⊓ U,
      ⟨hv, hy⟩, fun P hp => ?_⟩
    exact (htin P (hmem P hp)).symm.trans (hV P hp.1)
  · rintro ⟨hy', _, V, hv, hV⟩
    exact ⟨ht, V ⊓ W.S.basicOpen g, ⟨hv, hy'⟩, fun P hp => (htin P hp.2).trans (hV P hp.1)⟩


theorem cartier_sub {A B : Divisor W} (hA : Cartier A) (hB : Cartier B) : Cartier (A-B) := by
  simpa [sub_eq_add_neg] using Comparison.cartierAdd hA (Comparison.cartierInt hB (-1))

theorem ample_twist (hw : IsNormal W.S) (a : Modification W X) (D F : Divisor W)
    (hD : AmpleCartier a.f D) (hF : Cartier F)
    (he : ∀ x : X.S, ∃ (V : X.S.Opens) (e : W.F), x ∈ V ∧ e ≠ 0 ∧
      ∀ P : Prime W, a.f P.val ∈ V → F P = (ord P e : ℝ)) :
    AmpleCartier a.f (D - F) := by
  refine ⟨cartier_sub hD.1 hF, fun V x hx => ?_⟩
  obtain ⟨m, s, A, hm, hs, hxA, hA, hgen⟩ := hD.2 V x hx
  have hs0 := ((hgen x).mp hxA).2.1
  obtain ⟨U, e, hu, he0, heq⟩ := he (a.f x)
  obtain ⟨g, hg, hxg⟩ := V.property.exists_basicOpen_le (V := U) ⟨a.f x, hu⟩ hx
  let r := a.f.app V.val g
  have hr : W.S.basicOpen r = a.f ⁻¹ᵁ X.S.basicOpen g :=
    (Scheme.preimage_basicOpen a.f g).symm
  have hx' : x ∈ W.S.basicOpen r := by rw [hr]; exact hxg
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, Scheme.basicOpen_zero] at hx'
    exact hx'.elim
  have : Nonempty (a.f ⁻¹ᵁ V.val) := ⟨⟨x, hx⟩⟩
  have hsec : IsSection D (W.S.basicOpen r) m s :=
    (section_iff _ _ _ _ hs0).mpr fun P h =>
      (section_iff _ _ _ _ hs0).mp hs _ (W.S.basicOpen_le r h)
  have hval (P : Prime W) (hp : P.val ∈ W.S.basicOpen r) :
      (ord P (s * e^m) : ℝ) + m * (D-F) P = (ord P s : ℝ) + m * D P := by
    rw [hr] at hp
    rw [Finsupp.sub_apply, heq P (hg hp)]
    simp only [ord, Scheme.ord_mul hs0 (pow_ne_zero _ he0), Scheme.ord_pow]
    push_cast
    ring
  obtain ⟨t, ht, htg⟩ := extend_basic hw D (D-F) _ r hr0 m s (s * e^m)
    hs0 (mul_ne_zero hs0 (pow_ne_zero m he0)) hsec hval
  refine ⟨m, t, A ⊓ W.S.basicOpen r, hm, ht, ⟨hxA, hx'⟩, ?_, ?_⟩
  · have hle : A ≤ a.f ⁻¹ᵁ V.val := fun y h => ((hgen y).mp h).1
    rw [← W.S.basicOpen_res r (homOfLE hle).op]
    exact hA.basicOpen _
  · intro y
    constructor
    · rintro ⟨h, h'⟩
      obtain ⟨hv, hgs⟩ := (hgen y).mp h
      exact ⟨hv, (htg y hv).mpr ⟨h', hgs⟩⟩
    · rintro ⟨hv, ht⟩
      obtain ⟨h, hgs⟩ := (htg y hv).mp ht
      exact ⟨(hgen y).mpr ⟨hv, hgs⟩, h⟩

/-- The pushforward is read at the unique prime over each prime of X. -/
theorem push_integral (a : Modification W X) (hx : IsNormal X.S) (D : Divisor W)
    (hd : Cartier D) : ∃ E : Divisor X, IntegralDiv E ∧ PushesTo a D E := by
  choose y hy using fun P : Prime X => surjective a P.val
  let c (P : Prime X) : Prime W := ⟨y P, coheight_one a hx _ (by rw [hy]; exact P.property)⟩
  have hi : Function.Injective c := fun P Q h => Subtype.ext
    ((hy P).symm.trans ((congrArg (fun Z : Prime W => a.f Z.val) h).trans (hy Q)))
  refine ⟨D.comapDomain c hi.injOn, fun P => Comparison.integralOfCartier hd (c P), ?_⟩
  intro P Q he
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have := primeStalkDVR hx P
  obtain ⟨V, hv, hV⟩ :=
    exists_isIso_restrict_of_isDiscreteValuationRing a.f (birational a) P.val
  let z : a.f ⁻¹ᵁ V := ⟨Q.val, show a.f Q.val ∈ V by rwa [he]⟩
  let w : a.f ⁻¹ᵁ V := ⟨y P, show a.f (y P) ∈ V by rwa [hy]⟩
  have hw : w = z := by
    apply (a.f ∣_ V).isOpenEmbedding.injective
    exact Subtype.ext ((morphismRestrict_base_coe a.f V w).trans
      ((hy P).trans (he.symm.trans (morphismRestrict_base_coe a.f V z).symm)))
  have h : c P = Q := Subtype.ext (congrArg (fun t : a.f ⁻¹ᵁ V => t.val) hw)
  change D Q = D (c P)
  rw [h]

theorem ord_pull_nonneg (a : Modification W X) (hx : IsNormal X.S) (V : X.S.Opens)
    (E : Prime W) (he : a.f E.val ∈ V) (f : X.F) (hf : f ≠ 0)
    (hreg : ∀ P : Prime X, P.val ∈ V → 0 ≤ ord P f) : 0 ≤ ord E (a.pull f) := by
  obtain ⟨u, hu⟩ := Session3.ChartDivisor.germ_of_order_nonneg hx he f hreg
  have hn := (map_ne_zero_iff _ a.pull.injective).mpr hf
  rw [← hu, stalk_comm] at hn ⊢
  exact Scheme.ord_algebraMap_nonneg (fun h => hn (by rw [h, map_zero]))

theorem pull_cartier (a : Modification W X) (hx : IsNormal X.S) (D : Divisor X)
    (hd : Cartier D) :
    ∃ F : Divisor W, Cartier F ∧ ∀ x : X.S, ∃ (V : X.S.Opens) (f : X.F), x ∈ V ∧ f ≠ 0 ∧
      (∀ P : Prime X, P.val ∈ V → D P = (ord P f : ℝ)) ∧
      (∀ E : Prime W, a.f E.val ∈ V → F E = (ord E (a.pull f) : ℝ)) := by
  choose V f hv hf he using hd
  let g (P : Prime W) : ℝ := ord P (a.pull (f (a.f P.val)))
  have hle (x y : X.S) (P : Prime W) (hP : a.f P.val ∈ V x) (hP' : a.f P.val ∈ V y) :
      ord P (a.pull (f x)) ≤ ord P (a.pull (f y)) := by
    have h := ord_pull_nonneg a hx (V x ⊓ V y) P ⟨hP, hP'⟩ (f y / f x)
      (div_ne_zero (hf _) (hf _)) (by
        intro Q hQ
        rw [ord, Scheme.ord_div _ (hf _) (hf _)]
        have eq := (he y Q hQ.2).symm.trans (he x Q hQ.1)
        exact sub_nonneg.mpr (le_of_eq (Int.cast_injective (α := ℝ) eq.symm)))
    rw [map_div₀, ord, Scheme.ord_div _ ((map_ne_zero_iff _ a.pull.injective).mpr (hf _))
      ((map_ne_zero_iff _ a.pull.injective).mpr (hf _))] at h
    exact sub_nonneg.mp h
  have hg (x : X.S) (P : Prime W) (hp : a.f P.val ∈ V x) : g P = (ord P (a.pull (f x)) : ℝ) :=
    congrArg Int.cast (le_antisymm (hle _ x P (hv _) hp) (hle x _ P hp (hv _)))
  have := X.compact
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X.S))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hv x⟩)
  have hfin : (Function.support g).Finite := by
    apply (s.finite_toSet.biUnion (fun x _ => finiteOrderSupport (a.pull (f x)))).subset
    intro P hp
    obtain ⟨x, hx', hm⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (a.f P.val)))
    exact Set.mem_iUnion₂.mpr ⟨x, hx', fun h0 => hp ((hg x P hm).trans (by simp [h0]))⟩
  refine ⟨Finsupp.ofSupportFinite g hfin, fun y => ?_, fun x => ?_⟩
  · exact ⟨a.f ⁻¹ᵁ V (a.f y), a.pull (f (a.f y)), hv _, (map_ne_zero_iff _ a.pull.injective).mpr
      (hf _), hg _⟩
  · exact ⟨V x, f x, hv x, hf x, he x, hg x⟩


/-- A generating section upstairs has no divisorial poles downstairs
after multiplication by the corresponding power of a local equation
for the pushforward. Its pullback bounds the coefficient at P. -/
theorem effective_difference (a : Modification W X) (hx : IsNormal X.S)
    (D : Divisor W) (hd : AmpleCartier a.f D) (E : Divisor X) (he : PushesTo a D E)
    (F : Divisor W)
    (hf : ∀ x : X.S, ∃ (V : X.S.Opens) (f : X.F), x ∈ V ∧ f ≠ 0 ∧
      (∀ Q : Prime X, Q.val ∈ V → E Q = (ord Q f : ℝ)) ∧
      (∀ P : Prime W, a.f P.val ∈ V → F P = (ord P (a.pull f) : ℝ))) : 0 ≤ F-D := by
  intro P
  obtain ⟨V, f, hv, hf0, hE, hF⟩ := hf (a.f P.val)
  obtain ⟨U, hU, hu, hUV⟩ := exists_isAffineOpen_mem_and_subset hv
  obtain ⟨m, s, A, hm, hs, hp, _, ha⟩ := hd.2 ⟨U, hU⟩ P.val hu
  obtain ⟨hs0, B, hB, hg⟩ := ((ha P.val).mp hp).2
  have ht := (map_ne_zero_iff _ a.pull.symm.injective).mpr hs0
  have reg (Q : Prime X) (hq : Q.val ∈ U) : 0 ≤ ord Q (f^m * a.pull.symm s) := by
    obtain ⟨z, hz⟩ := surjective a Q.val
    have hzc : Order.coheight (a.f z) = 1 := by rw [hz]; exact Q.property
    let Z : Prime W := ⟨z, coheight_one a hx z hzc⟩
    have hs' := (section_iff D (a.f ⁻¹ᵁ U) m s hs0).mp hs Z
      (show a.f z ∈ U by rwa [hz])
    have ho : ord Z s = ord Q (a.pull.symm s) := by
      have h := ord_pull a hx z hzc (a.pull.symm s)
      rw [a.pull.apply_symm_apply, hz] at h
      exact h
    rw [ho, he Q Z hz, hE Q (hUV hq)] at hs'
    unfold ord at hs' ⊢
    rw [Scheme.ord_mul (pow_ne_zero m hf0) ht, Scheme.ord_pow, add_comm]
    exact_mod_cast hs'
  have h := ord_pull_nonneg a hx U P hu _ (mul_ne_zero (pow_ne_zero m hf0) ht) reg
  rw [map_mul, map_pow, a.pull.apply_symm_apply, ord,
    Scheme.ord_mul (pow_ne_zero m ((map_ne_zero_iff _ a.pull.injective).mpr hf0)) hs0,
    Scheme.ord_pow] at h
  have h' : 0 ≤ (m : ℝ) * (ord P (a.pull f) : ℝ) + (ord P s : ℝ) := by
    unfold ord
    exact_mod_cast h
  change 0 ≤ F P - D P
  rw [hF P hv]
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < m by exact_mod_cast hm)
  linarith [hg P hB]

theorem polar (a : Modification W X) (hx : ∀ x, IsRegularLocalRing (X.S.presheaf.stalk x))
    (hw : ∀ w, IsRegularLocalRing (W.S.presheaf.stalk w)) :
    ∃ G : Divisor W, Cartier G ∧ 0 ≤ G ∧ AmpleCartier a.f (-G) ∧
      ∀ P ∈ G.support, Order.coheight (a.f P.val) ≠ 1 := by
  have hn := normal_of_regular (X := X) hx
  have hn' := normal_of_regular (X := W) hw
  obtain ⟨D, hd, _⟩ := Session3.effectiveAmple hn' a.projective
  obtain ⟨E, hei, he⟩ := push_integral a hn D hd.1
  obtain ⟨F, hF, hf⟩ := pull_cartier a hn E (Graphs.Regular.integralCartier hx E hei)
  refine ⟨F-D, cartier_sub hF hd.1, effective_difference a hn D hd E he F hf, ?_, ?_⟩
  · rw [neg_sub]
    apply ample_twist hn' a D F hd hF
    intro x
    obtain ⟨V, f, hv, hf0, _, hF⟩ := hf x
    exact ⟨V, a.pull f, hv, (map_ne_zero_iff _ a.pull.injective).mpr hf0, hF⟩
  · intro P hp hc
    let Q : Prime X := ⟨a.f P.val, hc⟩
    obtain ⟨V, f, hv, _, hE, hF⟩ := hf (a.f P.val)
    apply Finsupp.mem_support_iff.mp hp
    rw [Finsupp.sub_apply, he Q P rfl, hE Q hv, hF P hv]
    exact sub_eq_zero.mpr (congrArg Int.cast (ord_pull a hn P.val hc f))

end BCHM.Resolution
end
end
