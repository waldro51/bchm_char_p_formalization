module

public import BCHM.Session1.RealDegree
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic

/-! Clear poles on an affine chart and then along an ample section. The
exponent is locally chosen, so no relative Serre vanishing is needed. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Session1
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

theorem eqn_at_prime {P : Prime X} {D : Divisor X} {f : X.F} (hf : f ≠ 0)
    (h : D P = (ord P f : ℝ)) : LocalEquation D P.val f := by
  obtain ⟨G, hg, _⟩ := principalExists f hf
  have hZ : IsClosed (support (D-G)) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨⟨_, hZ.isOpen_compl⟩, ?_, hf, fun Q hQ => ?_⟩
  · intro hp
    obtain ⟨Q, hQ, hpQ⟩ := Set.mem_iUnion₂.mp hp
    have hle : P.val ≤ Q.val := specializes_iff_mem_closure.mpr hpQ
    have he : P = Q := by
      apply Subtype.ext
      by_contra hn
      have hl := Order.coheight_add_one_le (show P.val < Q.val from
        lt_iff_le_not_ge.mpr ⟨hle, fun h => hn (Specializes.antisymm h hle).eq⟩)
      rw [P.property, Q.property] at hl
      norm_num at hl
    subst Q
    exact (Finsupp.mem_support_iff.mp hQ) (by rw [Finsupp.sub_apply, h, hg.2, sub_self])
  · rw [← hg.2, ← sub_eq_zero, ← Finsupp.sub_apply]
    by_contra hn
    exact (show Q.val ∉ support (D-G) from hQ) (Set.mem_iUnion₂.mpr
      ⟨Q, Finsupp.mem_support_iff.mpr hn, subset_closure (Set.mem_singleton Q.val)⟩)

/-- The open of a generator has strictly positive complement at the prime points. -/
theorem generator_boundary {H : Divisor X} {m : ℕ} {s : X.F} (hs : s ≠ 0)
    {W : X.S.Opens} (h : IsSection H W m s) (P : Prime X) (hp : P.val ∈ W)
    (hn : ¬ GeneratesAt H m s P.val) : 0 < (ord P s : ℝ) + m * H P := by
  have hle : 0 ≤ (ord P s : ℝ) + m * H P := by
    have hr := (h.resolve_left hs) P hp
    have hr' : 0 ≤ (ord P s : ℝ) + (⌊(m : ℝ) * H P⌋ : ℤ) := by exact_mod_cast hr
    exact hr'.trans (add_le_add_right (Int.floor_le _) _)
  refine lt_of_le_of_ne hle fun e => hn ?_
  have he : (m • H) P = (ord P s⁻¹ : ℝ) := by
    rw [Finsupp.smul_apply, nsmul_eq_mul, ord, Scheme.ord_inv, Int.cast_neg]
    exact eq_neg_of_add_eq_zero_right e.symm
  obtain ⟨V, hv, _, hh'⟩ := eqn_at_prime (inv_ne_zero hs) he
  refine ⟨hs, V, hv, fun Q hQ => ?_⟩
  have he' := hh' Q hQ
  rw [Finsupp.smul_apply, nsmul_eq_mul, ord, Scheme.ord_inv, Int.cast_neg] at he'
  rw [he']
  exact add_neg_cancel _

theorem clear_poles {V W : X.S.Opens} (D H : Divisor X) (f g : X.F)
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hc : ∀ P : Prime X, P.val ∈ V → 0 ≤ (ord P f : ℝ) + D P)
    (hz : ∀ P : Prime X, P.val ∈ V → (ord P g : ℝ) + H P = 0)
    (hp : ∀ P : Prime X, P.val ∈ W → P.val ∉ V → 0 < (ord P g : ℝ) + H P) :
    ∃ n : ℕ, ∀ P : Prime X, P.val ∈ W →
      0 ≤ (ord P (f * g ^ n) : ℝ) + (D + n • H) P := by
  obtain ⟨L, hl, _⟩ := principalExists f hf
  have h (P : Prime X) : ∀ᶠ n : ℕ in atTop, P.val ∈ W →
      0 ≤ (L+D) P + n * ((ord P g : ℝ) + H P) := by
    by_cases hw : P.val ∈ W
    · by_cases hv : P.val ∈ V
      · exact Eventually.of_forall fun n _ => by
          simpa [hz P hv, hl.2] using hc P hv
      have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (hp P hw hv)
      exact (ht.eventually (eventually_ge_atTop (-((L+D) P)))).mono fun n hn _ =>
        neg_le_iff_add_nonneg'.mp hn
    exact Eventually.of_forall fun _ he => (hw he).elim
  obtain ⟨n, hn⟩ := ((L+D).support.finite_toSet.eventually_all.mpr fun P _ => h P).exists
  refine ⟨n, fun P hw => ?_⟩
  have h' : 0 ≤ (L+D) P + n * ((ord P g : ℝ) + H P) := by
    by_cases hm : P ∈ (L+D).support
    · exact hn P hm hw
    rw [Finsupp.notMem_support_iff.mp hm, zero_add]
    apply mul_nonneg (Nat.cast_nonneg _)
    by_cases hv : P.val ∈ V
    · exact (hz P hv).ge
    exact (hp P hw hv).le
  rw [Finsupp.add_apply, hl.2] at h'
  rw [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, ord,
    Scheme.ord_mul hf (pow_ne_zero _ hg), Scheme.ord_pow]
  push_cast
  unfold ord at h'
  linarith

theorem basic_boundary {A : X.S.Opens} (hx : IsNormal X.S)
    (q : Γ(X.S,A)) (x : X.S) (hxq : x ∈ X.S.basicOpen q) :
    ∃ g : X.F, g ≠ 0 ∧ (∀ P : Prime X, P.val ∈ X.S.basicOpen q → ord P g = 0) ∧
      ∀ P : Prime X, P.val ∈ A → P.val ∉ X.S.basicOpen q → 0 < ord P g := by
  have hxA := X.S.basicOpen_le q hxq
  have : Nonempty A := ⟨⟨x,hxA⟩⟩
  have hn : X.S.germToFunctionField A q ≠ 0 := by
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hxA]
    exact Scheme.algebraMap_functionField_ne_zero ((X.S.mem_basicOpen q x hxA).mp hxq).ne_zero
  refine ⟨_, hn, fun P hp => ?_, fun P hp hP => ?_⟩
  · have h := X.S.basicOpen_le q hp
    rw [ord, ← X.S.algebraMap_germ_eq_germToFunctionField h]
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit ((X.S.mem_basicOpen q P.val h).mp hp)
  · have := primeStalkDVR hx P
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hp] at hn ⊢
    have hg : X.S.presheaf.germ A P.val hp q ≠ 0 := fun h => hn (by rw [h,map_zero])
    exact (Scheme.mem_maximalIdeal_iff_one_le_ord hg).mp
      (fun hu => hP ((X.S.mem_basicOpen q P.val hp).mpr hu))

theorem chart_section {D : Divisor X} (hx : IsNormal X.S) (hd : Cartier D)
    {A : X.S.Opens} (ha : IsAffineOpen A) {x : X.S} (hxA : x ∈ A) :
    ∃ t : X.F, (∀ P : Prime X, P.val ∈ A → 0 ≤ (ord P t : ℝ) + D P) ∧
      GeneratesAt D 1 t x := by
  obtain ⟨B, u, hxB, hu, he⟩ := hd x
  obtain ⟨q, hq, hxq⟩ := ha.exists_basicOpen_le (V := B) ⟨x, hxB⟩ hxA
  obtain ⟨g, hg, hz, hp⟩ := basic_boundary hx q x hxq
  obtain ⟨n, hn⟩ := clear_poles (V := X.S.basicOpen q) (W := A) D 0 u⁻¹ g
    (inv_ne_zero hu) hg (fun P h => by simp [he P (hq h), ord])
    (fun P h => by simp [hz P h]) (fun P h h' => by
      rw [Finsupp.zero_apply, add_zero]
      exact_mod_cast hp P h h')
  refine ⟨_, by simpa only [smul_zero,add_zero] using hn, mul_ne_zero (inv_ne_zero hu)
    (pow_ne_zero n hg), X.S.basicOpen q, hxq, fun P h => ?_⟩
  have e : Scheme.ord g P.val = 0 := hz P h
  rw [he P (hq h), ord, Scheme.ord_mul (inv_ne_zero hu) (pow_ne_zero _ hg),
    Scheme.ord_inv, Scheme.ord_pow, e]
  simp [ord]

theorem local_section {D H : Divisor X} (hx : IsNormal X.S) (hd : Cartier D)
    (hh : AmpleCartier π H) (V : U.S.affineOpens) (x : X.S) (hv : π x ∈ V.val) :
    ∃ (n : ℕ) (w : X.F) (B : X.S.Opens), x ∈ B ∧ B ≤ π ⁻¹ᵁ V.val ∧
      IsSection (D + n • H) (π ⁻¹ᵁ V.val) 1 w ∧ ∀ y ∈ B, GeneratesAt (D + n • H) 1 w y := by
  obtain ⟨m, s, A, _, hs, hxa, ha, he⟩ := hh.2 V x hv
  have hs0 := ((he x).mp hxa).2.1
  obtain ⟨t, ht, ht0, B, hxb, hb⟩ := chart_section hx hd ha hxa
  have hA (P : Prime X) (hp : P.val ∈ A) : (ord P s : ℝ) + (m • H) P = 0 := by
    obtain ⟨_, W, hw, hw'⟩ := ((he _).mp hp).2
    simpa only [Finsupp.smul_apply, nsmul_eq_mul] using hw' P hw
  obtain ⟨n, hn⟩ := clear_poles (V := A) (W := π ⁻¹ᵁ V.val) D (m • H) t s ht0 hs0 ht hA
    (fun P hp h => by
      rw [Finsupp.smul_apply, nsmul_eq_mul]
      exact generator_boundary hs0 hs P hp (fun hg => h ((he _).mpr ⟨hp,hg⟩)))
  have hw := mul_ne_zero ht0 (pow_ne_zero n hs0)
  refine ⟨n * m, t * s ^ n, A ⊓ B, ⟨hxa,hxb⟩, fun y hy => ((he y).mp hy.1).1, ?_, ?_⟩
  · rw [unroundedSectionTest _ _ _ _ hw, mul_smul]
    simpa only [Nat.cast_one, one_mul] using hn
  · intro y hy
    refine ⟨hw, A ⊓ B, hy, fun P hp => ?_⟩
    have h1 := hb P hp.2
    have h2 := hA P hp.1
    rw [Nat.cast_one, one_mul] at h1
    rw [Nat.cast_one, one_mul, mul_smul, Finsupp.add_apply, Finsupp.smul_apply,
      nsmul_eq_mul, ord, Scheme.ord_mul ht0 (pow_ne_zero _ hs0), Scheme.ord_pow]
    push_cast at h2 ⊢
    unfold ord at h1 h2
    linarith [congrArg (fun z : ℝ => (n : ℝ) * z) h2]

end BCHM.Session1
end
