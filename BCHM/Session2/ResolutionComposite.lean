module

public import BCHM.Session2.ResolutionPolar
public import BCHM.Session3.Rational
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Recover the affine-section criterion for an integral ample divisor. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Resolution
variable {k : Type u} [Field k] {X Y T W : Variety k}
variable {π : W.S ⟶ X.S}

/-- Products of sections of the two summands have as generation locus
the intersection of the two affine opens. -/
theorem ample_add [IsSeparated π] {D E : Divisor W} (hd : AmpleCartier π D)
    (he : AmpleCartier π E) : AmpleCartier π (D+E) := by
  refine ⟨Comparison.cartierAdd hd.1 he.1, fun U x hx => ?_⟩
  obtain ⟨m, f, A, hm, hf, hA, ha, ha'⟩ := hd.2 U x hx
  obtain ⟨n, g, B, hn, hg, hB, hb, hb'⟩ := he.2 U x hx
  have hf0 := ((ha' x).mp hA).2.1
  have hg0 := ((hb' x).mp hB).2.1
  have hf' := (section_iff _ _ _ _ hf0).mp hf
  have hg' := (section_iff _ _ _ _ hg0).mp hg
  let t := f^n * g^m
  have ht : t ≠ 0 := mul_ne_zero (pow_ne_zero n hf0) (pow_ne_zero m hg0)
  have ho (P : Prime W) : (ord P t : ℝ) + ↑(m*n) * (D+E) P =
      n * ((ord P f : ℝ) + m * D P) + m * ((ord P g : ℝ) + n * E P) := by
    simp only [t, ord, Scheme.ord_mul (pow_ne_zero n hf0) (pow_ne_zero m hg0), Scheme.ord_pow,
      Finsupp.add_apply]
    push_cast
    ring
  refine ⟨m*n, t, A ⊓ B, Nat.mul_pos hm hn, (section_iff _ _ _ _ ht).mpr ?_,
    ⟨hA, hB⟩, ?_, fun y => ?_⟩
  · intro P hp
    rw [ho]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf' P hp))
      (mul_nonneg (Nat.cast_nonneg _) (hg' P hp))
  · exact (isAffineHom_diagonal_iff (f := π)).mp inferInstance U.val U.property
      A (fun z hz => ((ha' z).mp hz).1) B (fun z hz => ((hb' z).mp hz).1) ha hb
  · constructor
    · rintro ⟨hy, hy'⟩
      obtain ⟨hv, _, V, hV, h₁⟩ := (ha' y).mp hy
      obtain ⟨_, _, L, hL, h₂⟩ := (hb' y).mp hy'
      refine ⟨hv, ht, V ⊓ L, ⟨hV, hL⟩, fun P hp => ?_⟩
      rw [ho, h₁ P hp.1, h₂ P hp.2, mul_zero, mul_zero, add_zero]
    · rintro ⟨hy, _, V, hV, hv⟩
      have hz (P : Prime W) (hp : P.val ∈ V ⊓ π ⁻¹ᵁ U.val) :
          (ord P f : ℝ) + m * D P = 0 ∧ (ord P g : ℝ) + n * E P = 0 := by
        have h := hv P hp.1
        rw [ho] at h
        obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (hf' P hp.2))
          (mul_nonneg (Nat.cast_nonneg _) (hg' P hp.2))).mp h
        exact ⟨(mul_eq_zero.mp h₁).resolve_left (Nat.cast_ne_zero.mpr hn.ne'),
          (mul_eq_zero.mp h₂).resolve_left (Nat.cast_ne_zero.mpr hm.ne')⟩
      exact ⟨(ha' y).mpr ⟨hy, hf0, V ⊓ π ⁻¹ᵁ U.val, ⟨hV, hy⟩, fun P hp => (hz P hp).1⟩,
        (hb' y).mpr ⟨hy, hg0, V ⊓ π ⁻¹ᵁ U.val, ⟨hV, hy⟩, fun P hp => (hz P hp).2⟩⟩

theorem ample_nat [IsSeparated π] {D : Divisor W} (h : AmpleCartier π D) {n : ℕ}
    (hn : 0 < n) : AmpleCartier π (n • D) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using h
  | succ n hn ih => rw [succ_nsmul]; exact ample_add ih h

theorem ample_of_nat {D : Divisor W} (hc : Cartier D) {n : ℕ} (hn : 0 < n)
    (h : AmpleCartier π (n • D)) : AmpleCartier π D := by
  refine ⟨hc, fun U x hx => ?_⟩
  obtain ⟨m,f,A,hm,hf,ha,hA,hg⟩ := h.2 U x hx
  refine ⟨m*n,f,A,Nat.mul_pos hm hn,?_,ha,hA,?_⟩
  · simpa only [IsSection, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_mul, mul_assoc] using hf
  · simpa only [GeneratesAt, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_mul, mul_assoc] using hg

private theorem ample_sum [IsSeparated π] {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (A : ι → Divisor W) (h : ∀ i, AmpleCartier π (A i)) :
    AmpleCartier π (∑ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rcases s.eq_empty_or_nonempty with rfl | h'
    · simpa using h i
    exact ample_add (h i) (ih h')

theorem ample_cartier [IsSeparated π] (D : Divisor W) (hc : Cartier D) (ha : Ample π D) :
    AmpleCartier π D := by
  obtain ⟨r, c, A, hA, he⟩ := ha
  let d : Fin (r+2) → ℝ := Fin.cons 1 c
  have hd (i : Fin (r+2)) : 0 < d i := by
    cases i using Fin.cases with
    | zero => exact one_pos
    | succ i => simpa [d] using (hA i).1
  obtain ⟨φ, n, hφ, hn⟩ := integerFunctional d (Finset.univ.image d) (by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hd i)
  have hp (i) : 0 < n i := by
    have h := hφ (d i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [hn] at h
    exact_mod_cast h
  have hp' (i) : 0 < (n i).toNat := by have := hp i; omega
  have hm (i) (m : ℤ) : φ (d i * (m : ℝ)) = ((n i).toNat : ℚ) * (m : ℚ) := by
    rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, hn, mul_comm]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (hp i).le]
  have eq : (n 0).toNat • D = ∑ i, (n i.succ).toNat • A i := by
    ext P
    obtain ⟨a, ha⟩ := Comparison.integralOfCartier hc P
    choose b hb using fun i => Comparison.integralOfCartier (hA i).2.1 P
    have h : d 0 * (a : ℝ) = ∑ i, d i.succ * (b i : ℝ) := by
      have h' := DFunLike.congr_fun he P
      simpa only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, ha, hb, d,
        Fin.cons_zero, Fin.cons_succ, one_mul] using h'
    have h' := congrArg φ h
    rw [hm, map_sum] at h'
    simp only [hm] at h'
    simp only [Finset.sum_apply', Finsupp.smul_apply, nsmul_eq_mul, ha, hb]
    exact_mod_cast h'
  apply ample_of_nat hc (hp' 0)
  rw [eq]
  exact ample_sum _ Finset.univ_nonempty _ fun i => ample_nat (hA i).2 (hp' i.succ)


/-- Pull back a section, including the exact locus on which it generates. -/
theorem pull_section (a : Modification W X) (hx : IsNormal X.S) (hw : IsNormal W.S)
    (D : Divisor X) (F : Divisor W) (U : X.S.Opens) (m : ℕ) (s : X.F)
    (hs0 : s ≠ 0) (hs : IsSection D U m s)
    (hf : ∀ x : X.S, ∃ (V : X.S.Opens) (f : X.F), x ∈ V ∧ f ≠ 0 ∧
      (∀ Q : Prime X, Q.val ∈ V → D Q = (ord Q f : ℝ)) ∧
      (∀ P : Prime W, a.f P.val ∈ V → F P = (ord P (a.pull f) : ℝ))) :
    IsSection F (a.f ⁻¹ᵁ U) m (a.pull s) ∧ ∀ y : W.S, a.f y ∈ U →
      (GeneratesAt F m (a.pull s) y ↔ GeneratesAt D m s (a.f y)) := by
  have ht := (map_ne_zero_iff _ a.pull.injective).mpr hs0
  have hl (x : X.S) (hxU : x ∈ U) :
      ∃ (V : X.S.Opens) (_ : Nonempty V) (r : Γ(X.S,V)), x ∈ V ∧
        (∀ Q : Prime X, Q.val ∈ V →
          (ord Q s : ℝ) + m * D Q = ord Q (X.S.germToFunctionField V r)) ∧
        (∀ P : Prime W, a.f P.val ∈ V →
          (ord P (a.pull s) : ℝ) + m * F P = ord P (a.pull (X.S.germToFunctionField V r))) ∧
        X.S.germToFunctionField V r ≠ 0 := by
    obtain ⟨V, f, hv, h0, he, he'⟩ := hf x
    have : Nonempty (V ⊓ U : X.S.Opens) := ⟨⟨x, hv, hxU⟩⟩
    have hn : s*f^m ≠ 0 := mul_ne_zero hs0 (pow_ne_zero _ h0)
    have ho (Q : Prime X) (hq : Q.val ∈ V) :
        (ord Q s : ℝ) + m * D Q = ord Q (s*f^m) := by
      rw [he Q hq]
      simp only [ord, Scheme.ord_mul hs0 (pow_ne_zero _ h0), Scheme.ord_pow]
      push_cast
      rfl
    obtain ⟨r, hr⟩ := exists_regular_section hx (V ⊓ U) (s*f^m) (by
      intro Q hq
      have h := (section_iff _ _ _ _ hs0).mp hs Q hq.2
      rw [ho Q hq.1] at h
      exact_mod_cast h)
    refine ⟨V ⊓ U, inferInstance, r, ⟨hv, hxU⟩,
      fun Q hq => by rw [hr]; exact ho Q hq.1, ?_, hr.symm ▸ hn⟩
    intro P hp
    rw [hr, he' P hp.1, map_mul, map_pow]
    simp only [ord, Scheme.ord_mul ht
      (pow_ne_zero m ((map_ne_zero_iff _ a.pull.injective).mpr h0)), Scheme.ord_pow]
    push_cast
    rfl
  refine ⟨(section_iff _ _ _ _ ht).mpr ?_, ?_⟩
  · intro P hp
    obtain ⟨V, hV, r, hv, _, he, h0⟩ := hl (a.f P.val) hp
    rw [he P hv]
    have h := ord_pull_nonneg a hx V P hv _ h0 fun Q hq => by
      have hn : X.S.presheaf.germ V Q.val hq r ≠ 0 := fun h =>
        h0 ((X.S.algebraMap_germ_eq_germToFunctionField hq r).symm.trans (by rw [h, map_zero]))
      rw [ord, ← X.S.algebraMap_germ_eq_germToFunctionField hq]
      exact Scheme.ord_algebraMap_nonneg hn
    exact_mod_cast h
  intro y hy
  obtain ⟨V, hV, r, hv, hd, he, h0⟩ := hl (a.f y) hy
  have hgr (z : W.S) (hz : a.f z ∈ V) :
      algebraMap (W.S.presheaf.stalk z) W.S.functionField
        (a.f.stalkMap z (X.S.presheaf.germ V _ hz r)) =
      a.pull (X.S.germToFunctionField V r) := by
    rw [← stalk_comm, X.S.algebraMap_germ_eq_germToFunctionField hz]
  constructor
  · rintro ⟨_, A, ha, hh⟩
    obtain ⟨t, hu, heq⟩ := Session3.ChartDivisor.germ_unit_of_order_zero hw
      (show y ∈ A ⊓ a.f ⁻¹ᵁ V from ⟨ha, hv⟩) _ ((map_ne_zero_iff _ a.pull.injective).mpr h0)
      (fun P hp => by
        have h := hh P hp.1
        rw [he P hp.2] at h
        exact_mod_cast h)
    have hh' := (FaithfulSMul.algebraMap_injective (W.S.presheaf.stalk y) W.S.functionField)
      ((hgr y hv).trans heq.symm)
    have hunit := isUnit_of_map_unit (a.f.stalkMap y).hom _ (hh'.symm ▸ hu)
    refine ⟨hs0, X.S.basicOpen r, (X.S.mem_basicOpen r _ hv).mpr hunit, fun Q hq => ?_⟩
    have hv' := X.S.basicOpen_le r hq
    rw [hd Q hv', ord, ← X.S.algebraMap_germ_eq_germToFunctionField hv',
      Scheme.ord_algebraMap_eq_zero_of_isUnit ((X.S.mem_basicOpen r _ hv').mp hq), Int.cast_zero]
  · rintro ⟨_, A, ha, hh⟩
    refine ⟨ht, a.f ⁻¹ᵁ (A ⊓ V), ⟨ha, hv⟩, fun P hp => ?_⟩
    obtain ⟨t, hu, heq⟩ := Session3.ChartDivisor.germ_unit_of_order_zero hx
      (show a.f P.val ∈ A ⊓ V from hp) _ h0 (fun Q hq => by
        have h := hh Q hq.1
        rw [hd Q hq.2] at h
        exact_mod_cast h)
    rw [he P hp.2, ← heq, stalk_comm, ord,
      Scheme.ord_algebraMap_eq_zero_of_isUnit (hu.map (a.f.stalkMap P.val).hom), Int.cast_zero]


private theorem generates_prime {D : Divisor W} {m : ℕ} {s : W.F} {P : Prime W}
    (hs : s ≠ 0) (hp : (ord P s : ℝ) + m * D P = 0) : GeneratesAt D m s P.val := by
  let S := {Q : Prime W | (ord Q s : ℝ) + m * D Q ≠ 0}
  have hf : S.Finite := ((finiteOrderSupport s).union D.support.finite_toSet).subset (by
    intro Q h
    by_contra hh
    exact h (by simp [show ord Q s = 0 from not_ne_iff.mp (fun h => hh (Or.inl h)),
      Finsupp.notMem_support_iff.mp (show Q ∉ D.support from fun h => hh (Or.inr h))]))
  let A : W.S.Opens := ⟨(⋃ Q ∈ S, Q.locus)ᶜ,
    (hf.isClosed_biUnion fun _ _ => isClosed_closure).isOpen_compl⟩
  refine ⟨hs, A, ?_, fun Q hq => Classical.byContradiction fun hn =>
    hq (Set.mem_iUnion₂.mpr ⟨Q, hn, subset_closure (Set.mem_singleton _)⟩)⟩
  intro h
  obtain ⟨Q, hQ, hpq⟩ := Set.mem_iUnion₂.mp h
  have hle := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hpq)
  have hne : P.val ≠ Q.val := fun h => hQ ((show P = Q from Subtype.ext h) ▸ hp)
  have hc := Order.coheight_add_one_le (show P.val < Q.val from
    lt_iff_le_not_ge.mpr ⟨hle, fun h => hne ((Scheme.le_iff_specializes.mp h).antisymm
      (Scheme.le_iff_specializes.mp hle)).eq⟩)
  rw [P.property, Q.property] at hc
  norm_num at hc

theorem extend_product (D H : Divisor W) (hd : Cartier D)
    (U V A : W.S.Opens) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (s t : W.F) (hs : s ≠ 0) (ht : t ≠ 0)
    (hsec : IsSection D U m s) (htsec : IsSection H V n t)
    (hv : ∀ y, y ∈ V ↔ y ∈ U ∧ GeneratesAt D m s y)
    (ha : ∀ y, y ∈ A ↔ y ∈ V ∧ GeneratesAt H n t y) :
    ∃ M : ℕ, ∀ N ≥ M, ∃ f : W.F, IsSection (H + N • D) U (m*n) f ∧
      ∀ y, y ∈ A ↔ y ∈ U ∧ GeneratesAt (H + N • D) (m*n) f y := by
  obtain ⟨M, hM⟩ := bound_orders (t^m) H (m*n)
  have hdz (P : Prime W) (hp : P.val ∈ V) :
      (ord P s : ℝ) + m * D P = 0 := by
    obtain ⟨_, _, Z, hZ, hz⟩ := (hv _).mp hp
    exact hz P hZ
  have hdp (P : Prime W) (hp : P.val ∈ U) (hp' : P.val ∉ V) :
      1 ≤ (ord P s : ℝ) + m * D P := by
    have h := (section_iff _ _ _ _ hs).mp hsec P hp
    have hne : 0 ≠ (ord P s : ℝ) + m * D P :=
      fun he => hp' ((hv _).mpr ⟨hp, generates_prime hs he.symm⟩)
    obtain ⟨d, hd⟩ := Comparison.integralOfCartier hd P
    rw [hd] at h hne ⊢
    have h' : (0 : ℤ) < ord P s + m * d := by exact_mod_cast lt_of_le_of_ne h hne
    exact_mod_cast (show 1 ≤ ord P s + (m : ℤ) * d from h')
  refine ⟨M, fun N hN => ?_⟩
  let f := t^m * s^(n*N)
  have hf : f ≠ 0 := mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ hs)
  let val (P : Prime W) := (ord P f : ℝ) + ↑(m*n) * (H + N • D) P
  have hval (P : Prime W) :
      val P = ((ord P (t^m) : ℝ) + ↑(m*n) * H P) +
        ↑n * ↑N * ((ord P s : ℝ) + m * D P) := by
    simp only [val, f, ord, Scheme.ord_mul (pow_ne_zero m ht) (pow_ne_zero (n*N) hs),
      Scheme.ord_pow, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  have hin (P : Prime W) (hp : P.val ∈ V) :
      val P = m * ((ord P t : ℝ) + n * H P) := by
    rw [hval, hdz P hp, mul_zero, add_zero, ord, Scheme.ord_pow, ord]
    push_cast
    ring
  have hout (P : Prime W) (hp : P.val ∈ U) (hp' : P.val ∉ V) : 0 < val P := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm' : (M : ℝ) ≤ N := by exact_mod_cast hN
    have hle : (M : ℝ) ≤ ↑n * ↑N * ((ord P s : ℝ) + m * D P) := by
      calc
        _ ≤ 1 * (N : ℝ) * 1 := by simpa using hm'
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg _))
          (hdp P hp hp') zero_le_one (by positivity)
    rw [hval]
    linarith only [hM P, hle]
  refine ⟨f, (section_iff _ _ _ _ hf).mpr ?_, fun y => ?_⟩
  · intro P hp
    change 0 ≤ val P
    by_cases hP : P.val ∈ V
    · rw [hin P hP]
      exact mul_nonneg (by positivity) ((section_iff _ _ _ _ ht).mp htsec P hP)
    exact (hout P hp hP).le
  rw [ha]
  constructor
  · rintro ⟨hy, _, Z, hz, hZ⟩
    refine ⟨((hv y).mp hy).1, hf, V ⊓ Z, ⟨hy, hz⟩, fun P hp => ?_⟩
    change val P = 0
    rw [hin P hp.1, hZ P hp.2, mul_zero]
  · rintro ⟨hy, _, Z, hz, hZ⟩
    have hmem (P : Prime W) (hp : P.val ∈ Z ⊓ U) : P.val ∈ V :=
      Classical.byContradiction fun h => (hout P hp.2 h).ne' (hZ P hp.1)
    refine ⟨(hv y).mpr ⟨hy, hs, Z ⊓ U, ⟨hz, hy⟩, fun P hp => hdz P (hmem P hp)⟩,
      ht, Z ⊓ U, ⟨hz, hy⟩, fun P hp => ?_⟩
    exact (mul_eq_zero.mp ((hin P (hmem P hp)).symm.trans (hZ P hp.1))).resolve_left
      (Nat.cast_ne_zero.mpr hm.ne')


/-- It suffices to exhibit the affine generation opens locally on any
affine cover of the target. -/
theorem ample_of_cover (a : Modification W X) (hw : IsNormal W.S)
    (H : Divisor W) (hc : Cartier H)
    (h : ∀ x : W.S, ∃ (U : X.S.affineOpens) (m : ℕ) (s : W.F) (A : W.S.Opens),
      0 < m ∧ IsSection H (a.f ⁻¹ᵁ U.val) m s ∧ x ∈ A ∧ IsAffineOpen A ∧
      ∀ y : W.S, y ∈ A ↔ a.f y ∈ U.val ∧ GeneratesAt H m s y) : AmpleCartier a.f H := by
  refine ⟨hc, fun V x hx => ?_⟩
  obtain ⟨U, m, s, A, hm, hs, hA, ha, hg⟩ := h x
  obtain ⟨hu, hs0, _⟩ := (hg x).mp hA
  obtain ⟨g, g', he, hxg⟩ :=
    exists_basicOpen_le_affine_inter V.property U.property (a.f x) ⟨hx, hu⟩
  let r := a.f.app V.val g
  have hr : W.S.basicOpen r = a.f ⁻¹ᵁ X.S.basicOpen g := (a.f.preimage_basicOpen g).symm
  have hx' : x ∈ W.S.basicOpen r := by rw [hr]; exact hxg
  have hr0 : r ≠ 0 := fun h => by rw [h, Scheme.basicOpen_zero] at hx'; exact hx'.elim
  have hr' : W.S.basicOpen r = W.S.basicOpen (a.f.app U.val g') := by
    rw [hr, he, Scheme.preimage_basicOpen]
  have hle : W.S.basicOpen r ≤ a.f ⁻¹ᵁ U.val := hr'.le.trans (W.S.basicOpen_le _)
  have : Nonempty (a.f ⁻¹ᵁ V.val) := ⟨⟨x, hx⟩⟩
  have hsec := (section_iff H (W.S.basicOpen r) m s hs0).mpr fun P hP =>
    (section_iff _ _ _ _ hs0).mp hs P (hle hP)
  obtain ⟨t, ht, ht'⟩ := extend_basic hw H H _ r hr0 m s s hs0 hs0 hsec (by intros; rfl)
  refine ⟨m, t, A ⊓ W.S.basicOpen r, hm, ht, ⟨hA, hx'⟩, ?_, fun y => ?_⟩
  · have hA' : A ≤ a.f ⁻¹ᵁ U.val := fun z hz => ((hg z).mp hz).1
    rw [hr', ← W.S.basicOpen_res (a.f.app U.val g') (homOfLE hA').op]
    exact ha.basicOpen _
  · constructor
    · rintro ⟨hy, hy'⟩
      have hv := W.S.basicOpen_le r hy'
      exact ⟨hv, (ht' y hv).mpr ⟨hy', ((hg y).mp hy).2⟩⟩
    · rintro ⟨hv, hy⟩
      obtain ⟨h',h''⟩ := (ht' y hv).mp hy
      exact ⟨(hg y).mpr ⟨hle h', h''⟩, h'⟩

theorem ample_composite_tail (u : Modification Y X) (v : Modification W Y) (a : Modification W X)
    (h : v.f ≫ u.f = a.f) (hy : IsNormal Y.S) (hw : IsNormal W.S)
    (D : Divisor Y) (F H : Divisor W) (hd : AmpleCartier u.f D)
    (hF : Cartier F) (hh : AmpleCartier v.f H)
    (hf : ∀ x : Y.S, ∃ (V : Y.S.Opens) (f : Y.F), x ∈ V ∧ f ≠ 0 ∧
      (∀ Q : Prime Y, Q.val ∈ V → D Q = (ord Q f : ℝ)) ∧
      (∀ P : Prime W, v.f P.val ∈ V → F P = (ord P (v.pull f) : ℝ))) :
    ∃ n : ℕ, ∀ N ≥ n, AmpleCartier a.f (H + N • F) := by
  have localChart (x : W.S) :
      ∃ (U : X.S.affineOpens) (A : W.S.Opens) (m M : ℕ), x ∈ A ∧ IsAffineOpen A ∧ 0 < m ∧
        ∀ N ≥ M, ∃ f : W.F, IsSection (H + N • F) (a.f ⁻¹ᵁ U.val) m f ∧
          ∀ y, y ∈ A ↔ a.f y ∈ U.val ∧ GeneratesAt (H + N • F) m f y := by
    obtain ⟨U, hU, hu, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (u.f (v.f x)))
    obtain ⟨m, s, V, hm, hs, hv, hV, hvs⟩ := hd.2 ⟨U,hU⟩ (v.f x) hu
    obtain ⟨n, t, A, hn, ht, ha, hA, hat⟩ := hh.2 ⟨V,hV⟩ x hv
    have hs0 := ((hvs _).mp hv).2.1
    have ht0 := ((hat _).mp ha).2.1
    obtain ⟨hsec, hgen⟩ := pull_section v hy hw D F _ m s hs0 hs hf
    have he (y : W.S) : y ∈ v.f ⁻¹ᵁ V ↔
        y ∈ v.f ⁻¹ᵁ u.f ⁻¹ᵁ U ∧ GeneratesAt F m (v.pull s) y := by
      rw [show (y ∈ v.f ⁻¹ᵁ V) = (v.f y ∈ V) from rfl, hvs]
      exact and_congr_right fun h => (hgen y h).symm
    obtain ⟨M, he'⟩ := extend_product F H hF _ _ A m n hm hn _ t
      ((map_ne_zero_iff _ v.pull.injective).mpr hs0) ht0 hsec ht he hat
    refine ⟨⟨U,hU⟩, A, m*n, M, ha, hA, Nat.mul_pos hm hn, ?_⟩
    rw [← h]
    exact he'
  choose U A m M hx ha hm hloc using localChart
  have := W.compact
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (A x : Set W.S))
    (fun x => (A x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨s.sup M, fun N hN => ample_of_cover a hw _ (Comparison.cartierAdd hh.1 (Comparison.cartierNat hF N)) ?_⟩
  intro y
  obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  obtain ⟨f, hsec, hg⟩ := hloc x N ((Finset.le_sup hxs).trans hN)
  exact ⟨U x, m x, f, A x, hm x, hsec, hyx, ha x, hg⟩

theorem ample_composite (u : Modification Y X) (v : Modification W Y) (a : Modification W X)
    (h : v.f ≫ u.f = a.f) (hy : IsNormal Y.S) (hw : IsNormal W.S)
    (D : Divisor Y) (F H : Divisor W) (hd : AmpleCartier u.f D)
    (hF : Cartier F) (hh : AmpleCartier v.f H)
    (hf : ∀ x : Y.S, ∃ (V : Y.S.Opens) (f : Y.F), x ∈ V ∧ f ≠ 0 ∧
      (∀ Q : Prime Y, Q.val ∈ V → D Q = (ord Q f : ℝ)) ∧
      (∀ P : Prime W, v.f P.val ∈ V → F P = (ord P (v.pull f) : ℝ))) :
    ∃ N : ℕ, AmpleCartier a.f (H + N • F) := by
  obtain ⟨n, hn⟩ := ample_composite_tail u v a h hy hw D F H hd hF hh hf
  exact ⟨n, hn n le_rfl⟩

/-- An effective relatively anti-ample divisor on a modification of a normal
scheme contains every exceptional divisor. Where a generating section is
a unit on the base, the whole inverse image lies in its affine chart.
The resulting affine proper birational morphism is an isomorphism. -/
theorem support_full (a : Modification W X) (hx : IsNormal X.S) (hw : IsNormal W.S)
    (G : Divisor W) (he : 0 ≤ G) (ha : AmpleCartier a.f (-G))
    (P : Prime W) (hp : G P = 0) : Order.coheight (a.f P.val) = 1 := by
  obtain ⟨U, hU, hu, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (a.f P.val))
  obtain ⟨m, s, A, _, hs, hP, hA, hg⟩ := ha.2 ⟨U,hU⟩ P.val hu
  obtain ⟨hs0, B, hB, hb⟩ := ((hg _).mp hP).2
  have h0 : ord P s = 0 := by simpa [hp] using hb P hB
  have hsec := (section_iff (-G) (a.f ⁻¹ᵁ U) m s hs0).mp hs
  have hnon (Q : Prime X) (hq : Q.val ∈ U) : 0 ≤ ord Q (a.pull.symm s) := by
    obtain ⟨z, hz⟩ := surjective a Q.val
    have hzc : Order.coheight (a.f z) = 1 := by rw [hz]; exact Q.property
    let Z : Prime W := ⟨z, coheight_one a hx z hzc⟩
    have h := hsec Z (show a.f z ∈ U by rwa [hz])
    rw [Finsupp.neg_apply, mul_neg, ← sub_eq_add_neg] at h
    have h' : (0 : ℝ) ≤ ord Z s :=
      le_trans (mul_nonneg (Nat.cast_nonneg _) (show 0 ≤ G Z from he Z)) (sub_nonneg.mp h)
    have ho : ord Z s = ord Q (a.pull.symm s) := by
      have h := ord_pull a hx z hzc (a.pull.symm s)
      rw [a.pull.apply_symm_apply, hz] at h
      exact h
    rw [ho] at h'
    exact_mod_cast h'
  have : Nonempty U := ⟨⟨a.f P.val, hu⟩⟩
  obtain ⟨r, hr⟩ := exists_regular_section hx U (a.pull.symm s) hnon
  let V := X.S.basicOpen r
  have ht (z : W.S) (hz : a.f z ∈ U) : algebraMap (W.S.presheaf.stalk z) W.S.functionField
      (a.f.stalkMap z (X.S.presheaf.germ U _ hz r)) = s := by
    rw [← stalk_comm, X.S.algebraMap_germ_eq_germToFunctionField hz, hr, a.pull.apply_symm_apply]
  have hv : a.f P.val ∈ V := by
    have := primeStalkDVR hw P
    apply (X.S.mem_basicOpen r _ hu).mpr
    apply isUnit_of_map_unit (a.f.stalkMap P.val).hom
    have hn : a.f.stalkMap P.val (X.S.presheaf.germ U _ hu r) ≠ 0 :=
      fun h => hs0 ((ht P.val hu).symm.trans (by rw [h, map_zero]))
    by_contra hn'
    have h := (Scheme.mem_maximalIdeal_iff_one_le_ord hn).mp hn'
    rw [ht P.val hu, show W.S.ord s P.val = 0 from h0] at h
    exact zero_lt_one.not_ge h
  have hle : a.f ⁻¹ᵁ V ≤ A := by
    intro z hz
    refine (hg z).mpr ⟨X.S.basicOpen_le r hz, hs0, a.f ⁻¹ᵁ V, hz, fun Q hq => ?_⟩
    have hq' := X.S.basicOpen_le r (show a.f Q.val ∈ V from hq)
    have hu' := (X.S.mem_basicOpen r _ hq').mp hq
    have hzero : ord Q s = 0 := by
      rw [ord, ← ht _ hq']
      exact Scheme.ord_algebraMap_eq_zero_of_isUnit (hu'.map (a.f.stalkMap _).hom)
    apply le_antisymm _ (hsec Q hq')
    rw [hzero, Int.cast_zero, zero_add, Finsupp.neg_apply, mul_neg]
    exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (he Q))
  have haff : IsAffineOpen (a.f ⁻¹ᵁ V) := by
    have hA' : A ≤ a.f ⁻¹ᵁ U := fun z hz => ((hg z).mp hz).1
    have eq : A ⊓ W.S.basicOpen (a.f.app U r) = a.f ⁻¹ᵁ V := by
      rw [← Scheme.preimage_basicOpen]
      exact inf_eq_right.mpr hle
    rw [← eq, ← W.S.basicOpen_res (a.f.app U r) (homOfLE hA').op]
    exact hA.basicOpen _
  have : Nonempty V.toScheme := ⟨⟨a.f P.val, hv⟩⟩
  have : Nonempty (a.f ⁻¹ᵁ V).toScheme := ⟨⟨P.val, hv⟩⟩
  have := isIntegral_of_isOpenImmersion V.ι
  have := isIntegral_of_isOpenImmersion (a.f ⁻¹ᵁ V).ι
  have : IsNormal V.toScheme := by
    apply (isNormal_iff_stalk_normal _).mpr
    intro y
    let e := (asIso (V.ι.stalkMap y)).commRingCatIsoToRingEquiv
    exact ⟨inferInstance, @IsIntegrallyClosed.of_equiv _ _ _ _ e (hx.stalk_normal _)⟩
  have : IsAffine V.toScheme := hU.basicOpen _
  have : IsAffine (a.f ⁻¹ᵁ V).toScheme := haff
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have : IsIntegralHom (a.f ∣_ V) :=
    IsIntegralHom.iff_universallyClosed_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  have hi := isIso_of_isIntegralHom_of_isBirational_of_isNormal _ ((birational a).morphismRestrict V)
  let j := (a.f ⁻¹ᵁ V).ι
  let y : (a.f ⁻¹ᵁ V).toScheme := ⟨P.val,hv⟩
  have hq : IsOpenImmersion (j ≫ a.f) := by
    rw [show j ≫ a.f = (a.f ∣_ V) ≫ V.ι from (morphismRestrict_ι _ _).symm]
    infer_instance
  have hjq : IsIso ((j ≫ a.f).stalkMap y) := inferInstance
  rw [Scheme.Hom.stalkMap_comp] at hjq
  have hi' : IsIso (a.f.stalkMap P.val) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ (a.f.stalkMap (j y)) (j.stalkMap y) inferInstance hjq
  have hd := ringKrullDim_eq_of_ringEquiv (asIso (a.f.stalkMap P.val)).commRingCatIsoToRingEquiv
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, P.property] at hd
  exact WithBot.coe_injective hd

theorem composite_polar (hx : IsNormal X.S)
    (u : Modification Y X) (v : Modification W Y) (a : Modification W X)
    (ha : v.f ≫ u.f = a.f)
    (hy : ∀ y, IsRegularLocalRing (Y.S.presheaf.stalk y))
    (hw : ∀ w, IsRegularLocalRing (W.S.presheaf.stalk w))
    (D : Divisor Y) (hd : Cartier D) (he : 0 ≤ D) (hp : Ample u.f (-D))
    (hs : ∀ E ∈ D.support, Order.coheight (u.f E.val) ≠ 1) :
    ∃ G : Divisor W, Cartier G ∧ 0 ≤ G ∧ Ample a.f (-G) ∧
      ∀ E, G E ≠ 0 ↔ Order.coheight (a.f E.val) ≠ 1 := by
  have hn := normal_of_regular (X := Y) hy
  have hn' := normal_of_regular (X := W) hw
  obtain ⟨E, hec, he0, heA, hexc⟩ := polar v hy hw
  obtain ⟨F, hF, hf⟩ := pull_cartier v hn D hd
  have hf0 : 0 ≤ F := by
    intro P
    obtain ⟨V, f, hv, hf0, hD, hF⟩ := hf (v.f P.val)
    have h := ord_pull_nonneg v hn V P hv f hf0 (by
      intro Q hq
      have h : 0 ≤ D Q := he Q
      rw [hD Q hq] at h
      exact_mod_cast h)
    change 0 ≤ F P
    rw [hF P hv]
    exact_mod_cast h
  have := isProper_of_isProjectiveMorphism u.f u.projective.1
  have hD := ample_cartier (-D) (by simpa using Comparison.cartierInt hd (-1)) hp
  have hF' : Cartier (-F) := by simpa using Comparison.cartierInt hF (-1)
  obtain ⟨N,hN⟩ : ∃ N : ℕ, AmpleCartier a.f (-E + N • -F) := by
    apply ample_composite u v a ha hn hn' (-D) (-F) (-E) hD hF' heA
    intro x
    obtain ⟨V, f, hv, hf0, hD, hF⟩ := hf x
    refine ⟨V, f⁻¹, hv, inv_ne_zero hf0, fun Q hq => ?_, fun P hp => ?_⟩
    · simp [hD Q hq, ord, Scheme.ord_inv]
    · simp [hF P hp, ord, Scheme.ord_inv]
  let G := E + N • F
  have hG : 0 ≤ G := add_nonneg he0 (nsmul_nonneg hf0 _)
  have hA : AmpleCartier a.f (-G) := by simpa [G, neg_add, nsmul_neg, add_comm] using hN
  refine ⟨G, Comparison.cartierAdd hec (Comparison.cartierNat hF N), hG,
    Session1.ampleOfCartier hA, fun P => ⟨fun hp hc => ?_, fun h hp => h
      (support_full a hx hn' G hG hA P hp)⟩⟩
  have h' : Order.coheight (u.f (v.f P.val)) = 1 := by
    rw [← ha, Scheme.Hom.comp_apply] at hc
    exact hc
  have hvc := coheight_one u hx (v.f P.val) h'
  let Q : Prime Y := ⟨v.f P.val, hvc⟩
  have hE : E P = 0 := Classical.byContradiction fun h =>
    hexc P (Finsupp.mem_support_iff.mpr h) hvc
  have hD' : D Q = 0 := Classical.byContradiction fun h =>
    hs Q (Finsupp.mem_support_iff.mpr h) h'
  obtain ⟨V, f, hv, _, hD, hF⟩ := hf (v.f P.val)
  have hF' : F P = D Q := (hF P hv).trans
    ((congrArg Int.cast (ord_pull v hn P.val hvc f)).trans (hD Q hv).symm)
  exact hp (by simp [G, hE, hF', hD'])

end BCHM.Resolution
end
end
