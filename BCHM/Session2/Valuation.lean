module

public import BCHM.Session2.LocalOrders
import BCHM.Session2.ResolutionLocus
import BCHM.Session3.Rational
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Nonzero sections in a conductor and sections attaining the pullback
bound of a rational ample divisor at one prescribed prime. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {Y X U : Variety k} {n : ℕ} {A : Setup k n}

/-- Push down a proper closed subscheme to the affine base. Its ideal
contains a nonzero global function, which we pull back to the conductor. -/
theorem conductorFunction (g : Modification X U) (ha : IsAffine U.S)
    (I : X.S.IdealSheafData) (hI : ∀ x ∈ I.support, 2 ≤ Order.coheight x) :
    ∃ b : X.F, b ≠ 0 ∧ ∀ x, InIdeal I x b := by
  have : IsProper g.f := isProper_of_isProjectiveMorphism _ g.projective.1
  have := (isSchemeTheoreticallyDominant_iff_isDominant g.f).mpr g.birational.isDominant
  have hgen : g.f (genericPoint X.S) = genericPoint U.S := by
    have h := g.birational
    rw [isBirational_iff, genericPoints_eq_singleton, genericPoints_eq_singleton,
      Set.bijOn_singleton] at h
    exact h.1
  have hm : I.map g.f ≠ ⊥ := by
    intro he
    have h : genericPoint U.S ∈ (I.map g.f).support := by
      rw [he, Scheme.IdealSheafData.support_bot]
      trivial
    rw [Scheme.IdealSheafData.support_map] at h
    change genericPoint U.S ∈ closure (g.f '' (I.support : Set X.S)) at h
    rw [(g.f.isClosedMap _ I.support.isClosed).closure_eq] at h
    obtain ⟨x, hx, heq⟩ := h
    obtain ⟨V, hv, hi⟩ := Resolution.iso_generic g
    let y : g.f ⁻¹ᵁ V := ⟨x, show g.f x ∈ V by rwa [heq]⟩
    let z : g.f ⁻¹ᵁ V := ⟨genericPoint X.S, show g.f _ ∈ V by rwa [hgen]⟩
    have hy : y = z := by
      apply (g.f ∣_ V).homeomorph.injective
      exact Subtype.ext (((morphismRestrict_base_coe g.f V y).trans heq).trans
        ((morphismRestrict_base_coe g.f V z).trans hgen).symm)
    have hco := hI x hx
    rw [show x = genericPoint X.S from congrArg Subtype.val hy, show
      Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at hco
    norm_num at hco
  let V : U.S.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have hne : (I.map g.f).ideal V ≠ ⊥ := by
    intro h
    apply hm
    apply bot_unique
    apply Scheme.IdealSheafData.le_of_isAffine
    change (I.map g.f).ideal V ≤ _
    rw [h]
    exact bot_le
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have : Nonempty (g.f ⁻¹ᵁ V.1) := ⟨⟨genericPoint X.S, trivial⟩⟩
  refine ⟨X.S.germToFunctionField (g.f ⁻¹ᵁ V.1) (g.f.app V.1 s), ?_, fun x => ?_⟩
  · exact (map_ne_zero_iff _ (Scheme.germToFunctionField_injective _ _)).mpr
      (fun h => hs0 ((g.f.app_injective V.1) (h.trans (map_zero _).symm)))
  obtain ⟨W, hw, hx, hh⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ g.f ⁻¹ᵁ V.val from trivial)
  have hle : W ≤ g.f ⁻¹ᵁ V.val := hh
  refine ⟨⟨W, hw⟩, hx, g.f.appLE V.val W hle s, ?_, ?_⟩
  · apply Scheme.IdealSheafData.comap_map_le I g.f ⟨W, hw⟩
    rw [Stacks.IdealSheaf.ideal_comap_appLE _ g.f V ⟨W, hw⟩ hle]
    exact Ideal.mem_map_of_mem _ hs
  · have : Nonempty W := ⟨⟨x, hx⟩⟩
    rw [X.S.algebraMap_germ_eq_germToFunctionField]
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

private def Attained (a : Modification Y X) (E : Prime Y) (D : Divisor X) : Prop :=
  ∃ f ∈ Sections D, f ≠ 0 ∧ PullbackCoeff a D E (-(ord E (a.pull f) : ℝ))

private theorem attainedSum (a : Modification Y X) (E : Prime Y) {r : ℕ}
    (B : Fin r → Divisor X) (h : ∀ i, Attained a E (B i)) (n : Fin r → ℕ)
    (s : Finset (Fin r)) : Attained a E (∑ i ∈ s, n i • B i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨1, fun _ => .inr fun P _ => by simp [ord], one_ne_zero,
      by simpa [ord] using coeffZero a E⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    obtain ⟨f, hf, hf0, he⟩ := h i
    obtain ⟨u, hu, hu0, hg⟩ := ih
    refine ⟨f ^ n i * u, fun x => localMul (localPow (hf x) _) (hu x),
      mul_ne_zero (pow_ne_zero _ hf0) hu0, ?_⟩
    have h' := coeffSmul he (n i)
    rw [Nat.cast_smul_eq_nsmul] at h'
    rw [map_mul, map_pow, ord, Scheme.ord_mul (pow_ne_zero _ ((map_ne_zero _).mpr hf0))
      ((map_ne_zero _).mpr hu0), Scheme.ord_pow, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, neg_add, ← mul_neg]
    exact coeffAdd h' hg

private theorem integralWeights {r : ℕ} (B : Fin r → Divisor X) (h : ∀ i, Cartier (B i))
    (D : Divisor X) (hd : QCartier D) (x : Fin r → ℝ) (hx : ∀ i, 0 < x i)
    (he : D = ∑ i, x i • B i) :
    ∃ (m : ℕ) (n : Fin r → ℕ), 0 < m ∧ m • D = ∑ i, n i • B i := by
  obtain ⟨d, hd0, hd'⟩ := hd
  let c : Fin (r+1) → ℝ := Fin.cons 1 x
  have hc (i) : 0 < c i := by
    cases i using Fin.cases <;> simp [c, hx]
  obtain ⟨φ, z, hpos, hz⟩ := integerFunctional c (Finset.univ.image c) (by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hc i)
  have hp (i) : 0 < z i := by
    have h' := hpos _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [hz] at h'
    exact_mod_cast h'
  have cast (i) : φ (c i) = ((z i).toNat : ℚ) := by
    rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg (hp i).le]
  have hz0 : φ 1 = ((z 0).toNat : ℚ) := by simpa [c] using cast 0
  have hz' (i : Fin r) : φ (x i) = ((z i.succ).toNat : ℚ) := by
    simpa [c] using cast i.succ
  refine ⟨(z 0).toNat, fun i => (z i.succ).toNat, by have := hp 0; omega, ?_⟩
  ext E
  obtain ⟨b, hb⟩ := integralOfCartier hd' E
  choose w hw using fun i => integralOfCartier (h i) E
  have h1 := congrArg (fun H : Divisor X => H E) he
  simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, hw] at h1
  rw [Finsupp.smul_apply, nsmul_eq_mul] at hb
  have h2 := congrArg φ hb
  rw [h1, ← nsmul_eq_mul, map_nsmul, map_sum] at h2
  have hleft (i : Fin r) : φ (x i * (w i : ℝ)) =
      ((z i.succ).toNat : ℚ) * (w i : ℚ) := by
    rw [mul_comm, ← zsmul_eq_mul, map_zsmul, hz', zsmul_eq_mul, mul_comm]
  have hright : φ (b : ℝ) = (b : ℚ) * (z 0).toNat := by
    rw [← mul_one (b : ℝ), ← zsmul_eq_mul, map_zsmul, hz0, zsmul_eq_mul]
  simp only [hleft, hright, nsmul_eq_mul] at h2
  have h3 : (d : ℝ) * (∑ i, ((z i.succ).toNat : ℝ) * (w i : ℝ)) =
      (b : ℝ) * (z 0).toNat := by exact_mod_cast h2
  simp only [Finset.sum_apply', Finsupp.smul_apply, nsmul_eq_mul, hw]
  apply mul_left_cancel₀ (by positivity : (d : ℝ) ≠ 0)
  rw [h3, mul_left_comm, hb, mul_comm]

theorem ampleAttains (π : X.S ⟶ U.S) (ha : IsAffine U.S) (D : Divisor X)
    (hd : QCartier D) (h : Ample π D) (a : Modification Y X) (E : Prime Y) :
    ∃ m : ℕ, 0 < m ∧ ∃ f ∈ Sections (m • D), f ≠ 0 ∧
      PullbackCoeff a (m • D) E (-(ord E (a.pull f) : ℝ)) := by
  obtain ⟨r, c, H, hH, he⟩ := h
  have gen (i : Fin (r+1)) : ∃ n : ℕ, 0 < n ∧ Attained a E (n • H i) := by
    obtain ⟨n, f, V, hn, hf, hv, _, hl⟩ :=
      (hH i).2.2 ⟨⊤, isAffineOpen_top _⟩ (a.f E.val) trivial
    obtain ⟨hf0, W, hw, hw'⟩ := ((hl _).mp hv).2
    refine ⟨n, hn, f, fun x => sectionOn.mp hf x trivial, hf0,
      W, 1, fun _ => -1, fun _ => f, hw, fun _ => hf0, fun P hp => ?_, by simp⟩
    simp only [Finsupp.smul_apply, nsmul_eq_mul, Finset.univ_unique, Finset.sum_singleton,
      neg_mul, one_mul]
    linarith only [hw' P hp]
  choose n hn hg using gen
  let B i := n i • H i
  let x i := c i / n i
  have hx (i) : 0 < x i := div_pos (hH i).1 (by exact_mod_cast hn i)
  have heq : D = ∑ i, x i • B i := by
    rw [he]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold x B
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_mul_cancel₀ _ (by exact_mod_cast (hn i).ne')]
  obtain ⟨m, l, hm, hm'⟩ := integralWeights B (fun i => cartierNat (hH i).2.1 _) D hd x hx heq
  exact ⟨m, hm, hm'.symm ▸ attainedSum a E B hg l Finset.univ⟩

private theorem shiftedZero (T : Target A) : Shifted T 0 0 0 := by
  have pull {Y X : Variety k} (g : Modification Y X) : PullsTo g 0 0 := fun P => coeffZero g P
  refine ⟨⟨1, one_pos, by simpa using (cartierZero (X := T.T))⟩, 0, 0, 0,
    ⟨1, one_pos, by simpa using (cartierZero (X := A.X)),
      by simpa using (cartierZero (X := A.S)), fun P => ?_⟩,
    pull _, pull _, by simp, 1, 1, 1, one_pos,
    ⟨one_ne_zero, fun _ => by simp [ord]⟩, ⟨1, map_one _, map_one (A.ν.ι.stalkMap _).hom⟩, ?_⟩
  · exact ⟨1, 1, ⟨⊤, trivial, one_ne_zero, fun _ _ => by simp [ord]⟩,
      ⟨1, map_one _, map_one (A.ν.ι.stalkMap _).hom⟩, one_ne_zero, by simp [ord]⟩
  · simp [Principal, ord]

theorem basicConductor (T : Target A) {p : ℕ} (hc : FullComparison p T) :
    ∃ (b : T.T.F) (N : ℕ), b ≠ 0 ∧
      (∀ m : ℕ, Restricted T 0 m ⊆ Sections (m • T.H)) ∧
      ∀ m : ℕ, N ≤ m → ∀ s ∈ Sections (m • T.H), b*s ∈ Restricted T 0 m := by
  have := A.affine
  have := A.finite
  obtain ⟨I, N, hI, _, h⟩ := hc.2.2 0 Fin.elim0
  obtain ⟨b, hb, hb'⟩ := conductorFunction T.τ (isAffine_of_isAffineHom A.base) I hI
  have h' (m : ℕ) :
      ((N : ℚ) ≤ m → IdealSections I (m • T.H) ⊆ Restricted T 0 m) ∧
      Restricted T 0 m ⊆ Sections (m • T.H) := by
    simpa using h Fin.elim0 m 0 (by simpa using shiftedZero T)
  refine ⟨b, N, hb, fun m => (h' m).2, fun m hm s hs =>
    (h' m).1 (by exact_mod_cast hm) ?_⟩
  exact fun x => ⟨1, fun _ => b, fun _ => s, fun _ => ⟨hb' x, hs x⟩, by simp⟩

end BCHM.Comparison
end
end

