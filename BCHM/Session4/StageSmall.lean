module

public import BCHM.Session4.InductionBound
public import BCHM.Types.BasePointFree
public import BCHM.Session4.Extraction
import BCHM.Session1.FrameRelations
import BCHM.Session1.Restriction
import BCHM.Session2.ResolutionStalk
import BCHM.Session4.ExPullback
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.BPF
open Session1 Session4
variable {k : Type u} [Field k] {X U Y : Variety k} {π : X.S ⟶ U.S}
  {D K B : Divisor X} {G : Divisor Y}

private theorem cartierPower (hD : Cartier D) (n : ℕ) :
    Cartier (n • D) := by
  intro x
  obtain ⟨V, f, hx, hf, he⟩ := hD x
  refine ⟨V, f^n, hx, pow_ne_zero n hf, fun P hP => ?_⟩
  simp [Finsupp.smul_apply, nsmul_eq_mul, he P hP, ord, Scheme.ord_pow, Int.cast_mul]

private theorem generatedPower (hD : Generated π D) (n : ℕ) :
    Generated π (n • D) := by
  refine ⟨cartierPower hD.1 n, fun V x hx => ?_⟩
  obtain ⟨s, hs, hs0, O, hOx, hO⟩ := hD.2 V x hx
  have hp := pow_ne_zero n hs0
  have he (P : Prime X) :
      (ord P (s^n) : ℝ) + ((1 : ℕ) : ℝ) * (n • D) P =
        n * ((ord P s : ℝ) + ((1 : ℕ) : ℝ) * D P) := by
    simp only [Finsupp.smul_apply, nsmul_eq_mul, ord, Scheme.ord_pow,
      Int.cast_mul, Int.cast_natCast]
    ring
  refine ⟨s^n, (unroundedSectionTest _ _ _ _ hp).mpr fun P hP => ?_,
    hp, O, hOx, fun P hP => ?_⟩
  · rw [he]
    exact mul_nonneg (Nat.cast_nonneg _) ((unroundedSectionTest _ _ _ _ hs0).mp hs P hP)
  · rw [he, hO P hP, mul_zero]

/-- A section generating upstairs generates downstairs once its descended
divisor is Cartier. Section inequalities descend at the strict transforms. -/
private theorem generatedOfPull (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (hD : Cartier D) (hp : PullsTo a D G)
    (hG : Generated (a.f ≫ π) G) : Generated π D := by
  refine ⟨hD, fun V x hxV => ?_⟩
  obtain ⟨y, rfl⟩ := Resolution.surjective a x
  obtain ⟨s, hs, hs0, O, hyO, hO⟩ := hG.2 V y hxV
  let t := a.pull.symm s
  have ht0 : t ≠ 0 := (map_ne_zero_iff _ a.pull.symm.injective).mpr hs0
  have hpush := PullsTo.pushesTo hp hx hy
  have hsec : IsSection D (π ⁻¹ᵁ V.1) 1 t := by
    refine (unroundedSectionTest _ _ _ _ ht0).mpr fun P hP => ?_
    obtain ⟨Q, hQ⟩ := (a.primeOver hx P).exists
    have hQ' : Q.val ∈ (a.f ≫ π) ⁻¹ᵁ V.1 := by
      change π (a.f Q.val) ∈ V.1
      exact hQ.symm ▸ hP
    have h := (unroundedSectionTest _ _ _ _ hs0).mp hs Q hQ'
    rw [hpush P Q hQ, ← show a.pull t = s from a.pull.apply_symm_apply s,
      a.ord_pull hx hy Q P hQ t] at h
    exact h
  obtain ⟨W, f, hyW, hf, hW⟩ := hD (a.f y)
  have hregular (P : Prime X) (hP : P.val ∈ W ⊓ π ⁻¹ᵁ V.1) :
      0 ≤ ord P (f*t) := by
    have h := (unroundedSectionTest _ _ _ _ ht0).mp hsec P hP.2
    rw [hW P hP.1, Nat.cast_one, one_mul, add_comm] at h
    rw [ord, Scheme.ord_mul hf ht0]
    exact_mod_cast h
  obtain ⟨z, hz⟩ := germ_of_order_nonneg hx (V := W ⊓ π ⁻¹ᵁ V.1) (x := a.f y)
    ⟨hyW, hxV⟩ _ hregular
  have hcoeff (R : Prime Y) (hR : R.val ∈ a.f ⁻¹ᵁ W) :
      G R = (ord R (a.pull f) : ℝ) :=
    PullbackCoeff.unique (hp R) (EquationOn.pullCoeff ⟨hf, hW⟩ a R hR) hx
  have hne : a.pull f*s ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr hf) hs0
  have hzero (R : Prime Y) (hR : R.val ∈ O ⊓ a.f ⁻¹ᵁ W) :
      ord R (a.pull f*s) = 0 := by
    have h := hO R hR.1
    rw [hcoeff R hR.2, Nat.cast_one, one_mul, add_comm] at h
    rw [ord, Scheme.ord_mul ((map_ne_zero _).mpr hf) hs0]
    exact_mod_cast h
  obtain ⟨u, hu, heu⟩ := germ_unit_of_order_zero hy (V := O ⊓ a.f ⁻¹ᵁ W) (x := y)
    ⟨hyO,hyW⟩ _ hne hzero
  have hez : a.f.stalkMap y z = u := by
    apply FaithfulSMul.algebraMap_injective _ Y.S.functionField
    rw [a.pull_stalk y z, hz, map_mul, heu]
    simp [t]
  have hzu : IsUnit z := (isUnit_map_iff (a.f.stalkMap y).hom z).mp (hez.symm ▸ hu)
  obtain ⟨A, hyA, w, hw⟩ := X.S.presheaf.exists_germ_eq z
  have : Nonempty A := ⟨⟨a.f y,hyA⟩⟩
  have ha : X.S.germToFunctionField A w = f*t := by
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hyA, hw, hz]
  refine ⟨t, hsec, ht0, W ⊓ X.S.basicOpen w,
    ⟨hyW, (X.S.mem_basicOpen _ _ hyA).mpr (hw.symm ▸ hzu)⟩, fun P hP => ?_⟩
  obtain ⟨hPA, hPat⟩ := (X.S.mem_basicOpen'' w P.val).mp hP.2
  have h := Scheme.ord_algebraMap_eq_zero_of_isUnit hPat
  rw [X.S.algebraMap_germ_eq_germToFunctionField hPA, ha, Scheme.ord_mul hf ht0] at h
  rw [hW P hP.1, Nat.cast_one, one_mul, add_comm]
  unfold ord
  exact_mod_cast h

theorem semiampleOfPull (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (hD : QCartier D) (hp : PullsTo a D G)
    (hG : SemiampleQ (a.f ≫ π) G) : SemiampleQ π D := by
  obtain ⟨m, hm, hM⟩ := hD
  obtain ⟨n, hn, hN⟩ := hG
  have hcart : Cartier ((m*n) • D) := by
    rw [mul_comm m n,mul_smul]
    exact cartierPower hM n
  have hgen : Generated (a.f ≫ π) ((m*n) • G) := by
    rw [mul_smul]
    exact generatedPower hN m
  refine ⟨m*n, Nat.mul_pos hm hn, generatedOfPull a hx hy hcart ?_ hgen⟩
  simpa only [Nat.cast_smul_eq_nsmul ℝ] using pullsSmul a hp ((m*n : ℕ) : ℝ)

private theorem nefPull [IsAlgClosed k] (hπ : ProjectiveOver π) (a : Modification Y X)
    (hproj : ProjectiveOver (a.f ≫ π)) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (hD : Nef π D) (hp : PullsTo a D G) :
    Nef (a.f ≫ π) G := by
  have hg := pullRCartier a hx hy hD.1 hp
  refine (nefCurveCriterion _ hproj hy _ hg).mpr fun C hC => ?_
  by_cases hv : C.Vertical a.f
  · exact (degreePullConstant a hx hy C hv hD.1 hp).symm ▸ le_rfl
  · have hnc : ∃ x y : C.T.S, a.f (C.f x) ≠ a.f (C.f y) := by
      simpa only [Curve.Vertical, not_forall] using hv
    rw [degreePullNonconstant a hx hy C hnc hD.1 hp]
    exact (nefCurveCriterion _ hπ hx _ hD.1).mp hD _ hC

theorem smallPullProof [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (hπ : ProjectiveOver π) {L : Divisor X} (h : Margin π K B L) :
    ∃ (Z : Variety k) (a : Modification Z X) (K' B' M : Divisor Z),
      QFactorial Z ∧ Small a ∧ PushesTo a K' K ∧ PushesTo a B' B ∧
      PullsTo a (K+B) (K'+B') ∧ PullsTo a L M ∧ Margin (a.f ≫ π) K' B' M ∧
      (SemiampleQ (a.f ≫ π) M → SemiampleQ π L) := by
  obtain ⟨hk, hq, hl, c, hc, hnef, hbig⟩ := h
  obtain ⟨Z, a, K', B', hfac, hpair, hK, hB, hpKB, he⟩ :=
    extractPlaces hp hd K B hk ∅ (fun v hv => (Finset.notMem_empty v hv).elim)
  have hx := hk.1.1
  have hz := hpair.1.1
  have hsmall : Small a := by
    intro E
    by_contra hE
    obtain ⟨v, hv, _⟩ := he.2 E hE
    exact Finset.notMem_empty v hv
  have hproj : ProjectiveOver (a.f ≫ π) := ⟨IsProjectiveMorphism.comp a.projective.1 hπ.1,
    by rw [Category.assoc,hπ.2,a.projective.2]⟩
  obtain ⟨m, hm, hL⟩ := hq
  obtain ⟨N, hN, hNc⟩ := hL.pull hx a
  let M := (m : ℝ)⁻¹ • N
  have hpM : PullsTo a L M := by
    have h := pullsSmul a hN (m : ℝ)⁻¹
    rwa [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')] at h
  have hqM : QCartier M := by
    refine ⟨m,hm,?_⟩
    change Cartier (m • ((m : ℝ)⁻¹ • N))
    rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hm.ne')]
  have hdiff := pullsSub a (pullsSmul a hpM c) hpKB
  exact ⟨Z, a, K', B', M, hfac, hsmall, hK, hB, hpKB, hpM,
    ⟨hpair, hqM, nefPull hπ a hproj hx hz hl hpM, c, hc,
      nefPull hπ a hproj hx hz hnef hdiff,
      (birationalPositivity π hπ hx a hz _ _ hnef.1 hdiff).1.mp hbig⟩,
    semiampleOfPull a hx hz ⟨m,hm,hL⟩ hpM⟩

end BCHM.BPF
end
