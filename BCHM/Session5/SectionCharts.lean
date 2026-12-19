module
public import BCHM.Session5.Residues
public import BCHM.Session5.Weights
public import BCHM.Session5.Centre
import BCHM.Session5.Avoid
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Choose finite trivializations for a generated period and simultaneous
local denominators for the rounded residual divisor. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Residues
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
variable {D : Divisor X} {V : X.S.Opens} {r j : ℕ}

theorem vanishAt (hx : IsNormal X.S) (hV : IsAffineOpen V) (P : Prime X) (hp : P.val ∈ V) :
    ∃ f : X.F, f ≠ 0 ∧ (∀ Q : Prime X, Q.val ∈ V → 0 ≤ ord Q f) ∧ 1 ≤ ord P f := by
  have := primeStalkDVR hx P
  have hv : Nonempty V := ⟨⟨P.val,hp⟩⟩
  let p : V := ⟨P.val,hp⟩
  let S := (hV.primeIdealOf p).asIdeal.primeCompl
  let T := X.S.presheaf.stalk p.val
  have : IsLocalization S T := hV.isLocalization_stalk p
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible T
  obtain ⟨⟨b,s⟩, he⟩ := IsLocalization.surj S t
  change t * algebraMap Γ(X.S,V) T s.val = algebraMap Γ(X.S,V) T b at he
  have hu := IsLocalization.map_units T s
  have hb : b ≠ 0 := by
    intro h
    exact mul_ne_zero ht.ne_zero hu.ne_zero (he.trans (by rw [h,map_zero]))
  refine ⟨X.S.germToFunctionField V b,
    (map_ne_zero_iff _ (X.S.germToFunctionField_injective V)).mpr hb,
    fun Q hQ => Scheme.ord_algebraMap_section_nonneg (U := V) ⟨Q.val,hQ⟩ hb, ?_⟩
  rw [ord, ← X.S.algebraMap_germ_eq_germToFunctionField hp]
  change 1 ≤ Scheme.ord (algebraMap T X.S.functionField (algebraMap Γ(X.S,V) T b)) p.val
  rw [← he, map_mul, Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero ht.ne_zero)
    (Scheme.algebraMap_functionField_ne_zero hu.ne_zero),
    Scheme.ord_algebraMap_irreducible ht, Scheme.ord_algebraMap_eq_zero_of_isUnit hu, add_zero]

theorem clearDivisor (hx : IsNormal X.S) (hV : IsAffineOpen V) (D : Divisor X) (j : ℕ) :
    ∃ f : X.F, f ≠ 0 ∧ ∀ P : Prime X, P.val ∈ V → ⌊(j : ℝ) * D P⌋ ≤ ord P f := by
  have h (P : Prime X) : ∃ g : X.F, g ≠ 0 ∧ (∀ Q : Prime X, Q.val ∈ V → 0 ≤ ord Q g) ∧
      (P.val ∈ V → ⌊(j : ℝ) * D P⌋ ≤ ord P g) := by
    by_cases hp : P.val ∈ V
    · obtain ⟨f,hf,hg,hp'⟩ := vanishAt hx hV P hp
      let n := ⌊(j : ℝ) * D P⌋.toNat
      refine ⟨f^n, pow_ne_zero _ hf, fun Q hQ => ?_, fun _ => ?_⟩
      · rw [ord, Scheme.ord_pow]
        exact mul_nonneg (by simp) (hg Q hQ)
      · rw [ord, Scheme.ord_pow]
        exact (Int.self_le_toNat _).trans (le_mul_of_one_le_right (by simp) hp')
    · exact ⟨1, one_ne_zero, fun _ _ => by simp [ord], fun h => (hp h).elim⟩
  choose g hg hnn he using h
  refine ⟨∏ P ∈ D.support, g P, Finset.prod_ne_zero_iff.mpr (fun i _ => hg i), fun P hp => ?_⟩
  rw [ord, Scheme.ord_prod _ _ _ (fun i _ => hg i)]
  by_cases hP : P ∈ D.support
  · exact (he P hp).trans (Finset.single_le_sum (fun Q _ => hnn Q P hp) hP)
  · rw [Finsupp.notMem_support_iff.mp hP, mul_zero, Int.floor_zero]
    exact Finset.sum_nonneg (fun Q _ => hnn Q P hp)

/-- Local data for the period. Allowing the zero period also gives
the fixed-degree result without a positivity assumption. -/
def Frame (D : Divisor X) (V : X.S.Opens) (r : ℕ) :=
  ∀ x ∈ V, ∃ t : X.F, IsSection D V r t ∧ GeneratesAt D r t x

theorem frameOfGenerated {W : U.S.affineOpens} (h : Generated π (r • D)) :
    Frame D (π ⁻¹ᵁ W.1) r := by
  intro x hx
  obtain ⟨t,hs,ht⟩ := h.2 W x hx
  refine ⟨t, ?_, ?_⟩
  · simpa [IsSection, Finsupp.smul_apply, nsmul_eq_mul] using hs
  · simpa [GeneratesAt, Finsupp.smul_apply, nsmul_eq_mul] using ht

theorem frameZero (D : Divisor X) (V : X.S.Opens) : Frame D V 0 :=
  fun _ hx => ⟨1, .inr (fun _ _ => by simp [ord]), one_ne_zero, V, hx, fun _ _ => by simp [ord]⟩

theorem localFrame (hx : IsNormal X.S) (h : Frame D V r) (j : ℕ) (x : V) :
    ∃ (A : X.S.Opens) (t b : X.F), x.val ∈ A ∧ IsSection D V r t ∧
      ∀ y ∈ A, ∀ (a : ℕ) (f : X.F), IsSection D V (a*r+j) f →
        ∃ s : X.S.presheaf.stalk y,
          f = algebraMap (X.S.presheaf.stalk y) X.S.functionField s * t^a * b := by
  obtain ⟨t, ht, ht0, L, hl, he⟩ := h x.val x.property
  obtain ⟨A, hA, hxa, hal⟩ := exists_isAffineOpen_mem_and_subset
    (show x.val ∈ V ⊓ L from ⟨x.property,hl⟩)
  obtain ⟨d, hd, hb⟩ := clearDivisor hx hA D j
  refine ⟨A, t, d⁻¹, hxa, ht, fun y hy a f hf => ?_⟩
  by_cases hf0 : f = 0
  · exact ⟨0, by simp [hf0]⟩
  have hr (P : Prime X) (hp : P.val ∈ A) : 0 ≤ ord P (f*d/t^a) := by
    have h₁ := (unroundedSectionTest D V (a*r+j) f hf0).mp hf P (hal hp).1
    have h₂ := he P (hal hp).2
    have h₃ := hb P hp
    have hi : - (ord P f - (a : ℤ) * ord P t) ≤ ⌊(j : ℝ) * D P⌋ := by
      rw [Int.le_floor, Int.cast_neg, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      have e : (r:ℝ)*D P = -(ord P t : ℝ) := by linarith
      rw [Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc, e] at h₁
      linarith
    unfold ord at *
    rw [Scheme.ord_div _ (mul_ne_zero hf0 hd) (pow_ne_zero _ ht0), Scheme.ord_mul hf0 hd, Scheme.ord_pow]
    omega
  have : Nonempty A := ⟨⟨y,hy⟩⟩
  obtain ⟨s,hs,_⟩ := regularInCodimensionOne hx A _ hr
  refine ⟨X.S.presheaf.germ A y hy s, ?_⟩
  rw [X.S.algebraMap_germ_eq_germToFunctionField hy, hs, div_mul_cancel₀ _ (pow_ne_zero _ ht0),
    mul_assoc, mul_inv_cancel₀ hd, mul_one]

theorem finiteFrame (hx : IsNormal X.S) (h : Frame D V r) (j : ℕ) :
    ∃ (T B : Set X.F), T.Finite ∧ B.Finite ∧ (∀ t ∈ T, IsSection D V r t) ∧
      ∀ y ∈ V, ∃ t ∈ T, ∃ b ∈ B, ∀ (a : ℕ) (f : X.F), IsSection D V (a*r+j) f →
        ∃ s : X.S.presheaf.stalk y,
          f = algebraMap (X.S.presheaf.stalk y) X.S.functionField s * t^a * b := by
  choose A t b ha ht he using localFrame hx h j
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  obtain ⟨s, hs⟩ := (NoetherianSpace.isCompact (V : Set X.S)).elim_finite_subcover
    (fun x => (A x : Set X.S)) (fun x => (A x).isOpen)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩, ha _⟩)
  refine ⟨t '' s, b '' s, s.finite_toSet.image _, s.finite_toSet.image _, ?_, fun y hy => ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact ht x
  · obtain ⟨x,hx',hm⟩ := Set.mem_iUnion₂.mp (hs hy)
    exact ⟨_, ⟨x,hx',rfl⟩, _, ⟨x,hx',rfl⟩, he x y hm⟩


theorem affineNagata (U : Variety k) (W : U.S.affineOpens) : IsNagataRing Γ(U.S,W.1) := by
  have := NR.varietyFiniteType U
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  have he : e.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso e).2
  have ht := U.toSpec.finiteType_appLE (isAffineOpen_top _) W.2 (show W.1 ≤ U.toSpec ⁻¹ᵁ ⊤ from le_top)
  let := (RingHom.comp (U.toSpec.appLE ⊤ W.1 le_top).hom e.hom).toAlgebra
  have : Algebra.FiniteType k Γ(U.S,W.1) := ht.comp he
  exact nagataOfFinite k Γ(U.S,W.1) IsNagataRing.of_field

abbrev baseAlgebra (π : X.S ⟶ U.S) (W : U.S.affineOpens) [Nonempty (π ⁻¹ᵁ W.1)] :
    Algebra Γ(U.S,W.1) X.F := (π.app W.1 ≫ X.S.germToFunctionField _).hom.toAlgebra

theorem finiteField (hπ : ProjectiveOver π) (W : U.S.affineOpens) [Nonempty (π ⁻¹ᵁ W.1)] :
    letI := baseAlgebra π W
    Algebra.EssFiniteType Γ(U.S,W.1) X.F := by
  let := baseAlgebra π W
  have := isProper_of_isProjectiveMorphism π hπ.1
  obtain ⟨x,hx⟩ := Classical.arbitrary (π ⁻¹ᵁ W.1)
  have hη : genericPoint X.S ∈ π ⁻¹ᵁ W.1 :=
    ((genericPoint_spec X.S).specializes trivial).mem_open (π ⁻¹ᵁ W.1).isOpen hx
  obtain ⟨A, ha, hA, hle⟩ := exists_isAffineOpen_mem_and_subset hη
  let y : A := ⟨genericPoint X.S,hA⟩
  have : Nonempty A := ⟨y⟩
  have hloc : IsLocalization (ha.primeIdealOf y).asIdeal.primeCompl X.F := ha.isLocalization_stalk y
  have : Algebra.EssFiniteType Γ(X.S,A) X.F :=
    Algebra.EssFiniteType.of_isLocalization X.F (ha.primeIdealOf y).asIdeal.primeCompl
  let := (π.appLE W.1 A hle).hom.toAlgebra
  have : Algebra.FiniteType Γ(U.S,W.1) Γ(X.S,A) := π.finiteType_appLE W.2 ha hle
  have : IsScalarTower Γ(U.S,W.1) Γ(X.S,A) X.F := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    exact (X.S.presheaf.germ_res_apply (homOfLE hle) _ hA (π.app W.1 c)).symm
  exact Algebra.EssFiniteType.comp Γ(U.S,W.1) Γ(X.S,A) X.F

end BCHM.Residues
end
end
