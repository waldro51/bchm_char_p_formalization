module

public import BCHM.Session1.BBValuation
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Affine charts for systems of nonzero sections. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k}

/-- A finite set of nonzero generators on an affine open. -/
theorem chartGenerators (hp : IsHProjective X.toSpec) (U : X.S.Opens) [Nonempty U]
    (hu : IsAffineOpen U) :
    ∃ s : Finset X.F, (∀ z ∈ s, z ≠ 0 ∧ ∃ t : Γ(X.S,U), X.S.germToFunctionField U t = z) ∧
      ∀ y : Γ(X.S,U), X.S.germToFunctionField U y ∈ Algebra.adjoin k (s : Set X.F) := by
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let a := X.toSpec.appLE ⊤ U (by simp)
  let g := a.hom.comp e.hom
  let : Algebra k Γ(X.S,U) := g.toAlgebra
  have he : e.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso e).2
  have hf : Algebra.FiniteType k Γ(X.S,U) :=
    (X.toSpec.finiteType_appLE (isAffineOpen_top _) hu _).comp he
  let f := (X.S.germToFunctionField U).hom
  have hc (z : k) : f (algebraMap k Γ(X.S,U) z) = algebraMap k X.F z :=
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  obtain ⟨s,hs⟩ := hf.1
  let T := (s.image f).erase 0
  let F := Algebra.adjoin k (T : Set X.F)
  refine ⟨T, fun z hz => ?_, fun y => ?_⟩
  · obtain ⟨hn, h⟩ := Finset.mem_erase.mp hz
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    exact ⟨hn, x, hx⟩
  · change f y ∈ F
    have h : y ∈ Algebra.adjoin k (s : Set Γ(X.S,U)) := by rw [hs]; trivial
    induction h using Algebra.adjoin_induction with
    | mem y hy =>
      by_cases h0 : f y = 0
      · rw [h0]; exact F.zero_mem
      exact Algebra.subset_adjoin (Finset.mem_erase.mpr ⟨h0, Finset.mem_image_of_mem f hy⟩)
    | algebraMap z => rw [hc]; exact F.algebraMap_mem z
    | add x y _ _ hx hy => rw [map_add]; exact F.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact F.mul_mem hx hy

variable {H : Divisor X}

private theorem subchart (hx : IsNormal X.S) {s u : X.F} (hs : s ≠ 0)
    (hs' : IsSection H ⊤ 1 s) (hu : u ≠ 0) (hu' : IsSection H ⊤ 1 (u^2/s))
    {U : X.S.Opens} [Nonempty U] (hU : ∀ x : X.S, x ∈ U ↔ GeneratesAt H 1 s x)
    {t : Γ(X.S,U)} (ht : X.S.germToFunctionField U t = u/s) (x : X.S) :
    x ∈ X.S.basicOpen t ↔ GeneratesAt H 1 u x := by
  constructor
  · intro hx'
    obtain ⟨_, V, hv, he⟩ := (hU x).mp (X.S.basicOpen_le _ hx')
    refine ⟨hu, V ⊓ X.S.basicOpen t, ⟨hv, hx'⟩, fun P hP => ?_⟩
    obtain ⟨hP', hz⟩ := (X.S.mem_basicOpen'' t P.val).mp hP.2
    have h := Scheme.ord_algebraMap_eq_zero_of_isUnit hz
    rw [X.S.algebraMap_germ_eq_germToFunctionField hP', ht, Scheme.ord_div _ hu hs] at h
    rw [ord, sub_eq_zero.mp h]
    exact he P hP.1
  · rintro ⟨_, V, hv, he⟩
    have hq (P : Prime X) (hP : P.val ∈ V) : (ord P s : ℝ) + (↑(1:ℕ) : ℝ) * H P = 0 := by
      have h := (unroundedSectionTest H ⊤ 1 _ (div_ne_zero (pow_ne_zero _ hu) hs)).mp hu' P trivial
      rw [ord, Scheme.ord_div _ (pow_ne_zero _ hu) hs, Scheme.ord_pow] at h
      have h₁ := he P hP
      have h₂ := (unroundedSectionTest H ⊤ 1 _ hs).mp hs' P trivial
      unfold ord at *
      push_cast at *
      linarith
    have hxu := (hU x).mpr ⟨hs, V, hv, hq⟩
    obtain ⟨v, hv', hv⟩ := Session1.germ_unit_of_order_zero hx hv _ (div_ne_zero hu hs)
      (fun P hP => by
        rw [ord, Scheme.ord_div _ hu hs, sub_eq_zero]
        change ord P u = ord P s
        exact Int.cast_injective (α := ℝ) (by linarith [he P hP, hq P hP]))
    have hh := FaithfulSMul.algebraMap_injective _ _ (hv.trans
      ((X.S.algebraMap_germ_eq_germToFunctionField hxu t).trans ht).symm)
    exact (X.S.mem_basicOpen t x hxu).mpr (hh ▸ hv')

theorem chartRing (hx : IsNormal X.S) (hp : IsHProjective X.toSpec) {T : Set X.F}
    (ha : ∀ w ∈ T, w ≠ 0 ∧ IsSection H ⊤ 1 w)
    (gen : ∀ x : X.S, ∃ w ∈ T, GeneratesAt H 1 w x)
    {s u : X.F} (hs : s ∈ T) (hu : u ∈ T) (hu' : IsSection H ⊤ 1 (u^2/s))
    (U : X.S.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (he : ∀ x : X.S, x ∈ U ↔ GeneratesAt H 1 s x)
    (hr : ∀ y : Γ(X.S,U), X.S.germToFunctionField U y ∈ Algebra.adjoin k ((· / s) '' T)) :
    ∃ (O : X.S.Opens) (_ : Nonempty O), IsAffineOpen O ∧
      (∀ x : X.S, x ∈ O ↔ GeneratesAt H 1 u x) ∧
      Set.range (fun y : Γ(X.S,O) => X.S.germToFunctionField O y) =
        ↑(Algebra.adjoin k ((· / u) '' T)) := by
  have hs0 := (ha _ hs).1
  have hu0 := (ha _ hu).1
  obtain ⟨t, ht, _⟩ := regularInCodimensionOne hx U (u/s) (fun P hP =>
    ratioOrder hs0 hu0 (ha _ hu).2 P (by
      obtain ⟨_, V, hv, hq⟩ := (he _).mp hP
      exact hq P hv))
  have hv := subchart hx hs0 (ha _ hs).2 hu0 hu' he ht
  have hne : Nonempty (X.S.basicOpen t) := by
    by_contra h
    have hz := (basicOpen_eq_bot_iff t).mp (show X.S.basicOpen t = ⊥ by
      exact bot_unique (fun x hx => (h ⟨⟨x,hx⟩⟩).elim))
    exact div_ne_zero hu0 hs0 (by rw [← ht, hz, map_zero])
  let V := X.S.basicOpen t
  let A := Algebra.adjoin k ((· / u) '' T)
  refine ⟨V, hne, hU.basicOpen t, hv, Set.Subset.antisymm ?_ ?_⟩
  · have hm (y : Γ(X.S,U)) : X.S.germToFunctionField U y ∈ A := by
      refine Algebra.adjoin_le ?_ (hr y)
      rintro _ ⟨z, hz, rfl⟩
      change z/s ∈ A
      rw [← show z/u * (u/s) = z/s from div_mul_div_cancel₀ hu0]
      exact A.mul_mem (Algebra.subset_adjoin ⟨z, hz, rfl⟩)
        (ratioInverse hx hp T gen hs hs0 hu0 hu')
    rintro _ ⟨y, rfl⟩
    have := hU.isLocalization_basicOpen t
    obtain ⟨⟨b, _, m, rfl⟩, hb⟩ := IsLocalization.surj (Submonoid.powers t) y
    have hf (a : Γ(X.S,U)) :
        X.S.germToFunctionField V (algebraMap Γ(X.S,U) Γ(X.S,V) a) =
          X.S.germToFunctionField U a :=
      TopCat.Presheaf.germ_res_apply _ _ _ _ _
    have hh := congrArg (X.S.germToFunctionField V) hb
    change X.S.germToFunctionField V (y * algebraMap Γ(X.S,U) Γ(X.S,V) (t^m)) =
      X.S.germToFunctionField V (algebraMap Γ(X.S,U) Γ(X.S,V) b) at hh
    rw [map_mul, hf, hf, map_pow, ht] at hh
    change X.S.germToFunctionField V y ∈ A
    rw [(eq_div_iff (pow_ne_zero _ (div_ne_zero hu0 hs0))).mpr hh, div_eq_mul_inv, ← inv_pow,
      inv_div]
    exact A.mul_mem (hm b) (A.pow_mem (Algebra.subset_adjoin ⟨s, hs, rfl⟩) _)
  · intro z hz
    change z ∈ A at hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨w, hw, rfl⟩ := hz
      apply ExistsUnique.exists
      apply regularInCodimensionOne hx
      intro P hP
      obtain ⟨_, _, hv', hq⟩ := (hv _).mp hP
      exact ratioOrder hu0 (ha w hw).1 (ha w hw).2 P (hq P hv')
    | algebraMap c =>
      let a := X.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c)
      exact ⟨X.S.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op a,
        TopCat.Presheaf.germ_res_apply _ _ _ _ _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a+b, map_add (X.S.germToFunctionField V).hom _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a*b, map_mul (X.S.germToFunctionField V).hom _ _⟩

end BCHM.BB
