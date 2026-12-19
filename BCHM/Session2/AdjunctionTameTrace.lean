module
public import BCHM.Session2.AdjunctionTameDifferentials
public import BCHM.Session2.AdjunctionTamePairing
import Mathlib.Tactic.Linarith
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! The residue of a local form with at most one simple pole has integral
trace on the base hyperplane. Clearing denominators on a finite set of
generators gives the trace test for the entire normalized branch. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
open Comparison Comparison.Frobenius Duality
variable {k : Type u} [Field k] {X W : Variety k}
variable {Y : Variety k} {P : Prime X} {ν : Normalization P Y}

theorem scaledLifts (hx : IsNormal X.S) {U : X.S.Opens} [Nonempty U]
    [Nonempty (ν.ι ⁻¹ᵁ U)] (hu : IsAffineOpen U) (x : X.S) (hx' : x ∈ U)
    (D : Divisor X) (G : Divisor Y) (Q : Prime Y) (he : ν.ι Q.val = x)
    (hz : ∀ S : Finset Y.F, (∀ b ∈ S, 0 ≤ ord Q b) →
      ∃ z : Y.F, z ≠ 0 ∧ (ord Q z:ℝ)+G Q < 0 ∧ ∀ b ∈ S, z*b ∈ LocalImage ν D x) :
    ∃ w : Y.F, w ≠ 0 ∧ (ord Q w:ℝ)+G Q < 0 ∧
      ∀ b : Γ(Y.S,ν.ι ⁻¹ᵁ U), ∃ t ∈ chart hx U D,
        RestrictsFunction ν.ι t (w*algebraMap _ Y.F b) := by
  have := ν.finite
  let V := ν.ι ⁻¹ᵁ U
  let := (ν.ι.app U).hom.toAlgebra
  have : Module.Finite Γ(X.S,U) Γ(Y.S,V) := ν.ι.finite_app U hu
  obtain ⟨S,hS⟩ := this.fg_top
  have hq : Q.val ∈ V := show ν.ι Q.val ∈ U by rwa [he]
  let ι := algebraMap Γ(Y.S,V) Y.F
  have hn (b : Γ(Y.S,V)) : 0 ≤ ord Q (ι b) := by
    change 0 ≤ Scheme.ord (Y.S.germToFunctionField V b) Q.val
    rw [← Y.S.algebraMap_germ_eq_germToFunctionField hq]
    by_cases hh : Y.S.presheaf.germ V Q.val hq b = 0
    · simp [hh]
    exact Scheme.ord_algebraMap_nonneg hh
  obtain ⟨z,hz₀,ho,hl⟩ := hz (S.image ι) (by simpa using fun b _ => hn b)
  have hfinite (T : Finset Γ(Y.S,V)) (hsub : T ⊆ S) :
      ∃ a : Γ(X.S,U), x ∈ X.S.basicOpen a ∧
      ∀ b ∈ T, ∃ t ∈ chart hx U D, RestrictsFunction ν.ι t (branchMap ν U a*z*algebraMap _ Y.F b) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1,(X.S.mem_basicOpen _ _ hx').mpr (by simp),by simp⟩
    | @insert b T _ ih =>
      obtain ⟨a,ha,ha'⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hsub)
      obtain ⟨s,hs,hs'⟩ := hl _ (Finset.mem_image_of_mem ι (hsub (Finset.mem_insert_self _ _)))
      obtain ⟨c,hc,hc'⟩ := clearAt hx hu hx' _ hs
      refine ⟨c*a,(X.S.mem_basicOpen _ _ hx').mpr ?_,fun d hd => ?_⟩
      · rw [map_mul]
        exact ((X.S.mem_basicOpen _ _ hx').mp hc).mul ((X.S.mem_basicOpen _ _ hx').mp ha)
      rw [map_mul,mul_assoc,mul_assoc]
      rcases Finset.mem_insert.mp hd with rfl | h
      · refine ⟨a • (c • s),Submodule.smul_mem _ _ hc',?_⟩
        rw [mul_left_comm]
        exact restrictMul (restrictChart ν U a) (restrictMul (restrictChart ν U c) hs')
      obtain ⟨t,ht,hr⟩ := ha' d h
      rw [mul_assoc] at hr
      exact ⟨c • t,Submodule.smul_mem _ _ ht,restrictMul (restrictChart ν U c) hr⟩
  obtain ⟨a,ha,h⟩ := hfinite S (Finset.Subset.refl _)
  have ha' : Q.val ∈ Y.S.basicOpen (ν.ι.app U a) := by
    rw [← ν.ι.preimage_basicOpen]
    exact show ν.ι Q.val ∈ X.S.basicOpen a by rwa [he]
  have hu' : IsUnit (Y.S.presheaf.germ V Q.val hq (ν.ι.app U a)) :=
    (Y.S.mem_basicOpen _ _ hq).mp ha'
  have hb : branchMap ν U a ≠ 0 := by
    change Y.S.germToFunctionField V _ ≠ 0
    rw [← Y.S.algebraMap_germ_eq_germToFunctionField hq]
    exact Scheme.algebraMap_functionField_ne_zero hu'.ne_zero
  have hr : Scheme.ord (branchMap ν U a) Q.val = 0 :=
    Scheme.ord_eq_zero_of_mem_basicOpen ⟨Q.val,hq⟩ ha'
  refine ⟨_,mul_ne_zero hb hz₀,?_,fun b => ?_⟩
  · unfold ord
    rw [Scheme.ord_mul hb hz₀,hr,zero_add]
    exact ho
  have hm : b ∈ Submodule.span Γ(X.S,U) (S : Set Γ(Y.S,V)) := hS.symm ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem b hb => exact h b hb
  | zero =>
    rw [map_zero,mul_zero]
    exact ⟨0,Submodule.zero_mem _,0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩
  | add b c _ _ hb hc =>
    obtain ⟨s,hs,hr⟩ := hb
    obtain ⟨t,ht,hr'⟩ := hc
    rw [map_add,mul_add]
    exact ⟨s+t,Submodule.add_mem _ hs ht,restrictAdd hr hr'⟩
  | smul c b _ hb =>
    obtain ⟨s,hs,hr⟩ := hb
    refine ⟨c • s,Submodule.smul_mem _ _ hs,?_⟩
    change RestrictsFunction _ _ (_ * algebraMap _ Y.F (ν.ι.app U c * b))
    rw [map_mul,mul_left_comm]
    exact restrictMul (restrictChart ν U c) hr

end BCHM.Adjunction.Tame
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Module
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
open Comparison Comparison.Frobenius Duality
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X} {ν : Normalization P Y} {U : X.S.Opens} [Nonempty U] [Nonempty (ν.ι ⁻¹ᵁ U)]
  {S H : Type u} [CommRing S] [IsDomain S] [IsRegularRing S] [IsIntegrallyClosed S]
  [UniqueFactorizationMonoid S] [Field H]
  [Algebra S H] [IsFractionRing S H] [Algebra S Γ(X.S,U)]
  [Module.Finite S Γ(X.S,U)] [Module.IsTorsionFree S Γ(X.S,U)]
  [Algebra S X.F] [Algebra H X.F] [IsScalarTower S Γ(X.S,U) X.F] [IsScalarTower S H X.F]
  [Module.Finite H X.F]

set_option maxHeartbeats 650000 in
theorem regularTrace [CharZero k] (H : Type u) [Field H] [Algebra S H] [IsFractionRing S H]
    [Algebra H X.F] [IsScalarTower S H X.F] [Module.Finite H X.F] 
    (hch : ∀ (I : Ideal S) [I.IsPrime], CharZero I.ResidueField)
    (hx : IsNormal X.S) (hu : IsAffineOpen U)
    (hp' : P.val ∈ U) (C : Divisor X)
    (I : Ideal S) [I.IsPrime] (hI : (hu.primeIdealOf ⟨P.val,hp'⟩).asIdeal.under S = I)
    (q : S) (hq : I = Ideal.span {q}) [Algebra I.ResidueField Y.F] [Module.Finite I.ResidueField Y.F]
    (hρ : ∀ s, branchMap ν U (algebraMap S Γ(X.S,U) s) =
      algebraMap I.ResidueField Y.F (algebraMap S I.ResidueField s))
    (hh : ∀ t : Y.F, ∃ a b : Γ(X.S,U), branchMap ν U b ≠ 0 ∧
      branchMap ν U b*t = branchMap ν U a)
    {γ : X.F} (hγ : γ ≠ 0) (ho : volumeOrder S hu C γ)
    {η : Y.F} (hr : RestrictsFunction ν.ι (algebraMap S X.F q*γ) η)
    (hpos : 1 ≤ ord P (algebraMap S X.F q))
    (u : X.F) (hu₁ : u ∈ chart hx U (C+P.divisor)) (w : Y.F) (hw : RestrictsFunction ν.ι u w) :
    ∃ d : ℕ, 0 < d ∧ d • Algebra.trace I.ResidueField Y.F (η*w) ∈
      Set.range (algebraMap S I.ResidueField) := by
  have : IsNoetherianRing Γ(X.S,U) := IsLocallyNoetherian.component_noetherian ⟨U,hu⟩
  have : IsIntegrallyClosed Γ(X.S,U) :=
    (isNormal_iff_forall_affineOpen_normal _).mp hx ⟨U,hu⟩ ‹Nonempty U›
  have := hch I
  have hi : I.height = 1 := by rw [← hI,heightUnder S,affineHeight hu,P.property]
  obtain ⟨d,hd',he⟩ := branchTrace I hi (branchMap ν U) hρ hh
  let b := algebraMap S X.F q * γ
  have hb : b ≠ 0 := mul_ne_zero (projectionNonzero H hu P hp' q (hI.trans hq)) hγ
  refine ⟨d,hd',?_⟩
  have hres := restrictMul hr hw
  by_cases hn : b*u = 0
  · have h₀ : η*w = 0 := by
      refine restrictUnique hres ⟨0,?_,map_zero (ν.ι.stalkMap _).hom⟩
      exact (map_zero _).trans hn.symm
    rw [h₀,map_zero,smul_zero]
    exact ⟨0,map_zero _⟩
  have hq₀ := left_ne_zero_of_mul hb
  change algebraMap S X.F q ≠ 0 at hq₀
  have hu₀ := right_ne_zero_of_mul hn
  have hcu : algebraMap S X.F q*u ∈ chart hx U C := by
    intro y hy
    refine .inr fun R hR => ?_
    have h := (hu₁ y hy).resolve_left hu₀ R hR
    rw [Finsupp.add_apply] at h
    have hl : P.divisor R ≤ (ord R (algebraMap S X.F q) : ℝ) := by
      by_cases he : P = R
      · subst R
        simpa [Prime.divisor] using (show (1:ℝ) ≤ ord P (algebraMap S X.F q) by exact_mod_cast hpos)
      simp only [Prime.divisor,Finsupp.single_apply,he,if_false]
      rw [IsScalarTower.algebraMap_apply S Γ(X.S,U) X.F]
      have hqe := onSection (X := X) (algebraMap S Γ(X.S,U) q) y hy
      have hqn : algebraMap Γ(X.S,U) X.F (algebraMap S Γ(X.S,U) q) ≠ 0 := by
        rwa [← IsScalarTower.algebraMap_apply]
      have hh := hqe.resolve_left hqn R hR
      rw [Finsupp.zero_apply,add_zero] at hh
      exact hh
    unfold ord at *
    rw [Scheme.ord_mul hq₀ hu₀,Int.cast_add]
    linarith only [h,hl]
  obtain ⟨r,hr'⟩ := (weightedTrace H hch hx hu hγ ho _).mpr hcu 1
  rw [map_one,mul_one,← mul_assoc,mul_comm γ] at hr'
  refine ⟨r,chartContribution hu hx hp' I hi hI _ _ hres ?_ _ hρ d he
    (fun _ => Ideal.algebraMap_residueField_eq_zero) r hr'.symm⟩
  intro R hR hRI
  have h₁ := ho R hR q (hRI.trans hq)
  have h₃ := (hu₁ _ hR).resolve_left (right_ne_zero_of_mul hn) R (specializes_refl _)
  change 0 ≤ ord R (b*(u)) ∧ (R ≠ P → 1 ≤ ord R (b*(u)))
  unfold b at *
  unfold ord at *
  rw [Scheme.ord_mul hb (right_ne_zero_of_mul hn),Scheme.ord_mul hq₀ hγ]
  rw [Finsupp.add_apply] at h₃
  by_cases hh : R = P
  · subst R
    simp [Prime.divisor] at h₃
    refine ⟨?_,fun hf => (hf rfl).elim⟩
    exact_mod_cast (show (0:ℝ) ≤ (Scheme.ord (algebraMap S X.F q) P.val:ℝ) +
      Scheme.ord γ P.val + Scheme.ord (u) P.val by linarith only [h₁,h₃])
  simp [Prime.divisor,Ne.symm hh] at h₃
  have h₀ : 1 ≤ Scheme.ord (algebraMap S X.F q) R.val + Scheme.ord γ R.val +
      Scheme.ord (u) R.val := by
    exact_mod_cast (show (1:ℝ) ≤ (Scheme.ord (algebraMap S X.F q) R.val:ℝ) +
      Scheme.ord γ R.val + Scheme.ord (u) R.val by linarith only [h₁,h₃])
  exact ⟨zero_le_one.trans h₀,fun _ => h₀⟩

end BCHM.Adjunction.Tame
end
