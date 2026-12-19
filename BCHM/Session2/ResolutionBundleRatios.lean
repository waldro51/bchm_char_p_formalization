module

public import BCHM.Session2.ResolutionBundlePoint
public import BCHM.Session3.Projective
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceCharts.AffineOverBase
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Tactic.FieldSimp

/-! On a normalized projective closure the chart of the i-th
coordinate consists of the points where every ratio with denominator
i is regular. This description is intrinsic to the marked field. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.BundleModel

variable {k : Type u} [Field k] {S X T : Variety k} {N : Divisor S} {d : ℕ}

open Session3.ChartDivisor Stacks.ProjectiveSpaceModuli Stacks.ProjectiveFromSections
open Stacks.TwistPullbackPinned Stacks.SectionsToProjectiveSpace Stacks.AmpleProjectiveImmersion

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

variable {L : Type u} [Field L] {n : ℕ} {I : Type*}

private theorem marked_appLE (φ : T.F →+* L) {V : T.S.Opens}
    (hv : genericPoint T.S ∈ V) (h : ⊤ ≤ marked (X := T) φ ⁻¹ᵁ V) :
    (marked (X := T) φ).appLE V ⊤ h =
      T.S.presheaf.germ V (genericPoint T.S) hv ≫ CommRingCat.ofHom φ ≫
        (Scheme.ΓSpecIso (.of L)).inv := by
  unfold marked η
  erw [Scheme.Hom.comp_appLE,Scheme.fromSpecStalk_app hv,Category.assoc,Category.assoc,
    Scheme.Hom.map_appLE]
  erw [Scheme.Hom.appLE_eq_app]
  exact congrArg (T.S.presheaf.germ V (genericPoint T.S) hv ≫ ·)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm

private theorem app_comp {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
    (h : f ≫ g = k) {U : Z.Opens} {V : Y.Opens} {W : X.Opens}
    (h₁ : V ≤ g ⁻¹ᵁ U) (h₂ : W ≤ f ⁻¹ᵁ V) (h₃ : W ≤ k ⁻¹ᵁ U) :
    g.appLE U V h₁ ≫ f.appLE V W h₂ = k.appLE U W h₃ := by
  subst k
  exact Scheme.Hom.appLE_comp_appLE f g U V W h₁ h₂

private theorem ratio_mark (g : T.S ⟶ projectiveSpaceAtUniverse.{u} n) (φ : T.F →+* L)
    (t : Fin (n+1) → Γ(Spec (.of L), ⊤)) (ht : Ideal.span (Set.range t) = ⊤)
    (h : marked (X := T) φ ≫ g = Stacks.SectionsToProjectiveSpace.toProjectiveSpaceAtUniverse t ht)
    (i j : Live (pullbackCoordSection g)) (hi : t i.val = 1) :
    (Scheme.ΓSpecIso (.of L)).inv (φ (quot (pullbackCoordSection g) i j)) = t j.val := by
  let D := Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i.val)
  have h₁ := (nvOpen_pullbackCoordSection g i.val).le
  have h₂ : ⊤ ≤ marked (X := T) φ ⁻¹ᵁ nvCover (pullbackCoordSection g) i.val := by
    intro x _
    change marked (X := T) φ x ∈ nvCover (pullbackCoordSection g) i.val
    rw [marked_generic]
    exact i.property
  have h₃ : ⊤ ≤ Stacks.SectionsToProjectiveSpace.toProjectiveSpaceAtUniverse t ht ⁻¹ᵁ D := by
    rw [← h]
    exact h₂.trans ((Opens.map (marked (X := T) φ).base).map (homOfLE h₁)).le
  let z := (Proj.awayToSection (coordGrading.{u} n) (MvPolynomial.X i.val)).hom
    (coordFrac.{u} i.val j.val)
  have he : g.appLE D (nvCover (pullbackCoordSection g) i.val) h₁ z =
      ratio (pullbackCoordSection g) i.val j.val :=
    eq_div _ le_rfl (resT_pullbackCoordSection_of_le g i.val j.val h₁).symm
  have hh := (ConcreteCategory.congr_hom (app_comp h h₁ h₂ h₃) z).trans
    (appLE_top_coordFrac t ht i.val j.val hi h₃)
  rw [ConcreteCategory.comp_apply,he,marked_appLE φ i.property h₂] at hh
  exact hh

private theorem criterion {M : T.S.Modules} [Stacks.Ample.IsInvertibleModule T.S M]
    (s : I → Γ(M,⊤)) (h : ∀ x : T.S, ∃ i, x ∈ nvCover s i)
    (i : Live s) (x : T.S) :
    x ∈ nvCover s i.val ↔ ∀ j : Live s, Reg x (quot s i j) := by
  refine ⟨fun hx j => ⟨_,quot_germ s i j hx⟩,fun hr => ?_⟩
  obtain ⟨j,hj⟩ := live_cover s h x
  obtain ⟨a,ha⟩ := hr j
  apply (quot_unit s j i hj).mpr
  apply isUnit_iff_exists_inv.mpr
  refine ⟨a,?_⟩
  apply FaithfulSMul.algebraMap_injective _ T.S.functionField
  rw [map_mul,quot_germ s j i hj,ha,quot_mul,map_one]
  unfold quot
  rw [ratio_self,map_one]

structure Marking (S : Variety k) (α : S.F →+* L) (a : I → L) where
  T : Variety k
  π : T.S ⟶ S.S
  ι : S.F →+* T.F
  φ : T.F →+* L
  normal : IsNormal T.S
  projective : ProjectiveOver π
  dominant : π (genericPoint T.S) = genericPoint S.S
  pull : ∀ f, RestrictsFunction π f (ι f)
  scalar : φ.comp ι = α
  W : I → T.S.Opens
  affine : ∀ i (V : S.S.affineOpens), IsAffineOpen (W i ⊓ π ⁻¹ᵁ V.val)
  cover : ∀ x : T.S, ∃ i, x ∈ W i
  live : ∀ i, genericPoint T.S ∈ W i
  chart : ∀ i x, x ∈ W i ↔ ∀ j, ∃ f : T.F, φ f = a j / a i ∧ Reg x f

private theorem mark (S : Variety k) (α : S.F →+* L) (a : Fin (n+1) → L)
    (hn : ∀ i, a i ≠ 0) : Nonempty (Marking S α a) := by
  let t := fun i => (Scheme.ΓSpecIso (.of L)).inv (a i / a 0)
  have h0 : t 0 = 1 := by simp [t, hn]
  have ht : Ideal.span (Set.range t) = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨0,h0⟩)
  obtain ⟨T,π,ι,g,φ,hT,hp,hd,hi,he,hg,ha⟩ := image S α t ht
  let s := pullbackCoordSection g
  have W (i : Fin (n+1)) : nvCover s i = g ⁻¹ᵁ Proj.basicOpen (coordGrading.{u} n)
      (MvPolynomial.X i) := nvOpen_pullbackCoordSection g i
  have live (i) : genericPoint T.S ∈ nvCover s i := by
    let y := IsLocalRing.closedPoint L
    rw [W,← marked_generic (X := T) φ y]
    change y ∈ (marked (X := T) φ ≫ g) ⁻¹ᵁ _
    rw [hg,Stacks.SectionsToProjectiveSpace.preimage_basicOpen]
    exact ((Spec (.of L)).mem_basicOpen_top _ _).mpr
      (((isUnit_iff_ne_zero.mpr (div_ne_zero (hn i) (hn 0))).map
        (Scheme.ΓSpecIso (.of L)).inv.hom).map _)
  let q (i) : Live s := ⟨i,live i⟩
  have e (i) : φ (quot s (q 0) (q i)) = a i / a 0 :=
    (Scheme.ΓSpecIso (.of L)).symm.commRingCatIsoToRingEquiv.injective
      (ratio_mark g φ t ht hg (q 0) (q i) h0)
  have eq (i j) : φ (quot s (q i) (q j)) = a j / a i := by
    apply mul_left_cancel₀ (div_ne_zero (hn i) (hn 0))
    rw [← e i,← map_mul,quot_mul,e,e]
    field_simp [hn]
  have cover : ∀ x : T.S, ∃ i, x ∈ nvCover s i := exists_mem_nvCover_of_generatesStalks s
    (taut_generates g)
  refine ⟨⟨T,π,ι,φ,hT,hp,hd,hi,he,nvCover s,fun i V => by rw [W];exact ha i V,
    cover,live,fun i x => ?_⟩⟩
  refine ⟨fun hx j => ⟨_,eq i j,(criterion s cover (q i) x).mp hx (q j)⟩,fun h => ?_⟩
  apply (criterion s cover (q i) x).mpr
  intro j
  obtain ⟨f,hf,hr⟩ := h j.val
  rwa [← φ.injective (hf.trans (eq i j.val).symm)]

theorem marking [Fintype I] [Nonempty I] (S : Variety k) (α : S.F →+* L) (a : I → L)
    (hn : ∀ i, a i ≠ 0) : Nonempty (Marking S α a) := by
  obtain ⟨n,hn'⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := I)).ne'
  let e := Fintype.equivFinOfCardEq hn'
  obtain ⟨M⟩ := mark S α (fun i => a (e.symm i)) (fun i => hn _)
  refine ⟨⟨M.T,M.π,M.ι,M.φ,M.normal,M.projective,M.dominant,M.pull,M.scalar,fun i => M.W (e i),
    fun i => M.affine _,?_,fun i => M.live _,fun i x => ?_⟩⟩
  · intro x
    obtain ⟨j,hj⟩ := M.cover x
    exact ⟨e.symm j, by simpa using hj⟩
  · rw [M.chart]
    simp only [Equiv.symm_apply_apply]
    constructor
    · intro h j
      simpa using h (e j)
    · exact fun h j => h _

end BCHM.Comparison.BundleModel
end
