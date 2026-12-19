module

public import BCHM.Session2.FoundationsSheaf
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder.Stalk
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness
import StacksFrontier.Topology.Sheaves.PresheafOfModules.StalkMap
import Mathlib.Tactic.Linarith

/-! The Cartier divisor of a rational frame of a line bundle. We use
the same section convention as the rational sheaf of Session 2. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Classical
universe u
namespace BCHM.Session3.Rank
open Foundations.Rational
open Stacks.SheafOfModules.TensorStalkRingedSpace
variable {k : Type u} [Field k] {X : Variety k}
variable {M : X.S.Modules} {U V : X.S.Opens}

abbrev Coordinate (M : X.S.Modules) :=
  M.presheaf.stalk (genericPoint X.S) ≃ₗ[X.S.presheaf.stalk (genericPoint X.S)]
    X.S.presheaf.stalk (genericPoint X.S)

def IsFrame (s : Γ(M,U)) : Prop :=
  ∀ (V : X.S.Opens) (h : V ≤ U),
    Function.Bijective fun c : Γ(X.S,V) => c • M.presheaf.map (homOfLE h).op s

theorem frames (M : X.S.Modules)
    [Stacks.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property M] (x : X.S) :
    ∃ U : X.S.Opens, x ∈ U ∧ ∃ s : Γ(M,U), IsFrame (M := M) s := by
  have h : Stacks.SheafOfModules.IsInvertible X.S.presheaf
      (structureSheafRing X.S.toRingedSpace).property M := ‹_›
  have hlocal : ∀ z : X.S.toRingedSpace.carrier, IsLocalRing (ringStalk X.S.toRingedSpace z) :=
    fun z => X.S.isLocalRing z
  obtain ⟨U,hU,s,hs⟩ := Stacks.SheafOfModules.exists_bijective_smul_of_isInvertible
    (X := X.S.toRingedSpace) M x
  exact ⟨U,hU,s,hs⟩

theorem coordinate_exists (M : X.S.Modules)
    [Stacks.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property M] :
    Nonempty (Coordinate M) := by
  obtain ⟨U,hU,s,hs⟩ := frames M (genericPoint X.S)
  have hb := Stacks.Divisors.isStalkBasis_germ_of_bijective_smul
    (X := X.S) (L := M) s hs _ hU
  exact ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _
    (M.presheaf.germ _ _ hU s)) hb).symm⟩

def value (φ : Coordinate M) (s : Γ(M,U)) (h : Nonempty U) : X.F :=
  φ (M.presheaf.germ U _ (generic h) s)

theorem value_res (φ : Coordinate M) (s : Γ(M,U)) (h : V ≤ U)
    (hv : Nonempty V) (hu : Nonempty U) :
    value (U := V) φ (M.presheaf.map (homOfLE h).op s) hv = value φ s hu := by
  unfold value
  exact congrArg φ (M.presheaf.germ_res_apply (homOfLE h) _ (generic hv) s)

theorem value_smul (φ : Coordinate M) (s : Γ(M,U)) (c : Γ(X.S,U))
    (hu : Nonempty U) :
    value φ (c • s) hu = X.S.germToFunctionField U c * value φ s hu := by
  exact (congrArg φ (Scheme.Modules.germ_smul M (generic hu) c s)).trans
    (map_smul φ _ _)

theorem frame_ne (φ : Coordinate M) (s : Γ(M,U)) (hs : IsFrame (M := M) s)
    (hu : Nonempty U) : value φ s hu ≠ 0 := by
  have hb := Stacks.Divisors.isStalkBasis_germ_of_bijective_smul
    (X := X.S) (L := M) s hs _ (generic hu)
  intro he
  have h₀ := φ.injective (show φ (M.presheaf.germ _ _ (generic hu) s) = φ 0 from
    he.trans (map_zero φ).symm)
  apply one_ne_zero (α := X.F)
  exact hb.1 (by simp [h₀])

theorem order_le (φ : Coordinate M) (s : Γ(M,U)) (hs : IsFrame (M := M) s)
    (t : Γ(M,V)) (hu : Nonempty U) (hv : Nonempty V)
    (ht : value φ t hv ≠ 0) (P : Prime X) (hp : P.val ∈ U) (hq : P.val ∈ V) :
    ord P (value φ s hu) ≤ ord P (value φ t hv) := by
  let W := U ⊓ V
  have hm : P.val ∈ W := ⟨hp,hq⟩
  have hw : Nonempty W := ⟨⟨_,hm⟩⟩
  obtain ⟨c,hc⟩ := (hs W inf_le_left).surjective (M.presheaf.map (homOfLE
    (show W ≤ V from inf_le_right)).op t)
  dsimp only at hc
  have he : X.S.germToFunctionField W c * value φ s hu = value φ t hv := by
    rw [← value_res φ s (show W ≤ U from inf_le_left) hw hu,← value_smul,hc,
      value_res φ _ _ _ hv]
  have hn : X.S.germToFunctionField W c ≠ 0 :=
    fun h => ht (he.symm.trans (by rw [h,zero_mul]))
  have hc0 : c ≠ 0 := fun h => hn (by rw [h,map_zero])
  have hd : 0 ≤ ord P (X.S.germToFunctionField W c) :=
    Scheme.ord_algebraMap_section_nonneg (U := W) ⟨P.val,hm⟩ hc0
  rw [← he,ord,ord,Scheme.ord_mul hn (frame_ne φ s hs hu)]
  exact le_add_of_nonneg_left hd

def Equations (φ : Coordinate M) (D : Divisor X) : Prop :=
  ∀ ⦃U : X.S.Opens⦄ (s : Γ(M,U)), IsFrame (M := M) s → ∀ h : Nonempty U,
    ∀ P : Prime X, P.val ∈ U → D P = (ord P (value φ s h)⁻¹ : ℝ)

theorem equations_exist (φ : Coordinate M)
    [Stacks.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property M] :
    ∃ D : Divisor X, Cartier D ∧ Equations φ D := by
  choose U hu s hs using frames M
  have hn (x) : Nonempty (U x) := ⟨⟨x,hu x⟩⟩
  let d (P : Prime X) := (ord P (value φ (s P.val) (hn P.val))⁻¹ : ℝ)
  have he (P : Prime X) (V : X.S.Opens) (t : Γ(M,V)) (ht : IsFrame (M := M) t)
      (hv : Nonempty V) (hp : P.val ∈ V) : d P = (ord P (value φ t hv)⁻¹ : ℝ) := by
    have h₁ := order_le φ _ (hs P.val) t (hn P.val) hv (frame_ne φ t ht hv) P (hu _) hp
    have h₂ := order_le φ t ht _ hv (hn P.val) (frame_ne φ _ (hs P.val) _) P hp (hu _)
    simp only [d,ord,Scheme.ord_inv,show Scheme.ord (value φ (s P.val) (hn P.val)) P.val =
      Scheme.ord (value φ t hv) P.val from le_antisymm h₁ h₂]
  have := X.compact
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X.S))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hu x⟩)
  have hfin : (Function.support d).Finite := by
    refine (I.finite_toSet.biUnion (fun x _ =>
      finiteOrderSupport (X := X) (value φ (s x) (hn x))⁻¹)).subset ?_
    intro P hp
    obtain ⟨x,hx,hPx⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ P.val))
    exact Set.mem_iUnion₂.mpr ⟨x,hx,fun h => hp ((he P _ _ (hs x) (hn x) hPx).trans
      (by rw [show ord P (value φ (s x) (hn x))⁻¹ = 0 from h,Int.cast_zero]))⟩
  refine ⟨Finsupp.ofSupportFinite d hfin,fun x => ?_,fun V t ht hv P hp => he P _ _ ht hv hp⟩
  exact ⟨U x,_,hu x,inv_ne_zero (frame_ne φ _ (hs x) _),fun P hp => he P _ _ (hs x) (hn x) hp⟩


variable [Stacks.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property M]
  {φ : Coordinate M} {D : Divisor X}

theorem Equations.section (h : Equations φ D) (s : Γ(M,U))
    (hu : Nonempty U) : IsSection D U 1 (value φ s hu) := by
  by_cases he : value φ s hu = 0
  · exact Or.inl he
  apply (unroundedSectionTest _ _ _ _ he).mpr
  intro P hp
  obtain ⟨V,hP,t,ht⟩ := frames M P.val
  have hv : Nonempty V := ⟨⟨P.val,hP⟩⟩
  have hle := order_le φ _ ht s hv hu he P hP hp
  rw [h t ht hv P hP,Nat.cast_one,one_mul,ord,ord,Scheme.ord_inv,Int.cast_neg,
    ← sub_eq_add_neg,sub_nonneg]
  exact_mod_cast hle

variable (hx : IsNormal X.S)

def toDivisor (h : Equations φ D) (U : X.S.Opens) (s : Γ(M,U)) :
    space hx D U := ⟨fun hU => value φ s hU.down,fun hU => h.section s hU.down⟩

def toSheaf (h : Equations φ D) : M ⟶ (show X.S.Modules from sheaf hx D) := by
  refine ⟨{ app := fun U => ModuleCat.ofHom ?_, naturality := ?_ }⟩
  · exact {
      toFun := toDivisor hx h U.unop
      map_add' := fun s t => Subtype.ext (funext fun hU => by
        change value φ (s+t) hU.down = value φ s hU.down + value φ t hU.down
        exact (congrArg φ (map_add (M.presheaf.germ U.unop _ (generic hU.down)).hom s t)).trans
          (map_add φ _ _))
      map_smul' := fun c s => Subtype.ext (funext fun hU => value_smul φ s c hU.down) }
  · intro U V f
    ext s
    refine Subtype.ext (funext fun hV => ?_)
    exact (value_res φ s (leOfHom f.unop) hV.down (subset_nonempty (leOfHom f.unop) hV.down))

private theorem basis_bijective {R M N : Type u} [CommRing R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N) (m : M)
    (hm : Function.Bijective fun r : R => r • m)
    (hn : Function.Bijective fun r : R => r • f m) : Function.Bijective f := by
  constructor
  · intro x y h
    obtain ⟨r,rfl⟩ := hm.2 x
    obtain ⟨s,rfl⟩ := hm.2 y
    rw [map_smul,map_smul] at h
    rw [hn.1 h]
  · intro y
    obtain ⟨r,rfl⟩ := hn.2 y
    exact ⟨_,map_smul f _ _⟩

theorem toSheaf_isIso (h : Equations φ D) : IsIso (toSheaf hx h) := by
  apply (AlgebraicGeometry.SheafOfModules.isIso_iff_bijective_stalkMap (toSheaf hx h)).mpr
  intro x
  obtain ⟨U,hu,s,hs⟩ := frames M x
  have hU : Nonempty U := ⟨⟨x,hu⟩⟩
  have hn := inv_ne_zero (frame_ne φ _ hs hU)
  let B : X.S.Modules := sheaf hx D
  let t := frame hx D hn (h s hs hU)
  have h₁ := Stacks.Divisors.isStalkBasis_germ_of_bijective_smul
    (X := X.S) (L := M) s hs x hu
  have h₂ := Stacks.Divisors.isStalkBasis_germ_of_bijective_smul
    (X := X.S) (L := B) t (trivial hx D hn (h s hs hU)) x hu
  let F := toSheaf hx h
  let L := stalkMapLinear (X := X.S.toTopCat) (R := X.S.presheaf) M.val B.val F.val x
  have hst : F.val.app (op U) s = t := by
    refine Subtype.ext (funext fun hu' => ?_)
    change value φ s hu'.down = (value φ s hU)⁻¹⁻¹
    exact (inv_inv (value φ s hU)).symm
  have he : L (M.presheaf.germ U x hu s) = B.presheaf.germ U x hu t :=
    (AlgebraicGeometry.SheafOfModules.stalkMap_germ X.S.ringCatSheaf x F U hu s).trans
      (congrArg (B.presheaf.germ U x hu) hst)
  exact basis_bijective L _ h₁ (by rw [he]; exact h₂)

theorem divisor_of_invertible (M : X.S.Modules)
    [Stacks.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property M] :
    ∃ D : Divisor X, Cartier D ∧ Nonempty (M ≅ (show X.S.Modules from sheaf hx D)) := by
  obtain ⟨ψ⟩ := coordinate_exists M
  obtain ⟨G,hg,h⟩ := equations_exist ψ
  have := toSheaf_isIso hx h
  exact ⟨G,hg,⟨asIso (toSheaf hx h)⟩⟩

end BCHM.Session3.Rank
end
