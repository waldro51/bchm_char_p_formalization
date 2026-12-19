module

public import BCHM.Session5.InFrame
import BCHM.Session5.Residues
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Simultaneous nonvanishing on a finite set, for sections defined over
one affine open of the base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Projection
open Session1 NV NV.GeneralFibre
variable {k : Type u} [Field k] {X : Variety k} {D : Divisor X} {V : X.S.Opens}
attribute [local instance] Variety.scalars

private def space (hx : IsNormal X.S) (D : Divisor X) (V : X.S.Opens) : Submodule k X.F where
  carrier := {s | IsSection D V 1 s}
  zero_mem' := Or.inl rfl
  add_mem' := fun hf hg => Residues.addSections hx hf hg
  smul_mem' := by
    intro c s h
    by_cases hc : c = 0
    · exact Or.inl (by rw [hc,zero_smul])
    by_cases hs : s = 0
    · exact Or.inl (by rw [hs,smul_zero])
    refine Or.inr fun P hp => ?_
    let f := (Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop
    have hu := (isUnit_iff_ne_zero.mpr hc).map f.hom
    have he : Scheme.ord (algebraMap k X.F c) P.val = 0 :=
      Scheme.ord_of_isUnit hu (Opens.mem_top _)
    rw [Algebra.smul_def,ord,Scheme.ord_mul ((map_ne_zero _).mpr hc) hs,he,zero_add]
    exact ((show IsSection D V 1 s from h).resolve_left hs) P hp

private def vanishing (L : Submodule k X.F) (x : X.S) (t : X.F) : Submodule k L where
  carrier := {s | ∃ a : X.S.presheaf.stalk x, a ∈ IsLocalRing.maximalIdeal _ ∧
    algebraMap _ X.S.functionField a = t * s.val}
  zero_mem' := ⟨0,Ideal.zero_mem _,by simp⟩
  add_mem' := by
    rintro s u ⟨a,ha,he⟩ ⟨b,hb,hf⟩
    exact ⟨a+b,Ideal.add_mem _ ha hb,by rw [map_add,he,hf,Submodule.coe_add,mul_add]⟩
  smul_mem' := by
    rintro c s ⟨a,ha,he⟩
    let b := X.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c)
    let u := X.S.presheaf.germ ⊤ x trivial b
    have hu : algebraMap _ X.S.functionField u = algebraMap k X.F c :=
      X.S.algebraMap_germ_eq_germToFunctionField trivial b
    refine ⟨u*a,Ideal.mul_mem_left _ _ ha,?_⟩
    rw [map_mul,hu,he,Submodule.coe_smul_of_tower,Algebra.smul_def,mul_left_comm]

private theorem unitGenerates {s t : X.F} {x : X.S} (ht : LocalEquation D x t)
    {u : X.S.presheaf.stalk x} (hu : IsUnit u)
    (he : algebraMap _ X.S.functionField u = t*s) : GeneratesAt D 1 s x := by
  obtain ⟨U,hU,ht,hd⟩ := ht
  have hn : t*s ≠ 0 := he ▸ Scheme.algebraMap_functionField_ne_zero hu.ne_zero
  have hs := right_ne_zero_of_mul hn
  obtain ⟨O,hO,b,rfl⟩ := X.S.presheaf.exists_germ_eq u
  have : Nonempty O := ⟨⟨x,hO⟩⟩
  refine ⟨hs,U ⊓ X.S.basicOpen b,⟨hU,(X.S.mem_basicOpen _ _ hO).mpr hu⟩,fun P hP => ?_⟩
  rw [X.S.algebraMap_germ_eq_germToFunctionField hO] at he
  have hh := Scheme.ord_eq_zero_of_mem_basicOpen (⟨P.val,X.S.basicOpen_le b hP.2⟩ : O) hP.2
  change Scheme.ord (X.S.germToFunctionField O b) P.val = 0 at hh
  rw [he,Scheme.ord_mul ht hs] at hh
  rw [Nat.cast_one,one_mul,hd P hP.1,add_comm,← Int.cast_add,ord,ord,hh,Int.cast_zero]

theorem simultaneous [Infinite k] (hx : IsNormal X.S) {ι : Type*} [Finite ι] (a : ι → X.S)
    (ha : ∀ i, a i ∈ V) (h : ∀ i, ∃ s, IsSection D V 1 s ∧ GeneratesAt D 1 s (a i)) :
    ∃ s, IsSection D V 1 s ∧ ∀ i, GeneratesAt D 1 s (a i) := by
  choose s hs hg using h
  let L := space hx D V
  let B := fun i => vanishing L (a i) (s i)⁻¹
  have hp (i) : B i ≠ ⊤ := by
    intro he
    obtain ⟨z,hz,he⟩ := (show (⟨s i,hs i⟩ : L) ∈ B i from he.symm ▸ Submodule.mem_top)
    change algebraMap _ X.S.functionField z = (s i)⁻¹ * s i at he
    rw [inv_mul_cancel₀ (hg i).1,← map_one (algebraMap (X.S.presheaf.stalk (a i)) X.S.functionField)] at he
    rw [FaithfulSMul.algebraMap_injective _ _ he] at hz
    exact (show ¬ IsUnit (1 : X.S.presheaf.stalk (a i)) from hz) isUnit_one
  obtain ⟨t,ht⟩ := Submodule.exists_forall_notMem_of_forall_ne_top B hp
  refine ⟨t.val,t.property,fun i => ?_⟩
  have hti : LocalEquation D (a i) (s i)⁻¹ := inverseFrame (hg i)
  obtain ⟨u,hu⟩ := multiplyGerm hx (ha i) (by simpa using hti : LocalEquation (1 • D) _ _)
    (show IsSection D V 1 t.val from t.property)
  exact unitGenerates hti (by_contradiction fun hn => ht i ⟨u,hn,hu⟩) hu

end BCHM.NR.Projection
end
