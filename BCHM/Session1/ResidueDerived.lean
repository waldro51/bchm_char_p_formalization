module

public import BCHM.Session1.ResidueFibres
public import BCHM.Session1.ResidueKernel
public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.DerivedFunctorAdditive
public import StacksFrontier.Algebra.Homology.RightDerivedDelta

/-! Coefficient exact sequences and the relative Kummer boundary. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
open Stacks.Cohomology.RightDerivedDelta
universe u v w
namespace BCHM.Session1.Lattice

variable {B : Type*} [Category* B] [Abelian B] [EnoughInjectives B]
    {D : Type*} [Category* D] [Abelian D] (Q : B ⥤ D) [Q.Additive]
    (G : B) (ℓ : ℕ) (A : ℕ → B) (j : ∀ n, A n ⟶ G)
    (w : ∀ n, j n ≫ (ℓ^n • 𝟙 G) = 0)
    (h : ∀ n, (ShortComplex.mk (j n) _ (w n)).ShortExact)

include h

theorem derived_sequence :
    Nonempty (Sequence (fun n q => (Q.rightDerived q).obj (A n))) := by
  choose i r e se using power_kernels G ℓ A j w h
  choose δ hm he using fun n => exists_delta_exact_composableArrows₅ (se n) Q
  exact ⟨⟨fun n q => (Q.rightDerived q).map (i n),
    fun n q => (Q.rightDerived q).map (r n),δ,fun n _ => hm n,fun n _ => he n⟩⟩

theorem relative_boundary (n : ℕ) :
    ∃ δ : (Q.rightDerived 1).obj G ⟶ (Q.rightDerived 2).obj (A n),
      ∀ (F : D ⥤ AddCommGrpCat.{w}) [F.Additive] [PreservesFiniteLimits F]
        [PreservesFiniteColimits F] (x : F.obj ((Q.rightDerived 1).obj G)),
        F.map δ x = 0 → ∃ y : F.obj ((Q.rightDerived 1).obj G), ℓ^n • y = x := by
  obtain ⟨d,_,hd⟩ := exists_delta_exact_composableArrows₅ (h n) Q
  refine ⟨d 1,fun F _ _ _ x hx => ?_⟩
  have hex := ((hd 1).exact 1).map F
  have hx' := ((ShortComplex.ab_exact_iff_function_exact _).mp hex x).mp hx
  obtain ⟨y,hy⟩ := hx'
  refine ⟨y,?_⟩
  change F.map ((Q.rightDerived 1).map (ℓ^n • 𝟙 G)) y = x at hy
  rw [Functor.map_nsmul,CategoryTheory.Functor.map_id,Functor.map_nsmul,CategoryTheory.Functor.map_id] at hy
  exact hy

omit h in
/-- Lift divisibility in the first derived image to a relation between
sections of an injective presentation, after any exact fibre functor. -/
theorem lift_relation [PreservesFiniteLimits Q] {S : ShortComplex B}
    [Injective S.X₂] (hs : S.ShortExact) :
    ∃ q : Q.obj S.X₃ ⟶ (Q.rightDerived 1).obj S.X₁,
      ∀ (F : D ⥤ AddCommGrpCat.{w}) [F.Additive] [PreservesFiniteLimits F]
        [PreservesFiniteColimits F] (m : ℕ) (z : F.obj (Q.obj S.X₃))
        (b : F.obj ((Q.rightDerived 1).obj S.X₁)), m • b = F.map q z →
        ∃ (v : F.obj (Q.obj S.X₂)) (t : F.obj (Q.obj S.X₃)),
          F.map (Q.map S.g) v + m • t = z := by
  obtain ⟨d,_,hd⟩ := exists_delta_exact_composableArrows₅ hs Q
  let i := Q.rightDerivedZeroIsoSelf
  have he : Epi (d 0) := ((hd 0).exact 2).epi_f_iff.mpr
    ((Q.isZero_rightDerived_obj_injective_succ 0 S.X₂).eq_zero_of_tgt _)
  let q := i.inv.app S.X₃ ≫ d 0
  refine ⟨q,fun F _ _ _ m z b hb => ?_⟩
  have heq : Epi q := by unfold q; infer_instance
  obtain ⟨t,ht⟩ := (AddCommGrpCat.epi_iff_surjective (F.map q)).mp (by infer_instance) b
  have hz : F.map (d 0) (F.map (i.inv.app S.X₃) (z - m • t)) = 0 := by
    rw [← CategoryTheory.Functor.map_comp_apply]
    change F.map q (z - m • t) = 0
    rw [map_sub,map_nsmul,ht,hb,sub_self]
  have hex := ((hd 0).exact 1).map F
  obtain ⟨a,ha⟩ := ((ShortComplex.ab_exact_iff_function_exact _).mp hex _).mp hz
  change F.map ((Q.rightDerived 0).map S.g) a = F.map (i.inv.app S.X₃) (z - m • t) at ha
  refine ⟨F.map (i.hom.app S.X₂) a,t,?_⟩
  rw [← CategoryTheory.Functor.map_comp_apply,← i.hom.naturality S.g,
    CategoryTheory.Functor.map_comp_apply,ha,← CategoryTheory.Functor.map_comp_apply,
    i.inv_hom_id_app,CategoryTheory.Functor.map_id,ConcreteCategory.id_apply,sub_add_cancel]

end BCHM.Session1.Lattice
end
