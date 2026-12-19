module

public import BCHM.Session2.KeelerLocal
public import StacksFrontier.AlgebraicGeometry.Modules.TensorStalkGenerators
public import StacksFrontier.Topology.Sheaves.PresheafOfModules.StalkMap
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHom
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness

/-! Evaluation of a local homomorphism through a line bundle. A single
nonzero specialized value suffices when the target stalk has length one. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.Ample Stacks.RelativeVeryAmple Stacks.Frobenius Stacks.Algebraization
open Stacks.ModuleStalkSpecialization
open Stacks.AlgebraicGeometry.HigherRankIrreducibleDevissage
open scoped Classical TensorProduct
universe u
namespace BCHM.Comparison.Keeler

attribute [local implicit_reducible] TopCat.Presheaf.stalk TopCat.Presheaf.stalkFunctor
attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.Hom

variable {X : Scheme.{u}} {P Q T : X.Modules}

def pairing (P Q : X.Modules) (α : T ⟶ (sheafHomFunctor X P).obj Q) :
    Stacks.BilinearMap P.val T.val Q.val where
  app U := AddMonoidHom.mk' (fun p =>
    AddMonoidHom.mk' (fun t => internalHomEvaluation P Q U.unop (α.val.app U t) p)
      (fun t t' => by rw [map_add,map_add]; rfl))
    (fun p p' => AddMonoidHom.ext fun t =>
      (internalHomEvaluation P Q U.unop (α.val.app U t)).map_add p p')
  map_smul_left U r p t := (internalHomEvaluation P Q U.unop (α.val.app U t)).map_smul r p
  map_smul_right U r p t := by
    change internalHomEvaluation P Q U.unop (α.val.app U (r • t)) p =
      (show Γ(X,U.unop) from r) • internalHomEvaluation P Q U.unop (α.val.app U t) p
    have h : α.val.app U (r • t) = r • α.val.app U t := map_smul (α.val.app U).hom r t
    rw [h]
    exact congrArg (fun z : Γ(P,U.unop) →ₗ[Γ(X,U.unop)] Γ(Q,U.unop) => z p)
      ((internalHomEvaluation P Q U.unop).map_smul (show Γ(X,U.unop) from r) (α.val.app U t))
  naturality {U V} i p t := by
    change Q.val.map i (internalHomEvaluation P Q U.unop (α.val.app U t) p) =
      internalHomEvaluation P Q V.unop (α.val.app V (T.val.map i t)) (P.val.map i p)
    rw [PresheafOfModules.naturality_apply α.val i t]
    exact (Stacks.SheafOfModules.evalSection_naturality X.presheaf P.val Q.val i
      (α.val.app U t) p).symm

def evaluate (P Q : X.Modules) (α : T ⟶ (sheafHomFunctor X P).obj Q) :
    tensorModules X P T ⟶ Q :=
  ((Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.sheaf).homEquiv _ _).symm
    (PresheafOfModules.ofBilinear (pairing P Q α))

theorem evaluate_app (P Q : X.Modules) (α : T ⟶ (sheafHomFunctor X P).obj Q)
    (U : X.Opens) (p : Γ(P,U)) (t : Γ(T,U)) :
    let m := (Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.sheaf).unit.app
      (PresheafOfModules.tensorObj P.val T.val)
    (evaluate P Q α).val.app (op U) (m.app (op U) (p ⊗ₜ[Γ(X,U)] t)) =
      internalHomEvaluation P Q U (α.val.app (op U) t) p := by
  intro m
  have h : (Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.sheaf).homEquiv _ _
      (evaluate P Q α) = PresheafOfModules.ofBilinear (pairing P Q α) :=
    Equiv.apply_symm_apply _ _
  exact (congrArg (fun g => PresheafOfModules.Hom.app g (op U) (p ⊗ₜ[Γ(X,U)] t)) h).trans
    (PresheafOfModules.ofBilinear_tmul (pairing P Q α) (op U) p t)

theorem evaluate_surjective (P Q : X.Modules) (α : T ⟶ (sheafHomFunctor X P).obj Q)
    (x : X) (hs : letI := stalkModule Q x
                  IsSimpleModule (X.presheaf.stalk x) (Q.presheaf.stalk x))
    (U : X.Opens) (hx : x ∈ U) (p : Γ(P,U)) (t : Γ(T,U))
    (h : Q.presheaf.germ U x hx
      (internalHomEvaluation P Q U (α.val.app (op U) t) p) ≠ 0) :
    x ∉ SheafOfModules.supp (cokernel (evaluate P Q α)) := by
  letI := stalkModule Q x
  letI := stalkModule (tensorModules X P T) x
  letI : IsSimpleModule (X.presheaf.stalk x) (Q.presheaf.stalk x) := hs
  let F := evaluate P Q α
  let u := (Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.sheaf).unit.app
    (PresheafOfModules.tensorObj P.val T.val)
  let z := u.app (op U) (p ⊗ₜ[Γ(X,U)] t)
  let b := (tensorModules X P T).presheaf.germ U x hx z
  let f := stalkMapLinear (X := X.toTopCat) (R := X.presheaf)
    (tensorModules X P T).val Q.val F.val x
  have he : f b = Q.presheaf.germ U x hx
      (internalHomEvaluation P Q U (α.val.app (op U) t) p) :=
    (AlgebraicGeometry.SheafOfModules.stalkMap_germ X.ringCatSheaf x F U hx z).trans
      (congrArg (Q.presheaf.germ U x hx) (evaluate_app P Q α U p t))
  apply Stacks.AlgebraicGeometry.CoherentDevissage.notMem_supp_cokernel_of_stalk_surjective F
  have hn : f ≠ 0 := fun e => h (he.symm.trans (by rw [e]; rfl))
  exact @LinearMap.surjective_of_ne_zero _ _ _ _ _ _ _ _ hs f hn

end BCHM.Comparison.Keeler
end
