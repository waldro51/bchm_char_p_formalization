module

public import BCHM.Session5.LineRestriction
public import StacksFrontier.AlgebraicGeometry.NormInvertible.PullbackGenerator

/-! The unit of pullback sends local frames to local frames. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Classical
universe u
namespace BCHM.NR.Line
open Foundations.Rational
open Stacks.SheafOfModules (GeneratorSections)
open Stacks.RingedSpace (pullbackUnit pullbackUnit_smul pullbackUnit_restrict pullbackFunctor)
variable {k : Type u} [Field k] {X Y : Variety k} {D : Divisor X} {E : Divisor Y}
  {hx : IsNormal X.S} {hy : IsNormal Y.S}

private theorem natural {S : Scheme.{u}} {M N : S.Modules} (e : M ⟶ N)
    {U V : S.Opens} (h : V ≤ U) (s : Γ(M,U)) :
    e.val.app (op V) (M.val.map (homOfLE h).op s) =
      N.val.map (homOfLE h).op (e.val.app (op U) s) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (e.val.naturality (homOfLE h).op)) s

private theorem spans_of_iso {M : Y.S.Modules}
    (e : M ≅ (show Y.S.Modules from sheaf hy E)) {U : Y.S.Opens}
    (s : GeneratorSections Y.S.toRingedSpace M U) :
    Spans (hx := hy) (D := E) (U := U) (e.hom.val.app (op U) s.val) := by
  intro V h t
  obtain ⟨c,hc⟩ := (s.property V h).surjective (e.inv.val.app (op V) t)
  refine ⟨c,?_⟩
  have he : e.hom.val.app (op V) (e.inv.val.app (op V) t) = t :=
    congrArg (fun m : (show Y.S.Modules from sheaf hy E) ⟶ sheaf hy E =>
      m.val.app (op V) t) e.inv_hom_id
  have h' : e.hom.val.app (op V) (c • M.val.map (homOfLE h).op s.val) = t :=
    (congrArg (e.hom.val.app (op V)) hc).trans he
  have hn := natural e.hom h s.val
  exact (congrArg (fun x : space hy E V => c • x) hn.symm).trans
    ((Scheme.Modules.Hom.app_smul e.hom c (M.val.map (homOfLE h).op s.val)).symm.trans h')

variable (f : Y.S ⟶ X.S)

abbrev inverseImage (f : Y.S ⟶ X.S) (M : X.S.Modules) : Y.S.Modules :=
  (pullbackFunctor f.toLRSHom.toShHom).obj M

def induced (hd : Cartier D) (e : inverseImage f (sheaf hx D) ≅ sheaf hy E) :
    Transport hx hy f D E where
  app U s := e.hom.val.app (op (f ⁻¹ᵁ U))
    (pullbackUnit f.toLRSHom.toShHom (sheaf hx D) (op U) s)
  gen {U t} h := by
    let z : GeneratorSections X.S.toRingedSpace (sheaf hx D) U :=
      ⟨frame hx D h.1 h.2,Foundations.Rational.trivial hx D h.1 h.2⟩
    exact spans_of_iso e (Stacks.SheafOfModules.pullbackGenerator f (sheaf hx D)
      (invertible hx D hd) U z)
  res {U V} h s := by
    have h' : f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U := fun _ h' => h h'
    exact (congrArg (e.hom.val.app (op (f ⁻¹ᵁ V)))
      (pullbackUnit_restrict f.toLRSHom.toShHom (sheaf hx D) (homOfLE h).op s).symm).trans
      (natural e.hom h' _)
  smul U c s := by
    exact (congrArg (e.hom.val.app (op (f ⁻¹ᵁ U)))
      (pullbackUnit_smul f.toLRSHom.toShHom (sheaf hx D) (op U) c s)).trans
      (Scheme.Modules.Hom.app_smul e.hom _ _)

end BCHM.NR.Line
end
