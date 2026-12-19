module

public import BCHM.Session2.LatticeSheaf
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
public import StacksFrontier.AlgebraicGeometry.Modules.TensorStalkGenerators
public import StacksFrontier.AlgebraicGeometry.TwistedSheaf.StepAssembly
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness
import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder.Stalk
import StacksFrontier.Topology.Sheaves.PresheafOfModules.StalkMap
import BCHM.Session2.Sections

/-! Tensor a lattice by an invertible divisorial sheaf. The multiplication
map on sections becomes multiplication by an inverse local equation
after one chooses a basis in the second factor of the tensor product. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Classical TensorProduct
universe u
namespace BCHM.Comparison.Lattice
open BCHM.Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k} {r : ℕ}
    (M : Lattice X r) (hx : IsNormal X.S) (D : Divisor X) (hc : Cartier D)

def action (U : X.S.Opens) :
    M.vectors U →+ space hx D U →+ (M.twist hx D hc).vectors U where
  toFun v := {
    toFun := fun a => ⟨fun h => a.val h • v.val h,fun h y hy => by
      have ha : Local D y (a.val h) := by
        simpa only [one_smul] using sectionOn.mp (a.property h) y hy
      exact ⟨1,fun _ => a.val h,fun _ => v.val h,fun _ => ⟨ha,v.property h y hy⟩,by simp⟩⟩
    map_zero' := Subtype.ext (funext fun _ => zero_smul _ _)
    map_add' := fun _ _ => Subtype.ext (funext fun _ => add_smul _ _ _) }
  map_zero' := AddMonoidHom.ext fun _ => Subtype.ext (funext fun _ => smul_zero _)
  map_add' _ _ := AddMonoidHom.ext fun _ => Subtype.ext (funext fun _ => smul_add _ _ _)

def pairing : Stacks.BilinearMap M.moduleSheaf.val (sheaf hx D).val
    (M.twist hx D hc).moduleSheaf.val where
  app U := M.action hx D hc U.unop
  map_smul_left U c v a := by
    refine Subtype.ext (funext fun h => ?_)
    have := h.down
    let z : M.vectors U.unop := v
    let b : space hx D U.unop := a
    exact smul_comm (b.val h) (X.S.germToFunctionField U.unop c) (z.val h)
  map_smul_right _ _ _ _ := Subtype.ext (funext fun _ => mul_smul _ _ _)
  naturality _ _ _ := rfl

def tensorAction : Scheme.Modules.tensorObj (X := X.S) M.moduleSheaf (sheaf hx D) ⟶
    (show X.S.Modules from (M.twist hx D hc).moduleSheaf) :=
  ((Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.S.sheaf).homEquiv _ _).symm
    (PresheafOfModules.ofBilinear (M.pairing hx D hc))

theorem tensorAction_app (U : X.S.Opens) (v : M.vectors U) (a : space hx D U) :
    let m := (Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.S.sheaf).unit.app
      (PresheafOfModules.tensorObj M.moduleSheaf.val (sheaf hx D).val)
    (M.tensorAction hx D hc).val.app (op U) (m.app (op U) (v ⊗ₜ[Γ(X.S,U)] a)) =
      M.action hx D hc U v a := by
  intro m
  have h : (Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.S.sheaf).homEquiv _ _
      (M.tensorAction hx D hc) = PresheafOfModules.ofBilinear (M.pairing hx D hc) :=
    Equiv.apply_symm_apply _ _
  exact (congrArg (fun g => PresheafOfModules.Hom.app g (op U) (v ⊗ₜ[Γ(X.S,U)] a)) h).trans
    (PresheafOfModules.ofBilinear_tmul (M.pairing hx D hc) (op U) v a)

private theorem pure_bijective {R A B : Type u} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (b : B) (hb : Function.Bijective fun t : R => t • b) :
    Function.Bijective fun a : A => a ⊗ₜ[R] b := by
  let e : R ≃ₗ[R] B := LinearEquiv.ofBijective (LinearMap.id.smulRight b) hb
  let f : A ≃ₗ[R] A ⊗[R] B := (TensorProduct.rid R A).symm.trans
    (TensorProduct.congr (LinearEquiv.refl R A) e)
  have h : (fun a : A => a ⊗ₜ[R] b) = f := by
    funext a
    change a ⊗ₜ[R] b = (TensorProduct.congr (LinearEquiv.refl R A) e)
      ((TensorProduct.rid R A).symm a)
    rw [TensorProduct.rid_symm_apply,TensorProduct.congr_tmul]
    exact congrArg (fun b' => a ⊗ₜ[R] b') (one_smul R b).symm
  rw [h]
  exact f.bijective

abbrev bundle : X.S.Modules := M.moduleSheaf

theorem germSame {U V : X.S.Opens} {x : X.S} (hu : x ∈ U) (hv : x ∈ V)
    (s : M.vectors U) (t : M.vectors V) :
    M.bundle.presheaf.germ U x hu s = M.bundle.presheaf.germ V x hv t ↔
      s.val ⟨⟨⟨x,hu⟩⟩⟩ = t.val ⟨⟨⟨x,hv⟩⟩⟩ := by
  constructor
  · intro h
    obtain ⟨W,hw,i,j,he⟩ := M.bundle.presheaf.germ_eq x hu hv s t h
    exact congrArg (fun a : M.vectors W => a.val ⟨⟨⟨x,hw⟩⟩⟩) he
  · intro h
    have hw : x ∈ U ⊓ V := ⟨hu,hv⟩
    rw [← M.bundle.presheaf.germ_res_apply (homOfLE inf_le_left) x hw s,
      ← M.bundle.presheaf.germ_res_apply (homOfLE inf_le_right) x hw t]
    exact congrArg (fun z : M.vectors (U ⊓ V) => M.bundle.presheaf.germ _ x hw z)
      (Subtype.ext (funext fun _ => h))

theorem represent {x : X.S} {U : X.S.Opens} (hu : x ∈ U)
    (v : M.bundle.presheaf.stalk x) :
    ∃ (V : X.S.Opens) (hv : x ∈ V) (_ : V ≤ U) (s : M.vectors V),
      M.bundle.presheaf.germ V x hv s = v := by
  obtain ⟨W,hw,w,he⟩ := M.bundle.presheaf.exists_germ_eq v
  exact ⟨W ⊓ U,⟨hw,hu⟩,inf_le_right,M.res inf_le_left w,
    (M.bundle.presheaf.germ_res_apply (homOfLE inf_le_left) x ⟨hw,hu⟩ w).trans he⟩

theorem tensorAction_iso : IsIso (M.tensorAction hx D hc) := by
  apply (AlgebraicGeometry.SheafOfModules.isIso_iff_bijective_stalkMap _).mpr
  intro x
  obtain ⟨U,t,hu,ht,hd⟩ := hc x
  let L : X.S.Modules := sheaf hx D
  let T := M.twist hx D hc
  let b := frame hx D ht hd
  let z := L.presheaf.germ U x hu b
  have hz : Function.Bijective (fun a : X.S.presheaf.stalk x => a • z) :=
    Stacks.Divisors.isStalkBasis_germ_of_bijective_smul (X := X.S) (L := sheaf hx D)
      b (trivial hx D ht hd) x hu
  let j := fun v : M.bundle.presheaf.stalk x => tensorStalkTmul M.bundle L x v z
  have hj : Function.Bijective j :=
    (tensorStalkEquiv M.bundle L x).symm.bijective.comp (pure_bijective z hz)
  let l := (AlgebraicGeometry.SheafOfModules.stalkMap X.S.ringCatSheaf x
    (M.tensorAction hx D hc)).hom
  apply (Function.Bijective.of_comp_iff l hj).mp
  have eval {V : X.S.Opens} (hv : x ∈ V) (h : V ≤ U) (s : M.vectors V) :
      (l ∘ j) (M.bundle.presheaf.germ V x hv s) =
        T.bundle.presheaf.germ V x hv (M.action hx D hc V s (restrict hx D h b)) := by
    have he : z = L.presheaf.germ V x hv (restrict hx D h b) :=
      (L.presheaf.germ_res_apply (homOfLE h) x hv b).symm
    unfold Function.comp j
    rw [he]
    refine (congrArg l (tensorStalkTmul_germ M.bundle L x V hv s (restrict hx D h b))).trans ?_
    let m := (Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.S.sheaf).unit.app
      (PresheafOfModules.tensorObj M.moduleSheaf.val (sheaf hx D).val)
    let y := m.app (op V) (s ⊗ₜ[Γ(X.S,V)] restrict hx D h b)
    exact (AlgebraicGeometry.SheafOfModules.stalkMap_germ X.S.ringCatSheaf x
      (M.tensorAction hx D hc) V hv y).trans
      (congrArg (T.bundle.presheaf.germ V x hv) (M.tensorAction_app hx D hc V s _))
  constructor
  · intro a a' e
    obtain ⟨V,hv,h,s,rfl⟩ := M.represent hu a
    obtain ⟨W,hw,g,s',rfl⟩ := M.represent hu a'
    rw [eval hv h,eval hw g] at e
    have eq := (T.germSame hv hw _ _).mp e
    change t⁻¹ • s.val ⟨⟨⟨x,hv⟩⟩⟩ = t⁻¹ • s'.val ⟨⟨⟨x,hw⟩⟩⟩ at eq
    have e' := congrArg (fun v : Fin r → X.F => t • v) eq
    exact (M.germSame hv hw _ _).mpr (by simpa only [smul_inv_smul₀ ht] using e')
  · intro y
    obtain ⟨V,hv,h,v,rfl⟩ := T.represent hu y
    have hmem (e) (p) (hp : p ∈ V) : t • v.val e ∈ M.stalk p :=
      (M.twist_iff hx (show LocalEquation D p t from ⟨U,h hp,ht,hd⟩)).mp (v.property e p hp)
    let w : M.vectors V := ⟨fun e => t • v.val e,hmem⟩
    refine ⟨M.bundle.presheaf.germ V x hv w,?_⟩
    rw [eval hv h]
    exact (T.germSame hv hv _ _).mpr (inv_smul_smul₀ ht _)

def twistIso : Stacks.RelativeVeryAmple.tensorModules X.S M.moduleSheaf (sheaf hx D) ≅
    (M.twist hx D hc).bundle :=
  let _ := M.tensorAction_iso hx D hc
  asIso (M.tensorAction hx D hc)

end BCHM.Comparison.Lattice
end
