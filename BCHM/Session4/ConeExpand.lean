module

public import BCHM.Session4.ConePolynomial
public import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open scoped Classical
universe u
namespace BCHM.BPF.Line.Cone

variable {S T : Scheme.{u}}

def polyEval (S : Scheme.{u}) (p : Polynomial Γ(S,⊤)) : Γ(Plane S,⊤) :=
  p.eval₂ (forget S).appTop.hom (variableT S)

theorem polyEval_eq (p : Polynomial Γ(S,⊤)) :
    polyEval S p = evalHom S ((MvPolynomial.uniqueAlgEquiv _ PUnit.{u+1}).symm p) := by
  unfold evalHom
  rw [ConcreteCategory.hom_ofHom,MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_uniqueAlgEquiv_symm]
  rfl

def expand (S : Scheme.{u}) [IsAffine S] (t : Γ(Plane S,⊤)) : Polynomial Γ(S,⊤) :=
  MvPolynomial.uniqueAlgEquiv _ PUnit.{u+1} (inv (evalHom S) t)

theorem expand_eval [IsAffine S] (p : Polynomial Γ(S,⊤)) :
    expand S (polyEval S p) = p := by
  unfold expand
  rw [polyEval_eq,← ConcreteCategory.comp_apply,IsIso.hom_inv_id,ConcreteCategory.id_apply,
    AlgEquiv.apply_symm_apply]

theorem eval_expand [IsAffine S] (t : Γ(Plane S,⊤)) :
    polyEval S (expand S t) = t := by
  unfold expand
  rw [polyEval_eq,AlgEquiv.symm_apply_apply,← ConcreteCategory.comp_apply,IsIso.inv_hom_id,
    ConcreteCategory.id_apply]

theorem coeff_scale {R : Type u} [CommRing R] (p : Polynomial R) (t : R) (n : ℕ) :
    (p.comp (C t * Polynomial.X)).coeff n = t^n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,hp,hq,coeff_add,mul_add]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,
      ← map_pow,← mul_assoc,← map_mul,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,
      coeff_monomial,coeff_monomial]
    by_cases h : m = n
    · subst m
      simp [mul_comm]
    simp [Ne.symm h]

theorem pull_polyEval (f : T ⟶ S) (a : T ⟶ Plane S) (h : a ≫ forget S = f)
    (p : Polynomial Γ(S,⊤)) :
    a.appTop (polyEval S p) = p.eval₂ f.appTop.hom (a.appTop (variableT S)) := by
  change a.appTop.hom (p.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  exact congrArg (fun b : T ⟶ S => b.appTop.hom) h

theorem expansion_change [IsAffine S] [IsAffine T] (f : T ⟶ S)
    (a : Plane T ⟶ Plane S) (h : a ≫ forget S = forget T ≫ f)
    (r : Γ(T,⊤)) (hr : a.appTop (variableT S) = (forget T).appTop r * variableT T)
    (s : Γ(Plane S,⊤)) (n : ℕ) :
    (expand T (a.appTop s)).coeff n = r^n * f.appTop ((expand S s).coeff n) := by
  let p := expand S s
  have he : a.appTop s = polyEval T ((p.map f.appTop.hom).comp (C r * Polynomial.X)) := by
    rw [← eval_expand s,pull_polyEval _ _ h,hr]
    unfold polyEval
    rw [eval₂_comp,eval₂_mul,eval₂_C,eval₂_X,eval₂_map]
    rfl
  rw [he,expand_eval,coeff_scale,coeff_map]

end BCHM.BPF.Line.Cone
end
