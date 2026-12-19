module

public import BCHM.Session1.DegreeLimit
public import BCHM.Session1.DegreeForm
import BCHM.Session1.ProjectiveAmple
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The diagonal projection formula from the normalized growth limits. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Pointwise Topology
universe u
namespace BCHM.Session1.Degree
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y U : Variety k}
  {π : X.S ⟶ U.S} {D H : Divisor X} {G : Divisor Y}
  {f : Y.S ⟶ X.S} {e : X.F →+* Y.F}

variable {ρ : Y.S ⟶ U.S} {n : ℕ}

structure Normalized (π : X.S ⟶ U.S) (I : (Fin n → Divisor X) → ℝ) : Prop where
  linear : LinearSlots I
  symmetric : ∀ A, ∀ e : Equiv.Perm (Fin n), I (A ∘ e) = I A
  diagonal : ∀ D, IntegralAmple π D → I (fun _ => D) = (n.factorial : ℝ) * volume n D

variable {I : (Fin n → Divisor X) → ℝ} {J : (Fin n → Divisor Y) → ℝ}

lemma diagonal_generated [Algebra X.F Y.F] [IsScalarTower k X.F Y.F] [Module.Finite X.F Y.F]
    (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hpx : IsHProjective X.toSpec) (hpy : IsHProjective Y.toSpec)
    (hu : IsIso U.toSpec) (hπ : ProjectiveOver π) (hρ : ProjectiveOver ρ)
    (dx : topologicalKrullDim X.S = n) (dy : topologicalKrullDim Y.S = n)
    (hi : Normalized π I) (hj : Normalized ρ J)
    (he : Compatible f (algebraMap X.F Y.F)) (hd : IntegralAmple π D)
    (hr : RestrictsCartier f D G) {A : Submodule k X.F} (ha : Generating D A) :
    J (fun _ => G) = (Module.finrank X.F Y.F : ℝ) * I (fun _ => D) := by
  obtain ⟨F,hF,_⟩ := effectiveAmple hy hρ
  have hf : IntegralAmple ρ F := ⟨hF.1,ampleOfCartier hF⟩
  obtain ⟨m,hm,B,hb⟩ := ample_generating hy hu hρ hf.1 hf.2
  obtain ⟨c,hc,hg⟩ := pull_free he hx hr ha
  have ht := volume_limit hx hy hpx hpy hu hπ hρ dx dy hd ha hc hg (hf.multiple hm) hb
  rw [hi.diagonal _ hd,mul_left_comm]
  refine tendsto_nhds_unique
    (hj.linear.ray (realCartier hg.cartier) (realCartier (hf.multiple hm).1))
    ((ht.const_mul (n.factorial : ℝ)).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with p hp
  rw [hj.diagonal _ ((hg.pow hp).add_ample hy hu (hf.multiple hm)),mul_div_assoc]

theorem diagonal [Algebra X.F Y.F] [IsScalarTower k X.F Y.F] [Module.Finite X.F Y.F]
    (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hpx : IsHProjective X.toSpec) (hpy : IsHProjective Y.toSpec)
    (hu : IsIso U.toSpec) (hπ : ProjectiveOver π) (hρ : ProjectiveOver ρ)
    (dx : topologicalKrullDim X.S = n) (dy : topologicalKrullDim Y.S = n)
    (hi : Normalized π I) (hj : Normalized ρ J)
    (he : Compatible f (algebraMap X.F Y.F)) (hd : IntegralAmple π D)
    (hr : RestrictsCartier f D G) :
    J (fun _ => G) = (Module.finrank X.F Y.F : ℝ) * I (fun _ => D) := by
  obtain ⟨r,hr',A,ha⟩ := ample_generating hx hu hπ hd.1 hd.2
  have h := diagonal_generated hx hy hpx hpy hu hπ hρ dx dy hi hj he
    (hd.multiple hr') (restrict_nat hr r) ha
  have e₁ := hi.linear.smul (fun _ => D) (fun _ => realCartier hr.1) r
  have e₂ := hj.linear.smul (fun _ => G) (fun _ => realCartier hr.2.1) r
  simp only [Nat.cast_smul_eq_nsmul] at e₁ e₂
  rw [e₁,e₂,mul_left_comm (Module.finrank X.F Y.F : ℝ)] at h
  exact mul_left_cancel₀ (by positivity : (r : ℝ)^n ≠ 0) h

end BCHM.Session1.Degree
end
