module

public import BCHM.Session1.DualDivisor
import BCHM.Session1.FibreOperator
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Ring

/-! Description of the all-opens test in terms of a single rational
scaling of the pullback of the divisor on the smooth target. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Duality
variable {k : Type u} [Field k] {X P : Variety k}


namespace Projection
variable (a : Projection X P) {K : Divisor P} {D : Divisor X} {b : X.F} {τ : X.F →+ P.F}

def Test (K : Divisor P) (D : Divisor X) (τ : X.F →+ P.F) : Prop :=
  ∀ V : P.S.Opens, Nonempty V → ∀ z : X.F,
    IsSection D (a.f ⁻¹ᵁ V) 1 z ↔
      ∀ t, IsSection 0 (a.f ⁻¹ᵁ V) 1 t → IsSection K V 1 (τ (z*t))

lemma adjust {Q : Prime X} {z u : X.F} (hz : z ≠ 0) (hu : u ≠ 0)
    (he : D Q = (ord Q u : ℝ)) :
    0 ≤ ord Q z + ⌊(1 : ℕ) * D Q⌋ ↔ 0 ≤ ord Q (u*z) := by
  rw [he,Nat.cast_one,one_mul,Int.floor_intCast,ord,ord,ord,Scheme.ord_mul hu hz,add_comm]

theorem test_scaled (hK : IntegralDiv K) (hb : a.Relates K D b) (hτ : a.Detector τ)
    {φ : X.F →+ P.F} (hφ : ∀ z, φ z = τ (b*z)) : a.Test K D φ := by
  intro V _ z
  by_cases hz : z = 0
  · subst z
    exact ⟨fun _ t _ => .inl (by simp),fun _ => .inl rfl⟩
  constructor
  · intro hs t ht
    by_cases ht' : t = 0
    · exact .inl (by simp [ht'])
    by_cases hn : φ (z*t) = 0
    · exact .inl hn
    refine .inr fun W hw => ?_
    obtain ⟨u,hu,he⟩ := frame (normal_smooth a.smooth) hK W
    rw [adjust hn hu he,hφ,← hτ.linear]
    apply hτ.forward
    intro Q hQ
    have hm : Q.val ∈ a.f ⁻¹ᵁ V := show (a.image Q).val ∈ V by rw [hQ]; exact hw
    have hu' := mul_ne_zero ((map_ne_zero a.i).mpr hu) hb.1
    have h₁ := (adjust hz hu' (hb.2 Q u hu (by rw [hQ]; exact he))).mp
      (hs.resolve_left hz Q hm)
    have h₂ : 0 ≤ ord Q t := by simpa using ht.resolve_left ht' Q hm
    rw [← mul_assoc b,← mul_assoc,← mul_assoc,ord,Scheme.ord_mul (mul_ne_zero hu' hz) ht']
    exact add_nonneg h₁ h₂
  intro hs
  refine .inr fun Q hm => ?_
  obtain ⟨u,hu,he⟩ := frame (normal_smooth a.smooth) hK (a.image Q)
  have hu' := mul_ne_zero ((map_ne_zero a.i).mpr hu) hb.1
  rw [adjust hz hu' (hb.2 Q u hu he)]
  refine hτ.reverse (a.image Q) _ ?_ Q rfl
  intro c hc
  have ht := hs c (hc.imp_right fun h R _ => h R (Opens.mem_top _))
  rw [mul_assoc,mul_assoc,hτ.linear,← hφ]
  rcases ht with h|h
  · simp [h,ord]
  by_cases ht' : φ (z*c) = 0
  · simp [ht',ord]
  exact (adjust ht' hu he).mp (h _ hm)

theorem extract (hK : IntegralDiv K) (hd : IntegralDiv D) (hg : a.Generated)
    (ht : τ ≠ 0) (hl : ∀ u x, τ (a.i u*x) = u*τ x) (h : a.Test K D τ) :
    ∃ b : X.F, a.Relates K D b := by
  letI := a.i.toAlgebra
  have : Module.Finite P.F X.F := a.generic.finite a.finite
  obtain ⟨ψ,hψ⟩ := a.detector hg
  let l : X.F →ₗ[P.F] P.F := { ψ with map_smul' := hψ.linear }
  let m : X.F →ₗ[P.F] P.F := { τ with map_smul' := hl }
  have hn : l ≠ 0 := fun he => hψ.nonzero (AddMonoidHom.ext fun x => DFunLike.congr_fun he x)
  obtain ⟨b,hb⟩ := Transport.represents l hn m
  have he (x) : τ x = ψ (b*x) := by rw [mul_comm]; exact (hb x).symm
  have hb' : b ≠ 0 := by
    intro hz
    apply ht
    ext x
    simp [he,hz]
  obtain ⟨E,hE,hbE⟩ := a.make hK hb'
  have ht' := a.test_scaled hK hbE hψ he
  have heq := a.determines hd hE (fun V hv z => (h V hv z).trans (ht' V hv z).symm)
  exact ⟨b,heq.symm ▸ hbE⟩

theorem realizes (hK : IntegralDiv K) (hg : a.Generated) (hb : a.Relates K D b) :
    ∃ τ : X.F →+ P.F, τ ≠ 0 ∧ (∀ u x, τ (a.i u*x) = u*τ x) ∧ a.Test K D τ := by
  obtain ⟨ψ,hψ⟩ := a.detector hg
  let τ : X.F →+ P.F := ψ.comp (AddMonoidHom.mulLeft b)
  have he (x) : τ x = ψ (b*x) := rfl
  refine ⟨τ,?_,fun u x => ?_,a.test_scaled hK hb hψ he⟩
  · intro ht
    apply hψ.nonzero
    ext x
    have hh := he (b⁻¹*x)
    rw [ht,← mul_assoc,mul_inv_cancel₀ hb.1,one_mul] at hh
    exact hh.symm
  · rw [he,he,mul_left_comm,hψ.linear]

end Projection

end BCHM.Session1.Duality
end
