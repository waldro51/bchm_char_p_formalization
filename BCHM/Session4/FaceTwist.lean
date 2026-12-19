module

public import BCHM.Session4.EtDlt
public import BCHM.Session4.StageFaceConnected
public import BCHM.Session4.QuotientFrame
import BCHM.Session3.ValPrime

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4.EtaleChange
open BCHM.BPF BCHM.NV.ScalarExtension
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
  {X Y U V : Variety k} {π : X.S ⟶ U.S} {K Δ C D : Divisor X}

set_option backward.isDefEq.respectTransparency false in
/-- The original transition units serve for the composite map. The
function field map transports the local equations and their ratios. -/
theorem twistPull (g : Y.S ⟶ X.S) {τ : X.F →+* Y.F}
    (hτ : Graphs.InducedField g τ) {E : Divisor Y}
    (he : ExtendsEquation g τ D E) (h : BaseTwist π D) : BaseTwist (g ≫ π) E := by
  obtain ⟨hc,I,O,t,ho,ht,u,hu,hr⟩ := h
  refine ⟨cartier he hc,I,O,fun l => τ (t l),ho,?_,u,hu,?_⟩
  · intro l
    exact ⟨(map_ne_zero _).mpr (ht l).1,
      fun P hp => he P (t l) ⟨π ⁻¹ᵁ O l,hp,ht l⟩⟩
  · intro i j h
    obtain ⟨y,hy⟩ := Classical.arbitrary ((g ≫ π) ⁻¹ᵁ (O i ⊓ O j))
    have hy' : g y ∈ π ⁻¹ᵁ (O i ⊓ O j) := hy
    have : Nonempty (π ⁻¹ᵁ (O i ⊓ O j)) := ⟨⟨_,hy'⟩⟩
    rw [← map_div₀,← hr i j,← X.S.algebraMap_germ_eq_germToFunctionField hy']
    symm
    refine Eq.trans (hτ.stalk y _).symm ?_
    rw [g.germ_stalkMap_apply]
    exact (Y.S.algebraMap_germ_eq_germToFunctionField hy
      (f := (g ≫ π).app (O i ⊓ O j) (u i j).val))

theorem relPull (g : Y.S ⟶ X.S) {τ : X.F →+* Y.F}
    (hτ : Graphs.InducedField g τ) (T : Divisor X →ₗ[ℝ] Divisor Y)
    (he : ∀ D, ExtendsEquation g τ D (T D))
    {q : Y.S ⟶ V.S} {f : V.S ⟶ U.S} (hsq : g ≫ π = q ≫ f)
    (h : QRel π C D) : QRel q (T C) (T D) := by
  obtain ⟨m,hm,hb⟩ := qRelIffTwist.mp h
  have h' := twistPull g hτ (he _) hb
  rw [hsq,map_nsmul,map_sub] at h'
  exact qRelIffTwist.mpr ⟨m,hm,baseTwistFactor q f h'⟩

end BCHM.Session4.EtaleChange
end
