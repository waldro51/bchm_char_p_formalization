module

public import BCHM.Session2.WallBoundary
public import BCHM.Session2.WallPower
public import BCHM.Session2.WallFixed
import BCHM.Session2.Primitive
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! All powers of a leading generator, after multiplication by a fixed
factor, come from the affine wall chart. Hence its graph misses infinity. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Joint
open Primitive Stacks.Chow
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {r : ℕ} {F : Fan r} {o : Fin r} {R : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p o} {ν : Normalization (R.E o.castSucc) Y}


namespace Coordinates
variable (L : Coordinates G T ν)

theorem excludes (pos : 0 ≤ slope D.ρ (F.v o.castSucc)) (hg : G.Valid) (h : AllPowers G)
    {Z : Scheme.{u}} [AlgebraicGeometry.IsIntegral L.U.U₀.toScheme] [IsDominant L.U.U₀.ι]
    (g : L.U.U₀.toScheme ⟶ Z)
    (hl : ∀ (f : X.F) (s : Y.F), Regular T f → RestrictsFunction ν.ι (p.pull f) s →
      ∃ a : Γ(Z,⊤), L.U.U₀.toScheme.germToFunctionField ⊤ (g.appTop a) =
        dominantFunctionFieldMap L.U.U₀.ι (L.e s)) :
    Boundary.Excludes L.U.U₀ g := by
  intro x hx
  obtain ⟨m,e,s,t,hm,hs,ht,ha⟩ := h (L.U.π x)
  obtain ⟨r,hr,hr'⟩ := L.vanish pos hg hx hm hs
  let j := dominantFunctionFieldMap L.U.U₀.ι
  refine ⟨r,j (L.leading e t),hr,(map_ne_zero j).mpr (L.leading_ne _ ht hg),fun n => ?_⟩
  obtain ⟨f,hf,hf'⟩ := ha n
  obtain ⟨v,hv,hv'⟩ := L.realize pos hg hf hf' (mul_ne_zero (pow_ne_zero _ hs.1) ht)
  obtain ⟨a,he⟩ := hl _ _ hv hv'
  refine ⟨a,?_⟩
  change algebraMap _ L.U.T.S.functionField r = (L.leading m s)⁻¹ at hr'
  rw [he,L.e.apply_symm_apply,hr',← map_pow,← map_mul,L.leading_mul,inv_pow,
    mul_right_comm,mul_inv_cancel₀ (pow_ne_zero _ (L.leading_ne m hs.1 hg)),one_mul]

end Coordinates
end BCHM.Comparison.WallChart.Joint
end
