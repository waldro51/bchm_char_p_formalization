module

public import BCHM.Session2.ResolutionFanDifferentials
public import BCHM.Session2.ResolutionFanRatios
import BCHM.Session3.Frames
import BCHM.Session3.ParameterForms
import BCHM.Types.Valuations
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Order of a logarithmic Jacobian along a regular ray. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m N : ℕ}
    {a : Modification Y X} {D : TwoFloors X W} {F : Fan m}

open Graphs
attribute [local instance] Variety.scalars
variable {C : Crossing D} {E : Prime Y} {s t : X.S.presheaf.stalk C.x}
  {u v : Y.S.presheaf.stalk E.val} {r p : Ray}

theorem Pair.change (h : Pair C s t) (e : a.f E.val = C.x)
    (hu : centreMap a e s^p.2 = centreMap a e t^p.1*u)
    (hv : centreMap a e t^r.1 = centreMap a e s^r.2*v) (hg : generated (centreMap a e) u v)
    {n : ℕ} (x : Fin n → X.S.presheaf.stalk C.x) (i j : Fin n) (hij : i ≠ j)
    (hi : x i = s) (hj : x j = t)
    (hx : letI := X.stalkScalars C.x
          Submodule.span (X.S.presheaf.stalk C.x)
            (Set.range fun l => KaehlerDifferential.D k (X.S.presheaf.stalk C.x) (x l)) = ⊤)
    (y : Fin n → Y.S.presheaf.stalk E.val) (l : Fin n) (hl : y l = u) :
    ∃ c : Y.S.presheaf.stalk E.val, (germ Y E.val u)⁻¹ •
      exteriorPower.ιMulti Y.F n (fun b => KaehlerDifferential.D k Y.F (germ Y E.val (y b))) =
      (germ Y E.val c * (a.pull (germ X C.x s) * a.pull (germ X C.x t))⁻¹) •
      exteriorPower.ιMulti Y.F n
        (fun b => KaehlerDifferential.D k Y.F (a.pull (germ X C.x (x b)))) := by
  let R := X.S.presheaf.stalk C.x
  let S := Y.S.presheaf.stalk E.val
  let := X.stalkScalars C.x
  let := (centreMap a e).toAlgebra
  let f := a.pull.toRingHom.comp (germ X C.x)
  let := f.toAlgebra
  have : IsScalarTower k R X.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top C.x) _).symm
  have : IsScalarTower k R Y.F := IsScalarTower.of_algebraMap_eq fun z => by
    rw [← a.pull_constants,IsScalarTower.algebraMap_apply k R X.S.functionField]
    rfl
  have : IsScalarTower R S Y.F := IsScalarTower.of_algebraMap_eq fun _ => (centreMap.comm e _).symm
  have hs : algebraMap R Y.F s ≠ 0 :=
    (map_ne_zero_iff f (a.pull.injective.comp (IsFractionRing.injective R X.S.functionField))).mpr
      h.axes.2.2.1
  have ht : algebraMap R Y.F t ≠ 0 :=
    (map_ne_zero_iff f (a.pull.injective.comp (IsFractionRing.injective R X.S.functionField))).mpr
      h.axes.2.2.2
  exact logarithmicChange (r := r) (p := p) hs ht hu hv hg x i j hij hi hj hx y l hl

theorem transition_order (hy : IsNormal Y.S) (hi : Irreducible u)
    {f g z w : Y.F} {c : Y.S.presheaf.stalk E.val}
    (hf : f ≠ 0) (hg : g ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (h : (germ Y E.val u)⁻¹ * g = germ Y E.val c * (z*w)⁻¹ * f) :
    1 - (ord E g : ℝ) ≤ (ord E z : ℝ) + ord E w - ord E f := by
  have := primeDVR hy E
  have hπ := Scheme.algebraMap_functionField_ne_zero hi.ne_zero
  have hc : c ≠ 0 := by
    intro he
    exact mul_ne_zero (inv_ne_zero hπ) hg (by rw [h,he,map_zero,zero_mul,zero_mul])
  have h0 := Scheme.algebraMap_functionField_ne_zero hc
  have h1 := mul_ne_zero hz hw
  have h2 := congrArg (ord E) h
  unfold germ ord at *
  rw [Scheme.ord_mul (inv_ne_zero hπ) hg,Scheme.ord_inv,Scheme.ord_algebraMap_irreducible hi,
    Scheme.ord_mul (mul_ne_zero h0 (inv_ne_zero h1)) hf,
    Scheme.ord_mul h0 (inv_ne_zero h1),Scheme.ord_inv,Scheme.ord_mul hz hw] at h2
  have h3 := Scheme.ord_algebraMap_nonneg hc
  exact_mod_cast (show 1 - ord E g ≤ ord E z + ord E w - ord E f by
    unfold ord
    linarith)

end BCHM.Comparison.FanBlowup
end
end

