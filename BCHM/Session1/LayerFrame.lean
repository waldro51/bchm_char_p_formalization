module

public import BCHM.Session1.LayerPoint
public import BCHM.Session1.LayerModel
import BCHM.Session1.JetLength
import BCHM.Session1.HilbertLower
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A linear system with its frame at the generic point of the curve.
Local sections are represented inside the local ring itself. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Module
open scoped Classical Pointwise Topology
universe u
namespace BCHM.Session1.Loss
open Degree
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {H D : Divisor X} {x : X.S} {s : X.F}
attribute [local instance] stalkScalar residueScalar

def localSpace (x : X.S) (H : Divisor X) (s : X.F) : Submodule k (X.S.presheaf.stalk x) :=
  (sections H 1).comap ((LinearMap.mulLeft k s).comp (incl X x).toLinearMap)

lemma image_local (hx : IsNormal X.S) (hg : GeneratesAt H 1 s x) :
    liftSpace s ((localSpace x H s).map (incl X x).toLinearMap) = sections H 1 := by
  apply le_antisymm
  · rintro z ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact hw
  intro z hz
  by_cases hz0 : z = 0
  · rw [hz0]; exact zero_mem _
  obtain ⟨hs,V,hv,he⟩ := hg
  obtain ⟨w,hw⟩ := germ_of_order_nonneg hx hv (z/s) (fun P hp => by
    rw [ord,Scheme.ord_div _ hz0 hs]
    have hh := (unroundedSectionTest _ _ _ _ hz0).mp (section_span_mem hx H z hz) P trivial
    have he' := he P hp
    unfold ord at hh he'
    exact_mod_cast (show (0:ℝ) ≤ (Scheme.ord z P.val:ℝ) - Scheme.ord s P.val by linarith))
  have he' : s * incl X x w = z := by
    change s * algebraMap (X.S.presheaf.stalk x) X.S.functionField w = _
    rw [hw,mul_div_cancel₀ _ hs]
  refine mem_liftSpace.mpr ⟨_,⟨w,?_,rfl⟩,he'⟩
  change s * incl X x w ∈ sections H 1
  rwa [he']

lemma local_clears {V : X.S.Opens} (hv : x ∈ V) (hs : BB.Chart H s V)
    (A : Submodule k (X.S.presheaf.stalk x))
    (ha : ∀ m : ℕ, 0 < m → liftSpace (s^m) ((A^m).map (incl X x).toLinearMap) = sections H m) :
    Clears (reduce X x) A := by
  intro n y
  have : Nonempty V := ⟨⟨x,hv⟩⟩
  let v : V := ⟨x,hv⟩
  let R := X.S.presheaf.stalk x
  let γ := X.S.presheaf.germ V x hv
  let := X.S.presheaf.algebra_section_stalk v
  have hA := hs.2.2.1
  have := hA.isLocalization_stalk v
  let S := (hA.primeIdealOf v).asIdeal.primeCompl
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite S y
  have hu : IsUnit (γ b.val) := IsLocalization.map_units R b
  have hγ (w : R) (hw : ∃ z : Γ(X.S,V), γ z = w) : ∀ᶠ m : ℕ in atTop, w ∈ A^m := by
    obtain ⟨z,rfl⟩ := hw
    have he : algebraMap Γ(X.S,V) X.S.functionField z = incl X x (γ z) :=
      (X.S.algebraMap_germ_eq_germToFunctionField hv z).symm
    filter_upwards [eventually_gt_atTop 0,extend_chart hs ⟨z,he⟩] with m hm h
    have hmem : s^m * incl X x (γ z) ∈ liftSpace (s^m) ((A^m).map (incl X x).toLinearMap) := by
      rw [ha m hm,mul_comm]
      exact Submodule.subset_span h
    obtain ⟨_,⟨u,hu',rfl⟩,he'⟩ := mem_liftSpace.mp hmem
    have he'' : u = γ z := FaithfulSMul.algebraMap_injective _ X.S.functionField
      (mul_left_cancel₀ (pow_ne_zero _ hs.1) he')
    exact he'' ▸ hu'
  have hy (i) := hγ (γ b.val * y i) (by
    obtain ⟨z,hz⟩ := hb i
    exact ⟨z,by rw [Algebra.smul_def] at hz; exact hz⟩)
  obtain ⟨m,hm,hm'⟩ := ((hγ (γ b.val) ⟨b.val,rfl⟩).and (eventually_all.mpr hy)).exists
  exact ⟨m,γ b.val,hm,(hu.map (reduce X x)).ne_zero,hm'⟩

end BCHM.Session1.Loss
end
