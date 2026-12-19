module

public import BCHM.Session1.LayerRestriction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The equality case in the index inequality, tested on an arbitrary
parametrized curve in the ambient variety. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Module Stacks.HProjective
open scoped Classical Pointwise Topology
universe u
namespace BCHM.Session1.Loss
open Degree Brunn
attribute [local instance] Variety.scalars stalkScalar residueScalar
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {H D : Divisor X} {x : X.S} {C : Curve X} {n : ℕ}
  {A : Submodule k (X.S.presheaf.stalk x)}

lemma Framed.fraction (h : Framed π x H A) :
    Degree.Clears (A.map (incl X x).toLinearMap) := by
  obtain ⟨s,hs,ha⟩ := h.frame
  refine clears_shift ha.clears (inv_ne_zero hs.1) ?_
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_liftSpace.mp hy
  rw [inv_mul_cancel_left₀ hs.1]
  exact hz

lemma Framed.clears_residue (h : Framed π x H A) :
    Degree.Clears (A.map (reduce X x).toLinearMap) := by
  intro n y
  choose z hz using fun i => X.S.residue_surjective x (y i)
  obtain ⟨m,t,_,ht,hy⟩ := h.localizes z
  refine ⟨m,_,ht,fun i => ?_⟩
  rw [← Submodule.map_pow]
  exact ⟨t*z i,hy i,(map_mul (reduce X x) _ _).trans
    (congrArg (reduce X x t * ·) (hz i))⟩

lemma Framed.ambient (h : Framed π x H A) (hx : IsNormal X.S)
    (hp : IsHProjective X.toSpec) (hu : IsIso U.toSpec) (hπ : ProjectiveOver π)
    (dx : topologicalKrullDim X.S = n)
    {I : (Fin n → Divisor X) → ℝ} (hi : Normalized π I) :
    Rate n A (diag I H / (n.factorial:ℝ)) := by
  unfold diag
  rw [hi.diagonal H h.ample,mul_div_cancel_left₀ _ (by positivity)]
  obtain ⟨s,hs,hg⟩ := h.frame
  have ht := hg.growth hx hp hu hπ (volume_spec hx hu hπ dx h.ample).2
  refine (rate_map (incl X x) (FaithfulSMul.algebraMap_injective _ X.S.functionField) A).mp
    (ht.congr fun m => ?_)
  rw [liftSpace_pow]
  have he : finrank k ((A.map (incl X x).toLinearMap)^m : Submodule k X.F) =
      finrank k (liftSpace (s^m) ((A.map (incl X x).toLinearMap)^m)) :=
    (Submodule.equivMapOfInjective _ (fun a b e => mul_left_cancel₀ (pow_ne_zero m hs.1) e)
      ((A.map (incl X x).toLinearMap)^m)).finrank_eq
  rw [← he]

variable [IsAlgClosed k]

lemma restricted_rates (hx : IsNormal X.S) (hu : IsIso U.toSpec)
    {ρ : C.T.S ⟶ U.S} (hρ : ProjectiveOver ρ)
    (ht : Algebra.trdeg k (X.S.residueField (imagePoint C)) = 1)
    (hf : letI := (residual C).toAlgebra
          Module.Finite (X.S.residueField (imagePoint C)) C.T.F) :
    ∃ q : ℝ, 0 < q ∧ ∀ H A, Framed π (imagePoint C) H A →
      Rate 1 (A.map (reduce X (imagePoint C)).toLinearMap) (q * degree C H) := by
  letI := (residual C).toAlgebra
  letI := residual_tower C
  letI : Module.Finite (X.S.residueField (imagePoint C)) C.T.F := hf
  obtain ⟨J,u,hj,hu',he⟩ := curve_form C hu hρ
  let d := finrank (X.S.residueField (imagePoint C)) C.T.F
  have hd : (0:ℝ) < d := by exact_mod_cast (finrank_pos : 0 < d)
  refine ⟨u/d,div_pos hu' hd,fun H A ha => ?_⟩
  obtain ⟨G,hG⟩ := restrictCartier_exists hx C.f ha.ample.1
  obtain ⟨c,hc,hc'⟩ := ha.restrict hx hG
  obtain ⟨v,hv⟩ := curve_rate (ha.fg.map (reduce X (imagePoint C)).toLinearMap) ht.le
  have hh := curve_slope C.normal C.proper hu hρ C.dim hj (ha.fg.map _) ha.clears_residue hv hc hc'
  rw [he G (realCartier hG.2.1)] at hh
  rw [degree_cartier hx C hG,div_mul_eq_mul_div,hh,mul_div_cancel_left₀ _ hd.ne']
  exact hv

theorem strict_index (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hu : IsIso U.toSpec) (hπ : ProjectiveOver π) (C : Curve X)
    {ρ : C.T.S ⟶ U.S} (hρ : ProjectiveOver ρ)
    (dx : topologicalKrullDim X.S = ↑(n+2 : ℕ)) (h : ProductBound k X.F (n+2))
    {I : (Fin (n+2) → Divisor X) → ℝ} (hi : Normalized π I)
    (hh : IntegralAmple π H) (hd : RCartier D)
    (ho : diag (fix I D) H = 0) (hq : diag (fix (fix I D) D) H = 0) :
    degree C D = 0 := by
  let y := imagePoint C
  obtain ⟨ht,hf,hdim⟩ := local_dim (d := n+1) dx C
  obtain ⟨q,hq',hr⟩ := restricted_rates (π := π) (C := C) hx hu hρ ht hf
  obtain ⟨r,E,u,v,he,hu',hU,hV⟩ := ample_direction hx hu hh hd (fun H => ∃ A, Framed π y H A)
    (fun _ => framed_multiple hx hu hπ y)
  choose A hA using he
  have hm : Model (reduce X y) (incl X y) A E I C q :=
    ⟨fun i => (hA i).fg,fun i => (hA i).one,fun i => realCartier (hA i).ample.1,
      fun z hz => (framed_grid hA z hz).localizes,
      fun z hz => (framed_grid hA z hz).fraction,
      fun z hz => (framed_grid hA z hz).ambient hx hp hu hπ dx hi,
      fun z hz => hr _ _ (framed_grid hA z hz)⟩
  obtain ⟨c,a,b,ha,hb⟩ := hm.bound hx (FaithfulSMul.algebraMap_injective _ X.S.functionField)
    (fun z hz => (IsLocalRing.residue_eq_zero_iff z).mpr hz) hdim (Nat.succ_pos _) hq' h
  refine hb.detect_degree ha hx ⟨hi.linear,hi.symmetric⟩ hm.real hu' hU hV ?_ ho hq
  unfold diag
  rw [hi.diagonal _ hh]
  exact mul_pos (by positivity) (volume_spec hx hu hπ dx hh).1

end BCHM.Session1.Loss
end
