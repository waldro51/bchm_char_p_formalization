module
import BCHM.Session1.FrameRelations
public import BCHM.Session2.PencilClear
import BCHM.Session2.InitialForm
import BCHM.Session1.Restriction
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Upper comparison on the two entire coordinate charts. The only
coefficient estimate used here is the one on the old cut. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilExpansion
open Primitive
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}
  {m : ℕ}

section
variable {T : Frame B G} {x : T.R.T.S}

def Bound (G : Cut C) (J : PencilWeights C) : Prop :=
  ∀ (m l r : ℕ) (v : X.F) (c : ℕ → ℕ → G.G.F),
    v ∈ Sections (Weight C ((m:ℤ)+l) r) → Initial G J.a J.b (J.a*l+J.b*r) v c →
    ∀ i j, J.a*i+J.b*j = J.a*l+J.b*r →
      c i j ∈ Sections (((m:ℤ)+l-i) • G.H + ((r:ℤ)-j) • G.Q)

def Frame.coordinate (T : Frame B G) := (T.R.ι T.z)⁻¹ * T.R.ζ ^ J.g

theorem chartAt (σ : Bool) (h : Reg x (signed σ T.coordinate))
    {l r : ℕ} (hr : σ = true → r = 0) (hl : σ = false → l = 0) :
    ChartAt T x l r := by
  cases σ with
  | true => exact ⟨.inr h,.inl (hr rfl)⟩
  | false => exact ⟨.inl (hl rfl),.inr h⟩

theorem chartFrame (hb : B.Properties) (hw : Bound G J) (σ : Bool)
    (h : Reg x (signed σ T.coordinate)) {f : B.Y.F} {s : T.U.F}
    (hf : ∀ P : Prime B.Y, Reg (B.f.f P.val) (signed σ (base B)) →
      0 ≤ (ord P f:ℝ) + (m • B.P) P)
    (hs : RestrictsFunction T.ν.ι f s) : Local (m • T.H) x (T.field s) := by
  by_cases hz : f = 0
  · have h0 : s = 0 := restrictUnique hs ⟨0,(map_zero _).trans hz.symm,
      map_zero (T.ν.ι.stalkMap _).hom⟩
    exact .inl (by simp [h0])
  obtain ⟨l,r,v,hr,hl,hv,he⟩ := clear hb σ hz hf
  obtain ⟨A⟩ := data B hb
  have hr' : Reg B.E.val f := by
    rw [← T.ν.generic]
    obtain ⟨u,hu,_⟩ := hs
    exact ⟨_,hu⟩
  have ho : ((J.a*l+J.b*r:ℕ):ℤ) ≤ ord B.E (B.r.pull v) := by
    rw [he,ord,Scheme.ord_mul hz (term_ne B _ _)]
    exact le_add_of_nonneg_of_le (nonnegative hr' (P := B.E) (specializes_refl _))
      (termE A l r).symm.le
  obtain ⟨c,hc⟩ := expand B hb G (InitialForm.wtReg hv) _ ho
  have ht := series hb (chartAt σ h hr hl) hc (hw m l r _ _ hv hc)
  rw [he,mul_div_cancel_right₀ _ (term_ne B l r)] at ht
  obtain ⟨u,hu,ht'⟩ := ht
  rwa [restrictUnique hs hu]

end

section
variable {T : PencilModel B G} {x : T.R.T.S}

theorem chart (hb : B.Properties) (hw : Bound G J) (σ : Bool)
    (h : Reg (T.π x) (signed σ (base B))) {f : B.Y.F} {s : T.U.F}
    (hf : ∀ P : Prime B.Y, Reg (B.f.f P.val) (signed σ (base B)) →
      0 ≤ (ord P f:ℝ) + (m • B.P) P)
    (hs : RestrictsFunction T.ν.ι f s) : Local (m • T.H) x (T.field s) := by
  refine chartFrame (T := frame T) (x := x) hb hw σ ?_ hf hs
  cases σ with
  | true => exact restrictAt T.coord h
  | false =>
    have hζ : T.R.ζ ≠ 0 := fun e => Polynomial.X_ne_zero (T.R.trans Polynomial.X (by simp [e]))
    have hz := mul_ne_zero (inv_ne_zero ((map_ne_zero T.R.ι).mpr T.relation.1))
      (pow_ne_zero J.g hζ)
    exact restrictAt (Session1.restrict_inv T.coord hz) h

end
end BCHM.Comparison.PencilExpansion
end
