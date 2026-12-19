module

public import BCHM.Types.Graphs
import BCHM.Session3.GStepsStein
import BCHM.Session3.GStepsSeparate
import BCHM.Session4.DirMarked
import BCHM.Numerical
import Mathlib.Tactic.Linarith

/-! Length, isolation and separation for one fixed source.
Keeping length as an explicit input permits the contraction argument
to be used before the general length theorem. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y W U T : Variety k}

def LengthOn (X : Variety k) : Prop :=
  ∀ {U : Variety k} (n : ℕ), topologicalKrullDim X.S = n → QFactorial X →
    ∀ π : X.S ⟶ U.S, ProjectiveOver π → ∀ K B : Divisor X, Dlt K B →
    ∀ α : CurveClass X, Extremal π α → SeesFloor B α → α (K+B) < 0 →
    ∃ C : Curve X, C.Vertical π ∧ C.Rational ∧ OnRay α C.cls ∧
      0 < -degree C (K+B) ∧ -degree C (K+B) ≤ 2*((n:ℝ)-1)

def GenerationOn (X : Variety k) : Prop :=
  ∀ {U : Variety k}, QFactorial X → ∀ π : X.S ⟶ U.S, ProjectiveOver π →
    ∀ K B L : Divisor X, Dlt K B → ∀ S : Prime X, B S = 1 → QCartier L → Nef π L →
    Ample π (L-(K+B)) → ∀ ε : ℚ, 0 < ε → Ample π (L-(ε:ℝ) • S.divisor) → SemiampleQ π L

variable [alg : IsAlgClosed k]
include alg

theorem isolateFloorOf (len : LengthOn X) (hX : QFactorial X)
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (K B H : Divisor X) (h : Dlt K B)
    (ha : Ample π H) (α : CurveClass X) (he : Extremal π α) (hf : SeesFloor B α)
    (hn : α (K+B) < 0) (hh : α H = 1) :
    ∃ V : Set (CurveClass X), IsOpen V ∧ α ∈ V ∧
      ∀ β ∈ V, Extremal π β → β H = 1 → β = α := by
  obtain ⟨n, hn', _⟩ := h.1.2.1.2.1
  obtain ⟨S, hs, hs'⟩ := hf
  let δ := -(α (K+B)) / 2
  have hδ : 0 < δ := half_pos (neg_pos.mpr hn)
  let bound := 2 * ((n : ℝ) - 1) / δ
  let T := {γ | ∃ C : Curve X, C.Vertical π ∧ γ = C.cls ∧ degree C H ≤ bound}
  let norm := fun γ : CurveClass X => (γ H)⁻¹ • γ
  have ht : T.Finite := boundedCurveClasses π hπ h.1.2.1.1 H ha bound
  let F := (norm '' T) \ {α}
  have hF : IsClosed F := (ht.image norm).sdiff.isClosed
  refine ⟨{β : CurveClass X | β (K+B) < -δ} ∩ {β | β S.divisor < 0} ∩ Fᶜ,
    ((isOpen_lt (continuous_apply _) continuous_const).inter
      (isOpen_lt (continuous_apply _) continuous_const)).inter hF.isOpen_compl,
    ⟨⟨show α (K+B) < -δ by unfold δ; linarith, hs'⟩, fun h => h.2 rfl⟩, ?_⟩
  rintro β ⟨⟨hβ, hβS⟩, hβF⟩ hbe hbh
  change β (K+B) < -δ at hβ
  obtain ⟨C, hv, _, ⟨t, ht, heq⟩, hneg, hlen⟩ :=
    len n hn' hX π hπ K B h β hbe ⟨S, hs, hβS⟩ (by linarith)
  have evalC (D : Divisor X) : degree C D = t * β D := by
    simpa [Curve.cls, realCartierOfFactorial hX] using congrFun heq D
  have ht' : t ≠ 0 := by intro h0; simp [evalC, h0] at hneg
  by_contra hne
  refine hβF ⟨⟨C.cls, ⟨C, hv, rfl, ?_⟩, ?_⟩, hne⟩
  · change degree C H ≤ 2 * ((n : ℝ)-1) / δ
    rw [evalC, hbh, mul_one, le_div_iff₀ hδ]
    rw [evalC] at hlen
    linarith [mul_le_mul_of_nonneg_left hβ.le ht]
  · dsimp only [norm]
    rw [heq, Pi.smul_apply, smul_eq_mul, hbh, mul_one, inv_smul_smul₀ ht']

theorem separateRayAux (hx : IsNormal X.S) (π : X.S ⟶ U.S) (hπ : ProjectiveOver π)
    (D H : Divisor X) (hc : RCartier D) (hh : Ample π H) (C : Curve X)
    (hr : Ray π C) (hd : degree C D < 0) (S : Prime X)
    (hs : QCartier S.divisor) (hn : degree C S.divisor < 0)
    (hi : ∃ V : Set (CurveClass X), IsOpen V ∧ (degree C H)⁻¹ • C.cls ∈ V ∧
      ∀ β ∈ V, Extremal π β → β H = 1 → OnRay C.cls β) :
    ∃ (L : Divisor X) (ε : ℚ), QCartier L ∧ Nef π L ∧ Ample π (L-D) ∧
      0 < ε ∧ Ample π (L-(ε:ℝ) • S.divisor) ∧
      ∀ β ∈ Cone π, β L = 0 ↔ OnRay C.cls β := by
  obtain ⟨L, hL, ⟨hnef, hzero⟩, hd', hs'⟩ :=
    supportsIsolated hx hπ hc hh C hr hd hs hn hi
  exact ⟨L, 1, hL, hnef, hd', zero_lt_one, by simpa using hs', hzero⟩

theorem commonSteinAux (a : Modification X Y) (b : Modification X W)
    (ha : Contraction a.f) (hb : Contraction b.f)
    (f : Y.S ⟶ U.S) (g : W.S ⟶ U.S) (hf : ProjectiveOver f) (hg : ProjectiveOver g)
    (he : a.f ≫ f = b.f ≫ g) (hc : ∀ C : Curve X, C.Vertical a.f ↔ C.Vertical b.f) :
    ∃ i : Y.S ≅ W.S, a.f ≫ i.hom = b.f ∧ i.hom ≫ g = f := by
  obtain ⟨F, hf'⟩ := Directed.descend_graph a b.f ha.2.1
    (affine_charts_of_contracted_curves a b fun C => (hc C).mp)
  obtain ⟨G, hg'⟩ := Directed.descend_graph b a.f hb.2.1
    (affine_charts_of_contracted_curves b a fun C => (hc C).mpr)
  have := Directed.epi_modification a
  have := Directed.epi_modification b
  have hfg : F ≫ G = 𝟙 _ := by
    rw [← cancel_epi a.f, ← Category.assoc, hf', hg', Category.comp_id]
  have hgf : G ≫ F = 𝟙 _ := by
    rw [← cancel_epi b.f, ← Category.assoc, hg', hf', Category.comp_id]
  exact ⟨⟨F, G, hfg, hgf⟩, hf', show F ≫ g = f by
    rw [← cancel_epi a.f, ← Category.assoc, hf', he]⟩

end BCHM.Graphs
end
