module

public import BCHM.Session2.WallRoot
import BCHM.Session2.CutBounds
import BCHM.Session2.PencilFactor
import BCHM.Session2.SourceWeight
import BCHM.Session2.Residues
import BCHM.Session2.Sections

/-! A single nonzero fixed factor puts every power of a generator on
the cut into the image from the old variety. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W} {C : Crossing D}

def AllPowers (G : Cut C) : Prop :=
  ∀ x : G.G.S, ∃ (m e : ℕ) (s t : G.G.F), 0 < m ∧ GeneratesAt G.H m s x ∧ t ≠ 0 ∧
    ∀ n : ℕ, ∃ f : X.F, f ∈ Sections ((n*m+e) • C.P) ∧ G.reduces f (s^n*t)

theorem allPowers [IsAlgClosed k] (hc : Retained C) (G : Cut C) (hg : G.Valid) :
    AllPowers G := by
  intro x
  have := D.affine
  obtain ⟨R,⟨A⟩⟩ := G.firstWitness hg hc
  obtain ⟨N,hN⟩ := A.valid.2.2.2.2.2.2.2
  have hh (l : ℕ) : R.image l 0 ⊆ Sections (l • R.H) := by
    simpa [Side.weight] using (hN l 0).1
  have hl (l : ℕ) (h : N ≤ l) : IdealSections R.I (l • R.H) ⊆ R.image l 0 := by
    simpa [Side.weight] using (hN l 0).2 (by simp;exact_mod_cast h)
  obtain ⟨e,s,t,he,hs,ht,ht'⟩ := A.fixed hh hl
  obtain ⟨m,hm,ha⟩ := finiteSpans A.valid.2.1 A.valid.1
  obtain ⟨_,r,u,hu,hgen⟩ := ha m (dvd_refl m)
  obtain ⟨j,hj⟩ := hgen (A.ν.ι x)
  obtain ⟨v,hv',hvg⟩ := A.leading (hu j) hj
  refine ⟨m,e,v,t,hm,hvg,ht',fun n => ?_⟩
  have hu' : u j ^ n ∈ Sections ((n*m) • R.H) := by
    rw [mul_smul];exact fun y => localPow (hu j y) n
  have hprod := idealMul hs hu'
  rw [← add_smul] at hprod
  obtain ⟨z,hz,hz'⟩ := A.realize hl (he.trans (Nat.le_add_left e _)) hprod
    (restrictMul (restrictPow hv' n) ht)
  exact ⟨_,hz,⟨z,rfl,hz'⟩⟩

end BCHM.Comparison.WallChart
end
