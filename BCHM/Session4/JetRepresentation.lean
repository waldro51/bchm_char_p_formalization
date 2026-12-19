module

public import BCHM.Session4.JetPower
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.Ample
open scoped Classical
universe u
namespace BCHM.BPF.Jets
variable {k : Type u} [Field k] {Z : Variety k}

theorem valueRes {V W : Z.S.Opens} (h : V ≤ W) [Nonempty V] [Nonempty W]
    (s : Γ(Z.S,W)) :
    Z.S.germToFunctionField V (Z.S.presheaf.map (homOfLE h).op s) =
      Z.S.germToFunctionField W s := TopCat.Presheaf.germ_res_apply _ (homOfLE h) _ _ s

variable (P : Line Z.S) (f : P.I → Z.F)

theorem regularOnChart {n : ℕ} (s : Γ(P.tensorModule n,⊤))
    (ht : ∀ i j, ∀ [Nonempty ((P.V i ⊓ P.V j) : Z.S.Opens)],
      Z.S.germToFunctionField _ (P.u i j).val = f i / f j)
    (i j : P.I) [Nonempty (P.V i)] [Nonempty (P.V j)]
    [Nonempty ((P.V i ⊓ P.V j) : Z.S.Opens)] :
    Z.S.germToFunctionField _ (coord s (frame P n i)) =
      Z.S.germToFunctionField _ (coord s (frame P n j)) * (f i / f j)^n := by
  let V := P.V i ⊓ P.V j
  have h := congrArg (Z.S.germToFunctionField V) (chartCoord P s i j V inf_le_left inf_le_right)
  rw [valueRes,map_mul,valueRes] at h
  have he : Z.S.germToFunctionField V (P.powerTransition n j i V inf_le_right inf_le_left).val =
      (f i / f j)^n := by
    change Z.S.germToFunctionField V (Z.S.presheaf.map
      (homOfLE (show V ≤ P.V i ⊓ P.V j from le_rfl)).op ((P.u i j).val^n)) = _
    rw [valueRes,map_pow,ht]
  rw [he] at h
  exact h

/-- An affine nonvanishing open of a power is cut out by one rational
function in all the prescribed frames, even when the scheme is nonnormal. -/
theorem witness (hf : ∀ i, ∀ x ∈ P.V i, f i ≠ 0)
    (ht : ∀ i j, ∀ [Nonempty ((P.V i ⊓ P.V j) : Z.S.Opens)],
      Z.S.germToFunctionField _ (P.u i j).val = f i / f j)
    (ha : letI := invModule P 1; Stacks.Ample.IsAmple Z.S (P.tensorModule 1))
    (y : Z.S) :
    ∃ (n : ℕ) (s : Z.F) (O : Z.S.Opens), 0 < n ∧ y ∈ O ∧ IsAffineOpen O ∧
      ∀ x : Z.S, ∃ (j : P.I) (b : Z.S.presheaf.stalk x), x ∈ P.V j ∧
        algebraMap _ Z.F b = s*(f j)^n ∧ (x ∈ O ↔ IsUnit b) := by
  letI := invModule P 1
  obtain ⟨n,hn,t,O,hO,hy,haff⟩ := ha.2 y
  let e := powerIso P n
  let s := e.hom.app ⊤ t
  have hu : (O : Set Z.S) = nonvanishingLocus (P.tensorModule n) s :=
    hO.trans (nonvanishingLocus_congr e t).symm
  have cov (x : Z.S) : ∃ i, x ∈ P.V i := Opens.mem_iSup.mp (P.cover.symm ▸
    (show x ∈ (⊤ : Z.S.Opens) from trivial))
  obtain ⟨i,hi⟩ := cov y
  have : Nonempty (P.V i) := ⟨⟨y,hi⟩⟩
  let u := Z.S.germToFunctionField _ (coord s (frame P n i))
  refine ⟨n,u/(f i)^n,O,hn,hy,haff,?_⟩
  intro x
  obtain ⟨j,hj⟩ := cov x
  have : Nonempty (P.V j) := ⟨⟨x,hj⟩⟩
  have : Nonempty (P.V i ⊓ P.V j : Z.S.Opens) := ⟨⟨genericPoint Z.S,
    (genericPoint_specializes y).mem_open (P.V i).isOpen hi,
    (genericPoint_specializes x).mem_open (P.V j).isOpen hj⟩⟩
  refine ⟨j,Z.S.presheaf.germ _ x hj (coord s (frame P n j)),hj,?_,?_⟩
  · unfold u
    rw [Z.S.algebraMap_germ_eq_germToFunctionField,regularOnChart P f s ht i j,div_pow]
    have hi' := hf i y hi
    have hj' := hf j x hj
    field_simp
  · have := P.tensorModuleInvertible n
    exact (Set.ext_iff.mp hu x).trans (nonvanishing s (frame P n j) x hj)

end BCHM.BPF.Jets
end
