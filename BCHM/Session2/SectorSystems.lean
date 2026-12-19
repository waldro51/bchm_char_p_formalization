module

public import BCHM.Session2.SectorPolar
public import BCHM.Session2.WallBoundBelow
public import BCHM.Session2.WallVary
import BCHM.Session2.Sections
import Mathlib.Tactic.Linarith

/-! The enlarged polar divisor has the same coefficients at the three
labels used in the Laurent expansion. Every lower witness still works. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W Y Z : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R U : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p i} {ν : Normalization (R.E i.castSucc) Y}
  {μ : Normalization (U.E i.castSucc) Z} {L : Divisor U.Y}


open Sector
variable {w : Fin m}

theorem OldFrame.sectorAdjacent (a : InitialMap C R p) (tr : Tracks R U) (hl : OldFrame C U L)
    (hi : w.succ ≤ i.castSucc) {n l : ℕ} {f : X.F} (hf : f ≠ 0)
    (hs : image U D f ∈ Sections (l • (L+n • Sector.polar F w U.E i))) :
    (∀ P, P ≠ D.S → P ≠ D.A → 0 ≤ (ord P f : ℝ) + ((l:ℤ) • C.P) P) ∧
      0 ≤ ord (R.E i.castSucc) (p.pull f) ∧ 0 ≤ ord (R.E i.succ) (p.pull f) ∧
      ∀ j : Fin m, j.succ = i.castSucc → -((l*n:ℕ):ℤ) ≤ ord (R.E j.castSucc) (p.pull f) := by
  have hoff (P) (hp : P ∉ Set.range U.E) :
      (l • (L+n • Sector.polar F w U.E i)) P = ((l : ℤ) • L) P := by
    simp [polarOff U w i hp]
  obtain ⟨h,hh⟩ := (hl.test a tr hoff hf).mp hs
  have hle : i.castSucc ≤ i.succ := Nat.le_succ _
  have hw : w.castSucc ≤ i.castSucc := (show w.castSucc < w.succ from Fin.castSucc_lt_succ).le.trans hi
  refine ⟨h,?_,?_,fun j hj => ?_⟩
  · have h' := hh i.castSucc
    simp only [Finsupp.smul_apply,Finsupp.add_apply,polarAt U i hw,wallZero U i _ le_rfl hle,
      hl.zero a tr,smul_zero,add_zero] at h'
    exact_mod_cast h'
  · have h' := hh i.succ
    simp only [Finsupp.smul_apply,Finsupp.add_apply,polarAt U i (hw.trans hle),wallZero U i _ hle le_rfl,
      hl.zero a tr,smul_zero,add_zero] at h'
    exact_mod_cast h'
  have hj' : w.castSucc ≤ j.castSucc := by
    rw [← hj] at hi
    exact Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_succ_iff.mp hi)
  have h' := hh j.castSucc
  simp only [Finsupp.smul_apply,Finsupp.add_apply,polarAt U i hj',wallBefore U i j hj,hl.zero a tr,
    smul_zero,zero_add,nsmul_eq_mul,mul_one] at h'
  exact_mod_cast neg_le_iff_add_nonneg.mpr h'

theorem Joint.Coordinates.sectorAbove [IsAlgClosed k] (A : Coordinates G T ν)
    (hi : w.succ ≤ i.castSucc) (hc : Retained C) (hg : G.Valid) {j : Fin m} (hj : j.succ = i.castSucc)
    (tr : Tracks R U) (hl : OldFrame C U L) {σ : Y.F ≃+* Z.F}
    (hσ : ∀ f s, RestrictsFunction ν.ι (p.pull f) s → RestrictsFunction μ.ι (image U D f) (σ s))
    (n : ℕ) :
    WallCompare.Upper μ σ A.e (L+n • Sector.polar F w U.E i) (A.H+n • A.U.Zᵢ.divisor) := by
  intro l s t _ hs ht ht0
  obtain ⟨f,rfl⟩ := (image U D).surjective s
  have hf := (map_ne_zero _).mp (nonzeroSource ht ((map_ne_zero _).mpr ht0))
  obtain ⟨h,he,hn,hp⟩ := hl.sectorAdjacent T.start tr hi hf hs
  obtain ⟨u,hu,hs'⟩ := A.fullUpper hc hg hj l ((l*n:ℕ):ℤ) 0 f h he
    (by simpa using hn) (hp j hj)
  have heq := σ.injective (restrictUnique ht (hσ _ _ hu))
  rw [heq,smul_add,← mul_smul]
  simpa only [natCast_zsmul,zero_smul,add_zero] using hs'


end BCHM.Comparison.WallChart
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallCompare
variable {k : Type u} [Field k] {Y U V : Variety k} {L : Prime Y}
    {K : Type u} [Field K] {ν : Normalization L U} {σ : K ≃+* U.F} {τ : K ≃+* V.F}
    {A D : Divisor Y} {B : Divisor V}

theorem Lower.mono (h : Lower ν σ τ A B) (he : A ≤ D) : Lower ν σ τ D B := by
  intro x
  obtain ⟨m,e,s,t,hm,hs,ht,hl,hh⟩ := h x
  refine ⟨m,e,s,t,hm,hs,ht,hl,fun n => ?_⟩
  obtain ⟨f,v,hf,hv,hv'⟩ := hh n
  exact ⟨f,v,fun y => localMono (nsmul_le_nsmul_right he _) (hf y),hv,hv'⟩

end BCHM.Comparison.WallCompare
end
