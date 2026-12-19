module

public import BCHM.Session2.WallBounds
public import BCHM.Session2.WallOrderTest
public import BCHM.Session2.WallFull
import BCHM.Session2.Sections

/-! The upper bound for a positive perturbation of the interior wall. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W Y Z : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R U : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p i} {ν : Normalization (R.E i.castSucc) Y}
  {μ : Normalization (U.E i.castSucc) Z} {L : Divisor U.Y}

theorem nonzeroSource {ι : Y.S ⟶ X.S} {s : X.F} {t : Y.F}
    (h : RestrictsFunction ι s t) (ht : t ≠ 0) : s ≠ 0 := by
  rintro rfl
  exact ht (restrictUnique h ⟨0,map_zero _,map_zero (ι.stalkMap _).hom⟩)

theorem Joint.Coordinates.boundAbove [IsAlgClosed k] (A : Coordinates G T ν)
    (hc : Retained C) (hg : G.Valid) {j : Fin m} (hj : j.succ = i.castSucc)
    (tr : Tracks R U) (hl : OldFrame C U L) {σ : Y.F ≃+* Z.F}
    (hσ : ∀ f s, RestrictsFunction ν.ι (p.pull f) s → RestrictsFunction μ.ι (image U D f) (σ s))
    (n : ℕ) :
    WallCompare.Upper μ σ A.e (L+n • wall F U.E i) (A.H+n • A.U.Zᵢ.divisor) := by
  intro l s t _ hs ht ht0
  obtain ⟨f,rfl⟩ := (image U D).surjective s
  have hf := (map_ne_zero _).mp (nonzeroSource ht ((map_ne_zero _).mpr ht0))
  obtain ⟨h,he,hn,hp⟩ := hl.adjacent T.start tr hf hs
  obtain ⟨u,hu,hs'⟩ := A.fullUpper hc hg hj l ((l*n:ℕ):ℤ) 0 f h he
    (by simpa using hn) (hp j hj)
  have heq := σ.injective (restrictUnique ht (hσ _ _ hu))
  rw [heq,smul_add,← mul_smul]
  simpa only [natCast_zsmul,zero_smul,add_zero] using hs'

end BCHM.Comparison.WallChart
end
