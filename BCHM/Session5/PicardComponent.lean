module

public import BCHM.Session5.PicardLocus
public import BCHM.Session5.PicardModels
public import BCHM.Session5.Products

/-! Build the parameter variety from an open component of the representing scheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Line
open Stacks.Picard
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Variety k}
  {Y : Over (Spec (.of k))}

theorem component (hn : IsNormal C.S) (δ : ofScheme C.S → Prop)
    (U : Y.left.Opens) [IsProperVariety k (U.ι ≫ Y.hom)] [Smooth (U.ι ≫ Y.hom)]
    (hp : IsProjectiveMorphism (U.ι ≫ Y.hom)) (L : ofScheme (pullback C.toSpec Y.hom))
    (hbij : Set.BijOn (pointClass C L) {r | Set.range r.left ⊆ (U : Set Y.left)} {e | δ e})
    (hdeg : ∀ r, δ (pointClass C L r) → Set.range r.left ⊆ (U : Set Y.left))
    (hall : ∀ (T : Variety k) (Q : Product T C) (B : ofScheme Q.W.S),
        ∃ (a : Over.mk T.toSpec ⟶ Y) (N : ofScheme T.S),
          B = schemePullbackClass (into Q a) L + schemePullbackClass Q.fst N) :
    Nonempty (Classifier C δ) := by
  let Z := Over.mk (U.ι ≫ Y.hom)
  have : IsProperVariety k Z.hom := inferInstanceAs (IsProperVariety k (U.ι ≫ Y.hom))
  have : Smooth Z.hom := inferInstanceAs (Smooth (U.ι ≫ Y.hom))
  let J := model Z hp
  have hj : IsNormal J.S := normal_model Z hp
  obtain ⟨Q⟩ := Product.exists_product hj hn
  let ι : Over.mk J.toSpec ⟶ Y := Over.homMk U.ι rfl
  have : IsOpenImmersion ι.left := inferInstanceAs (IsOpenImmersion U.ι)
  have hi : Set.range ι.left = (U : Set Y.left) := U.range_ι
  refine classifier hn hj hp Q ι L ?_ ?_ hall
  · simpa only [hi] using hbij
  · simpa only [hi] using hdeg

end BCHM.NR.Line
end
