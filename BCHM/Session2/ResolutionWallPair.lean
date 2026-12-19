module

public import BCHM.Session2.WallAffine

/-! A normal ample model of the opposite side of a given wall.
The last curve inequality is a separate claim, to be proved on this
pair before forming the full `Advances` relation. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Comparison

variable {k : Type u} [Field k] {W : Variety k} {m : ℕ}
    {F : Fan m} {T U : FanModel F W} {i : Fin m}

structure WallChart.Datum.Opposite (A : WallChart.Datum T i) (U : FanModel F W) where
  target : IsNormal U.Y.S
  h : Modification U.Y A.V
  comm : h.f ≫ A.v.f = U.f.f
  small : Small h
  contr : Contraction h.f
  ample : Ample h.f U.total
  same : ∀ j, A.g.f (T.E j).val = h.f (U.E j).val

structure WallPair (A : WallMap T i) (U : FanModel F W) where
  target : IsNormal U.Y.S
  h : Modification U.Y A.V
  comm : h.f ≫ A.v.f = U.f.f
  small : Small h
  contr : Contraction h.f
  ample : Ample h.f U.total
  same : ∀ j, A.g.f (T.E j).val = h.f (U.E j).val

def WallPair.asOpposite {A : WallMap T i} (R : WallPair A U) :
    (WallChart.datum A).Opposite U :=
  ⟨R.target,R.h,R.comm,R.small,R.contr,R.ample,R.same⟩

theorem WallPair.advance {A : WallMap T i} (R : WallPair A U)
    (current : ∀ C : Curve U.Y, C.Vertical U.f.f →
      Set.range (⇑C.f) ⊆ (U.E i.castSucc).locus → 0 ≤ degree C U.total) : Advances T U i :=
  ⟨A.V,A.g,R.h,A.v,A.M,A.comm,R.comm,A.proper.1,R.small,A.proper.2.1,R.contr,
    A.proper.2.2,A.wallClass.1,A.wallClass.2,A.negative.1,R.ample,R.same,current⟩

end BCHM.Comparison
end
