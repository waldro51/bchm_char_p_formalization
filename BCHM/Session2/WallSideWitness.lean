module

public import BCHM.Session2.CutBounds
import BCHM.Session2.FloorUnit
import BCHM.Session2.TraceModel
import BCHM.Session2.PrimeHeight
import BCHM.Divisors

/-! The two marked side maps each identify the residue field at the crossing. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {J : Prime X} {G : Cut C} {S : Side C J}

theorem markedSide (hc : Retained C) (hg : G.Valid) {i j : ℤ} {f : X.F}
    (hs : S.Valid) (hm : G.OnSide S i j f) :
    ∃ A : Cuts.Witness S G G.H, OtherDivisor S i j f A.E.divisor ∧
      ∀ y : G.G.S, Order.coheight y ≤ 1 → A.ν.ι y ∉ S.I.support := by
  obtain ⟨E,ν,hν,hm,_,hoff,hH,_,hres⟩ := hm
  obtain ⟨P,hP,_⟩ := S.s.primeOver S.normal E
  have he : S.ν.ι (S.r.f P.val) = C.x := by
    symm
    apply FloorInput.smallInjective D _ _ (le_of_eq hc)
    change _ = (S.r.f ≫ S.ν.ι ≫ D.f.f) P.val
    rw [S.comm,Scheme.Hom.comp_apply,hP,← ν.generic,← Scheme.Hom.comp_apply,hν,hg.1]
  let Q : Prime S.U := ⟨S.r.f P.val,FloorInput.primeUnder S.ν.ι S.ν.finite
    (by rw [S.ν.generic,J.property]) _ (by rw [he,C.codim])⟩
  have hz := (FloorInput.weightsZero hs hc E Q P hP rfl he).1
  have hu : E.val ∉ S.I.support := by
    intro h
    have he := hs.2.2.2.2.2.2.1 _ h
    rw [E.property] at he
    norm_num at he
  exact ⟨⟨hs,E,ν,hz,hu,hH,hres⟩,hm,hoff⟩

end BCHM.Comparison.WallChart
end
