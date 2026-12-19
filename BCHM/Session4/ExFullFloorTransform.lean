module

public import BCHM.ExceptionalSteps

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] {X Y : Variety k} {K B : Divisor X}

/-- Strict transforms on a contraction over the original base preserve the
full floor condition. The error also transforms when the pulled-back
adjoint comes from the same wall divisor. -/
theorem fullFloorTransform (a : Modification Y X) (R : ExceptionalSteps.FullFloor a K B)
    (φ : BirationalContraction a.f) (b : Modification φ.Y X) (hb : b.f = φ.ρ)
    (L G D : Divisor φ.Y) (hdlt : Dlt L G) (hfac : QFactorial φ.Y)
    (hL : TransformsTo φ R.L L) (hG : TransformsTo φ R.G G) (hD : TransformsTo φ R.D D)
    (hp : PullsTo b (K+B) D) :
    ∃ R' : ExceptionalSteps.FullFloor b K B,
      R'.L = L ∧ R'.G = G ∧ R'.D = D ∧ TransformsTo φ R.error R'.error := by
  have hcomp (E : Prime φ.W) (P : Prime Y) (Q : Prime φ.Y)
      (hP : φ.a.f E.val = P.val) (hQ : φ.b.f E.val = Q.val) : a.f P.val = b.f Q.val := by
    rw [← hP, ← hQ, ← Scheme.Hom.comp_apply, φ.overBase, Scheme.Hom.comp_apply, hb]
  have hpush {F : Divisor Y} {F' : Divisor φ.Y} {F₀ : Divisor X}
      (ht : TransformsTo φ F F') (hp : PushesTo a F F₀) : PushesTo b F' F₀ := by
    intro S Q hS
    obtain ⟨E, hE⟩ := (φ.b.primeOver φ.normal Q).exists
    let P : Prime Y := ⟨φ.a.f E.val, φ.noExtraction E (by rw [hE]; exact Q.property)⟩
    exact (ht E P Q rfl hE).trans (hp S P ((hcomp E P Q rfl hE).trans hS))
  have hfloor (Q : Prime φ.Y) (hQ : Exceptional b Q) : G Q = 1 := by
    obtain ⟨E, hE⟩ := (φ.b.primeOver φ.normal Q).exists
    let P : Prime Y := ⟨φ.a.f E.val, φ.noExtraction E (by rw [hE]; exact Q.property)⟩
    have hP : Exceptional a P := by
      change Order.coheight (a.f P.val) ≠ 1
      rwa [hcomp E P Q rfl hE]
    exact (hG E P Q rfl hE).trans (R.floor P hP)
  let R' : ExceptionalSteps.FullFloor b K B :=
    ⟨L, G, hdlt, hfac, hpush hL R.canonical, hpush hG R.boundary, hfloor, D, hp⟩
  refine ⟨R', rfl, rfl, rfl, fun E P Q hP hQ => ?_⟩
  change (L+G-D) Q = (R.L+R.G-R.D) P
  simp only [Finsupp.sub_apply, Finsupp.add_apply, hL E P Q hP hQ, hG E P Q hP hQ,
    hD E P Q hP hQ]

end BCHM.Session4
end
end
