module

public import BCHM.Numerical
public import BCHM.Session2.Sections
public import BCHM.Session4.ExPullback

/-! Degree comparison for divisors differing by equations over base charts. -/
universe u

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical

namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}

/-- Every vertical curve sees a local equation over one point of the
base, giving degree zero for that difference. -/
theorem numericalOfBaseLocalEquations (hx : IsNormal X.S) (A H : Divisor X)
    (hA : Cartier A) (hH : Cartier H)
    (h : ∀ u : U.S, ∃ (V : U.S.Opens) (f : X.F), u ∈ V ∧
      EquationOn (H-A) (π ⁻¹ᵁ V) f) : NumEq π H A := by
  have hCart : Cartier (H-A) := by
    simpa only [sub_eq_add_neg, neg_one_zsmul] using
      Comparison.cartierAdd hH (Comparison.cartierInt hA (-1))
  have hReal := Session1.realCartier hCart
  refine ⟨hReal,fun C hC => ?_⟩
  let η := genericPoint C.T.S
  obtain ⟨V,f,hV,hf⟩ := h (π (C.f η))
  have localD (z : C.T.S) : LocalEquation (H-A) (C.f z) f := by
    refine ⟨π ⁻¹ᵁ V,?_,hf⟩
    change π (C.f z) ∈ V
    rwa [hC z η]
  have hZero : Cartier (0 : Divisor C.T) := fun z =>
    ⟨⊤,1,trivial,one_ne_zero,by simp [ord,Scheme.ord_one]⟩
  have hr : RestrictsCartier C.f (H-A) 0 := by
    refine ⟨hCart,hZero,f,1,localD η,one_ne_zero,fun P => ?_⟩
    refine ⟨f,1,localD P.val,⟨1,?_⟩,one_ne_zero,by simp [ord,Scheme.ord_one]⟩
    exact ⟨by rw [map_one,div_self hf.1],map_one _⟩
  have hR : Restricts C.f (H-A) 0 :=
    ⟨1,fun _ => 1,fun _ => H-A,fun _ => 0,fun _ => hr,by simp,by simp⟩
  simpa using (degreeRestriction C (H-A) hReal hx).2 0 hR

/-- Ampleness is unchanged by a numerical comparison of real Cartier
divisors over the same base. -/
theorem ampleOfNumericComparison (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    {D E : Divisor X} (hD : RCartier D) (hE : RCartier E)
    (he : ∀ C : Curve X, C.Vertical π → degree C D = degree C E)
    (hAmp : Ample π E) : Ample π D := by
  apply (ampleConeCriterion π hπ hx D hD).mpr
  intro α hα hn
  rw [Session1.cone_eq hD hE he hα]
  exact (ampleConeCriterion π hπ hx E hE).mp hAmp α hα hn

end BCHM.Session4
end
