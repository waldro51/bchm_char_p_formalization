module

public import BCHM.Session1.Restriction

/-! Transitivity of pullback in rational Cartier frames. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Session1
variable {k : Type u} [Field k] {X Y Z : Variety k}

/-- Pass a Cartier frame through an intermediate variety. This holds even
when neither map is dominant and the chosen divisor contains the image. -/
theorem restrictCartierThrough (hx : IsNormal X.S) {f : Y.S ⟶ X.S} {g : Z.S ⟶ Y.S}
    {D : Divisor X} {L : Divisor Y} {G : Divisor Z}
    (hf : RestrictsCartier f D L) (hg : RestrictsCartier (g ≫ f) D G) :
    RestrictsCartier g L G := by
  obtain ⟨_, hL, t, s, ht, hs, hcoeff⟩ := hf
  obtain ⟨_, hG, a, w, ha, hw, hW⟩ := hg
  have frame (y : Y.S) (e : X.F) (he : LocalEquation D (f y) e) :
      ∃ b, b ≠ 0 ∧ RestrictsFunction f (e/t) b ∧ LocalEquation L y (s*b) := by
    obtain ⟨V, hv, he⟩ := he
    have hη : f (genericPoint Y.S) ∈ V :=
      ((genericPoint_spec Y.S).specializes (Set.mem_univ y)).mem_open (f ⁻¹ᵁ V).isOpen hv
    obtain ⟨b, hb, hb0⟩ := restrict_ratio hx ⟨V, hη, he⟩ ht
    refine ⟨b, hb0, hb, f ⁻¹ᵁ V, hv, mul_ne_zero hs hb0, fun Q hQ => ?_⟩
    obtain ⟨a', c, ha', hc, hc0, hq⟩ := hcoeff Q
    have eq := order_agreement hx Q ha' ⟨V, hQ, he⟩ he.1 hc hb hb0
    rw [hq, ord, ord, Scheme.ord_mul hs hc0, Scheme.ord_mul hs hb0]
    exact congrArg (fun n : ℤ => ((ord Q s + n : ℤ) : ℝ)) eq
  let η := genericPoint Z.S
  obtain ⟨b, hb0, hb, hLb⟩ := frame (g η) a ha
  refine ⟨hL, hG, s*b, w, hLb, hw, fun P => ?_⟩
  obtain ⟨e, d, he, hd, hd0, hP⟩ := hW P
  obtain ⟨c, hc0, hc, hLc⟩ := frame (g P.val) e he
  refine ⟨s*c, d, hLc, ?_, hd0, hP⟩
  obtain ⟨u, hu, hu'⟩ := hd
  refine ⟨f.stalkMap (g η) u, ?_, ?_⟩
  · have hh := restrict_germ f (g η) u
    change algebraMap (X.S.presheaf.stalk (f (g η))) X.S.functionField u = e/a at hu
    rw [hu] at hh
    have h := restrict_mul hh hb
    have ha0 : a ≠ 0 := by obtain ⟨_, _, h, _⟩ := ha; exact h
    rw [div_mul_div_cancel₀ ha0] at h
    rw [mul_div_mul_left _ _ hs, eq_div_iff hb0]
    exact restrict_unique h hc
  · rw [Scheme.Hom.stalkMap_comp] at hu'
    exact hu'

end BCHM.Session1
