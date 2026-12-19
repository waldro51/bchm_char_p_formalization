module

public import BCHM.Types.Comparison
import BCHM.Session3.FlipPositivity
import BCHM.Session5.IncidenceOpen
import BCHM.Session2.Lattice
import BCHM.Session2.BundlePositive
import BCHM.Session3.SmallModel
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! A local Cartier index on a chart where a small modification from a
Q-factorial variety is an isomorphism. Clear the equation away from a
point to obtain a global section there. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
open Session3
variable {k : Type u} [Field k] {X Y Z : Variety k}

theorem localIndex (g : Z.S ⟶ X.S) (hz : QFactorial Z) (j : Y.S ⟶ X.S) [IsOpenImmersion j]
    (x : Y.S) {V : X.S.Opens} (hx : j x ∈ V) [IsIso (g ∣_ V)]
    {D : Divisor Y} (hD : IntegralDiv D) :
    ∃ (d : ℕ) (t : Y.F), 0 < d ∧ LocalEquation (d • D) x t := by
  let O := j ⁻¹ᵁ V
  let W := NR.openPart Y O (show (O : Set Y.S).Nonempty from ⟨x,hx⟩)
  have : AlgebraicGeometry.IsIntegral W.S := W.integral
  let i : W.S ⟶ Y.S := O.ι
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion O.ι)
  have := Open.dominant i
  let k : W.S ⟶ Z.S := (j ∣_ V) ≫ inv (g ∣_ V) ≫ (g ⁻¹ᵁ V).ι
  have : IsOpenImmersion k := by unfold k;infer_instance
  obtain ⟨d,hd,hc⟩ := Open.factorial k hz (Open.divisor i D) (fun P => hD (Open.prime i P))
  let y : W.S := ⟨x,hx⟩
  obtain ⟨U,s,hu,hs,he⟩ := hc y
  obtain ⟨t,rfl⟩ := (functionFieldEquiv_openImmersion i).surjective s
  refine ⟨d,t,hd,i ''ᵁ U,⟨y,hu,rfl⟩,(map_ne_zero _).mp hs,?_⟩
  intro Q hQ
  obtain ⟨z,hz,e⟩ := hQ
  change i z = Q.val at e
  let P : Prime W := ⟨z,by rw [← coheight_eq_of_isOpenImmersion i,e];exact Q.property⟩
  have hp : Open.prime i P = Q := Subtype.ext e
  have h := he P hz
  change (d • Open.divisor i D) P = (ord P (dominantFunctionFieldMap i t) : ℝ) at h
  rw [Finsupp.smul_apply,Open.coeff,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion] at h
  rw [← hp,Finsupp.smul_apply]
  exact h

theorem globalAt [IsAffine X.S] (hx : IsNormal X.S)
    {M : Divisor X} {x : X.S} {t : X.F} (h : LocalEquation M x t) :
    ∃ u, u ∈ Sections M ∧ GeneratesAt M 1 u x := by
  have ht := Lattice.eqn_ne h
  obtain ⟨u,hu,hg,hv⟩ := Models.clear_away hx ⊤ (isAffineOpen_top _) x trivial
    M (t⁻¹) (inv_ne_zero ht) ((Lattice.invertLocal h).resolve_left (inv_ne_zero ht))
  have hl : u ∈ Sections M := fun _ => .inr fun P _ => hg P trivial
  refine ⟨u,hl,(Bundle.generator_iff hu (show Local ((1:ℕ) • M) x u by simpa using hl x)).mpr ?_⟩
  rw [one_smul]
  obtain ⟨V,hV,_,he⟩ := h
  refine .inr fun P hP => ?_
  rw [Finsupp.neg_apply,he P (hP.mem_open V.isOpen hV),ord,Scheme.ord_inv,
      show X.S.ord u P.val = _ from hv P hP,ord,Scheme.ord_inv]
  simp [ord]

end BCHM.Comparison.WallChart
end
