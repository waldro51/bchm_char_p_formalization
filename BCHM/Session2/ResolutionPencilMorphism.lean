module

public import BCHM.Session2.ResolutionPencilTrans
import BCHM.Divisors
import BCHM.Session3.GStepsSupport
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.IntegralSchemes

/-! The projective comparison of the two normalized graphs. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.Divisors
open scoped Classical
universe u
namespace BCHM.Comparison.PencilBlowup

open FanBlowup
variable {k : Type u} [Field k] {X Y W Z : Variety k}
    {a : Modification Y X} {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}


theorem lift_modification (a : Modification Y W) (b : Modification Z W)
    (j : Y.S ⟶ Z.S) (hj : j ≫ b.f = a.f) :
    ∃ f : Modification Y Z, f.f = j := by
  have := isProper_of_isProjectiveMorphism _ b.projective.1
  have hp : ProjectiveOver j := by
    refine ⟨IsProjectiveMorphism.of_comp j b.f (by rw [hj];exact a.projective.1),?_⟩
    rw [← b.projective.2,← Category.assoc,hj,a.projective.2]
  apply Resolution.modification_of_birational j hp
  have h : IsBirational (j ≫ b.f) := hj.symm ▸ Resolution.birational a
  have hη : j (genericPoint Y.S) = genericPoint Z.S := genericOfImage b _
    (((tfae_isDominant_of_isIntegral (j ≫ b.f)).out 1 2).mp h.isDominant)
  apply Resolution.generic_birational j hη
  have h1 := h.isIso_stalkMap (genericPoint Y.S) (by rw [genericPoints_eq_singleton];rfl)
  have h2 := (Resolution.birational b).isIso_stalkMap (j (genericPoint Y.S))
    (by rw [hη,genericPoints_eq_singleton];rfl)
  rw [Scheme.Hom.stalkMap_comp] at h1
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ (b.f.stalkMap (j (genericPoint Y.S)))
    (j.stalkMap (genericPoint Y.S)) h2 h1

theorem pencils (J : PencilWeights C) : ∃ B : Pencil J, Blown J B.r := by
  have := D.affine
  obtain ⟨Y,a,ha⟩ := blow_pencil J
  obtain ⟨E,he⟩ := ha.existsPrime
  obtain ⟨V,b,hb⟩ := affine_graph (D.f.pull.symm J.μ) ((map_ne_zero _).mpr (divisor_mu J).1)
  let g := Resolution.compose D.f a
  have hg (y : Y.S) :
      Reg y (g.pull (D.f.pull.symm J.μ)) ∨ Reg y (g.pull (D.f.pull.symm J.μ))⁻¹ := by
    rw [← Modification.pull_comp D.f a g rfl,D.f.pull.apply_symm_apply]
    exact ha.graph.2.1 y
  obtain ⟨j,hj,_⟩ := hb.2.2 Y ha.graph.1 g hg
  obtain ⟨f,hf⟩ := lift_modification g b j hj
  obtain ⟨P,hP,_⟩ := pullbackExists D.dlt.1.2.1.1 ha.graph.1 a _
    (realCartierOfFactorial D.factorial C.P)
  exact ⟨⟨Y,V,a,b,f,ha.graph,hb,by rw [hf,hj];rfl,E,P,he,hP⟩,ha⟩

theorem integral (B : Pencil J) (h : Blown J B.r) : IntegralDiv B.P := by
  intro P
  have hx := D.dlt.1.2.1.1
  by_cases hp : Order.coheight (B.r.f P.val) = 1
  · let Q : Prime X := ⟨_,hp⟩
    have hP := B.pull.pushesTo hx B.gx.1 Q P rfl
    have hQ := C.divt.2 Q
    obtain ⟨z,hz⟩ := primeIntegral D.S Q
    rw [Finsupp.sub_apply,hz] at hQ
    refine ⟨z - ord Q C.t,?_⟩
    rw [Int.cast_sub,hP]
    linarith
  obtain rfl := h.unique B.exceptional hp
  let V : X.S.Opens := ⟨(support C.P)ᶜ,(Graphs.support_closed _).isOpen_compl⟩
  have he : EquationOn C.P V 1 := by
    refine ⟨one_ne_zero,fun Q hQ => ?_⟩
    have hz : C.P Q = 0 := by_contra fun hn => hQ (Graphs.support_of_coeff hn)
    simp [ord,hz]
  refine ⟨0,?_⟩
  simpa [ord] using (B.pull B.E).unique (he.pullCoeff B.r B.E
    (by rw [B.exceptional];exact C.avoids.1)) hx

end BCHM.Comparison.PencilBlowup
end
end

