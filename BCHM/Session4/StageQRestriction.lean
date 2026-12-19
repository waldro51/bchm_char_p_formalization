module

public import BCHM.Session4.StageLineRestriction
public import BCHM.Session4.QuotientTwist
public import BCHM.Session4.FacePull
public import BCHM.Session4.StageEquivalence
import BCHM.Session5.AmpleSums
import BCHM.Session1.FrameRelations
import BCHM.Session1.SystemsTwists

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5 Bounded
variable {k : Type u} [Field k] {X Y U : Variety k} {π : X.S ⟶ U.S} {f : Y.S ⟶ X.S}
    {D E : Divisor X} {G H : Divisor Y}

/-- A real restriction with rational endpoints admits a common integral
presentation on the source and target. -/
theorem qPullOfRationalRestriction (hD : RationalDiv D) (hG : RationalDiv G)
    (h : Restricts f D G) : QPull f G D := by
  obtain ⟨r,c,A,B,hAB,he,hg⟩ := h
  let I := insert (1 : ℝ) (Finset.univ.image c)
  obtain ⟨φ,hφ,hi⟩ := integerWeights ({1} : Finset ℝ) I (by simp)
  obtain ⟨m,hm,hmφ⟩ := positiveIndex φ (hφ 1 (Finset.mem_singleton_self _))
    (hi 1 (Finset.mem_insert_self ..))
  apply QPull.ofExact hm
  rw [← mappedRational φ hD hmφ,← mappedRational φ hG hmφ,he,hg,map_sum,map_sum]
  apply restrict_sum
  intro i
  obtain ⟨z,hz⟩ := hi (c i) (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  rw [mappedCartier φ (hAB i).1 hz,mappedCartier φ (hAB i).2.1 hz]
  exact restrict_int (hAB i) z

set_option backward.isDefEq.respectTransparency false in
/-- Pulling a base twist through an arbitrary Cartier restriction preserves
the transition functions from the base, even without dominance. -/
theorem twistOfRestriction (hx : IsNormal X.S) (ht : BaseTwist π D)
    (hr : RestrictsCartier f D G) : BaseTwist (f ≫ π) G := by
  obtain ⟨_,I,V,t,hV,ht,u,hu,h⟩ := ht
  let A : Line U.S := ⟨I,V,hV,u,hu⟩
  have hp : Presents (A.pull π) D := ⟨t,ht,h⟩
  obtain ⟨s,hs,htrans⟩ := hp.restrict hx hr
  refine ⟨hr.2.1,I,V,s,hV,hs,u,hu,fun i j hne => ?_⟩
  erw [Scheme.Hom.comp_app,CommRingCat.comp_apply]
  exact @htrans i j hne

theorem qRelRestriction (hx : IsNormal X.S) (h : QRel π D E)
    (hg : QPull f G D) (hh : QPull f H E) : QRel (f ≫ π) G H := by
  obtain ⟨m,hm,hM⟩ := (hg.difference hh).exact
  obtain ⟨n,hn,hN⟩ := qRelIffTwist.mp h
  apply qRelIffTwist.mpr
  refine ⟨n*m,Nat.mul_pos hn hm,?_⟩
  rw [mul_smul]
  have h' := restrict_nat hM n
  rw [smul_comm n m (D-E)] at h'
  exact twistOfRestriction hx ((twists π).nsmul_mem hN m) h'

end BCHM.BPF
end
