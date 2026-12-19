module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.Lengths
public import BCHM.Session4.FibreDimensions
public import BCHM.NefReduction
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
open Session1 BPF
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}
    {K B L : Divisor X} {p : ℕ} [InductionBound.{u} p] [CharP k p]

/-- The cone summand nonnegative on the adjoint vanishes when its
opposite is numerically ample. This argument works over countable fields too. -/
theorem fanoSpanning (hp : p.Prime) (hd : InScope p X)
    (h : ReducedSetting π K B L) (hu : PointBase U) (hz : NumEq π L 0) :
    AbsTrivial L ∧ NR.RationalSpanning X := by
  have : Subsingleton U.S := pointSubsingleton hu
  have hv (C : Curve X) : C.Vertical π := fun _ _ => Subsingleton.elim _ _
  have ht : AbsTrivial L := by
    simp only [NumEq,sub_zero] at hz
    exact ⟨hz.1,fun C => hz.2 C (hv C)⟩
  refine ⟨ht,fun D hD hr => ⟨hD,fun C => ?_⟩⟩
  obtain ⟨_,hc,_,hk,_,_,_,ha⟩ := h
  have hx := hk.1.1
  obtain ⟨n,hn⟩ := dimensionNatural X
  obtain ⟨S,_,hs,_,dec⟩ := coneDecomposition hp hd hc.1 hn K B (lcOfKlt hk)
  obtain ⟨β,hβ,hβk,r,F,t,hF,he⟩ := dec _ (curve_mem (hv C))
  have hzero : β 0 = 0 := by
    simpa using (cone_linear hx realZero realZero 1 hβ).symm
  have hβl : β L = 0 := (cone_eq ht.1 realZero
    (fun A _ => (ht.2 A).trans (degree_zero hx A).symm) hβ).trans hzero
  have hb : β = 0 := by
    by_contra hne
    have hpos := (ampleConeCriterion π hc.1 hx _ (realSub ht.1 hk.1.2.2)).mp ha β hβ hne
    have hlin := cone_linear hx ht.1 hk.1.2.2 (-1) hβ
    rw [neg_one_smul,← sub_eq_add_neg,hβl] at hlin
    linarith
  have hev : degree C D = C.cls D := by simp only [Curve.cls,ite_eq_left hD]
  rw [hev,he,hb,zero_add,Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by
    simp only [Pi.smul_apply,smul_eq_mul,Curve.cls,ite_eq_left hD,
      hr _ (hs _ (hF i).1).2.1,mul_zero]

/-- The torsion input in the reduction library is currently stated over
uncountable fields. -/
theorem numericalUncountable [Uncountable k] (hp : p.Prime) (hd : InScope p X)
    (h : ReducedSetting π K B L) (hu : PointBase U) (hz : NumEq π L 0) : QLin L 0 := by
  obtain ⟨ht,hr⟩ := fanoSpanning hp hd h hu hz
  obtain ⟨m,hm,he⟩ := NR.rationalTorsion h.2.2.2.1.1.1 (projectiveOfPoint h.2.1.1 h.1 hu)
    L h.2.2.2.2.2.1 ht hr
  exact ⟨m,hm,by rwa [smul_zero]⟩

end BCHM.Session4
end
end
