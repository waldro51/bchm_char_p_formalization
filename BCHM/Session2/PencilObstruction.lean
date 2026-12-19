module
import BCHM.Session2.ResolutionPencilImage
public import BCHM.Session2.PencilReflection
public import BCHM.Session2.PencilAffine
import BCHM.Session4.ExDimension
import BCHM.Divisors
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! For a principal relation with scalar one, the primitive coordinate
is regular at the generic image of the marked divisor by normality. A
sign change for even weights violates the estimate in degree zero. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Reflection
open Session4 PencilExpansion
variable {k : Type u} [Field k] {X W : Variety k}
  {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}
  {G : Cut C} {B : Pencil J} {T : PencilModel B G}

private theorem primitiveRoot (T : PencilModel B G) (h : J.z = 1) :
    ∃ (f : B.V.F) (b : T.R.T.F),
      B.f.pull f = B.r.pull (C.u ^ J.a / C.t ^ J.b) ∧ RestrictsFunction T.π f b := by
  let a := C.u ^ J.a / C.t ^ J.b
  let f := B.s.pull (D.f.pull.symm a)
  have hp : f^J.g = B.s.pull (D.f.pull.symm J.μ) := by
    have he : a^J.g = J.μ := by
      rw [PencilWeights.μ,h,inv_one,one_mul]
      unfold a
      rw [div_pow,← pow_mul,← pow_mul,
        show J.a * J.g = J.l from Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),
        show J.b * J.g = J.m from Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    rw [← he,map_pow,map_pow]
  let y := T.π (genericPoint T.R.T.S)
  have hr : Reg y (f^J.g) := by
    obtain ⟨s,hs,_⟩ := T.coord
    exact ⟨s,hs.trans hp.symm⟩
  have := B.gw.1
  have : IsIntegrallyClosed (B.V.S.presheaf.stalk y) := IsNormal.stalk_normal _
  have hr' : Reg y f := IsIntegrallyClosed.algebraMap_eq_of_integral
    (IsIntegral.of_pow (Nat.gcd_pos_of_pos_left _ J.pos.1)
      (IsIntegrallyClosed.isIntegral_iff.mpr hr))
  obtain ⟨s,hs⟩ := hr'
  refine ⟨f,T.π.stalkMap (genericPoint T.R.T.S) s,?_,s,hs,rfl⟩
  unfold f
  rw [Modification.pull_comp B.s B.f (composeModification B.r D.f) B.comm,
    ← Modification.pull_comp D.f B.r _ rfl,D.f.pull.apply_symm_apply]

theorem incompatible (ht : Compatible T) (h₂ : (2:k) ≠ 0) (hz : J.z = 1) (he : Even J.g) :
    ∃ T' : PencilModel B G, ¬ Compatible T' := by
  obtain ⟨e,hs,hc⟩ := symmetry T.R
  let T' := model T he e hs hc
  obtain ⟨f,b,hf,hb⟩ := primitiveRoot T hz
  obtain ⟨t,h,h'⟩ := T.primitive
  rw [← hf] at h
  refine ⟨T',fun hu => ?_⟩
  have h₁ : T.field t = b := ht.2 h hb
  have h₂' : e (T.field t) = b := hu.2 h hb
  rw [h',hs,← h₁,h'] at h₂'
  have hn : T.R.ζ ≠ 0 := by
    intro hzero
    exact Polynomial.X_ne_zero (T.R.trans Polynomial.X (by simpa using hzero))
  letI := T.R.T.scalars
  have hne : (2:T.R.T.F) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap k T.R.T.F)).mpr h₂
  exact (mul_ne_zero hne hn) (by rw [two_mul];exact neg_eq_iff_add_eq_zero.mp h₂')

theorem failure (ht : Compatible T) (h₂ : (2:k) ≠ 0) (hz : J.z = 1) (he : Even J.g) :
    ∃ (T' : PencilModel B G) (V : B.V.S.affineOpens) (f : B.Y.F) (s : T'.U.F),
      IsSection B.P (B.f.f ⁻¹ᵁ V.1) 0 f ∧ RestrictsFunction T'.ν.ι f s ∧
        ¬ IsSection T'.H (T'.π ⁻¹ᵁ V.1) 0 (T'.field s) := by
  obtain ⟨T',h⟩ := incompatible ht h₂ hz he
  by_contra hn
  apply h
  have hr : PencilRoots.ScalarRegular T' := PencilRoots.regularOfUpper
    (fun V f s h₁ h₂ => of_not_not fun h₃ => hn ⟨T',V,f,s,h₁,h₂,h₃⟩)
  exact ⟨PencilRoots.genericOfRegular hr,fun hf h' => PencilRoots.markingOfRegular hr hf h'⟩

end BCHM.Comparison.Reflection
end
