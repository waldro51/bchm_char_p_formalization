module
public import BCHM.Session2.Sections
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic

/-! A sign change of a rational bundle coordinate leaves the signed charts
and the divisor unchanged. For even weights it also preserves the specified
power in the definition of a pencil model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Reflection
variable {k : Type u} [Field k] {X W Y : Variety k} {N : Divisor X}

private theorem reflectExpansion (ι : X.F →+* Y.F)
    (ζ : Y.F) (σ : ℤ) (V : X.S.affineOpens) (f : Y.F)
    (h : ∃ (m : ℕ) (c : Fin m → X.F),
      (∀ j x, x ∈ V.1 → Local ((σ * (j.val : ℤ)) • N) x (c j)) ∧
      f = ∑ j, ι (c j) * ζ ^ (σ * (j.val : ℤ))) :
    ∃ (m : ℕ) (c : Fin m → X.F),
      (∀ j x, x ∈ V.1 → Local ((σ * (j.val : ℤ)) • N) x (c j)) ∧
      f = ∑ j, ι (c j) * (-ζ) ^ (σ * (j.val : ℤ)) := by
  obtain ⟨m,c,hc,rfl⟩ := h
  refine ⟨m,fun j => if Even (σ * (j.val : ℤ)) then c j else -c j,?_,?_⟩
  · intro j x hx
    dsimp only
    split
    · exact hc j x hx
    · simpa only [Local,ord,Scheme.ord_neg,neg_eq_zero] using hc j x hx
  · refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rcases Int.even_or_odd (σ * (j.val : ℤ)) with he|ho
    · rw [if_pos he,he.neg_zpow]
    · rw [if_neg (Int.not_even_iff_odd.mpr ho),ho.neg_zpow,map_neg,neg_mul_neg]

theorem signed {π : Y.S ⟶ X.S} {ι : X.F →+* Y.F} {ζ : Y.F} {U : Y.S.Opens} {σ : ℤ}
    (h : SignedChart N π ι ζ U σ) : SignedChart N π ι (-ζ) U σ := by
  intro V hv
  refine ⟨(h V hv).1,fun f => ((h V hv).2 f).trans ⟨reflectExpansion ι ζ σ V f,?_⟩⟩
  intro hh
  simpa only [neg_neg] using reflectExpansion ι (-ζ) σ V f hh

private def changeSign (K : Type u) [Field K] : Polynomial K ≃+* Polynomial K where
  toFun p := p.comp (-Polynomial.X)
  invFun p := p.comp (-Polynomial.X)
  left_inv p := by simp [Polynomial.comp_assoc,Polynomial.neg_comp]
  right_inv p := by simp [Polynomial.comp_assoc,Polynomial.neg_comp]
  map_mul' _ _ := Polynomial.mul_comp ..
  map_add' _ _ := Polynomial.add_comp ..

theorem symmetry (R : Bundle N) :
    ∃ e : R.T.F ≃+* R.T.F, e R.ζ = -R.ζ ∧ ∀ c, e (R.ι c) = R.ι c := by
  let v := Polynomial.eval₂RingHom R.ι R.ζ
  letI := v.toAlgebra
  have : FaithfulSMul (Polynomial X.F) R.T.F := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    intro p q h
    apply sub_eq_zero.mp
    apply R.trans
    change v (p-q) = 0
    rw [map_sub,sub_eq_zero]
    exact h
  have : IsFractionRing (Polynomial X.F) R.T.F :=
    IsFractionRing.of_field _ _ fun z => by
      obtain ⟨a,b,_,he⟩ := R.rational z
      exact ⟨a,b,he⟩
  let e : R.T.F ≃+* R.T.F := IsFractionRing.ringEquivOfRingEquiv (changeSign X.F)
  have he (p : Polynomial X.F) : e (v p) = v (p.comp (-Polynomial.X)) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap (changeSign X.F) p
  refine ⟨e,?_,fun c => ?_⟩
  · simpa [v] using he Polynomial.X
  · simpa [v] using he (Polynomial.C c)

def bundle (R : Bundle N) : Bundle N where
  T := R.T
  normal := R.normal
  π := R.π
  projective := R.projective
  dominant := R.dominant
  ι := R.ι
  pull := R.pull
  U₀ := R.U₀
  Uᵢ := R.Uᵢ
  cover := R.cover
  Z₀ := R.Z₀
  Zᵢ := R.Zᵢ
  axes := R.axes
  zero := R.zero
  infinity := R.infinity
  ζ := -R.ζ
  trans p h := by
    have hz : (p.comp (-Polynomial.X)).eval₂ R.ι R.ζ = 0 := by
      simp only [Polynomial.eval₂_comp,Polynomial.eval₂_neg,Polynomial.eval₂_X,neg_neg];exact h
    have he := congrArg (fun q : Polynomial X.F => q.comp (-Polynomial.X)) (R.trans _ hz)
    simpa [Polynomial.comp_assoc,Polynomial.neg_comp] using he
  rational a := by
    obtain ⟨p,q,hq,he⟩ := R.rational a
    refine ⟨p.comp (-Polynomial.X),q.comp (-Polynomial.X),?_,?_⟩
    · simp only [Polynomial.eval₂_comp,Polynomial.eval₂_neg,Polynomial.eval₂_X,neg_neg];exact hq
    · simp only [Polynomial.eval₂_comp,Polynomial.eval₂_neg,Polynomial.eval₂_X,neg_neg];exact he
  plus := signed R.plus
  minus := signed R.minus
  divisor := by
    obtain ⟨P,h,h₀,hP⟩ := R.divisor
    exact ⟨P,h,neg_ne_zero.mpr h₀,fun Q => by simpa [ord] using hP Q⟩

variable {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}
    {G : Cut C} {B : Pencil J}

def model (T : PencilModel B G) (he : Even J.g) (e : T.R.T.F ≃+* T.R.T.F)
    (hz : e T.R.ζ = -T.R.ζ) (hc : ∀ c, e (T.R.ι c) = T.R.ι c) : PencilModel B G where
  R := bundle T.R
  π := T.π
  projective := T.projective
  comm := T.comm
  H := T.H
  pol := T.pol
  ample := T.ample
  z := T.z
  resz := T.resz
  relation := T.relation
  coord := by
    change RestrictsFunction T.π _ ((T.R.ι T.z)⁻¹ * (-T.R.ζ)^J.g)
    rw [he.neg_pow]
    exact T.coord
  U := T.U
  ν := T.ν
  field := T.field.trans e
  primitive := by
    obtain ⟨t,h,h'⟩ := T.primitive
    exact ⟨t,h,(congrArg e h').trans hz⟩
  coefficients a b h := by
    obtain ⟨t,ht,ht'⟩ := T.coefficients a b h
    exact ⟨t,ht,(congrArg e ht').trans (hc b)⟩

end BCHM.Comparison.Reflection
end
