module

public import BCHM.Session5.MovFieldSaturation
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.RingTheory.Localization.Submodule

/-! An algebraic extension has a uniform linear loss of jet order. Factor
the polynomial at the given image of a generator and retain the full
multiplicity of that root. -/
@[expose] public noncomputable section
open scoped Classical TensorProduct
universe u
namespace BCHM.NV.FieldJet
variable {K : Type u} [Field K] {Ω : Type u} [Field Ω] [Algebra K Ω]
    {R S E : Type u} [Field R] [Field S] [Field E]
    [Algebra K R] [Algebra K S] [Algebra K E]

variable [Algebra R S] [IsScalarTower K R S]

lemma polynomial_root (y : S →ₐ[K] Ω) (s : S) {p : Polynomial R}
    (hp : Polynomial.eval₂ (algebraMap R S) s p = 0) :
    let i := IsScalarTower.toAlgHom K R S
    let x := y.comp i
    Polynomial.eval₂ (algebraMap Ω (Ω ⊗[K] S)) (1 ⊗ₜ[K] s) (p.map x.toRingHom) ∈
      (ideal x).map (scalarMap Ω i) := by
  intro i x
  let I := (ideal x).map (scalarMap Ω i)
  let q := Ideal.Quotient.mk I
  let h := (Algebra.TensorProduct.includeRight : S →ₐ[K] Ω ⊗[K] S).toRingHom
  have he : (q.comp (algebraMap Ω (Ω ⊗[K] S))).comp x.toRingHom =
      (q.comp h).comp (algebraMap R S) := by
    ext r
    change q (x r ⊗ₜ[K] (1:S)) = q (1 ⊗ₜ[K] i r)
    symm
    rw [← sub_eq_zero,← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have h' := Ideal.mem_map_of_mem (scalarMap Ω i) (delta_mem x r)
    simpa only [delta,map_sub,scalarMap_tmul,map_one] using h'
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q _ = 0
  rw [Polynomial.hom_eval₂,Polynomial.eval₂_map,he]
  change Polynomial.eval₂ ((q.comp h).comp _) ((q.comp h) s) _ = _
  rw [← Polynomial.hom_eval₂,hp,map_zero]

lemma algebraic_delta (y : S →ₐ[K] Ω) (s : S) (hs : IsAlgebraic R s) :
    let i := IsScalarTower.toAlgHom K R S
    delta y s ∈ (sat (augment y).toRingHom
      ((ideal (y.comp i)).map (scalarMap Ω i))).radical := by
  intro i
  let x := y.comp i
  obtain ⟨p,hp,hz⟩ := hs
  obtain ⟨q,hq,hne⟩ := (p.map x.toRingHom).exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (Polynomial.map_ne_zero hp) (y s)
  let t := (1:Ω) ⊗ₜ[K] s
  let j := algebraMap Ω (Ω ⊗[K] S)
  let b := Polynomial.eval₂ j t q
  let n := (p.map x.toRingHom).rootMultiplicity (y s)
  refine Ideal.mem_radical_iff.mpr ⟨n,b,?_,?_⟩
  · have he : (augment y).toRingHom.comp j = RingHom.id Ω := by
      ext z
      exact (augment y).commutes z
    have ht : (augment y).toRingHom t = y s := (aug_tmul _ _ _).trans (one_mul _)
    unfold b
    rw [Polynomial.hom_eval₂,he,ht]
    exact mt Polynomial.dvd_iff_isRoot.mpr hne
  · have h := polynomial_root y s (p := p) hz
    change Polynomial.eval₂ j t (p.map x.toRingHom) ∈ _ at h
    rw [hq,Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_sub,
      Polynomial.eval₂_X,Polynomial.eval₂_C] at h
    rw [mul_comm]
    exact h

lemma finiteReflects [FiniteDimensional R S] [Algebra.EssFiniteType K S]
    (y : S →ₐ[K] Ω) :
    ∃ N : ℕ, 0 < N ∧ Reflects (IsScalarTower.toAlgHom K R S) y N := by
  have ha : Algebra.EssFiniteType Ω (Ω ⊗[K] S) :=
    Algebra.EssFiniteType.baseChange K S Ω
  have : IsNoetherianRing (Ω ⊗[K] S) := Algebra.EssFiniteType.isNoetherianRing Ω _
  let i := IsScalarTower.toAlgHom K R S
  let J := sat (augment y).toRingHom ((ideal (y.comp i)).map (scalarMap Ω i))
  have h : ideal y ≤ J.radical :=
    ideal_le fun s => algebraic_delta y s (Algebra.IsAlgebraic.isAlgebraic s)
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h
    (IsNoetherian.noetherian (ideal y))
  exact ⟨n+1,Nat.succ_pos _,sat_reflect y ((Ideal.pow_le_pow_right n.le_succ).trans hn)⟩

end BCHM.NV.FieldJet
end

