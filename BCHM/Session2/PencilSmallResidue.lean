module
public import BCHM.Session2.ResolutionFanSurface
import BCHM.Session4.ExDimension
import BCHM.Divisors
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Algebraic.Basic

/-! Transcendence of the pencil coordinate survives passage to the
centre on the normalized graph over the base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.PencilNumerical
open FanBlowup Session4
section
variable {L R S T : Type u} [CommRing L] [CommRing R] [CommRing S] [CommRing T]
  [IsLocalRing L] [IsLocalRing R] [IsLocalRing S] [IsLocalRing T]

theorem residueDegree (g : L →+* R) (d : L →+* S) (p : R →+* T) (q : S →+* T)
    [IsLocalHom g] [IsLocalHom d] [IsLocalHom p] [IsLocalHom q]
    (he : ∀ a, p (g a) = q (d a)) {u : T}
    (ht : letI := (ResidueField.map p).toAlgebra
          Transcendental (ResidueField R) (residue T u))
    (hv : ∃ v : S, q v = u ∨ q v * u = 1) :
    letI := (ResidueField.map d).toAlgebra
    Algebra.trdeg (ResidueField L) (ResidueField S) ≠ 0 := by
  letI := (ResidueField.map p).toAlgebra
  letI := (ResidueField.map d).toAlgebra
  letI := (ResidueField.map g).toAlgebra
  letI := (ResidueField.map q).toAlgebra
  letI := ((ResidueField.map p).comp (ResidueField.map g)).toAlgebra
  have : IsScalarTower (ResidueField L) (ResidueField R) (ResidueField T) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (ResidueField L) (ResidueField S) (ResidueField T) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    obtain ⟨a,rfl⟩ := residue_surjective x
    change ResidueField.map p (ResidueField.map g (residue L a)) =
      ResidueField.map q (ResidueField.map d (residue L a))
    rw [ResidueField.map_residue,ResidueField.map_residue,ResidueField.map_residue,
      ResidueField.map_residue,he]
  intro h
  have := trdeg_eq_zero_iff.mp h
  obtain ⟨v,hv⟩ := hv
  have ha : IsAlgebraic (ResidueField L) (residue T (q v)) := by
    rw [← ResidueField.map_residue]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ResidueField L) (residue S v)).algebraMap
  apply ht
  apply IsAlgebraic.tower_top (K := ResidueField L)
  rcases hv with h|h
  · rwa [← h]
  have e : (residue T (q v))⁻¹ = residue T u :=
    inv_eq_of_mul_eq_one_right (by rw [← map_mul,h,map_one])
  rw [← e]
  exact ha.inv

end

variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
    {C : Crossing D} {J : PencilWeights C}

def Marked (B : Pencil J) : Prop :=
  ∃ u : B.Y.S.presheaf.stalk B.E.val,
    algebraMap _ B.Y.S.functionField u = B.r.pull J.μ ∧
    (letI := (ResidueField.map (centreMap B.r B.exceptional)).toAlgebra
     Transcendental (ResidueField (X.S.presheaf.stalk C.x)) (residue _ u))

theorem basePoint (B : Pencil J) : B.s.f (B.f.f B.E.val) = D.f.f C.x := by
  change (B.f.f ≫ B.s.f) _ = _
  rw [B.comm,Scheme.Hom.comp_apply,B.exceptional]

theorem baseDegree (B : Pencil J) (ht : Marked B) :
    letI := (ResidueField.map (centreMap B.s (basePoint B))).toAlgebra
    Algebra.trdeg (ResidueField (W.S.presheaf.stalk (D.f.f C.x)))
      (ResidueField (B.V.S.presheaf.stalk (B.f.f B.E.val))) ≠ 0 := by
  obtain ⟨u,hu,ht⟩ := ht
  apply residueDegree (D.f.f.stalkMap C.x).hom _ _ (B.f.f.stalkMap B.E.val).hom _ ht
  · have hcoord : B.f.pull (B.s.pull (D.f.pull.symm J.μ)) = B.r.pull J.μ := by
      rw [Modification.pull_comp B.s B.f (composeModification B.r D.f) B.comm,
        ← Modification.pull_comp D.f B.r _ rfl,D.f.pull.apply_symm_apply]
    rcases B.gw.2.1 (B.f.f B.E.val) with ⟨v,hv⟩|⟨v,hv⟩
    · refine ⟨v,.inl ?_⟩
      apply IsFractionRing.injective _ B.Y.S.functionField
      rw [hu,← hcoord,← hv]
      exact B.f.pull_stalk B.E.val v
    · refine ⟨v,.inr ?_⟩
      apply IsFractionRing.injective _ B.Y.S.functionField
      have hn : B.r.pull J.μ ≠ 0 := by
        apply (map_ne_zero _).mpr
        exact div_ne_zero (mul_ne_zero (inv_ne_zero J.rel.1) (pow_ne_zero _ C.divu.1))
          (pow_ne_zero _ C.divt.1)
      rw [map_mul,hu,map_one,show algebraMap _ B.Y.S.functionField
          ((B.f.f.stalkMap B.E.val).hom v) = _ from B.f.pull_stalk _ v,
        hv,map_inv₀,hcoord,inv_mul_cancel₀ hn]
  · intro a
    apply IsFractionRing.injective _ B.Y.S.functionField
    change algebraMap _ B.Y.S.functionField (centreMap B.r B.exceptional (D.f.f.stalkMap C.x a)) =
      algebraMap _ B.Y.S.functionField (B.f.f.stalkMap _ (centreMap B.s (basePoint B) a))
    rw [centreMap.comm,D.f.pull_stalk,B.f.pull_stalk,centreMap.comm,
      Modification.pull_comp B.s B.f (composeModification B.r D.f) B.comm,
      ← Modification.pull_comp D.f B.r _ rfl]

end BCHM.Comparison.PencilNumerical
end
