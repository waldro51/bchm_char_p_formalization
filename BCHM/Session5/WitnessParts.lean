module

public import BCHM.Session5.WitnessDirections
public import BCHM.Session5.WitnessError
import BCHM.Session2.DilutionRegular
import BCHM.Session5.BigBase
import BCHM.Session5.DesIdealBound
import BCHM.Session5.MovBases
import BCHM.Session5.MovCompare

/-! The pullback of each weighted summand separates into an ample class
on the model of sections and an effective fixed part. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.NV.FreeLimit
variable {k : Type u} [Field k] {X U Z Y : Variety k}
  {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
  {S : MovingSequence P} {Q : MapGraph π} {D : FreeLimit S Q}

theorem Series.split (J : D.Series) (M : ∀ j, J.Model j) (b : Modification Y D.W)
    (hy : IsNormal Y.S) {j : ℕ} (r : Y.S ⟶ (J.part j).Y.S)
    (hr : r ≫ (J.part j).a.f = b.f ≫ D.g) (hs : Function.Surjective r)
    {B : Divisor D.W} (hb : ProperRestriction D.g (J.term j) B) :
    ∃ A F, ProperRestriction r ((J.part j).Q + J.t j • (M j).H) A ∧
      ProperRestriction r (J.part j).F F ∧ 0 ≤ F ∧ PullsTo b B (A+F) := by
  let L := J.part j
  have hv := normalOfRegular D.regV
  have hw := normalOfRegular D.regW
  have hcart (E : Divisor L.Y) (he : Cartier (L.m • E)) : RCartier E := by
    have h := Session1.realSmul (realOfCartier he) (L.m : ℝ)⁻¹
    rwa [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr L.pos.ne')] at h
  have hh := realOfCartier (pullCartier hv L.normal J.ampleH.1 (M j).pull)
  have hq := Session1.realAdd (hcart _ L.freeCartier) (Session1.realSmul hh (J.t j))
  obtain ⟨A,_,ha⟩ := properExists hs L.normal hq
  obtain ⟨F,_,hf⟩ := properExists hs L.normal (hcart _ (fixedCartier hv L))
  refine ⟨A,F,ha,hf,properNonnegative hs L.normal hf L.effective,?_⟩
  have ht : PullsTo L.a (J.term j) (L.Q + J.t j • (M j).H + L.F) := by
    rw [add_right_comm]
    exact pullbackLinear L.a _ _ _ _ L.total (M j).pull (J.t j)
  have hc := pullProper L.a hv L.normal (Dilution.realCartierOnRegular hv D.regV _) ht
  have h := properComposition (Resolution.surjective L.a) hs hv L.normal hc (properAdd ha hf)
  rw [show r ≫ L.a.f = b.f ≫ D.g from hr] at h
  have hB := Dilution.realCartierOnRegular hw D.regW B
  obtain ⟨T,hT,_,_⟩ := pullbackExists hw hy b B hB
  have h' := properComposition D.contraction.2.2.1 (Resolution.surjective b) hv hw hb
    (pullProper b hw hy hB hT)
  have hs' : Function.Surjective (b.f ≫ D.g) := D.contraction.2.2.1.comp (Resolution.surjective b)
  rw [properUnique hs' hv h h']
  exact hT

/-- Nonpositivity at the perturbed parameter and the polarization
comparison together give nonnegativity of the unperturbed difference. -/
theorem lateDifference [IsAlgClosed k] (D : FreeLimit S Q) (i : ℕ)
    (b : Modification Y D.W) (c : Modification Y (S.T i).φ.W) (hy : IsNormal Y.S)
    (hc : b.f ≫ D.a.f = c.f ≫ (S.T i).φ.a.f) :
    ∃ T A, PullsTo (chainMod b D.a) P.D T ∧ PullsTo b D.L.D T ∧
      PullsTo (chainMod c (S.T i).φ.b) (S.T i).D A ∧ 0 ≤ T-A := by
  let x := chainMod b D.a
  let y := chainMod c (S.T i).φ.b
  have hw := normalOfRegular D.regW
  have hd := realCartierOfFactorial P.qfact
  have ht := realCartierOfFactorial (S.T i).model.1
  have hn := (S.T i).φ.normal
  obtain ⟨T,hT,_,_⟩ := pullbackExists hw hy b _ (Dilution.realCartierOnRegular hw D.regW D.L.D)
  have hT' := pullbackComposite D.a b x rfl P.normal hw hy _ _ _ (hd _) D.L.d hT
  obtain ⟨A,hA,_,_⟩ := pullbackExists hn hy y _ (ht (S.T i).D)
  obtain ⟨H,hH,_,_⟩ := pullbackExists P.normal hy x _ (hd P.H)
  obtain ⟨I,hI,_,_⟩ := pullbackExists hn hy y _ (ht (S.T i).H)
  have hle := polarizationComparison P (S.T i) x y hy c ⟨hc.symm,rfl⟩ hH hI
  have h := nonPositiveRefinement (S.T i).φ P.normal x y hy c ⟨hc.symm,rfl⟩
    (hd _) (S.T i).neg.1 (pullbackLinear x _ _ _ _ hT' hH _) (pullbackLinear y _ _ _ _ hA hI _)
  refine ⟨T,A,hT',hT,hA,sub_nonneg.mpr ?_⟩
  exact le_of_add_le_add_right (le_trans (add_le_add le_rfl
    (smul_le_smul_of_nonneg_left hle (S.T i).pos.le)) h)

end BCHM.NV.FreeLimit
end
