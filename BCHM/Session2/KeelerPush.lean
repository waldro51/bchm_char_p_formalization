module

public import BCHM.Session2.KeelerExact
public import StacksFrontier.AlgebraicGeometry.ProjectionFormula.HigherDirectImage
public import StacksFrontier.AlgebraicGeometry.TensorCoherence.Basic
public import StacksFrontier.AlgebraicGeometry.Picard.FrobeniusPicardClass
public import StacksFrontier.AlgebraicGeometry.AmpleTwistAcyclicity.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Frobenius.Absolute

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Ample Stacks.Frobenius Stacks.RelativeVeryAmple

universe u

namespace BCHM.Comparison.Keeler

open Stacks.SheafOfModules (picardClass picardClass_eq_iff picardClass_zero
  picardClass_tensorSheaf isInvertible_tensorSheaf)
open Stacks.SheafInternalHom (isSheaf_structureRingPresheaf)

variable {X : Scheme.{u}}

private theorem picardPower (L : X.Modules) [hL : IsInvertibleModule X L] (n : ℕ) :
    picardClass X.presheaf (isSheaf_structureRingPresheaf X) (tensorPowModule X L (n : ℤ))
        (isInvertibleModule_tensorPowModule X L _) =
      (n : ℤ) • picardClass X.presheaf (isSheaf_structureRingPresheaf X) L hL := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_smul]
    exact ((picardClass_eq_iff X.presheaf (isSheaf_structureRingPresheaf X) _ _ _ _).2
      ⟨tensorPowModuleZeroIso X L⟩).trans
        (picardClass_zero X.presheaf (isSheaf_structureRingPresheaf X))
  | succ n ih =>
    rw [Nat.cast_succ, add_zsmul, one_zsmul, ← ih]
    let h := isInvertibleModule_tensorPowModule X L (n : ℤ)
    have hT := isInvertible_tensorSheaf X.presheaf (isSheaf_structureRingPresheaf X)
      (tensorPowModule X L (n : ℤ)) L
    rw [picardClass_tensorSheaf X.presheaf (isSheaf_structureRingPresheaf X) _ _ h hL hT]
    exact (picardClass_eq_iff X.presheaf (isSheaf_structureRingPresheaf X) _ _ _ _).2
      ⟨(tensorPowModuleAddIso X L n 1).symm ≪≫
        tensorModulesMapIso X (Iso.refl _) (tensorPowModuleOneIso X L)⟩

variable {p : ℕ} [Fact p.Prime]

/-- The absolute Frobenius pulls a line bundle back to its p-th tensor power. -/
def frobeniusLine (hc : IsInCharacteristic X p) (L : X.Modules) [hL : IsInvertibleModule X L] :
    (Scheme.Modules.pullback (absoluteFrobenius X p hc)).obj L ≅ tensorPowModule X L (p : ℤ) :=
  Classical.choice (by
    have he := Stacks.Picard.pullbackClass_classOf
      (absoluteFrobenius X p hc).toLRSHom.toShHom L hL
    have hf := Stacks.Picard.schemePullbackClass_absoluteFrobenius X p hc
      (picardClass X.presheaf (isSheaf_structureRingPresheaf X) L hL)
    exact (picardClass_eq_iff X.presheaf (isSheaf_structureRingPresheaf X) _ _ _ _).1
      (he.symm.trans (hf.trans (picardPower L p).symm)))

theorem coherentTensor (M L : X.Modules) [M.IsCoherent] [IsInvertibleModule X L] :
    (Stacks.RelativeVeryAmple.tensorModules X M L).IsCoherent :=
  AlgebraicGeometry.SheafOfModules.isCoherent_tensorSheaf_of_isInvertible X M L

/-- The projection formula and affine cohomology comparison give the input
vanishing for a Frobenius pushforward. -/
theorem push (hc : IsInCharacteristic X p)
    [AlgebraicGeometry.IsFinite (absoluteFrobenius X p hc)]
    {M L : X.Modules} [M.IsCoherent] [hL : IsInvertibleModule X L] {q : ℕ}
    (h : Vanish M (tensorPowModule X L (p : ℤ)) q) :
    Vanish ((Scheme.Modules.pushforward (absoluteFrobenius X p hc)).obj M) L q := by
  let f := absoluteFrobenius X p hc
  let A := tensorPowModule X L (p : ℤ)
  let B := Stacks.RelativeVeryAmple.tensorModules X M A
  have hB : B.IsCoherent := coherentTensor M A
  have : B.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent B
  let e := Stacks.AffineCohomologyPushforward.cohomologyPushforwardIsoApp f q B
  let d := (Scheme.Modules.pushforward f).mapIso
      (tensorModulesMapIso X (Iso.refl M) (frobeniusLine hc L).symm) ≪≫
    (Stacks.ProjectionFormula.pushforwardTensorRightNatIso f L).app M
  exact IsZero.of_iso h (e ≪≫ (Hfunctor X.ringCatSheaf ⊤ q).mapIso d).symm

end BCHM.Comparison.Keeler

end
