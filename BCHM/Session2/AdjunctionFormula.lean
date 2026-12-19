module
public import BCHM.Session2.AdjunctionCorrespondence
public import BCHM.Session2.AdjunctionDualOrders
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Local complementary duality in a rational residue frame. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction.Duality
open Comparison
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k} {P : Prime X} {n : ℕ}

theorem dualFormula (p : ℕ) [CharP k p] [Fact p.Prime] (hx : IsNormal X.S)
    (ν : Normalization P Y) (K : Frame X n) (hK : K.K P = -1)
    (Q : Prime Y) (hc : Order.coheight (ν.ι Q.val) = 2)
    (hr : ∀ z : Y.F, 0 ≤ ord Q z → z ∈ LocalImage ν 0 (ν.ι Q.val)) :
    ∃ (C : Divisor X) (H : Divisor Y), IntegralDiv C ∧ C P = 0 ∧
      LocalRestriction ν (ν.ι Q.val) (C-(K.K+P.divisor)) H ∧
      ∀ D : Divisor X, IntegralDiv D → D P = 0 → ∀ i j l : ℤ,
        Value ν Q D i → Value ν Q (C-D) j → Value ν Q C l → i+j=l := by
  obtain ⟨U,hu,hq,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (ν.ι Q.val))
  have hp : P.val ∈ U := ν.generic ▸ ((genericPoint_specializes Q.val).map ν.ι.continuous).mem_open
    U.isOpen hq
  have : Nonempty U := ⟨⟨_,hp⟩⟩
  have := X.locallyFiniteType
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let a := X.toSpec.appLE ⊤ U (by simp)
  let : Algebra k Γ(X.S,U) := (a.hom.comp e.hom).toAlgebra
  have he : e.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso e).2
  have : Algebra.FiniteType k Γ(X.S,U) :=
    (X.toSpec.finiteType_appLE (isAffineOpen_top _) hu _).comp he
  obtain ⟨r,f,hf,hf'⟩ := exists_finite_inj_algHom_of_fg k Γ(X.S,U)
  let S := MvPolynomial (Fin r) k
  let H := FractionRing S
  let : Algebra S Γ(X.S,U) := f.toRingHom.toAlgebra
  have : Module.Finite S Γ(X.S,U) := hf'
  have : FaithfulSMul S Γ(X.S,U) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
  have : IsFractionRing Γ(X.S,U) X.F := functionField_isFractionRing_of_isAffineOpen _ _ hu
  let : Algebra S X.F := ((algebraMap Γ(X.S,U) X.F).comp f.toRingHom).toAlgebra
  have : IsScalarTower S Γ(X.S,U) X.F := IsScalarTower.of_algebraMap_eq' rfl
  have : FaithfulSMul S X.F := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    ((IsFractionRing.injective Γ(X.S,U) X.F).comp hf)
  let : Algebra H X.F := FractionRing.liftAlgebra S X.F
  have : IsScalarTower S H X.F := FractionRing.isScalarTower_liftAlgebra S X.F
  have : Module.Finite H X.F := fieldFinite (S := S) (A := Γ(X.S,U))
  obtain ⟨T,c,d,ht,hd⟩ := polynomialTrace k r p
  obtain ⟨W,hw,hw',hs⟩ := extendTrace H p (Fact.out : p.Prime).pos T ht c d hd
  obtain ⟨φ,D,b,hφ,hD,hDP,hM,hb,hbP,hD'⟩ := corrected p hx hu K P hp hK W hw hw' hs
  let C := D+P.divisor
  have hC : IntegralDiv C := by
    intro R
    obtain ⟨i,hi⟩ := hD R
    obtain ⟨j,hj⟩ := primeIntegral P R
    exact ⟨i+j,by simp [C,hi,hj]⟩
  have hCP : C P = 0 := by simp [C,hDP,Prime.divisor]
  obtain ⟨z,hz,hz'⟩ := restrictionOfOrder hx ν.generic hb hbP
  obtain ⟨J,hJ,_⟩ := principalExists z hz'
  let α := -((p:ℝ)-1)⁻¹
  refine ⟨C,α • J,hC,hCP,?_,fun A hA hAP i j l hi hj hl =>
    dualOrders (S := S) hx hu hq hc hr φ hφ hCP ?_ hA hAP hi hj hl⟩
  · refine ⟨1,fun _ => α,fun _ => b,fun _ => z,fun _ => ⟨hb,hz,hz'⟩,?_,?_⟩
    · intro R hR
      simp only [Fin.sum_univ_one,Finsupp.sub_apply,Finsupp.add_apply,C,
        hD' R (hR.mem_open U.isOpen hq),α]
      ring
    intro R _
    simp [hJ.2]
  rw [show C-P.divisor = D from add_sub_cancel_right D _]
  exact hM

end BCHM.Adjunction.Duality
end
