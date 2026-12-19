module

public import BCHM.Session2.WallLocalIndex
import BCHM.Session2.BundlePositive
import BCHM.Session2.Lattice
import BCHM.Session2.Sections
import BCHM.Session2.Residues
import BCHM.Session2.LocalOrders
import BCHM.Session1.Restriction
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! A leading generator detects a generator downstairs. The upper
bound applied to a global section generating at the point shows that
the quotient of the two sections restricts to a unit. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
open Lattice
variable {k : Type u} [Field k] {X Z : Variety k}

theorem detects [IsAffine X.S] (hx : IsNormal X.S) (hz : IsNormal Z.S)
    {π : Z.S ⟶ X.S} {E : Prime X} (he : π (genericPoint Z.S) = E.val)
    {M : Divisor X} {H : Divisor Z} (ha : M E = 0)
    (hup : ∀ (f : X.F) (s : Z.F), f ∈ Sections M → RestrictsFunction π f s → s ∈ Sections H)
    {x : Z.S} {t b : X.F} {v : Z.F} (ht : LocalEquation M (π x) t)
    (hb : b ∈ Sections M) (hr : RestrictsFunction π b v) (hg : GeneratesAt H 1 v x) :
    GeneratesAt M 1 b (π x) := by
  obtain ⟨u,hu,hgen⟩ := globalAt hx ht
  have hu₀ := hgen.1
  have hv₀ := hg.1
  have hreg : Reg (π x) (u⁻¹*b) := (localEqn hx (eqnGen hgen)).mp (hb _)
  obtain ⟨r,hrr⟩ := hreg
  let c := algebraMap (Z.S.presheaf.stalk x) Z.S.functionField ((π.stalkMap x).hom r)
  have hres : RestrictsFunction π (u⁻¹*b) c := by
    rw [← hrr]
    exact Session1.restrict_germ _ _ _
  have huu : ∃ w, RestrictsFunction π u w := by
    have ho := sectionAtPrime hu hu₀ E
    rw [ha,add_zero] at ho
    have := primeDVR hx E
    have hr : Reg (π (genericPoint Z.S)) u := by
      rw [he]
      exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
        (show 0 ≤ ord E u by exact_mod_cast ho)
    obtain ⟨a,ha⟩ := hr
    exact ⟨_,⟨a,ha,rfl⟩⟩
  obtain ⟨w,hw⟩ := huu
  have heq : w*c = v := by
    have h := restrictMul hw hres
    rw [mul_inv_cancel_left₀ hu₀] at h
    exact restrictUnique h hr
  have hc₀ : c ≠ 0 := right_ne_zero_of_mul (heq.trans_ne hv₀)
  have hv : Local (-H) x v⁻¹ := by
    have hi : Local (-((1:ℕ) • H)) x v⁻¹ := by
      obtain ⟨_,U,hU,hg'⟩ := hg
      refine .inr fun P hP => ?_
      have h := hg' P (hP.mem_open U.isOpen hU)
      rw [ord,Scheme.ord_inv,Int.cast_neg,one_smul,Finsupp.neg_apply]
      simp only [ord,Nat.cast_one,one_mul] at h
      linarith
    simpa using hi
  have hi : Reg x c⁻¹ := by
    apply regOfLocal hz
    have h := localMul (hup _ _ hu hw x) hv
    rw [← heq,mul_inv,← mul_assoc,mul_inv_cancel₀ (left_ne_zero_of_mul (heq.trans_ne hv₀)),
      one_mul,add_neg_cancel] at h
    exact h
  obtain ⟨s,hs⟩ := hi
  have hunit : IsUnit ((π.stalkMap x).hom r) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨s,IsFractionRing.injective _ Z.S.functionField ?_⟩
    rw [map_mul,map_one,hs]
    exact mul_inv_cancel₀ hc₀
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp (IsLocalHom.map_nonunit _ hunit)
  have hh := congrArg (algebraMap _ X.S.functionField) ha
  rw [map_mul,map_one,hrr] at hh
  have hb₀ := right_ne_zero_of_mul (left_ne_zero_of_mul (hh.trans_ne one_ne_zero))
  apply (Bundle.generator_iff hb₀ (show Local ((1:ℕ) • M) (π x) b by simpa using hb _)).mpr
  rw [one_smul]
  have hu' : Local (-M) (π x) u⁻¹ := by
    simpa using (Bundle.generator_iff hu₀ (show Local ((1:ℕ) • M) (π x) u by simpa using hu _)).mp hgen
  have hi' : Reg (π x) (u⁻¹*b)⁻¹ := ⟨a,(inv_eq_of_mul_eq_one_right hh).symm⟩
  simpa only [add_zero,mul_inv,inv_inv,← mul_assoc,inv_mul_cancel₀ hu₀,one_mul] using
    localMul hu' (localOfReg hi')

end BCHM.Comparison.WallChart
end
