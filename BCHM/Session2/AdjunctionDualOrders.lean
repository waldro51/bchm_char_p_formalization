module
public import BCHM.Session2.AdjunctionPairChart
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Tactic.Ring

/-! The maximum pole orders for D and C−D add up to the maximum
pole order for C. Here C−P represents the complementary module. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction.Duality
open Comparison Comparison.Frobenius
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X}
  {ν : Normalization P Y} {Q : Prime Y} {U : X.S.Opens} [Nonempty U]
  {S H : Type u} [CommRing S] [IsDomain S] [IsRegularRing S] [IsIntegrallyClosed S] [Field H]
  [Algebra S H] [IsFractionRing S H] [Algebra S Γ(X.S,U)]
  [Module.Finite S Γ(X.S,U)] [FaithfulSMul S Γ(X.S,U)] [Algebra H X.F]
  [Algebra S X.F] [IsScalarTower S Γ(X.S,U) X.F] [IsScalarTower S H X.F]
  [Module.Finite H X.F] {D C : Divisor X} {i j l : ℤ}

theorem dualOrders (hx : IsNormal X.S) (hu : IsAffineOpen U) (hq : ν.ι Q.val ∈ U)
    (hc : Order.coheight (ν.ι Q.val) = 2)
    (hr : ∀ z : Y.F, 0 ≤ ord Q z → z ∈ LocalImage ν 0 (ν.ι Q.val))
    (φ : X.F →ₗ[H] H) (hφ : ∃ t, φ t ≠ 0)
    (hC : C P = 0) (hM : chart hx U (C-P.divisor) = complementary S Γ(X.S,U) φ)
    (hD : IntegralDiv D) (hd : D P = 0)
    (vD : Value ν Q D i) (vE : Value ν Q (C-D) j) (vC : Value ν Q C l) : i+j=l := by
  have hp : P.val ∈ U := ν.generic ▸ ((genericPoint_specializes Q.val).map ν.ι.continuous).mem_open
    U.isOpen hq
  have : Nonempty (ν.ι ⁻¹ᵁ U) := ⟨⟨Q.val,hq⟩⟩
  have : IsFractionRing Γ(X.S,U) X.F := functionField_isFractionRing_of_isAffineOpen _ _ hu
  have : IsNoetherianRing Γ(X.S,U) := IsLocallyNoetherian.component_noetherian ⟨U,hu⟩
  have := chartFinite hx hu D
  let E := (chart hx U D).restrictScalars S
  have : Module.Finite S E := by
    rw [Module.Finite.iff_fg]
    exact (Module.Finite.iff_fg.mp (chartFinite hx hu D)).restrictScalars
  have : IsLocalizedModule (nonZeroDivisors S) E.subtype :=
    genericLocalization H E (denominatorField S (chart hx U D) (chartNonzero hx hu D))
  have hs (s : S) (hs : s ≠ 0) : IsSMulRegular E s := by
    intro a b h
    have h' : algebraMap S X.F s*a.val = algebraMap S X.F s*b.val := by
      rw [← Algebra.smul_def,← Algebra.smul_def]
      exact congrArg Subtype.val h
    have hn : algebraMap S X.F s ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply S H X.F]
      exact (map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective S H)).mpr hs)
    exact Subtype.ext (mul_left_cancel₀ hn h')
  have : Module.IsTorsionFree S E := ⟨fun r h => hs r h.ne_zero⟩
  have : Module.IsReflexive S E := chartReflexive S hx hu D
  obtain ⟨m,hm,w,hmw,hw,ho⟩ := vD.optimal hx hu hq
  obtain ⟨u,hu',z,huz,hz,hz'⟩ := vC.optimal hx hu hq
  let I := (hu.primeIdealOf ⟨_,hq⟩).asIdeal
  have hI : (I.under S).height ≤ 2 :=
    ((heightUnder S I).trans ((affineHeight hu _ hq).trans hc)).le
  let ρ := branchMap ν U
  have huM (a : Γ(X.S,U)) (ha : ρ a = 0) : a • u ∈ complementary S Γ(X.S,U) φ := by
    rw [← hM]
    apply (chartKernel hx ν hp hC ((chart hx U C).smul_mem a hu')).mp
    have h := restrictMul (restrictChart ν U a) huz
    change RestrictsFunction ν.ι (a • u) (ρ a*z) at h
    rwa [ha,zero_mul] at h
  choose r hr' using fun x : E => chartRestrict hx ν hp hd (z := x.val) x.property
  let v : E →+ Y.F := {
    toFun := fun x => r x / w
    map_zero' := by
      rw [restrictUnique (hr' 0) (show RestrictsFunction ν.ι 0 0 from
        ⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩),zero_div]
    map_add' := fun x y => by
      rw [restrictUnique (hr' (x+y)) (restrictAdd (hr' x) (hr' y)),add_div] }
  have hv (x : E) (a : Γ(X.S,U)) : ∃ y : E, y.val = a • x.val ∧ v y = ρ a * v x := by
    let y : E := ⟨_,(chart hx U D).smul_mem a x.property⟩
    have he : r y = ρ a * r x := restrictUnique (hr' y) (restrictMul (restrictChart ν U a) (hr' x))
    exact ⟨y,rfl,by change r y / w = ρ a * (r x / w);rw [he,mul_div_assoc]⟩
  have hl (x : E) : ∃ b ∉ I, ∃ a : Γ(X.S,U), ρ a = ρ b * v x :=
    liftRatio hx hu hq hr vD hw ho ⟨x.val,x.property _ hq,hr' x⟩
  obtain ⟨a,ha,η,hη⟩ := liftFunctional φ hφ E hs u ρ huM I hI v hv hl
  obtain ⟨ha₀,ha'⟩ := branchUnit ν Q ((hu.mem_basicOpen_iff_notMem_primeIdealOf ⟨_,hq⟩ a).mpr ha)
  have aux (x : E) : η*x.val ∈ chart hx U C ∧
      RestrictsFunction ν.ι (η*x.val) (ρ a * v x * z) := by
    obtain ⟨b,hb,he⟩ := hη x
    rw [← hM] at he
    have hle : C-P.divisor ≤ C := sub_le_self _ (primeEffective _)
    have he' : η*x.val - b • u ∈ chart hx U C :=
      fun y hy => localMono hle (he y hy)
    have hres := restrictAdd ((chartKernel hx ν hp hC he').mpr he)
      (restrictMul (restrictChart ν U b) huz)
    change RestrictsFunction ν.ι (η*x.val - b • u + b • u) (0+ρ b*z) at hres
    rw [sub_add_cancel,zero_add,hb] at hres
    exact ⟨by simpa using (chart hx U C).add_mem he' ((chart hx U C).smul_mem b hu'),hres⟩
  let m' : E := ⟨m,hm⟩
  have hm' : v m' = 1 := by
    change r m' / w = 1
    rw [restrictUnique (hr' m') hmw,div_self hw]
  have h₀ := (aux m').2
  change RestrictsFunction ν.ι (η*m) (ρ a * v m' * z) at h₀
  rw [hm',mul_one] at h₀
  have hm0 : m ≠ 0 := by
    intro he
    rw [he] at hmw
    exact hw (restrictUnique hmw ⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩)
  have ht := restrictMul h₀ (Session1.restrict_inv hmw hw)
  rw [mul_inv_cancel_right₀ hm0,← div_eq_mul_inv] at ht
  have h₁ : ρ a * z / w ≠ 0 := div_ne_zero (mul_ne_zero ha₀ hz) hw
  have hη0 : η ≠ 0 := by
    intro h
    rw [h] at ht
    exact h₁ (restrictUnique ht ⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩)
  have h₂ := chartTest hx hu hD C η hη0 (fun t ht => (aux ⟨t,ht⟩).1)
  have h₃ := vE.2 _ ⟨η,h₂ _ hq,ht⟩ h₁
  have h₄ : i+j ≤ l := vD.super vE (by rw [add_comm,sub_add_cancel]; exact vC)
  change ord Q (ρ a) = 0 at ha'
  unfold ord at h₃ hz' ha' ho
  rw [Scheme.ord_div _ (mul_ne_zero ha₀ hz) hw,Scheme.ord_mul ha₀ hz,ha',hz',ho] at h₃
  omega

end BCHM.Adjunction.Duality
end
