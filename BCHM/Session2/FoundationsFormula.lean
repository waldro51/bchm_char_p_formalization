module

public import BCHM.Intersection
public import BCHM.Session2.FoundationsCech
public import BCHM.Session2.FoundationsSheaf
public import BCHM.Types.Bounded
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic
public import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
public import StacksFrontier.AlgebraicGeometry.Modules.TensorStalkGenerators
public import StacksFrontier.AlgebraicGeometry.TwistedSheaf.StepAssembly
import BCHM.Session1.BBVeryAmple
import BCHM.Session1.BoundedHilbert
import BCHM.Session1.FrameRelations
import BCHM.Session1.ProjectiveAmple
import BCHM.Session2.DilutionRegular
import BCHM.Session2.FoundationsQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness
import StacksFrontier.AlgebraicGeometry.AffineCohomologyVanishing.AffineBase
import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder.Stalk
import StacksFrontier.AlgebraicGeometry.EulerCharVanishing.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.NonvanishingOpen.Basic
import StacksFrontier.AlgebraicGeometry.ProperAmpleCohomology.Basic
import StacksFrontier.CategoryTheory.Sites.GlobalSections.CohomologyAtTheTerminalObject
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.CohomologyPresheafComparison
import StacksFrontier.Topology.Sheaves.Cohomology.Vanishing.SpectralSpaces
import StacksFrontier.Topology.Sheaves.PresheafOfModules.StalkMap

/-! Tensor products of the rational models of invertible divisorial sheaves. -/

universe u

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Classical TensorProduct
namespace BCHM.Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k}
    (hx : IsNormal X.S) (D E : Divisor X)

theorem section_mul {U : X.S.Opens} {z w : X.F}
    (hz : IsSection D U 1 z) (hw : IsSection E U 1 w) : IsSection (D+E) U 1 (z*w) := by
  by_cases h : z = 0
  · exact Or.inl (by simp [h])
  by_cases h' : w = 0
  · exact Or.inl (by simp [h'])
  apply (unroundedSectionTest _ _ _ _ (mul_ne_zero h h')).mpr
  intro P hp
  have ha := (unroundedSectionTest _ _ _ _ h).mp hz P hp
  have hb := (unroundedSectionTest _ _ _ _ h').mp hw P hp
  rw [Finsupp.add_apply,ord,Scheme.ord_mul h h',Int.cast_add]
  unfold ord at ha hb
  linarith only [ha,hb]

def product (U : X.S.Opens) : space hx D U →+ space hx E U →+ space hx (D+E) U where
  toFun a := {
    toFun := fun b => ⟨a.val*b.val,fun h => section_mul D E (a.property h) (b.property h)⟩
    map_zero' := Subtype.ext (mul_zero _)
    map_add' := fun _ _ => Subtype.ext (mul_add _ _ _) }
  map_zero' := AddMonoidHom.ext fun _ => Subtype.ext (zero_mul _)
  map_add' _ _ := AddMonoidHom.ext fun _ => Subtype.ext (add_mul _ _ _)

def bilinear : Stacks.BilinearMap (sheaf hx D).val (sheaf hx E).val (sheaf hx (D+E)).val where
  app U := product hx D E U.unop
  map_smul_left _ _ _ _ := Subtype.ext (mul_assoc _ _ _)
  map_smul_right _ _ _ _ := Subtype.ext (mul_left_comm _ _ _)
  naturality _ _ _ := rfl

def tensorMap : Scheme.Modules.tensorObj (X := X.S) (sheaf hx D) (sheaf hx E) ⟶
    (show X.S.Modules from sheaf hx (D+E)) :=
  ((Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.S.sheaf).homEquiv _ _).symm
    (PresheafOfModules.ofBilinear (bilinear hx D E))

theorem tensorMap_app (U : X.S.Opens) (a : space hx D U) (b : space hx E U) :
    let m := (Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.S.sheaf).unit.app
      (PresheafOfModules.tensorObj (sheaf hx D).val (sheaf hx E).val)
    (tensorMap hx D E).val.app (op U) (m.app (op U) (a ⊗ₜ[Γ(X.S,U)] b)) =
      product hx D E U a b := by
  intro m
  have h : (Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.S.sheaf).homEquiv _ _
      (tensorMap hx D E) = PresheafOfModules.ofBilinear (bilinear hx D E) :=
    Equiv.apply_symm_apply _ _
  exact (congrArg (fun g => PresheafOfModules.Hom.app g (op U) (a ⊗ₜ[Γ(X.S,U)] b)) h).trans
    (PresheafOfModules.ofBilinear_tmul (bilinear hx D E) (op U) a b)

private theorem basis_bijective {R M N : Type u} [CommRing R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N) (m : M)
    (hm : Function.Bijective fun r : R => r • m)
    (hn : Function.Bijective fun r : R => r • f m) : Function.Bijective f := by
  constructor
  · intro x y h
    obtain ⟨r,rfl⟩ := hm.2 x
    obtain ⟨s,rfl⟩ := hm.2 y
    rw [map_smul,map_smul] at h
    rw [hn.1 h]
  · intro y
    obtain ⟨r,rfl⟩ := hn.2 y
    exact ⟨_,map_smul f _ _⟩

theorem tensorMap_iso (hd : Cartier D) (he : Cartier E) :
    IsIso (tensorMap hx D E) := by
  apply (AlgebraicGeometry.SheafOfModules.isIso_iff_bijective_stalkMap (tensorMap hx D E)).mpr
  intro x
  obtain ⟨U,f,hxU,hf,hU⟩ := hd x
  obtain ⟨V,g,hxV,hg,hV⟩ := he x
  let W := U ⊓ V
  have hw : x ∈ W := ⟨hxU,hxV⟩
  have h₁ (P : Prime X) (hp : P.val ∈ W) : D P = (ord P f : ℝ) := hU P hp.1
  have h₂ (P : Prime X) (hp : P.val ∈ W) : E P = (ord P g : ℝ) := hV P hp.2
  have h₃ (P : Prime X) (hp : P.val ∈ W) : (D+E) P = (ord P (f*g) : ℝ) := by
    rw [Finsupp.add_apply,h₁ P hp,h₂ P hp]
    simp [ord,hf,hg]
  let a := frame hx D hf h₁
  let b := frame hx E hg h₂
  let c := frame hx (D+E) (mul_ne_zero hf hg) h₃
  have ha := Stacks.Divisors.isStalkBasis_germ_of_bijective_smul (X := X.S) (L := sheaf hx D) a (trivial hx D hf h₁) x hw
  have hb := Stacks.Divisors.isStalkBasis_germ_of_bijective_smul (X := X.S) (L := sheaf hx E) b (trivial hx E hg h₂) x hw
  have hc := Stacks.Divisors.isStalkBasis_germ_of_bijective_smul (X := X.S) (L := sheaf hx (D+E)) c
    (trivial hx (D+E) (mul_ne_zero hf hg) h₃) x hw
  have hm := isStalkBasis_tensorStalkTmul (X := X.S) (sheaf hx D) (sheaf hx E) x ha hb
  erw [tensorStalkTmul_germ (X := X.S) (sheaf hx D) (sheaf hx E) x W hw a b] at hm
  let F := tensorMap hx D E
  let A := Scheme.Modules.tensorObj (X := X.S) (sheaf hx D) (sheaf hx E)
  let B : X.S.Modules := sheaf hx (D+E)
  let L := stalkMapLinear (X := X.S.toTopCat) (R := X.S.presheaf) A.val B.val F.val x
  let z := PresheafOfModules.tensorSheafGerm X.S.sheaf (sheaf hx D) (sheaf hx E) x W hw a b
  have hab : product hx D E W a b = c := by
    refine Subtype.ext (funext fun _ => ?_)
    change f⁻¹ * g⁻¹ = (f*g)⁻¹
    rw [mul_inv_rev,mul_comm]
  have hL : L z = B.presheaf.germ W x hw c := by
    let m := (Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.S.sheaf).unit.app
      (PresheafOfModules.tensorObj (sheaf hx D).val (sheaf hx E).val)
    let t := m.app (op W) (a ⊗ₜ[Γ(X.S,W)] b)
    exact (AlgebraicGeometry.SheafOfModules.stalkMap_germ X.S.ringCatSheaf x F W hw t).trans
      (congrArg (B.presheaf.germ W x hw) ((tensorMap_app hx D E W a b).trans hab))
  exact basis_bijective L z hm (by rw [hL]; exact hc)

def tensorIso (hd : Cartier D) (he : Cartier E) :
    Scheme.Modules.tensorObj (X := X.S) (sheaf hx D) (sheaf hx E) ≅ sheaf hx (D+E) :=
  let _ := tensorMap_iso hx D E hd he
  asIso (tensorMap hx D E)

end BCHM.Foundations.Rational
end

/-! The local equation test for an ample divisorial sheaf. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.Ample Stacks.ModuleStalk
open scoped Classical

namespace BCHM.Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k}
    (hx : IsNormal X.S) (D : Divisor X)

private theorem basis_avoids {R M : Type u} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] (a : M)
    (h : Function.Bijective fun r : R => r • a) :
    a ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) := by
  intro hm
  let I := IsLocalRing.maximalIdeal R
  have ha : ∃ r ∈ I, r • a = a := by
    refine Submodule.smul_induction_on (p := fun x => ∃ r ∈ I, r • a = x) hm ?_ ?_
    · intro r hr x _
      obtain ⟨s,rfl⟩ := h.surjective x
      exact ⟨r*s,Ideal.mul_mem_right _ _ hr,(mul_smul r s a)⟩
    · rintro _ _ ⟨r,hr,rfl⟩ ⟨s,hs,rfl⟩
      exact ⟨r+s,I.add_mem hr hs,add_smul _ _ _⟩
  obtain ⟨r,hr,he⟩ := ha
  have : r = 1 := h.injective (he.trans (one_smul R a).symm)
  exact IsLocalRing.notMem_maximalIdeal.mpr isUnit_one (this ▸ hr)

def topSection {z : X.F} (hz : IsSection D ⊤ 1 z) : (sheaf hx D).val.obj (op ⊤) :=
  (⟨fun _ => z,fun _ => hz⟩ : space hx D ⊤)

theorem nonvanishing (hc : Cartier D) {z : X.F} (hz : IsSection D ⊤ 1 z)
    (x : X.S) : x ∈ nonvanishingLocus (X := X.S) (sheaf hx D) (topSection hx D hz) ↔
      GeneratesAt D 1 z x := by
  let M : X.S.Modules := sheaf hx D
  let s : Γ(M,⊤) := topSection hx D hz
  change M.presheaf.Γgerm x s ∉ maximalSmul M x ↔ GeneratesAt D 1 z x
  constructor
  · intro hn
    obtain ⟨U,f,hxU,hf,hU⟩ := hc x
    have hu : Nonempty U := ⟨⟨x,hxU⟩⟩
    let e : Γ(M,U) := frame hx D hf hU
    let i : U ⟶ ⊤ := homOfLE le_top
    obtain ⟨c,hc⟩ := (trivial hx D hf hU U le_rfl).surjective (M.presheaf.map i.op s)
    have hce : c • e = M.presheaf.map i.op s := hc
    have hg : M.presheaf.Γgerm x s =
        X.S.presheaf.germ U x hxU c • M.presheaf.germ U x hxU e := by
      rw [← TopCat.Presheaf.Γgerm_res_apply (i := i) M.presheaf x hxU s,← hce,
        Scheme.Modules.germ_smul]
    have hunit : IsUnit (X.S.presheaf.germ U x hxU c) := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro h
      apply hn
      rw [hg]
      exact Submodule.smul_mem_smul h (Submodule.mem_top : M.presheaf.germ U x hxU e ∈
        (⊤ : Submodule (X.S.presheaf.stalk x) (M.presheaf.stalk x)))
    have hc0 : c ≠ 0 := by intro h; exact hunit.ne_zero (by rw [h,map_zero])
    have hcf : X.S.germToFunctionField U c * f⁻¹ = z :=
      congrArg (fun y : space hx D U => y.val ⟨hu⟩) hce
    have h₀ := (map_ne_zero_iff _ (X.S.germToFunctionField_injective U)).mpr hc0
    rw [← hcf]
    refine ⟨mul_ne_zero h₀ (inv_ne_zero hf),X.S.basicOpen c,(X.S.mem_basicOpen c x hxU).mpr hunit,fun P hp => ?_⟩
    have ho : ord P (X.S.germToFunctionField U c) = 0 :=
      Scheme.ord_eq_zero_of_mem_basicOpen ⟨P.val,X.S.basicOpen_le c hp⟩ hp
    rw [hU P (X.S.basicOpen_le c hp)]
    unfold ord at *
    rw [Scheme.ord_mul h₀ (inv_ne_zero hf),ho,Scheme.ord_inv]
    simp
  · rintro ⟨h₀,U,hxU,hU⟩
    have he (P : Prime X) (hp : P.val ∈ U) : D P = (ord P z⁻¹ : ℝ) := by
      have h := hU P hp
      simp only [Nat.cast_one,one_mul] at h
      rw [ord,Scheme.ord_inv,Int.cast_neg]
      unfold ord at h
      linarith
    let e : Γ(M,U) := frame hx D (inv_ne_zero h₀) he
    let i : U ⟶ ⊤ := homOfLE le_top
    have hs : M.presheaf.map i.op s = e := by
      refine Subtype.ext (funext fun _ => ?_)
      exact (inv_inv z).symm
    have hq := Stacks.Divisors.isStalkBasis_germ_of_bijective_smul (X := X.S) (L := M)
      e (trivial hx D (inv_ne_zero h₀) he) x hxU
    change M.presheaf.Γgerm x s ∉ maximalSmul M x
    rw [← TopCat.Presheaf.Γgerm_res_apply (i := i) M.presheaf x hxU s,hs]
    exact basis_avoids (M.presheaf.germ U x hxU e) hq

theorem ample_of_embed [IsInvertibleModule X.S (sheaf hx D)]
    (he : Bounded.CanEmbed (Bounded.complete D 1) D) : IsAmple X.S (sheaf hx D) := by
  obtain ⟨_,v,⟨hc,hs,hg,ha⟩,_⟩ := he
  refine ⟨X.compact,fun x => ?_⟩
  obtain ⟨i,hi⟩ := hg x
  obtain ⟨U,_,hu,hU,_⟩ := ha i
  let e := (tensorPowModuleOneIso X.S (sheaf hx D)).symm
  let t := topSection hx D (hs i).2
  refine ⟨1,le_rfl,e.hom.app ⊤ t,U,?_,(hU x).mpr hi,hu⟩
  refine Eq.trans ?_ (nonvanishingLocus_congr e t).symm
  exact Set.ext fun y => (hU y).trans (nonvanishing hx D hc (hs i).2 y).symm

end BCHM.Foundations.Rational
end

/-! Positive powers and the two-variable twists needed for Euler characteristics. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.Ample
open scoped Classical

namespace BCHM.Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k}
    (hx : IsNormal X.S) (D E : Divisor X)

theorem multiple_cartier (hc : Cartier D) (n : ℕ) : Cartier (n • D) := by
  intro x
  obtain ⟨V,f,hx,hf,hV⟩ := hc x
  exact ⟨V,f^n,hx,pow_ne_zero n hf,fun P hp => by simp [hV P hp,ord,nsmul_eq_mul]⟩

theorem zero_cartier (X : Variety k) : Cartier (0 : Divisor X) :=
  fun x => ⟨⊤,1,Opens.mem_top x,one_ne_zero,fun _ _ => by simp [ord]⟩

def tensorCongr {Y : Scheme.{u}} {M N M' N' : Y.Modules} (e : M ≅ M') (f : N ≅ N') :
    Scheme.Modules.tensorObj M N ≅ Scheme.Modules.tensorObj M' N' :=
  let T := Stacks.SheafOfModules.Tensor.sheafTensor Y.sheaf
  (T.mapIso e).app N ≪≫ (T.obj M').mapIso f

def powerIso [IsInvertibleModule X.S (sheaf hx D)] (hd : Cartier D) (n : ℕ) (hn : 0 < n) :
    tensorPowModule X.S (sheaf hx D) (n : ℤ) ≅ sheaf hx (n • D) := by
  induction n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      simpa only [Nat.zero_add,Nat.cast_one,one_smul] using tensorPowModuleOneIso X.S (sheaf hx D)
    rw [Nat.cast_succ,succ_nsmul]
    exact (tensorPowModuleAddIso X.S _ n 1).symm ≪≫
      tensorCongr (Y := X.S) (ih (Nat.pos_of_ne_zero h)) (tensorPowModuleOneIso X.S _) ≪≫
      tensorIso hx _ _ (multiple_cartier D hd n) hd

def powerWithZeroIso [IsInvertibleModule X.S (sheaf hx D)] (hd : Cartier D) (n : ℕ) (hn : 0 < n) :
    Scheme.Modules.tensorObj (X := X.S) (sheaf hx 0)
      (tensorPowModule X.S (sheaf hx D) (n : ℤ)) ≅ sheaf hx (n • D) :=
  tensorCongr (Y := X.S) (Iso.refl (sheaf hx 0)) (powerIso hx D hd n hn) ≪≫
    tensorIso hx _ _ (zero_cartier X) (multiple_cartier D hd n) ≪≫
    eqToIso (congrArg (fun E => (show X.S.Modules from sheaf hx E)) (zero_add _))

def pair (i : Fin 2) : X.S.Modules := ![sheaf hx D,sheaf hx E] i

theorem invertible_pair (hd : Cartier D) (he : Cartier E) (i : Fin 2) :
    AlgebraicGeometry.SheafOfModules.IsInvertible X.S.presheaf X.S.ringCatSheaf.property
      (pair hx D E i) := by
  apply (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp
  fin_cases i
  · exact invertible hx D hd
  · exact invertible hx E he

def pairIso [∀ i, AlgebraicGeometry.SheafOfModules.IsInvertible X.S.presheaf
    X.S.ringCatSheaf.property (pair hx D E i)] (hd : Cartier D) (he : Cartier E)
    (a b : ℕ) : twistedSheaf (sheaf hx 0) (pair hx D E) ![(a : ℤ),(b : ℤ)] ≅
      sheaf hx (a • D + b • E) := by
  induction b with
  | zero =>
    induction a with
    | zero =>
      rw [show ![((0:ℕ):ℤ),((0:ℕ):ℤ)] = (0 : Fin 2 → ℤ) by
        funext i; fin_cases i <;> rfl,zero_smul,zero_smul,zero_add]
      exact twistedSheafZeroIso _ _
    | succ a ih =>
      let v := ![(a:ℤ),((0:ℕ):ℤ)]
      have h : ![((a+1:ℕ):ℤ),((0:ℕ):ℤ)] = Function.update v 0 (v 0+1) := by
        funext i; fin_cases i <;> simp [v]
      rw [h,succ_nsmul,add_right_comm]
      exact twistedSheafUpdateIso _ _ v 0 ≪≫
        tensorCongr (Y := X.S) ih (Iso.refl (sheaf hx D)) ≪≫
        tensorIso hx _ _ (Session1.cartier_add (multiple_cartier D hd a)
          (multiple_cartier E he 0)) hd
  | succ b ih =>
    let v := ![(a:ℤ),(b:ℤ)]
    have h : ![(a:ℤ),((b+1:ℕ):ℤ)] = Function.update v 1 (v 1+1) := by
      funext i; fin_cases i <;> simp [v]
    rw [h,succ_nsmul,← add_assoc]
    exact twistedSheafUpdateIso _ _ v 1 ≪≫
      tensorCongr (Y := X.S) ih (Iso.refl (sheaf hx E)) ≪≫
      tensorIso hx _ _ (Session1.cartier_add (multiple_cartier D hd a)
        (multiple_cartier E he b)) he

end BCHM.Foundations.Rational
end

/-! Euler characteristics of rational Cartier sheaves on surfaces. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.HProjective Stacks.Cohomology Stacks.Cohomology.AffineBase
open scoped Classical

namespace BCHM.Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k}
    (hx : IsNormal X.S) (D : Divisor X)
attribute [local instance] Variety.scalars

theorem coherent (hc : Cartier D) : (sheaf hx D).IsCoherent :=
  have := invertible hx D hc
  Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X.S (sheaf hx D)

private abbrev base (X : Variety k) : k →+* Γ(X.S,⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop).hom

private abbrev sections := (ModuleCat.restrictScalars (base X)).obj
  ((moduleGlobalSections X.S).obj (sheaf hx D))

private def sectionValue : (sections hx D) →ₗ[k] X.F where
  toFun z := (show space hx D ⊤ from z).val ⟨inferInstance⟩
  map_add' _ _ := rfl
  map_smul' c _ := (Algebra.smul_def c _).symm

theorem dimension_zero : dimension hx D 0 = hZero D := by
  let F := ModuleCat.restrictScalars.{u} (base X)
  let e := (eqToIso (cohomologyOverField_eq_restrictScalars_appTop k X.toSpec (sheaf hx D) 0)) ≪≫
    F.mapIso ((moduleGlobalSections X.S).rightDerivedZeroIsoSelf.app (sheaf hx D))
  let L := sectionValue hx D
  have hi : Function.Injective L := fun a b h => Subtype.ext (funext fun _ => h)
  have hr : L.range = Submodule.span k {z : X.F | IsSection D ⊤ 1 z} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro z ⟨a,rfl⟩
      exact Submodule.subset_span ((show space hx D ⊤ from a).property ⟨inferInstance⟩)
    · intro z hz
      exact ⟨(⟨fun _ => z, fun _ => hz⟩ : space hx D ⊤),rfl⟩
  exact e.toLinearEquiv.finrank_eq.trans
    ((LinearMap.finrank_range_of_inj hi).symm.trans (congrArg (fun S : Submodule k X.F =>
      Module.finrank k S) hr))

theorem vanishing (hd : topologicalKrullDim X.S = 2) (p : ℕ) (hp : 2 < p) :
    dimension hx D p = 0 := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  have hdim : topologicalKrullDim X.S ≤ ((2 : ℕ) : WithBot ℕ∞) := by simpa using hd.le
  let J := Opens.grothendieckTopology X.S
  have : HasExt.{u} (Sheaf J AddCommGrpCat.{u}) := hasExt_of_enoughInjectives _
  let F := (SheafOfModules.toSheaf.{u} X.S.ringCatSheaf).obj (sheaf hx D)
  have h := (ModuleComparison.isZero_rightDerivedSections_iff_isZero_cohomologyPresheaf
    J X.S.ringCatSheaf ⊤ p (sheaf hx D)).mpr
    (AddCommGrpCat.isZero_iff_subsingleton.mpr
      ((TerminalCohomology.subsingleton_H_iff_subsingleton_H'_top F p).mp
        (Stacks.CohomologyVanishing.subsingleton_sheafCohomology_of_noetherianSpace_of_dim_le
          hdim hp F)))
  have := ModuleCat.subsingleton_of_isZero
    (isZero_cohomologyOverField_of_isZero_Hgroup k X.toSpec (sheaf hx D) p h)
  exact Module.finrank_zero_of_subsingleton

def chi : ℤ := hZero D - (dimension hx D 1 : ℤ) + dimension hx D 2

theorem chi_eq (hd : topologicalKrullDim X.S = 2) [IsProper X.toSpec]
    [(sheaf hx D).IsCoherent] :
    chi hx D = eulerCharacteristic k X.toSpec (sheaf hx D) := by
  refine Eq.trans ?_ (eulerCharacteristic_eq_finsum k X.toSpec (sheaf hx D)).symm
  change _ = ∑ᶠ p : ℕ, (-1 : ℤ)^p * (dimension hx D p : ℤ)
  rw [finsum_eq_sum_of_support_subset
    (f := fun p : ℕ => (-1 : ℤ)^p * (dimension hx D p : ℤ))
    (s := Finset.range 3) fun p hp => ?_]
  · rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,dimension_zero]
    unfold chi
    ring
  · by_contra hn
    simp only [Finset.coe_range,Set.mem_Iio,not_lt] at hn
    simp [vanishing hx D hd p hn] at hp

end BCHM.Foundations.Rational
end

/-! Recover the leading term on a regular surface by comparing three ample rays. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Filter
open Stacks.HProjective Stacks.Ample
open scoped Classical

namespace BCHM.Foundations.Rational
open Bounded
variable {k : Type u} [Field k] {X : Variety k}
    (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)

private def point (k : Type u) [Field k] : Variety k where
  S := Spec (.of k)
  toSpec := 𝟙 _
  quasiProjective := IsHProjective.isHQuasiProjective
    ⟨0, (projectiveSpaceOver.zeroIsoBase _).inv, inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩

include hx hp in
private theorem polarizations (D : Divisor X) (hc : Cartier D) :
    ∃ H : Divisor X, CanEmbed (complete H 1) H ∧
      CanEmbed (complete (H+D) 1) (H+D) ∧ CanEmbed (complete (H+H+D) 1) (H+H+D) := by
  have hpi : ProjectiveOver (X := X) (U := point k) X.toSpec := ⟨hp,Category.comp_id _⟩
  obtain ⟨A,ha,_⟩ := Session1.effectiveAmple hx hpi
  have hu : IsIso (point k).toSpec := inferInstanceAs (IsIso (𝟙 _))
  obtain ⟨b,_,hb,n,s,hs,hg,hc'⟩ := BB.veryAmplePower hx hp (BB.affinePower hu ha)
  have he : Embedding (b • A) s := ⟨hb,hs,hg,hc'⟩
  obtain ⟨m,hm,hn⟩ := ((GrowthBound.eventuallyEmbedded hx he (zero_cartier X)).and
    (GrowthBound.eventuallyEmbedded hx he hc)).exists
  have hs := GrowthBound.sumEmbedding hx he hn m
  rw [← add_assoc] at hs
  simp only [add_zero] at hm
  exact ⟨_,hm,hn,hs⟩

include hx hp in
private theorem asymptotic (D : Divisor X) (he : CanEmbed (complete D 1) D) :
    ∀ᶠ m : ℕ in atTop, chi hx (m • D) = (hZero (m • D) : ℤ) := by
  have hd : Cartier D := by obtain ⟨_,_,h,_⟩ := he; exact h.1
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  have hI : IsInvertibleModule X.S (sheaf hx D) := invertible hx D hd
  have hC := coherent hx 0 (zero_cartier X)
  obtain ⟨m₀,hm⟩ :=
    Stacks.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist
      X.toSpec (sheaf hx 0) (sheaf hx D) (ample_of_embed hx D he)
  filter_upwards [eventually_ge_atTop m₀,eventually_gt_atTop 0] with m hm' hm0
  have h (p : ℕ) (hp : 0 < p) : dimension hx (m • D) p = 0 := by
    let e := powerWithZeroIso hx D hd m hm0
    have h0 := isZero_cohomologyOverField_of_isZero_Hgroup k X.toSpec
      (Scheme.Modules.tensorObj (X := X.S) (sheaf hx 0)
        (tensorPowModule X.S (sheaf hx D) (m : ℤ))) p (hm m p hm' hp)
    have := ModuleCat.subsingleton_of_isZero h0
    exact (finrank_cohomologyOverField_eq_of_iso k X.toSpec e p).symm.trans
      Module.finrank_zero_of_subsingleton
  simp [chi,h 1 one_pos,h 2 (by decide)]

include hx hp in
private theorem polynomial (hdim : topologicalKrullDim X.S = 2) (H D : Divisor X)
    (hh : Cartier H) (hd : Cartier D) :
    ∃ P : MvPolynomial (Fin 2) ℚ, P.totalDegree ≤ 2 ∧
      ∀ a b : ℕ, MvPolynomial.eval ![(a:ℚ),(b:ℚ)] P = (chi hx (a • H + b • D) : ℚ) := by
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  have h0 := coherent hx 0 (zero_cartier X)
  have hi := invertible_pair hx H D hh hd
  obtain ⟨P,hP,he⟩ := exists_eulerPolynomial_twistedSheaf_of_finiteDimensional_cohomology
    k X.toSpec (pair hx H D) (forall_finiteDimensional_cohomologyOverField_of_isProper k X.toSpec)
      (sheaf hx 0) h0
  refine ⟨P,?_,fun a b => ?_⟩
  · rcases hP with rfl|hP
    · simp
    have h := (hP.trans (topologicalKrullDim_subspace_le X.S _)).trans hdim.le
    exact_mod_cast h
  · have hc := coherent hx _ (Session1.cartier_add (multiple_cartier H hh a)
      (multiple_cartier D hd b))
    let n := ![(a:ℤ),(b:ℤ)]
    let e := pairIso hx H D hh hd a b
    have h := he n
    have hv : (fun i => (n i : ℚ)) = ![(a:ℚ),(b:ℚ)] := by
      funext i; fin_cases i <;> simp [n]
    rw [hv] at h
    have ht := twistedSheaf_isCoherent (sheaf hx 0) (pair hx H D) n
    exact h.trans (congrArg Int.cast ((eulerCharacteristic_eq_of_iso k X.toSpec e).trans
      (chi_eq hx _ hdim).symm))

include hx hp in
theorem eulerArithmetic (hr : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x))
    (I : IntersectionForm X 2) (D : Divisor X) (hc : Cartier D) :
    ∃ b c : ℤ, ∀ m : ℕ,
      2*(chi hx (m • D) : ℝ) = (m : ℝ)^2 * I.pair D D D + (m : ℝ)*b + c := by
  obtain ⟨H,hH,h₁,h₂⟩ := polarizations hx hp D hc
  have hn (E : Divisor X) (he : CanEmbed (complete E 1) E) : Cartier E ∧ AbsAmple E := by
    obtain ⟨_,_,h,_⟩ := he
    exact ⟨h.1,GrowthBound.ample hp h⟩
  obtain ⟨P,hP,he⟩ := polynomial hx hp (by simpa using I.dimension) H D (hn H hH).1 hc
  let T := fun a b : ℕ => chi hx (a • H + b • D)
  have h := Surface.from_three_rays I H D (Dilution.realCartierOnRegular hx hr)
    T P hP he (by
      intro E h
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with rfl|rfl|rfl
      · exact hn _ hH
      · exact hn _ h₁
      · exact hn _ h₂)
    (by simpa [T] using asymptotic hx hp H hH)
    (by simpa only [T,smul_add] using asymptotic hx hp (H+D) h₁)
    (by simpa only [T,smul_add,mul_smul,two_smul] using asymptotic hx hp (H+H+D) h₂)
  simpa [T] using h

end BCHM.Foundations.Rational
end
