module

public import BCHM.Session3.RankAmple
public import BCHM.Session2.FoundationsSheaf
public import StacksFrontier.AlgebraicGeometry.Modules.TensorStalkGenerators
public import StacksFrontier.AlgebraicGeometry.TwistedSheaf.StepAssembly
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder.Stalk
import StacksFrontier.Topology.Sheaves.PresheafOfModules.StalkMap
import Mathlib.Tactic.Linarith

/-! Comparison of relative ampleness on sections and on invertible
modules. The tensor construction is adapted from Session2.FoundationsFormula
and the affine tests from Session3.RankPower. Both modules depend on
Intersection, which itself imports Numerical. Here we only need the
rational sheaf, its frames and the nonvanishing test. -/

universe u

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Classical TensorProduct
namespace BCHM.Session1.Kleiman
open BCHM.Foundations.Rational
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

end BCHM.Session1.Kleiman
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.Ample
open scoped Classical

namespace BCHM.Session1.Kleiman
open BCHM.Foundations.Rational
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

end BCHM.Session1.Kleiman
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.Ample Stacks.NonvanishingLocusRestrict Stacks.SectionPowerOpen
open scoped Classical
namespace BCHM.Session1.Kleiman
open BCHM.Session3.Rank
open Foundations.Rational
variable {k : Type u} [Field k] {X W : Variety k} {π : X.S ⟶ W.S}
  (hx : IsNormal X.S) (D : Divisor X) [IsInvertibleModule X.S (sheaf hx D)]

private theorem test_section (hd : Cartier D) (U : X.S.Opens)
    (m : ℕ) (hm : 0 < m) (z : X.F) (hz : IsSection D U m z) :
    ∃ s : Γ(tensorPowModule X.S (sheaf hx D) (m : ℤ),U),
      ∀ y : X.S, y ∈ nonvanishingLocusOn (tensorPowModule X.S (sheaf hx D) (m : ℤ)) U s ↔ y ∈ U ∧ GeneratesAt D m z y := by
  have hz' : IsSection (m • D) U 1 z := by simpa [IsSection,nsmul_eq_mul] using hz
  let e := (powerIso hx D hd m hm).symm
  let N : X.S.Modules := sheaf hx (m • D)
  let t : Γ(N,U) := localSection hx _ hz'
  refine ⟨Scheme.Modules.Hom.app (X := X.S) e.hom U t,fun y => ?_⟩
  rw [locus_congr e U t]
  simpa [GeneratesAt,nsmul_eq_mul] using
    local_nonvanishing hx _ (multiple_cartier D hd m) hz' y

private theorem test_power (hd : Cartier D) (U : X.S.Opens) (hU : Nonempty U)
    (m : ℕ) (hm : 0 < m) (s : Γ(tensorPowModule X.S (sheaf hx D) (m : ℤ),U)) :
    ∃ z : X.F, IsSection D U m z ∧
      ∀ y : X.S, y ∈ nonvanishingLocusOn (tensorPowModule X.S (sheaf hx D) (m : ℤ)) U s ↔ y ∈ U ∧ GeneratesAt D m z y := by
  let e := powerIso hx D hd m hm
  let t : space hx (m • D) U := Scheme.Modules.Hom.app (X := X.S) e.hom U s
  let z := t.val ⟨hU⟩
  have hz : IsSection (m • D) U 1 z := t.property _
  refine ⟨z,by simpa [IsSection,nsmul_eq_mul] using hz,fun y => ?_⟩
  have he : Scheme.Modules.Hom.app (X := X.S) e.hom U s = localSection hx _ hz := by
    refine Subtype.ext (funext fun h => ?_)
    exact congrArg t.val (Subsingleton.elim _ _)
  rw [← locus_congr e U s,he]
  simpa [GeneratesAt,nsmul_eq_mul] using
    local_nonvanishing hx _ (multiple_cartier D hd m) hz y

theorem relatively_ample (hπ : ProjectiveOver π) (hd : Cartier D) :
    Stacks.RelativeAmple.IsRelativelyAmple π (sheaf hx D) ↔ AmpleCartier π D := by
  have := isProper_of_isProjectiveMorphism π hπ.1
  constructor
  · intro h
    refine ⟨hd,fun V x hxV => ?_⟩
    let U := π ⁻¹ᵁ V.1
    have hU : x ∈ U := hxV
    have he := h.2 V.1 V.2
    haveI : CompactSpace U := he.1
    obtain ⟨m,hm,s,hx',hA⟩ := (power_test _ U).mp he x hU
    obtain ⟨z,hz,heq⟩ := test_power hx D hd U ⟨⟨x,hU⟩⟩ m hm s
    exact ⟨m,z,_,hm,hz,hx',hA,heq⟩
  · intro h
    refine ⟨inferInstance,fun V hV => ?_⟩
    let U := π ⁻¹ᵁ V
    haveI : CompactSpace U := isCompact_iff_compactSpace.mp (π.isCompact_preimage hV.isCompact)
    apply (power_test _ U).mpr
    intro x hxV
    obtain ⟨m,z,A,hm,hz,hxA,hA,he⟩ := h.2 ⟨V,hV⟩ x hxV
    obtain ⟨s,hs⟩ := test_section hx D hd U m hm z hz
    have : IsInvertibleModule X.S (tensorPowModule X.S (sheaf hx D) (m : ℤ)) :=
      isInvertibleModule_tensorPowModule X.S (sheaf hx D) (m : ℤ)
    have heq : nonvanishingOpenOn (tensorPowModule X.S (sheaf hx D) (m : ℤ)) U s = A :=
      SetLike.ext fun y => (hs y).trans (he y).symm
    exact ⟨m,hm,s,heq.symm ▸ hxA,heq.symm ▸ hA⟩

end BCHM.Session1.Kleiman
end
