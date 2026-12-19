module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Polynomial.Basic

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Line.Cone

open MvPolynomial

/-- Finiteness of a parametrized monomial curve. Only one coordinate
needs to have invertible coefficient. -/
theorem finiteRingMap {A R : Type u} [CommRing A] [CommRing R]
    (φ : A →+* MvPolynomial PUnit.{u+1} R)
    (hC : ∀ c : R, ∃ a, φ a = C c)
    {c : R} (hc : IsUnit c) {m : ℕ} (hm : 0 < m)
    (ha : ∃ a, φ a = C c * X PUnit.unit ^ m) : φ.Finite := by
  let : Algebra A (MvPolynomial PUnit.{u+1} R) := φ.toAlgebra
  let t : MvPolynomial PUnit.{u+1} R := X PUnit.unit
  obtain ⟨a,ha⟩ := ha
  obtain ⟨u,rfl⟩ := hc
  obtain ⟨b,hb⟩ := hC ↑u⁻¹
  have he : algebraMap A _ (b*a) = t^m := by
    change φ (b*a) = _
    rw [map_mul,hb,ha,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]
  have hi : _root_.IsIntegral A t := by
    refine ⟨_,Polynomial.monic_X_pow_sub_C (b*a) hm.ne',?_⟩
    change Polynomial.aeval t (Polynomial.X ^ m - Polynomial.C (b*a)) = 0
    rw [map_sub,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,he,sub_self]
  let S := Algebra.adjoin A ({t} : Set (MvPolynomial PUnit.{u+1} R))
  have : Module.Finite A S := Algebra.finite_adjoin_simple_of_isIntegral hi
  have ht : t ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  apply Module.Finite.of_surjective S.val.toLinearMap
  intro p
  refine ⟨⟨p,?_⟩,rfl⟩
  induction p using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨d,hd⟩ := hC c
    exact hd ▸ S.algebraMap_mem d
  | add p q hp hq => exact S.add_mem hp hq
  | mul_X p i hp => cases i; exact S.mul_mem hp ht

variable {S : Scheme.{u}} {ι : Type u}

abbrev Plane (S : Scheme.{u}) := 𝔸(PUnit.{u+1}; S)
abbrev forget (S : Scheme.{u}) := Plane S ↘ S
abbrev variableT (S : Scheme.{u}) : Γ(Plane S,⊤) := AffineSpace.coord S PUnit.unit

def evalHom (S : Scheme.{u}) :
    CommRingCat.of (MvPolynomial PUnit.{u+1} Γ(S,⊤)) ⟶ Γ(Plane S,⊤) :=
  CommRingCat.ofHom (eval₂Hom ((forget S).appTop).hom (AffineSpace.coord S))

theorem evalHom_C (r : Γ(S,⊤)) : evalHom S (C r) = (forget S).appTop r := by
  unfold evalHom
  rw [ConcreteCategory.hom_ofHom,coe_eval₂Hom,eval₂_C]

theorem evalHom_X (S : Scheme.{u}) : evalHom S (X PUnit.unit) = variableT S := by
  unfold evalHom
  rw [ConcreteCategory.hom_ofHom,coe_eval₂Hom,eval₂_X]

instance [IsAffine S] : IsIso (evalHom S) := by
  have he : evalHom S = (Scheme.ΓSpecIso _).inv ≫
      (AffineSpace.isoOfIsAffine PUnit.{u+1} S).hom.appTop := by
    rw [AffineSpace.isoOfIsAffine_hom_appTop,Iso.inv_hom_id_assoc]
    rfl
  rw [he]
  have : IsIso (AffineSpace.isoOfIsAffine PUnit.{u+1} S).hom.appTop :=
    inferInstanceAs (IsIso ((AffineSpace.isoOfIsAffine PUnit.{u+1} S).hom.app ⊤))
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem finiteMonomial [IsAffine S] (f : Plane S ⟶ 𝔸(ι; S))
    (hf : f ≫ 𝔸(ι; S) ↘ S = forget S)
    (j : ι) {c : Γ(S,⊤)} (hc : IsUnit c) {m : ℕ} (hm : 0 < m)
    (he : f.appTop (AffineSpace.coord S j) = (forget S).appTop c * variableT S ^ m) :
    AlgebraicGeometry.IsFinite f := by
  let φ := f.appTop ≫ inv (evalHom S)
  have hφ (a : Γ(𝔸(ι; S),⊤)) : evalHom S (φ a) = f.appTop a := by
    change (φ ≫ evalHom S) a = _
    rw [show φ ≫ evalHom S = f.appTop by simp [φ]]
  have hi := ConcreteCategory.bijective_of_isIso (evalHom S)
  have hC (r : Γ(S,⊤)) : ∃ a, φ.hom a = C r := by
    refine ⟨(𝔸(ι; S) ↘ S).appTop r,hi.1 ?_⟩
    rw [evalHom_C]
    refine (hφ _).trans ?_
    change (f ≫ 𝔸(ι; S) ↘ S).appTop r = _
    rw [hf]
  have ha : ∃ a, φ.hom a = C c * X PUnit.unit ^ m := by
    refine ⟨AffineSpace.coord S j,hi.1 ?_⟩
    rw [map_mul,map_pow,evalHom_C,evalHom_X]
    exact (hφ _).trans he
  have h1 := finiteRingMap φ.hom hC hc hm ha
  have h2 := RingHom.Finite.of_surjective (evalHom S).hom hi.2
  rw [HasAffineProperty.iff_of_isAffine (P := @AlgebraicGeometry.IsFinite)]
  refine ⟨inferInstance,?_⟩
  have h : φ ≫ evalHom S = f.appTop := by simp [φ]
  rw [← h]
  exact h2.comp h1

end BCHM.BPF.Line.Cone
end
