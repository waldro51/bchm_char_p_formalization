module

public import BCHM.Session4.ConeLocalize
public import BCHM.Session4.ConeFibre
public import BCHM.Session4.ConeDifference

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Line
variable {X Y : Scheme.{u}} (L : Line X) (s : Γ(L.total,⊤))

namespace Cone

theorem coeff_overlap [IsAffine Y] (i j : L.I) (f : Y ⟶ X)
    (hi : ∀ y, f y ∈ L.V i) (hj : ∀ y, f y ∈ L.V j) (n : ℕ) :
    (fibrePolynomial L s i f hi).coeff n = factor L i j f hi hj ^ n *
      (fibrePolynomial L s j f hj).coeff n := by
  have he := fibrePolynomial_change L s i j f hj (𝟙 Y) (fun y => hi y) n
  simpa only [Category.id_comp,Scheme.Hom.id_appTop,ConcreteCategory.id_apply] using he

theorem coeff_on_open (i : L.I) (n : ℕ) :
    ∃ t : Γ(X,L.window (𝟙 X) i), ∀ {Y : Scheme.{u}} [IsAffine Y] (f : Y ⟶ X)
      (h : ∀ y, f y ∈ L.V i),
      evalOn f t (fun y => ⟨trivial,h y⟩) = (fibrePolynomial L s i f h).coeff n := by
  obtain ⟨t,ht⟩ := of_affine_tests (X:=X) (U:=L.window (𝟙 X) i)
    (fun f h => (fibrePolynomial L s i f (fun y => (h y).2)).coeff n)
    (fun a f h => fibrePolynomial_natural L s i f (fun y => (h y).2) a n)
  exact ⟨t,fun f h => ht f (fun y => ⟨trivial,h y⟩)⟩

/-- Extraction of a homogeneous piece, checked on arbitrary affine tests. -/
theorem exists_coefficient (n : ℕ) :
    ∃ t : PatchSection L (𝟙 X) n, ∀ {Y : Scheme.{u}} [IsAffine Y] (f : Y ⟶ X)
      (i : L.I) (h : ∀ y, f y ∈ L.V i),
      localCoeff L t i f h = (fibrePolynomial L s i f h).coeff n := by
  choose t ht using fun i => coeff_on_open L s i n
  refine ⟨⟨t,?_⟩,fun f i h => ht i f h⟩
  intro i j x hi hj
  obtain ⟨_,⟨W₀,hw,rfl⟩,hxW,hV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ L.V i ⊓ L.V j from ⟨hi,hj⟩) (L.V i ⊓ L.V j).isOpen
  let W : X.Opens := W₀
  have : IsAffine W.toScheme := hw
  let z : W.toScheme := ⟨x,hxW⟩
  have h₁ : ∀ z, W.ι z ∈ L.V i := fun z => (hV z.property).1
  have h₂ : ∀ z, W.ι z ∈ L.V j := fun z => (hV z.property).2
  have he := coeff_overlap L s i j W.ι h₁ h₂ n
  rw [← ht i W.ι h₁,← ht j W.ι h₂] at he
  have hg := congrArg (W.toScheme.presheaf.germ ⊤ z trivial) he
  unfold factor at hg
  erw [map_mul,map_pow,germ_evalOn,germ_evalOn,germ_evalOn] at hg
  rw [Scheme.Hom.stalkMap_id]
  apply (ConcreteCategory.bijective_of_isIso (W.ι.stalkMap z)).1
  erw [map_mul,map_pow]
  exact hg

end Cone

/-- The degree n coefficient of a regular function on the total space. -/
def coefficient (n : ℕ) : PatchSection L (𝟙 X) n :=
  (Cone.exists_coefficient L s n).choose

theorem coefficient_eval (n : ℕ) [IsAffine Y] (f : Y ⟶ X) (i : L.I) (h : ∀ y, f y ∈ L.V i) :
    Cone.localCoeff L (L.coefficient s n) i f h = (Cone.fibrePolynomial L s i f h).coeff n :=
  (Cone.exists_coefficient L s n).choose_spec f i h

/-- A function separating a vector from the origin supplies a nonvanishing
global section of a positive power of the line bundle. -/
theorem exists_nonzero_coefficient [IsAffine Y] (f : Y ⟶ X) (i : L.I) (h : ∀ y, f y ∈ L.V i)
    (t : Γ(Y,⊤)) (y : Y) (hu : IsUnit (Y.presheaf.germ ⊤ y trivial
      ((L.atVector i f h t).appTop s - (L.atVector i f h 0).appTop s))) :
    ∃ n, 0 < n ∧ (L.coefficient s n).NonzeroAt (f y) := by
  rw [Cone.eval_fibrePolynomial,Cone.eval_fibrePolynomial] at hu
  obtain ⟨n,hn,hc⟩ := Cone.unitCoeff_of_unitDifference _ (Y.presheaf.germ ⊤ y trivial).hom _ hu
  refine ⟨n,hn,i,h y,?_⟩
  change IsUnit (Y.presheaf.germ ⊤ y trivial ((Cone.fibrePolynomial L s i f h).coeff n)) at hc
  rw [← coefficient_eval,Cone.germ_localCoeff] at hc
  exact (isUnit_map_iff (f.stalkMap y).hom _).mp hc

end BCHM.BPF.Line
end
