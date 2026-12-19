module

public import BCHM.Session4.GenericFrames

/-! Rational frames may be restricted along maps whose image need
not be dense if their coefficients are units at the generic image. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.RationalFrames
variable {S T R : Scheme.{u}} [IsIntegral T] [IsIntegral R]
    {L : Line S} {g : T ⟶ S} {m : ℕ}

def Restricts (r : RationalFrames L g m) (f : R ⟶ T)
    (s : RationalFrames L (f ≫ g) m) : Prop :=
  ∀ (x : R) i, g (f x) ∈ L.V i → ∀ a : T.presheaf.stalk (f x),
    algebraMap _ T.functionField a = r.weight i →
      algebraMap _ R.functionField (f.stalkMap x a) = s.weight i

theorem Restricts.regularAt {r : RationalFrames L g m} {f : R ⟶ T}
    {s : RationalFrames L (f ≫ g) m} (h : r.Restricts f s) {x : R}
    (hx : r.RegularAt (f x)) : s.RegularAt x := by
  intro i hi
  obtain ⟨a,hu,ha⟩ := hx i hi
  exact ⟨_,hu.map (f.stalkMap x).hom,h x i hi a ha⟩

private theorem injects (x : R) (v : R.presheaf.stalk x) (h : IsUnit v) :
    algebraMap (R.presheaf.stalk x) R.functionField v ≠ 0 :=
  (h.map (algebraMap _ R.functionField)).ne_zero

private theorem liftWeight (r : RationalFrames L g m) (f : R ⟶ T)
    (h : r.RegularAt (f (genericPoint R))) (i : L.I) : ∃ w : R.functionField, w ≠ 0 ∧
      ∀ (x : R), g (f x) ∈ L.V i → ∀ a : T.presheaf.stalk (f x),
        algebraMap _ T.functionField a = r.weight i →
          algebraMap _ R.functionField (f.stalkMap x a) = w := by
    let z := genericPoint R
    by_cases hi : g (f z) ∈ L.V i
    swap
    · exact ⟨1,one_ne_zero,fun x hx => (hi (((genericPoint_specializes x).map
        (f ≫ g).continuous).mem_open (L.V i).isOpen hx)).elim⟩
    obtain ⟨u,hu,hu'⟩ := h i hi
    refine ⟨_,injects z _ (hu.map (f.stalkMap z).hom),
      fun x hx a ha => ?_⟩
    have e : T.presheaf.stalkSpecializes (f.base.hom.map_specializes (genericPoint_specializes x)) a = u := by
      apply IsFractionRing.injective _ T.functionField
      rw [specialize,ha,hu']
    rw [← specialize (genericPoint_specializes x),← Scheme.Hom.stalkSpecializes_stalkMap_apply f _ _ (genericPoint_specializes x),e]

private theorem restrictedTransition (r : RationalFrames L g m) (f : R ⟶ T)
    (w : L.I → R.functionField)
    (he : ∀ i (x : R), g (f x) ∈ L.V i → ∀ a : T.presheaf.stalk (f x),
      algebraMap _ T.functionField a = r.weight i →
        algebraMap _ R.functionField (f.stalkMap x a) = w i) :
    ∀ (x : R), r.RegularAt (f x) → ∀ i j, ∀ hi : (f ≫ g) x ∈ L.V i,
      ∀ hj : (f ≫ g) x ∈ L.V j, w i =
        (algebraMap (R.presheaf.stalk x) R.functionField
          ((f ≫ g).stalkMap x (S.presheaf.germ (L.V i ⊓ L.V j) ((f ≫ g) x) ⟨hi,hj⟩
            (L.u i j).val)))^m * w j := by
  intro y hy i j hi hj
  obtain ⟨a,_,ha⟩ := hy i hi
  obtain ⟨b,_,hb⟩ := hy j hj
  let c := g.stalkMap (f y) (S.presheaf.germ (L.V i ⊓ L.V j) (g (f y)) ⟨hi,hj⟩ (L.u i j).val)
  have eq : a = c^m * b := by
    apply IsFractionRing.injective _ T.functionField
    rw [map_mul,map_pow,ha,hb]
    exact r.trans i j (f y) hi hj
  let φ := algebraMap (R.presheaf.stalk y) R.functionField
  let k := (f.stalkMap y).hom
  have H : φ (k a) = φ (k c) ^ m * φ (k b) := by
    rw [eq,map_mul k,map_pow k,map_mul φ,map_pow φ]
  have J : (f ≫ g).stalkMap y (S.presheaf.germ (L.V i ⊓ L.V j) ((f ≫ g) y)
      ⟨hi,hj⟩ (L.u i j).val) = k c := by
    rw [Scheme.Hom.stalkMap_comp]
    rfl
  rw [J,← he i y hi a ha,← he j y hj b hb]
  exact H

theorem exists_restriction (r : RationalFrames L g m) (f : R ⟶ T)
    (h : r.RegularAt (f (genericPoint R))) :
    ∃ s : RationalFrames L (f ≫ g) m, r.Restricts f s := by
  choose w hw he using liftWeight r f h
  have ht := restrictedTransition r f w he (genericPoint R) h
  refine ⟨⟨w,hw,?_⟩,fun x i => he i x⟩
  exact transitionAt (g := f ≫ g) (L := L) (m := m) (𝟙 R) (genericPoint R) rfl w ht

end BCHM.BPF.RationalFrames
end
