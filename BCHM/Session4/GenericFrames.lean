module

public import BCHM.Session4.FibreProblem
public import BCHM.Session4.RationalFrames

/-! A trivialization on a generic fibre gives a rational section
whose coefficients are regular units at all points above that fibre. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.RationalFrames
variable {S T R : Scheme.{u}} [IsIntegral T] {L : Line S} {g : T ⟶ S} {m : ℕ}

def RegularAt (r : RationalFrames L g m) (x : T) : Prop :=
  ∀ i, g x ∈ L.V i → ∃ u : T.presheaf.stalk x, IsUnit u ∧
    algebraMap _ T.functionField u = r.weight i

theorem specialize {x y : T} (h : x ⤳ y) (a : T.presheaf.stalk y) :
    algebraMap (T.presheaf.stalk x) T.functionField (T.presheaf.stalkSpecializes h a) =
      algebraMap (T.presheaf.stalk y) T.functionField a := by
  exact congrArg (fun g => (g : T.presheaf.stalk y ⟶ T.functionField) a)
    (T.presheaf.stalkSpecializes_comp (genericPoint_specializes x) h)

set_option backward.isDefEq.respectTransparency false in
private theorem liftUnit (j : R ⟶ T) [IsPreimmersion j] (z : R)
    (hz : j z = genericPoint T) (V : T.Opens) (s : Γ(R,j ⁻¹ᵁ V))
    (hs : ∀ y, ∀ hy : j y ∈ V, IsUnit (R.presheaf.germ (j ⁻¹ᵁ V) y hy s)) :
    ∃ w : T.functionField, w ≠ 0 ∧ ∀ y, ∀ hy : j y ∈ V, ∃ a : T.presheaf.stalk (j y),
      IsUnit a ∧ algebraMap _ T.functionField a = w ∧
      j.stalkMap y a = R.presheaf.germ (j ⁻¹ᵁ V) y hy s := by
  by_cases hV : j z ∈ V
  swap
  · refine ⟨1,one_ne_zero,fun y hy => ?_⟩
    have h : j z ⤳ j y := hz.symm ▸ genericPoint_specializes (j y)
    exact (hV (h.mem_open V.isOpen hy)).elim
  obtain ⟨a,ha⟩ := j.stalkMap_surjective z (R.presheaf.germ (j ⁻¹ᵁ V) z hV s)
  have hu := (isUnit_map_iff (j.stalkMap z).hom a).mp (ha.symm ▸ hs z hV)
  refine ⟨_,(hu.map (algebraMap _ T.functionField)).ne_zero,fun y hy => ?_⟩
  obtain ⟨b,hb⟩ := j.stalkMap_surjective y (R.presheaf.germ (j ⁻¹ᵁ V) y hy s)
  refine ⟨b,(isUnit_map_iff (j.stalkMap y).hom b).mp (hb.symm ▸ hs y hy),?_,hb⟩
  have h : z ⤳ y := j.isEmbedding.isInducing.specializes_iff.mp (by rw [hz]; exact genericPoint_specializes _)
  have hinj (x : T) (hx : x = genericPoint T) (u : T.presheaf.stalk x ⟶ R.presheaf.stalk z) :
      Function.Injective u := by
    subst x
    exact (show T.functionField →+* R.presheaf.stalk z from u.hom).injective
  rw [← specialize (j.base.hom.map_specializes h)]
  apply congrArg (algebraMap (T.presheaf.stalk (j z)) T.functionField)
  apply hinj (j z) hz (j.stalkMap z)
  erw [Scheme.Hom.stalkSpecializes_stalkMap_apply j _ _ h,hb,ha,TopCat.Presheaf.germ_stalkSpecializes_apply]

set_option backward.isDefEq.respectTransparency false in
/-- To form a rational section it suffices to check the transition
law at any point over the generic point of the source. -/
theorem transitionAt (j : R ⟶ T) (z : R) (hz : j z = genericPoint T)
    (w : L.I → T.functionField)
    (h : ∀ i l, ∀ hi : g (j z) ∈ L.V i, ∀ hl : g (j z) ∈ L.V l,
      w i = (algebraMap (T.presheaf.stalk (j z)) T.functionField
        (g.stalkMap (j z) (S.presheaf.germ (L.V i ⊓ L.V l) _ ⟨hi,hl⟩
          (L.u i l).val)))^m * w l) :
    ∀ i l x, ∀ hi : g x ∈ L.V i, ∀ hl : g x ∈ L.V l,
      w i = (algebraMap (T.presheaf.stalk x) T.functionField
        (g.stalkMap x (S.presheaf.germ (L.V i ⊓ L.V l) _ ⟨hi,hl⟩ (L.u i l).val)))^m * w l := by
  intro i l x hi hl
  have hη : g (j z) ⤳ g x := (by rw [hz]; exact (genericPoint_specializes x).map g.continuous)
  have hi' := hη.mem_open (L.V i).isOpen hi
  have hl' := hη.mem_open (L.V l).isOpen hl
  have : Nonempty (g ⁻¹ᵁ (L.V i ⊓ L.V l)) := ⟨⟨x,hi,hl⟩⟩
  rw [h i l hi' hl',Scheme.Hom.germ_stalkMap_apply,Scheme.Hom.germ_stalkMap_apply,
    T.algebraMap_germ_eq_germToFunctionField,T.algebraMap_germ_eq_germToFunctionField]

set_option backward.isDefEq.respectTransparency false in
theorem ofTrivialPower (j : R ⟶ T) [IsPreimmersion j] (hz : genericPoint T ∈ Set.range j)
    (ht : TrivialPower L (j ≫ g)) :
    ∃ m : ℕ, 0 < m ∧ ∃ r : RationalFrames L g m, ∀ y, r.RegularAt (j y) := by
  obtain ⟨z,hz⟩ := hz
  obtain ⟨m,s,hm,hu,hs⟩ := ht
  choose w hw ha using fun i => liftUnit j z hz (g ⁻¹ᵁ L.V i) (s i) (hu i)
  refine ⟨m,hm,⟨w,hw,transitionAt j z hz w ?_⟩,?_⟩
  · intro i l hi hl
    obtain ⟨a,_,ha',ha''⟩ := ha i z hi
    obtain ⟨b,_,hb',hb''⟩ := ha l z hl
    rw [← ha',← hb',← map_pow,← map_mul]
    apply congrArg (algebraMap (T.presheaf.stalk (j z)) T.functionField)
    have hinj (x : T) (hx : x = genericPoint T) (u : T.presheaf.stalk x ⟶ R.presheaf.stalk z) :
        Function.Injective u := by
      subst x
      exact (show T.functionField →+* R.presheaf.stalk z from u.hom).injective
    apply hinj (j z) hz (j.stalkMap z)
    erw [map_mul,map_pow,ha'',hb'',hs i l z hi hl,Scheme.Hom.stalkMap_comp,CommRingCat.comp_apply]
    rfl
  · intro y i hi
    obtain ⟨a,hu,ha',_⟩ := ha i y hi
    exact ⟨a,hu,ha'⟩

end BCHM.BPF.RationalFrames
end
