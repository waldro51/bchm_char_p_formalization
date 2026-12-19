module

public import BCHM.Session2.AmbientTuple
public import BCHM.Session2.ResolutionSystems
import BCHM.Session3.AmpleModels
import BCHM.Session2.ChartOpen
public import BCHM.Resolution
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Principalizing the coordinate ideal in the ambient space dominates
the prescribed projective model on the strict transform. It suffices
to test the inverse ratios on a common graph. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.Ambient
open Resolution
variable {k : Type u} [Field k] {X Y Z T W : Variety k} {r : ℕ}

theorem inverseDown (b : Modification T X) (t : T.S) {s : X.F}
    (hs : Reg (b.f t) s) (hn : s ≠ 0) (h : Reg t (b.pull s⁻¹)) :
    Reg (b.f t) s⁻¹ := by
  obtain ⟨z,hz⟩ := hs
  obtain ⟨u,hu⟩ := h
  have he : b.f.stalkMap t z * u = 1 := by
    apply FaithfulSMul.algebraMap_injective _ T.S.functionField
    rw [map_mul,← stalk_comm,hz,hu,← map_mul,mul_inv_cancel₀ hn,map_one,map_one]
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp
    ((isUnit_map_iff (b.f.stalkMap t).hom z).mp (IsUnit.of_mul_eq_one _ he))
  exact ⟨v,eq_inv_of_mul_eq_one_right (by rw [← hz,← map_mul,hv,map_one])⟩

theorem spanOn (p : Z.S ⟶ W.S) {ι : Type u} [IsAffine W.S] (f : ι → Γ(W.S,⊤))
    (z : Z.S) :
    ∃ c : ι → Z.S.presheaf.stalk z,
      IdealSheafData.stalk
        ((Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range f))).comap p) z =
        Ideal.span (Set.range c) ∧
      ∀ i, algebraMap (Z.S.presheaf.stalk z) Z.S.functionField (c i) = scalar p (f i) := by
  let I := Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range f))
  let U : W.S.affineOpens := ⟨⊤,isAffineOpen_top _⟩
  let φ := Resolution.Chart.atPoint p U z trivial
  refine ⟨fun i => φ (f i),?_,fun i => scalarAt p z _⟩
  obtain ⟨V,hV,hv,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top z)
  rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨V,hV⟩ hv]
  change ((I.comap p).ideal ⟨V,hV⟩).map _ = _
  have he : I.ideal U = Ideal.span (Set.range f) := by simp [I,U]
  rw [← Resolution.Chart.comap_germ I p U z trivial ⟨V,hV⟩ hv,he,Ideal.map_span,← Set.range_comp]
  rfl

theorem spanUnder {I : Y.S.IdealSheafData} (ι : Z.S ⟶ Y.S) (z : Z.S)
    (h : InvertibleAt I (ι z)) :
    ∃ b : Z.S.presheaf.stalk z, IdealSheafData.stalk (I.comap ι) z = Ideal.span {b} := by
  obtain ⟨U,hu,t,_,ht⟩ := h
  obtain ⟨V,hV,hv,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top z)
  refine ⟨Resolution.Chart.atPoint ι U z hu t,?_⟩
  rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨V,hV⟩ hv,
    ← Resolution.Chart.comap_germ I ι U z hu ⟨V,hV⟩ hv,ht,Ideal.map_span,Set.image_singleton]

namespace Cover
variable (F : Cover X r) (π : X.S ⟶ W.S) [IsAffine W.S]

theorem outside (x : X.S) (hs : Function.Surjective (π.stalkMap x)) :
    π x ∉ (F.ideal π).support := by
  obtain ⟨z,hz⟩ := F.lift π x hs
  intro h
  change π x ∈ W.S.zeroLocus (U := ⊤) (Ideal.span (Set.range (F.generator π))) at h
  rw [Scheme.mem_zeroLocus_iff] at h
  exact h _ (Ideal.subset_span (Set.mem_range_self z)) hz

theorem nonzeroRow (hs : Function.Surjective (π.stalkMap (genericPoint X.S))) :
    ∃ z, scalar π (F.generator π z) ≠ 0 := by
  obtain ⟨z,hz⟩ := F.lift π _ hs
  have h := (W.S.mem_basicOpen _ _ trivial).mp hz
  refine ⟨z,?_⟩
  have aux (x : X.S) (u : Γ(W.S,⊤)) (hu : IsUnit (W.S.presheaf.germ ⊤ (π x) trivial u)) :
      scalar π u ≠ 0 := by
    rw [← scalarAt π x]
    exact ((hu.map (π.stalkMap x).hom).map
      (algebraMap (X.S.presheaf.stalk x) X.S.functionField)).ne_zero
  exact aux _ _ h

theorem ratios (hs : Function.Surjective (π.stalkMap (genericPoint X.S)))
    (p : Z.S ⟶ W.S) (a : Modification T Z) (b : Modification T X)
    (he : a.f ≫ p = b.f ≫ π) (z : Z.S)
    (h : ∃ u : Z.S.presheaf.stalk z,
      IdealSheafData.stalk ((F.ideal π).comap p) z = Ideal.span {u}) :
    ∃ i, ∀ t : T.S, a.f t = z → ∀ j, Reg t (b.pull (F.s j/F.s i)) := by
  obtain ⟨c,hc,hc'⟩ := spanOn p (F.generator π) z
  have ht (w) : a.pull (algebraMap (Z.S.presheaf.stalk z) Z.S.functionField (c w)) =
      b.pull (scalar π (F.generator π w)) := by rw [hc',scalarComp,he,scalarComp]
  obtain ⟨u,hu⟩ := h
  have hspan := hc.symm.trans hu
  have hn : u ≠ 0 := by
    intro hz
    obtain ⟨w,hw⟩ := F.nonzeroRow π hs
    have hm : c w ∈ Ideal.span {u} := hspan ▸ Ideal.mem_span_range_self
    rw [hz,Ideal.span_singleton_eq_bot.mpr rfl,Ideal.mem_bot] at hm
    exact (map_ne_zero _).mpr hw ((ht w).symm.trans (by rw [hm,map_zero,map_zero]))
  obtain ⟨⟨R,i⟩,hi⟩ := Systems.principal_member c hn hspan
  have hn' : R.t ≠ 0 := by
    have hci : c (R,i) ≠ 0 := by
      intro h0
      rw [h0,Ideal.span_singleton_eq_bot.mpr rfl] at hi
      exact hn (Ideal.span_singleton_eq_bot.mp hi)
    have h0 := ht (R,i)
    rw [generator,R.eq] at h0
    intro h'
    rw [h',zero_mul,map_zero] at h0
    exact (map_ne_zero _).mpr (Scheme.algebraMap_functionField_ne_zero hci) h0
  refine ⟨i,fun t htz j => ?_⟩
  obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp
    (show c (R,j) ∈ Ideal.span {c (R,i)} by rw [← hi,← hspan]; exact Ideal.mem_span_range_self)
  have hq' : b.pull (F.s j / F.s i) =
      a.pull (algebraMap (Z.S.presheaf.stalk z) Z.S.functionField q) := by
    have eq := ht (R,j)
    rw [hq,map_mul,map_mul,ht] at eq
    change b.pull (scalar π (R.b i)) * _ = b.pull (scalar π (R.b j)) at eq
    rw [R.eq,R.eq,map_mul,map_mul,mul_assoc] at eq
    have hh := mul_left_cancel₀ ((map_ne_zero _).mpr hn') eq
    rw [map_div₀,div_eq_iff ((map_ne_zero _).mpr (F.nonzero i)),mul_comm]
    exact hh.symm
  rw [hq']
  subst z
  exact ⟨_,(stalk_comm a t q).symm⟩

theorem descend (hs : Function.Surjective (π.stalkMap (genericPoint X.S)))
    (p : Z.S ⟶ W.S) (a : Modification T Z) (b : Modification T X)
    (he : a.f ≫ p = b.f ≫ π) (hz : IsNormal Z.S)
    (h : ∀ z : Z.S, ∃ u : Z.S.presheaf.stalk z,
      IdealSheafData.stalk ((F.ideal π).comap p) z = Ideal.span {u}) :
    ∃ g : Z.S ⟶ X.S, a.f ≫ g = b.f := by
  apply Session3.Models.descend_graph a b.f hz
  intro z
  obtain ⟨i,hi⟩ := F.ratios π hs p a b he z (h z)
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  let V := b.f ⁻¹ᵁ (F.U i)
  let U : Z.S.Opens := ⟨_,(a.f.isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨U,F.U i,?_,F.affine i,?_⟩
  · rintro ⟨t,ht,he⟩
    obtain ⟨j,hj⟩ := F.cover (b.f t)
    apply ht
    apply F.unit _ j hj
    have hu := inverseDown b t (F.ratio _ j hj i) (div_ne_zero (F.nonzero i) (F.nonzero j))
    rw [inv_div] at hu
    exact hu (hi t he j)
  · intro t ht
    exact Classical.byContradiction fun hn => ht ⟨t,hn,rfl⟩

end Cover

theorem dominate {S : Variety k} [IsAffine W.S] (F : Cover X r)
    (a : Modification X S) (b : Modification Z S) (f : S.S ⟶ W.S)
    (hs : Function.Surjective ((a.f ≫ f).stalkMap (genericPoint X.S)))
    (ι : Z.S ⟶ Y.S) (g : Y.S ⟶ W.S) (he : ι ≫ g = b.f ≫ f)
    (hz : IsNormal Z.S)
    (h : ∀ y : Y.S, InvertibleAt ((F.ideal (a.f ≫ f)).comap g) y) :
    ∃ d : Modification Z X, d.f ≫ a.f = b.f := by
  obtain ⟨T,c,d,hcd,_⟩ := Resolution.graph b a
  obtain ⟨v,hv⟩ := F.descend (a.f ≫ f) hs (b.f ≫ f) c d
    (by rw [← Category.assoc,hcd,Category.assoc]) hz (fun z => by
      rw [← he,Scheme.IdealSheafData.comap_comp]
      exact spanUnder ι z (h _))
  have := Session3.Models.epi_modification c
  have hv' : v ≫ a.f = b.f := by rw [← cancel_epi c.f,← Category.assoc,hv,hcd]
  obtain ⟨w,hw⟩ := Refinement.factor b a v hv'
  exact ⟨w,hw.symm ▸ hv'⟩

end BCHM.Comparison.Ambient
end
