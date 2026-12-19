module

public import BCHM.Session4.FibreAffine
public import BCHM.Session4.FibreDimensions
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension

/-! Presentations of line bundles and the generic fibre of an equal-dimensional map. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {d : ℕ} {X Y : Variety k}

theorem Line.exists_presentation (L : Line X.S) :
    ∃ D : Divisor X, Cartier D ∧ Presents L D := by
  have := X.compact
  have hcov (x : X.S) : ∃ i, x ∈ L.V i := by
    apply Opens.mem_iSup.mp
    rw [L.cover]
    trivial
  obtain ⟨b,hb⟩ := hcov (genericPoint X.S)
  let t : L.I → X.F := fun i =>
    if hi : genericPoint X.S ∈ L.V i then
      X.S.presheaf.germ (L.V i ⊓ L.V b) (genericPoint X.S) ⟨hi,hb⟩ (L.u i b).val else 1
  have ht (i : L.I) : t i ≠ 0 := by
    unfold t
    split
    · rename_i hi
      exact ((L.u i b).isUnit.map
        (X.S.presheaf.germ (L.V i ⊓ L.V b) (genericPoint X.S) ⟨hi,hb⟩).hom).ne_zero
    · exact one_ne_zero
  have he (i j : L.I) [h : Nonempty ((L.V i ⊓ L.V j) : X.S.Opens)] :
      X.S.germToFunctionField _ (L.u i j).val * t j = t i := by
    obtain ⟨x,hx⟩ := h.some
    have hη : genericPoint X.S ∈ (L.V i ⊓ L.V j : X.S.Opens) :=
      (genericPoint_specializes x).mem_open (L.V i ⊓ L.V j : X.S.Opens).isOpen hx
    unfold t
    have hi : genericPoint X.S ∈ L.V i := hη.1
    have hj : genericPoint X.S ∈ L.V j := hη.2
    rw [dite_eq_left hj,dite_eq_left hi]
    exact L.cocycle i j (genericPoint X.S) hη b hb
  have hv (i j : L.I) (P : Prime X) (hi : P.val ∈ L.V i) (hj : P.val ∈ L.V j) :
      ord P (t i) = ord P (t j) := by
    have : Nonempty ((L.V i ⊓ L.V j) : X.S.Opens) := ⟨⟨P.val,hi,hj⟩⟩
    have hu := (L.u i j).isUnit.map (X.S.presheaf.germ (L.V i ⊓ L.V j) P.val ⟨hi,hj⟩).hom
    rw [← he i j,← X.S.algebraMap_germ_eq_germToFunctionField (x := P.val) (show P.val ∈ (L.V i ⊓ L.V j : X.S.Opens) from ⟨hi,hj⟩),
      ord,Scheme.ord_mul (hu.map (algebraMap _ X.F)).ne_zero (ht j),
      Scheme.ord_algebraMap_eq_zero_of_isUnit hu,zero_add]
    rfl
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun i => (L.V i : Set X.S))
    (fun i => (L.V i).isOpen) (fun x _ => Set.mem_iUnion.mpr (hcov x))
  have hI' (P : Prime X) : ∃ i : I, P.val ∈ L.V i.val := by
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ P.val))
    exact ⟨⟨i,hi⟩,hx⟩
  choose a ha using hI'
  let v : Prime X → ℝ := fun P => ord P (t (a P).val)
  have hfin : (Function.support v).Finite := by
    refine (Set.finite_iUnion fun i : I => finiteOrderSupport (X := X) (t i.val)).subset ?_
    intro P hp
    exact Set.mem_iUnion.mpr ⟨a P,fun h => hp (by simp [v,h])⟩
  let D : Divisor X := Finsupp.ofSupportFinite v hfin
  have hD (i : L.I) : EquationOn D (L.V i) (t i) :=
    ⟨ht i,fun P hp => congrArg (Int.cast (R := ℝ)) (hv _ _ P (ha P) hp)⟩
  refine ⟨D,fun x => ?_,t,hD,fun i j _ => (eq_div_iff (ht j)).mpr (he i j)⟩
  obtain ⟨i,hi⟩ := hcov x
  exact ⟨_,_,hi,hD i⟩

theorem genericDimensionZero (f : X.S ⟶ Y.S) (hp : ProjectiveOver f)
    (hs : Function.Surjective f) (hd : topologicalKrullDim X.S = topologicalKrullDim Y.S) :
    topologicalKrullDim (f.fiber (genericPoint Y.S)) = 0 := by
  have := Session4.finiteTypeStructure X
  have := Session4.finiteTypeStructure Y
  let C := Closeds.closure (Set.range f.base)
  have he : topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal C).subscheme =
      topologicalKrullDim Y.S := by
    rw [Session4.dimReduced C]
    change topologicalKrullDim (closure (Set.range f.base)) = _
    rw [Set.range_eq_univ.mpr hs,closure_univ]
    exact (Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq
  have h := topologicalKrullDim_fiber_genericPoint_eq_imageClosure_sub k X.toSpec Y.toSpec
    f hp.2 (genericPoint X.S) (genericPoint_spec _)
  rw [genericImage f hs,he,hd,tsub_self,Nat.cast_zero] at h
  exact h

theorem verticalOfGenericDimensionZero (f : X.S ⟶ Y.S) (hp : ProjectiveOver f)
    (hs : Function.Surjective f) (hd : topologicalKrullDim X.S = topologicalKrullDim Y.S)
    (P : Prime X) : f P.val ≠ genericPoint Y.S := by
  have := isProper_of_isProjectiveMorphism _ hp.1
  have := LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField (genericPoint Y.S))
  have : IsLocallyArtinian (f.fiber (genericPoint Y.S)) :=
    IsLocallyArtinian.of_topologicalKrullDim_le_zero (genericDimensionZero f hp hs hd).le
  intro he
  have hP : P.val ∈ Set.range (f.fiberι (genericPoint Y.S)) := by
    rw [f.range_fiberι]
    exact he
  obtain ⟨x,hx⟩ := hP
  have hy : genericPoint X.S ∈ Set.range (f.fiberι (genericPoint Y.S)) := by
    rw [f.range_fiberι]
    exact genericImage f hs
  obtain ⟨y,hy⟩ := hy
  have hxy : y ⤳ x := (f.fiberι (genericPoint Y.S)).isEmbedding.isInducing.specializes_iff.mp
    (by rw [hx,hy]; exact genericPoint_specializes _)
  have hE := P.property
  rw [← hx,← hxy.eq,hy,show Order.coheight (genericPoint X.S) = 0 from
    Order.coheight_eq_zero.mpr (fun _ _ => genericPoint_specializes _)] at hE
  exact zero_ne_one hE

end BCHM.BPF
end
