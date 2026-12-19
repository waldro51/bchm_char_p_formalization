module

public import BCHM.Session5.SpreadAcross
public import BCHM.Session5.SpreadIrreducible
import BCHM.Session5.MovNef
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Zero
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! An open set of the Stein base with constant fibre dimension.
A single parametrized null fibre suffices to control the others. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Null
open NV Session1
variable {k : Type u} [Field k] {X W B : Variety k}

set_option backward.isDefEq.respectTransparency.types false in
theorem uniform (f : W.S ⟶ B.S) (hf : Contraction f) (hw : IsNormal W.S) :
    ∃ V : B.S.Opens, genericPoint B.S ∈ V ∧ Flat (f ∣_ V) ∧
      (∀ y ∈ V, IsIrreducible (f ⁻¹' {y})) ∧
      ∀ x ∈ V, ∀ y ∈ V, topologicalKrullDim (f ⁻¹' {x}) = topologicalKrullDim (f ⁻¹' {y}) := by
  obtain ⟨O,ho,hflat,hi⟩ := Applications.spreadIrreducible f hf hw
  have := varietyFiniteType W
  have := varietyFiniteType B
  have := isProper_of_isProjectiveMorphism f hf.1.1
  obtain ⟨hu,hd⟩ := isOpen_and_dense_setOf_topologicalKrullDimAt_fiber_eq k
    W.toSpec B.toSpec f hf.1.2 _ (by rw [dimImage f hf.2.2.1])
  let V : B.S.Opens := ⟨_,Parameters.openImage f hf.1 O hflat hu⟩
  have hle : V ≤ O := fun _ h => h.1
  have hh : genericPoint B.S ∈ V := by
    obtain ⟨x,hx⟩ := hf.2.2.1 (genericPoint B.S)
    obtain ⟨z,hz,hz'⟩ := hd.inter_open_nonempty _ (f ⁻¹ᵁ O).isOpen
      ⟨x,show f x ∈ O from hx.symm ▸ ho⟩
    exact (genericPoint_specializes (f z)).mem_open V.isOpen ⟨hz,z,hz',rfl⟩
  have hd' (y : B.S) (hy : y ∈ V) : topologicalKrullDim (f ⁻¹' {y}) =
      (((topologicalKrullDim W.S).unbotD 0).toNat -
        ((topologicalKrullDim B.S).unbotD 0).toNat : ℕ) := by
    obtain ⟨hy,x,hx,rfl⟩ := hy
    have : IrreducibleSpace (f ⁻¹' {f x}) :=
      Subtype.irreducibleSpace (irreducibleOverOpen f O hi _ hy)
    have : IrreducibleSpace (f.fiber (f x)) :=
      (f.fiberHomeo (f x)).irreducibleSpace_iff.mpr inferInstance
    have : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) :=
      MorphismProperty.pullback_snd _ _ inferInstance
    rw [← (f.fiberHomeo (f x)).isHomeomorph.topologicalKrullDim_eq,
      topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible (B.S.residueField (f x)) _
        (f.fiberToSpecResidueField (f x)) (f.asFiber x)]
    exact hx
  exact ⟨V,hh,Spread.flatSmall hflat hle,fun y hy => irreducibleOverOpen f O hi _ (hle hy),
    fun x hx y hy => (hd' x hx).trans (hd' y hy).symm⟩

theorem curveDimension (C : Curve W) : topologicalKrullDim (Set.range C.f) = 1 := by
  have := W.quasiProjective.isSeparated
  have hp : ProjectiveOver C.f :=
    ⟨IsProjectiveMorphism.of_comp _ W.toSpec (by rw [C.overK]; exact C.proper),C.overK⟩
  obtain ⟨R,i,g,hi,hi',he,hs⟩ := NV.closedImage hp
  have hr : Set.range C.f = Set.range i := by
    rw [← he,Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,hs.range_eq,Set.image_univ]
  have hd : topologicalKrullDim R.S = 1 := by
    obtain ⟨u,v,hu⟩ := C.nonconstant
    rw [← he] at hu
    exact Parameters.imageCurve C g (projectiveOnImage hi he hp) hs
      ⟨u,v,fun h => hu (congrArg i h)⟩
  rw [hr,← i.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq]
  exact hd

theorem parametrize (hp : IsHProjective W.toSpec) {S : Set W.S}
    (hc : IsClosed S) (hi : IsIrreducible S) (hd : topologicalKrullDim S = 1) :
    ∃ A : Curve W, Set.range A.f = S := by
  have h : ¬ Subsingleton S := by
    intro h
    have : Nonempty S := Set.nonempty_coe_sort.mpr hi.1
    exact zero_ne_one (topologicalKrullDim_eq_zero_of_subsingleton.symm.trans hd)
  obtain ⟨p,q,hpq⟩ := not_subsingleton_iff_nontrivial.mp h |>.exists_pair_ne
  obtain ⟨A,_,_,hr⟩ := curveThroughClosedSet W hp ⟨S,hi,hc⟩ hd p.property q.property
    (fun e => hpq (Subtype.ext e))
  exact ⟨A,hr⟩

theorem graph (f : W.S ⟶ B.S) (hf : Contraction f) (hp : IsHProjective B.toSpec) :
    ∃ h : (𝟙 W.S) ≫ W.toSpec = f ≫ B.toSpec,
      IsClosedImmersion (pullback.lift (𝟙 _) f h) := by
  have := hp.isSeparated
  rw [← hf.1.2]
  exact ⟨Category.id_comp _,inferInstance⟩

section
variable [IsAlgClosed k]

theorem nullImage (hn : IsNormal W.S) (C : Curve W) {N : Divisor W} (hN : AbsNef N)
    (h : degree C N = 0) (D : Curve W) (hd : Set.range D.f ⊆ Set.range C.f) :
    degree D N = 0 := by
  obtain ⟨E,he,hE⟩ := Parameters.nefPull hn C.normal C.overK hN
  let A := Dimension.CurveTheory.asCurve C.proper C.dim C.normal
  have hz : degree A E = 0 := by
    change mapDeg A A.f E = 0
    rw [mapDegRestriction C.normal C.normal hn A A.overK C.overK he]
    change mapDeg A (𝟙 _ ≫ C.f) N = 0
    erw [Category.id_comp]
    exact h
  exact trivialOnImage hn C.normal C.proper C.overK hN.1 he
    (FibreIndex.one C.normal C.proper C.dim hE.1 A hz) D hd

theorem transport (f : W.S ⟶ B.S) (hf : Contraction f) (hp : IsHProjective B.toSpec)
    (hn : IsNormal W.S) {N : Divisor W} (hN : AbsNef N)
    {V : B.S.Opens} (hflat : Flat (f ∣_ V)) (hi : ∀ y ∈ V, IsIrreducible (f ⁻¹' {y}))
    {x y : B.S} (hx : IsClosed ({x} : Set B.S)) (hy : IsClosed ({y} : Set B.S))
    (hxv : x ∈ V) (hyv : y ∈ V) (A : Curve W) (ha : Set.range A.f = f ⁻¹' {x})
    (hz : degree A N = 0)
    (slice : ∀ (R : Variety k), IsNormal R.S → IsHProjective R.toSpec →
      ∀ {n : ℕ} (I : IntersectionForm R (n+2)) {H F D : Divisor R},
      RCartier H → RCartier F → RCartier D →
      (∀ C : Curve R, Set.range C.f ⊆ support F → degree C D = 0) → I.pair H F D = 0)
    (D : Curve W) (hd : Set.range D.f = f ⁻¹' {y}) : degree D N = 0 := by
  let G : Graph W := ⟨W,B,hf.2.1,hp,Modification.identity W,f,hf.1,hf.2.2.1,graph f hf hp⟩
  have e (z : B.S) : G.fibre z = f ⁻¹' {z} := Set.image_id _
  have hg : G.Good 0 V :=
    ⟨⟨x,hxv⟩,hflat,fun z hz _ => ⟨hi z hz,fun C _ => degree_zero hn C⟩⟩
  refine Spread.across hn G hN hg hx hy hxv hyv (fun C hc => ?_) slice D (hd.trans (e y).symm).le
  exact nullImage hn A hN hz C (hc.trans ((e x).trans ha.symm).le)

end
end BCHM.NR.Null
end
