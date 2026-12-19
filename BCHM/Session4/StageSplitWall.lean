module

public import BCHM.Session4.StageSplitDivisors
import BCHM.Session4.Lower
import BCHM.Session4.StageFlatGraph
import BCHM.Session4.ExFloorWall

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session4
variable {k : Type u} [Field k] {U X Y : Variety k}

private theorem genericDoubleStratum {B : Divisor X} {P Q : Prime X}
    (hP : B P = 1) (hQ : B Q = 1) (h : (P.locus ∩ Q.locus).Nonempty) :
    ∃ x : X.S, x ∈ P.locus ∩ Q.locus ∧ Stratum B (closure {x}) := by
  let C := P.locus ∩ Q.locus
  obtain ⟨x,hx⟩ := h
  let E := irreducibleComponent (⟨x,hx⟩ : C)
  have hE := irreducibleComponent_mem_irreducibleComponents (⟨x,hx⟩ : C)
  let A := Subtype.val '' E
  have hir : IsIrreducible A := hE.1.image Subtype.val continuous_subtypeVal.continuousOn
  have hC : IsClosed C := isClosed_closure.inter isClosed_closure
  have hA : IsClosed A := hC.isClosedEmbedding_subtypeVal.isClosedMap E
    (isClosed_of_mem_irreducibleComponents E hE)
  obtain ⟨y,hy⟩ := QuasiSober.sober hir hA
  refine ⟨y,?_,?_⟩
  · have h' : y ∈ A := hy.def ▸ subset_closure rfl
    obtain ⟨z,_,rfl⟩ := h'
    exact z.property
  rw [hy.def]
  refine ⟨{P,Q},⟨P,by simp⟩,?_,hir,?_,?_⟩
  · intro R hR
    rcases Finset.mem_insert.mp hR with rfl|hR
    · exact hP
    simpa using (Finset.mem_singleton.mp hR).symm ▸ hQ
  · intro R hR u hu
    obtain ⟨z,_,rfl⟩ := hu
    rcases Finset.mem_insert.mp hR with rfl|hR
    · exact z.property.1
    simpa only [Finset.mem_singleton.mp hR] using z.property.2
  · intro T hT hTC hAT
    have hTC' : T ⊆ C := fun z hz => ⟨hTC P (by simp) hz,hTC Q (by simp) hz⟩
    let j : T → C := fun z => ⟨z.val,hTC' z.property⟩
    have hj : Continuous j := continuous_subtypeVal.subtype_mk _
    have hTr : Set.range j = Subtype.val ⁻¹' T := by ext z; simp [j,Subtype.ext_iff]
    have : IrreducibleSpace T := isIrreducible_iff_irreducibleSpace.mp hT
    have hjir : IsIrreducible (Set.range j) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ T).image _ hj.continuousOn
    have hsub : E ⊆ Set.range j := by rw [hTr]; exact fun z hz => hAT ⟨z,hz,rfl⟩
    have hback := hE.2 hjir hsub
    intro z hz
    exact ⟨⟨z,hTC' hz⟩,hback ⟨⟨z,hz⟩,rfl⟩,rfl⟩

private theorem isoAtGenerizes (f : X.S ⟶ Y.S) {x y : Y.S}
    (h : x ⤳ y) (hy : IsoAt f y) : IsoAt f x := by
  obtain ⟨V,hyV,hi⟩ := hy
  exact ⟨V,h.mem_open V.isOpen hyV,hi⟩

private theorem coheightOfIsoAt (f : X.S ⟶ Y.S) (x : X.S) (h : IsoAt f (f x)) :
    Order.coheight (f x) = Order.coheight x := by
  obtain ⟨V,hV,hiso⟩ := h
  let z : (f ⁻¹ᵁ V).toScheme := ⟨x,hV⟩
  calc
    _ = Order.coheight ((f ∣_ V) z) := by
      rw [← morphismRestrict_base_coe f V z]
      exact coheight_eq_of_isOpenImmersion V.ι
    _ = Order.coheight z := coheight_eq_of_isOpenImmersion (f ∣_ V)
    _ = _ := (coheight_eq_of_isOpenImmersion (f ⁻¹ᵁ V).ι).symm

private theorem specializesOfIsoAt (f : X.S ⟶ Y.S) {x y : X.S}
    (h : IsoAt f (f y)) (he : f x ⤳ f y) : x ⤳ y := by
  obtain ⟨V,hy,hi⟩ := h
  let s : (f ⁻¹ᵁ V).toScheme := ⟨x,he.mem_open V.isOpen hy⟩
  let t : (f ⁻¹ᵁ V).toScheme := ⟨y,hy⟩
  apply (subtype_specializes_iff s t).mp
  apply (f ∣_ V).isOpenEmbedding.isEmbedding.isInducing.specializes_iff.mp
  apply (subtype_specializes_iff _ _).mpr
  rwa [morphismRestrict_base_coe,morphismRestrict_base_coe]

theorem disjointAfterWall {s t : Stage U} {u : ℝ} (w : Wall s t u)
    {B' : Divisor t.X} {D E : Divisor s.X} {D' E' : Divisor t.X}
    (hD : SameTransform w.a w.b D D') (hE : SameTransform w.a w.b E E')
    (hs : Disjoint (support D) (support E))
    (hunitD : ∀ P ∈ D'.support, B' P = 1) (hunitE : ∀ Q ∈ E'.support, B' Q = 1)
    (hiso : ∀ y, Stratum B' (closure {y}) →
      IsoAt w.f.f (w.g.f y) ∧ IsoAt w.g.f (w.g.f y)) :
    Disjoint (support D') (support E') := by
  refine Set.disjoint_left.mpr (fun z hzD hzE => ?_)
  obtain ⟨P,hP,hzP⟩ := Set.mem_iUnion₂.mp hzD
  obtain ⟨Q,hQ,hzQ⟩ := Set.mem_iUnion₂.mp hzE
  obtain ⟨y,⟨hyP,hyQ⟩,hy⟩ := genericDoubleStratum (hunitD P hP) (hunitE Q hQ) ⟨z,hzP,hzQ⟩
  obtain ⟨hf,hg⟩ := hiso y hy
  obtain ⟨x,hx⟩ := Resolution.surjective w.f (w.g.f y)
  have h (R : Prime t.X) (hyR : y ∈ R.locus) :
      ∃ (T : Prime s.X) (J : Prime w.W), w.a.f J.val = T.val ∧
        w.b.f J.val = R.val ∧ x ∈ T.locus := by
    obtain ⟨J,hJ⟩ := (w.b.primeOver t.pair.1.2.1.1 R).exists
    have hj : w.f.f (w.a.f J.val) = w.g.f R.val := by
      change (w.a.f ≫ w.f.f) J.val = _
      rw [w.comm,Scheme.Hom.comp_apply,hJ]
    have hsp := (specializes_iff_mem_closure.mpr hyR).map w.g.f.continuous
    have hco : Order.coheight (w.a.f J.val) = 1 := by
      rw [← coheightOfIsoAt _ (w.a.f J.val) (hj.symm ▸ isoAtGenerizes w.f.f hsp hf),
        hj,coheightOfIsoAt _ R.val (isoAtGenerizes w.g.f hsp hg),R.property]
    let T : Prime s.X := ⟨_,hco⟩
    have hsp' : w.f.f T.val ⤳ w.f.f x := by rwa [← hj,← hx] at hsp
    exact ⟨T,J,rfl,hJ,(specializesOfIsoAt _ (hx.symm ▸ hf) hsp').mem_closure⟩
  obtain ⟨P₀,J,hJ,hJP,hxP⟩ := h P hyP
  obtain ⟨Q₀,F,hF,hFQ,hxQ⟩ := h Q hyQ
  have hnP : P₀ ∈ D.support := Finsupp.mem_support_iff.mpr
    ((hD J P₀ P hJ hJP) ▸ Finsupp.mem_support_iff.mp hP)
  have hnQ : Q₀ ∈ E.support := Finsupp.mem_support_iff.mpr
    ((hE F Q₀ Q hF hFQ) ▸ Finsupp.mem_support_iff.mp hQ)
  exact Set.disjoint_left.mp hs (Set.mem_iUnion₂.mpr ⟨P₀,hnP,hxP⟩)
    (Set.mem_iUnion₂.mpr ⟨Q₀,hnQ,hxQ⟩)

end BCHM.BPF
end
