module

public import BCHM.Session4.NormalDescent
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Topology.Clopen
import StacksFrontier.AlgebraicGeometry.Properties.NormalCoproduct
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme

/-! Normal descent is local on the base. The exponent can be chosen
uniformly over one quasi-compact open. A quasi-compact base gives one
exponent for all affine opens. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF

variable {S T B Z : Scheme.{u}} {k : Type u} [Field k]

/-- Each point of a locally Noetherian normal scheme lies on an
integral normal component which is both open and closed. -/
private theorem integralComponent [IsLocallyNoetherian S] (hn : IsNormal S) (x : S) :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (_ : IsNormal Z) (j : Z ⟶ S),
      IsOpenImmersion j ∧ IsClosed (Set.range j) ∧ ∃ z, j z = x := by
  obtain ⟨I,Y,hN,hI,⟨e⟩⟩ := (isNormal_iff_exists_iso_coproduct_integral_normal S).mp hn
  let E := (sigmaMk Y).trans (Scheme.homeoOfIso e.symm)
  obtain ⟨⟨i,z⟩,hz⟩ := E.surjective x
  let j := Sigma.ι Y i ≫ e.inv
  have he (y : Y i) : E ⟨i,y⟩ = j y := by
    change e.inv (sigmaMk Y ⟨i,y⟩) = e.inv (Sigma.ι Y i y)
    rw [sigmaMk_mk]
  refine ⟨Y i,hI i,hN i,j,by dsimp [j]; infer_instance,?_,z,(he z).symm.trans hz⟩
  have he' : (j : Y i → S) = E ∘ (@Sigma.mk I (fun k => ↥(Y k)) i) := funext fun y => (he y).symm
  rw [he',Set.range_comp]
  exact E.isClosedMap _ isClosed_range_sigmaMk

set_option backward.isDefEq.respectTransparency false in
/-- Extension by zero across the complement of an open and closed
immersion, with formulas for the germs on both pieces. -/
private theorem extendClopen (j : Z ⟶ S) [IsOpenImmersion j]
    (hc : IsClosed (Set.range j)) (V : S.Opens) (s : Γ(Z,j ⁻¹ᵁ V)) :
    ∃ t : Γ(S,V), (∀ z : Z, ∀ hz : j z ∈ V,
      j.stalkMap z (S.presheaf.germ V (j z) hz t) =
        Z.presheaf.germ (j ⁻¹ᵁ V) z hz s) ∧
      ∀ y : S, ∀ hy : y ∈ V, y ∉ Set.range j → S.presheaf.germ V y hy t = 0 := by
  let C : S.Opens := ⟨(Set.range j)ᶜ,hc.isOpen_compl⟩
  let U := V ⊓ j.opensRange
  let W := V ⊓ C
  have hi : j ⁻¹ᵁ U ≤ j ⁻¹ᵁ V := j.preimage_mono inf_le_left
  have : IsIso (j.app U) := j.isIso_app _ (fun _ h => h.2)
  obtain ⟨t,ht⟩ := (ConcreteCategory.bijective_of_isIso (j.app U)).2
    (Z.presheaf.map (homOfLE hi).op s)
  let A : Bool → S.Opens
    | true => U
    | false => W
  let a : ∀ i, Γ(S,A i)
    | true => t
    | false => 0
  have hle (i : Bool) : A i ≤ V := by cases i <;> exact inf_le_left
  have hcov : V ≤ iSup A := by
    intro y hy
    apply Opens.mem_iSup.mpr
    by_cases h : y ∈ Set.range j
    · exact ⟨true,hy,h⟩
    · exact ⟨false,hy,h⟩
  have hcompat : TopCat.Presheaf.IsCompatible S.presheaf A a := by
    intro i l
    apply TopCat.Presheaf.section_ext S.sheaf
    intro y hy
    change S.presheaf.germ (A i ⊓ A l) y hy
        (S.presheaf.map (Opens.infLELeft _ _).op (a i)) =
      S.presheaf.germ (A i ⊓ A l) y hy
        (S.presheaf.map (Opens.infLERight _ _).op (a l))
    erw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    cases i <;> cases l
    · rfl
    · exact (hy.1.2 hy.2.2).elim
    · exact (hy.2.2 hy.1.2).elim
    · rfl
  obtain ⟨r,hr,_⟩ := S.sheaf.existsUnique_gluing' A V (fun i => homOfLE (hle i)) hcov a hcompat
  have hg (i : Bool) (y : S) (hy : y ∈ A i) :
      S.presheaf.germ V y (hle i hy) r = S.presheaf.germ (A i) y hy (a i) := by
    have hres : S.presheaf.map (homOfLE (hle i)).op r = a i := hr i
    have h := congrArg (S.presheaf.germ (A i) y hy) hres
    rwa [TopCat.Presheaf.germ_res_apply] at h
  refine ⟨r,fun z hz => ?_,fun y hy h => ?_⟩
  · have he : S.presheaf.germ V (j z) hz r = S.presheaf.germ U (j z) ⟨hz,⟨z,rfl⟩⟩ t :=
      hg true (j z) ⟨hz,⟨z,rfl⟩⟩
    erw [he,Scheme.Hom.germ_stalkMap_apply,ht,TopCat.Presheaf.germ_res_apply]
  · exact (hg false y ⟨hy,h⟩).trans (map_zero _)

set_option backward.isDefEq.respectTransparency false in
private theorem generatorPull (L : Line S) (j : Z ⟶ S) (m : ℕ) (V : Z.Opens) (x : Z)
    (h : (L.pull j).generator (𝟙 Z) m V x) : L.generator j m V x := by
  obtain ⟨s,hs,i,hi,hu⟩ := h
  refine ⟨s,fun a b y hy ha hb => ?_,i,hi,hu⟩
  have he := hs a b y hy ha hb
  erw [Scheme.Hom.stalkMap_id] at he
  erw [Scheme.Hom.germ_stalkMap_apply j _ y]
  exact he

set_option backward.isDefEq.respectTransparency false in
private theorem generatorExtend (P : Line S) (j : Z ⟶ S) [IsOpenImmersion j]
    (hc : IsClosed (Set.range j)) (O : S.Opens) (z : Z) {m : ℕ}
    (h : (P.pull j).generator (𝟙 Z) m (j ⁻¹ᵁ O) z) :
    P.generator (𝟙 S) m O (j z) := by
  obtain ⟨s,hs,i,hi,hu⟩ := generatorPull P j m _ z h
  let V (l : P.I) := O ⊓ P.V l
  choose t ht hz using fun l => extendClopen j hc (V l) (s l)
  refine ⟨t,fun a b y hy ha hb => ?_,i,hi,?_⟩
  · change S.presheaf.germ (V a) y ⟨hy,ha⟩ (t a) =
      (𝟙 S : S ⟶ S).stalkMap y (S.presheaf.germ (P.V a ⊓ P.V b) y ⟨ha,hb⟩ (P.u a b).val)^m *
        S.presheaf.germ (V b) y ⟨hy,hb⟩ (t b)
    by_cases h : y ∈ Set.range j
    · obtain ⟨w,rfl⟩ := h
      apply (ConcreteCategory.bijective_of_isIso (j.stalkMap w)).1
      erw [Scheme.Hom.stalkMap_id, map_mul, map_pow, ht a, ht b]
      exact hs a b w hy ha hb
    · rw [hz a y _ h,hz b y _ h,mul_zero]
  · change IsUnit (S.presheaf.germ (V i) (j z) hi (t i))
    apply (isUnit_map_iff (j.stalkMap z).hom _).mp
    change IsUnit (j.stalkMap z (S.presheaf.germ (V i) (j z) hi (t i)))
    rw [ht]
    exact hu

/-- On a compact normal scheme, separate powers on the integral
components suffice for a single globally generated power. -/
theorem normalGeneratorsOfComponents [IsLocallyNoetherian S] [CompactSpace S]
    (hn : IsNormal S) (L : Line S)
    (h : ∀ (Z : Scheme.{u}) [IsIntegral Z] [IsNormal Z] (j : Z ⟶ S) [IsOpenImmersion j],
      IsClosed (Set.range j) → ∃ m : ℕ, 0 < m ∧ Generates (L.pull j) (𝟙 Z) m ⊤) :
    ∃ m : ℕ, 0 < m ∧ Generates L (𝟙 S) m ⊤ := by
  refine uniformGenerators L ⊤ isCompact_univ ?_
  intro x _
  obtain ⟨Z,hI,hN,j,hj,hc,z,rfl⟩ := integralComponent hn x
  obtain ⟨m,hm,hg⟩ := h Z j hc
  exact ⟨m,hm,generatorExtend L j hc ⊤ z (hg z trivial)⟩

/-- Restrict a proper surjection onto an integral scheme to the reduced
closure of a lift of the generic point. Descent on this closure suffices
to produce one generating section at each point of the target. -/
private theorem integralTarget [IsIntegral Z] (i : T ⟶ Z) [IsProper i]
    (hs : Function.Surjective i) (hn : IsNormal Z) (P : Line Z) (O : Z.Opens)
    {n : ℕ} (hn' : 0 < n) (h : Generates P i n (i ⁻¹ᵁ O)) :
    ∀ y : Z, y ∈ O → ∃ m : ℕ, 0 < m ∧ P.generator (𝟙 Z) m O y := by
  obtain ⟨x,hx⟩ := hs (genericPoint Z)
  let C : Closeds T := ⟨closure {x},isClosed_closure⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  let j := I.subschemeι
  have hj : Set.range j = closure {x} :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal C
  have : IrreducibleSpace I.subscheme :=
    Scheme.IdealSheafData.irreducibleSpace_subscheme _ _
      (hj.symm ▸ isIrreducible_singleton.closure)
  have : IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have sur : Function.Surjective (j ≫ i) := by
    obtain ⟨z,hz⟩ : x ∈ Set.range j := by rw [hj]; exact subset_closure rfl
    have hη : genericPoint Z ∈ Set.range (j ≫ i) := ⟨z,by rw [Scheme.Hom.comp_apply,hz,hx]⟩
    exact fun y => (genericPoint_specializes y).mem_closed (j ≫ i).isClosedMap.isClosed_range hη
  exact NormalCoefficients.generator sur hn P O hn' (h.pullOpen j)

/-- On a quasi-compact open of a normal locally Noetherian scheme,
generation descends through an arbitrary proper surjection after taking
a power. The source may be reducible or nonreduced. -/
theorem normalDescentOnOpen [IsLocallyNoetherian S]
    (g : T ⟶ S) (hg : IsProper g) (hs : Function.Surjective g) (hn : IsNormal S)
    (P : Line S) (O : S.Opens) (ho : IsCompact (O : Set S))
    {n : ℕ} (hn' : 0 < n) (h : Generates P g n (g ⁻¹ᵁ O)) :
    ∃ m : ℕ, 0 < m ∧ Generates P (𝟙 S) m O := by
  refine uniformGenerators P O ho ?_
  intro x hx
  obtain ⟨Z,hI,hN,j,hj,hc,z,rfl⟩ := integralComponent hn x
  have : Surjective g := ⟨hs⟩
  let u := pullback.snd g j
  have h' : Generates (P.pull j) u n (u ⁻¹ᵁ (j ⁻¹ᵁ O)) := by
    rw [generatesPull]
    change Generates P (pullback.snd g j ≫ j) n ((pullback.snd g j ≫ j) ⁻¹ᵁ O)
    rw [← pullback.condition]
    exact h.pullOpen (pullback.fst g j)
  obtain ⟨m,hm,hgen⟩ := integralTarget u u.surjective hN (P.pull j) (j ⁻¹ᵁ O) hn' h' z hx
  exact ⟨m,hm,generatorExtend P j hc O z hgen⟩

/-- Relative normal descent over each affine open. No compactness
assumption on the full base is used here. -/
theorem normalDescentAffine
    (b : B ⟶ Spec (CommRingCat.of k)) (hb : LocallyOfFiniteType b)
    (π : S ⟶ B) (hπ : IsProper π) (g : T ⟶ S) (hg : IsProper g)
    (hs : Function.Surjective g) (hn : IsNormal S)
    (L : Line S) (h : SemiPull π L g) (A : B.affineOpens) :
    ∃ m : ℕ, 0 < m ∧ Generates L (𝟙 S) m (π ⁻¹ᵁ A.1) := by
  have := LocallyOfFiniteType.isLocallyNoetherian b
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨n,hn',hgen⟩ := h
  exact normalDescentOnOpen g hg hs hn L _ (π.isCompact_preimage A.2.isCompact) hn' (hgen A)

/-- Proper normal descent with a single exponent over a quasi-compact
base. This holds over arbitrary fields and in all characteristics. -/
theorem normalDescentCompact
    (b : B ⟶ Spec (CommRingCat.of k)) (hb : LocallyOfFiniteType b) (hc : CompactSpace B)
    (π : S ⟶ B) (hπ : IsProper π) (g : T ⟶ S) (hg : IsProper g)
    (hs : Function.Surjective g) (hn : IsNormal S)
    (L : Line S) (h : SemiPull π L g) : SemiPull π L (𝟙 S) := by
  have := LocallyOfFiniteType.isLocallyNoetherian b
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have : AlgebraicGeometry.IsNoetherian S := ⟨⟩
  refine semiPullOfAffinePowers π (fun A => ?_)
  rw [Category.id_comp]
  exact normalDescentAffine b hb π hπ g hg hs hn L h A

end BCHM.BPF
end
