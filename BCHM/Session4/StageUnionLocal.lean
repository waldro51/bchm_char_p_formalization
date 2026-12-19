module

public import BCHM.Session4.StageClosedUnionGenerated
public import BCHM.Session4.StageBranchLocalization
public import BCHM.Session4.LocalSemi
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Frobenius
open scoped Classical
universe u
namespace BCHM.BPF
open Scheme.IdealSheafData
variable {X Y T R : Scheme.{u}}
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem restrictBranch {f : T ⟶ Y} [IsProper f] {V : T.Opens} {U : Y.Opens}
    (h : V = f ⁻¹ᵁ U) :
    ∃ a : V.toScheme ⟶ U.toScheme, IsProper a ∧ IsPullback V.ι a f U.ι := by
  subst V
  exact ⟨f ∣_ U,inferInstance,(isPullback_morphismRestrict f U).flip⟩

theorem unionLocal {P : Line X} {Q : Line Y}
    [IsLocallyNoetherian X] [CompactSpace X] [IsLocallyNoetherian Y] [CompactSpace Y]
    {p n : ℕ} (hp : p.Prime) (hx : IsInCharacteristic X p) (hy : IsInCharacteristic Y p)
    (A B : Closeds X) {i : R ⟶ X} {g : R ⟶ Y} [IsReduced R] [IsProper i] [IsProper g]
    (hi : Set.range i = (B : Set X)) (hci : ConnectedOver i Set.univ)
    (hframe : (P.pull i).CommonFrame (Q.pull g)) (hc : ConnectedOver g (i ⁻¹' (A : Set X)))
    (V : X.Opens) (U : Y.Opens) (he : i ⁻¹ᵁ V = g ⁻¹ᵁ U)
    (hQ : (Q.pull U.ι).Extendible)
    (hn : 0 < n) (hgen : Generates P (vanishingIdeal A).subschemeι n
      ((vanishingIdeal A).subschemeι ⁻¹ᵁ V)) :
    ∃ m, 0 < m ∧ Generates P (vanishingIdeal (A ⊔ B)).subschemeι m
      ((vanishingIdeal (A ⊔ B)).subschemeι ⁻¹ᵁ V) := by
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have : AlgebraicGeometry.IsNoetherian Y := ⟨⟩
  have : IsLocallyNoetherian V.toScheme := LocallyOfFiniteType.isLocallyNoetherian V.ι
  have : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian U.ι
  have : CompactSpace V.toScheme := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  let A' : Closeds V.toScheme := ⟨V.ι ⁻¹' (A : Set X), A.isClosed.preimage V.ι.continuous⟩
  let B' : Closeds V.toScheme := ⟨V.ι ⁻¹' (B : Set X), B.isClosed.preimage V.ι.continuous⟩
  let I := vanishingIdeal A
  let I' := vanishingIdeal A'
  have hgen' : Generates (P.pull V.ι) I'.subschemeι n ⊤ := by
    rw [generatesPull]
    have hsub : Set.range (I'.subschemeι ≫ V.ι) ⊆ Set.range I.subschemeι := by
      rw [range_subschemeι_vanishingIdeal]
      rintro _ ⟨x,rfl⟩
      exact (range_subschemeι_vanishingIdeal A').le (Set.mem_range_self x)
    obtain ⟨f,hf⟩ := liftReduced I.subschemeι _ hsub
    rw [← hf]
    apply hgen.pullTopOfRange
    intro x
    change (f ≫ I.subschemeι) x ∈ V
    rw [hf]
    exact (I'.subschemeι x).property
  obtain ⟨v,hv,hv'⟩ := restrictBranch (f := g) he
  let j := i ∣_ V
  let t := (i ⁻¹ᵁ V).ι
  have hj : IsPullback t j i V.ι := (isPullback_morphismRestrict i V).flip
  have hci' : ConnectedOver j Set.univ := hci.baseChange hj
  have hc' : ConnectedOver v (j ⁻¹' (A' : Set V.toScheme)) := by
    have e : j ⁻¹' (A' : Set V.toScheme) = t ⁻¹' (i ⁻¹' (A : Set X)) := by
      ext z
      change (j ≫ V.ι) z ∈ A ↔ (t ≫ i) z ∈ A
      rw [hj.w]
    rw [e]
    exact hc.baseChange hv'
  have hr : Set.range j = (B' : Set V.toScheme) := by
    have h := Scheme.image_preimage_eq_of_isPullback hj (Set.univ : Set R)
    simp only [Set.preimage_univ,Set.image_univ,hi] at h
    exact h
  obtain ⟨C,E,hCE⟩ := hframe.square t hj.w hv'.w
  obtain ⟨m,hm,hz⟩ := PatchSection.closedUnionGenerated hp (PatchSection.subChar hx V.ι)
    (PatchSection.subChar hy U.ι) A' B' hr hci' hQ C E hCE hc' hn hgen'
  let J := vanishingIdeal (A ⊔ B)
  let J' := vanishingIdeal (A' ⊔ B')
  let W := J.subschemeι ⁻¹ᵁ V
  let b := J.subschemeι ∣_ V
  have hsub : Set.range b ⊆ Set.range J'.subschemeι := by
    rw [range_subschemeι_vanishingIdeal]
    rintro _ ⟨x,rfl⟩
    change V.ι (b x) ∈ A ⊔ B
    rw [← Scheme.Hom.comp_apply,morphismRestrict_ι]
    exact (range_subschemeι_vanishingIdeal (A ⊔ B)).le (Set.mem_range_self _)
  obtain ⟨l,hl⟩ := liftReduced J'.subschemeι b hsub
  refine ⟨m,hm,Generates.ofOpen W.ι W.range_ι ?_⟩
  rw [generatesPull] at hz
  have hg := hz.pullTopOfRange l (fun _ => trivial)
  rw [← Category.assoc,hl,morphismRestrict_ι] at hg
  exact hg

end BCHM.BPF
end
