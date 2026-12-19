module

public import BCHM.Session5.SpreadAcross
public import BCHM.Session5.SpreadIrreducible
public import BCHM.Applications
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.DenseFlatLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! A flat open of numerically trivial fibres. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Spread
open NV Session1
variable {k : Type u} [Field k] [IsAlgClosed k] [Uncountable k] {X : Variety k}

theorem initial (hn : IsNormal X.S) (G : Graph X)
    (hv : VeryGeneral G.Y fun y => IsIrreducible (G.q ⁻¹' {y})) :
    ∃ V : G.Y.S.Opens, genericPoint G.Y.S ∈ V ∧ G.Good 0 V := by
  obtain ⟨W,a,hw,_⟩ := Resolution.normalization G.Γ
  have hq : ProjectiveOver (a.f ≫ G.q) :=
    ⟨IsProjectiveMorphism.comp a.projective.1 G.proj.1,
      by rw [Category.assoc,G.proj.2,a.projective.2]⟩
  obtain ⟨B,p,g,hp,hg,hfin,he⟩ := Applications.projectiveStein _ hq hw
  obtain ⟨O,ho,_,hi⟩ := Applications.spreadIrreducible _ hp hw
  obtain ⟨U,hu,hir⟩ := spread G.proj hg a p he.symm O ho (irreducibleOverOpen p O hi) hv
  have := isProper_of_isProjectiveMorphism _ G.proj.1
  obtain ⟨V,hV,hflat,_⟩ := exists_dense_open_flat_finitePresentation_structureSheaf G.q
  rw [Scheme.Hom.resLE_eq_morphismRestrict] at hflat
  have hη : genericPoint G.Y.S ∈ U ⊓ V :=
    ⟨hu,(genericPoint_specializes hV.nonempty.choose).mem_open V.isOpen hV.nonempty.choose_spec⟩
  exact ⟨_,hη,⟨_,hη⟩,flatSmall hflat inf_le_right,
    fun y hy _ => ⟨hir y hy.1,fun C _ => degree_zero hn C⟩⟩

theorem good (hn : IsNormal X.S) (L : Divisor X) (hl : AbsNef L) (G : Graph X)
    (h : VeryGeneral G.Y (fun y => ∃ (F : NormalizedFibre G.q y) (N : Divisor F.F),
      Restricts (F.a.f ≫ F.i ≫ G.p.f) L N ∧ AbsTrivial N))
    (slice : ∀ (R : Variety k), IsNormal R.S → IsHProjective R.toSpec →
      ∀ {n : ℕ} (I : IntersectionForm R (n+2)) {H F D : Divisor R},
      RCartier H → RCartier F → RCartier D →
      (∀ C : Curve R, Set.range C.f ⊆ support F → degree C D = 0) → I.pair H F D = 0) :
    ∃ V : G.Y.S.Opens, G.Good L V := by
  have hir : VeryGeneral G.Y fun y => IsIrreducible (G.q ⁻¹' {y}) := by
    apply h.imp
    rintro y ⟨F,_⟩
    rw [← F.image,← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ F.i.continuous.continuousOn
  obtain ⟨V,hV,hg⟩ := initial hn G hir
  obtain ⟨S,hs,h⟩ := h
  obtain ⟨x,hx,hc,ho⟩ := avoidClosed S hs V ⟨_,hV⟩
  obtain ⟨F,N,hr,ht⟩ := h x hc ho
  have hk : (F.a.f ≫ F.i ≫ G.p.f) ≫ X.toSpec = F.F.toSpec := by
    rw [Category.assoc,Category.assoc,G.p.projective.2,F.overK,F.a.projective.2]
  have he : Set.range (F.a.f ≫ F.i ≫ G.p.f) = G.fibre x := by
    rw [← Category.assoc,Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,
      normalizedFibreRange]
    rfl
  have hz (C : Curve X) (hC : Set.range C.f ⊆ G.fibre x) : degree C L = 0 :=
    trivialOnImage hn F.normal F.proper hk hl.1 hr ht C (he.symm ▸ hC)
  exact ⟨V,hg.1,hg.2.1,fun y hy hyc =>
    ⟨(hg.2.2 y hy hyc).1,across hn G hl hg hc hyc hx hy hz slice⟩⟩

end BCHM.NR.Spread
end
