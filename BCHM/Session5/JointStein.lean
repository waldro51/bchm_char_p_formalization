module

public import BCHM.Session5.GlobalFrames
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceCharts.AffineOverBase
public import BCHM.Applications
public import BCHM.Session2.ResolutionGraph
public import BCHM.Session5.TwistDescent
public import BCHM.Session1.FrameRelations
public import BCHM.Session5.CanonicalTarget
import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Morphism
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import BCHM.Session5.DesPullback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A finite family of nonzero generating sections yields a map to projective
space over the base. Compute its coordinate opens on the source. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjectiveSpaceCharts
open scoped Classical
universe u
namespace BCHM.Session5.GlobalFrame
variable {k : Type u} [Field k] {X U : Variety k} {D : Divisor X}

theorem ratioSection (hx : IsNormal X.S) (s t : GlobalFrame D) :
    ∃ u : Γ(X.S,s.nv), X.S.germToFunctionField _ u = t.f / s.f := by
  apply ExistsUnique.exists
  refine regularInCodimensionOne hx _ _ (fun P hp => ?_)
  rw [ord,Scheme.ord_div _ t.ne s.ne]
  have ht := t.nn P
  have he := s.eq P hp
  unfold ord at ht he
  exact_mod_cast (show (0 : ℝ) ≤ (Scheme.ord t.f P.val : ℝ) - Scheme.ord s.f P.val from
    by linarith)

theorem basicRatio (hx : IsNormal X.S) (s t : GlobalFrame D) {u : Γ(X.S,s.nv)}
    (hu : X.S.germToFunctionField _ u = t.f / s.f) :
    X.S.basicOpen u = s.nv ⊓ t.nv := by
  ext x
  constructor
  · intro h
    refine ⟨X.S.basicOpen_le u h,t.ne,X.S.basicOpen u,h,fun P hp => ?_⟩
    have hz := Scheme.ord_eq_zero_of_mem_basicOpen ⟨P.val,X.S.basicOpen_le u hp⟩ hp
    change Scheme.ord (X.S.germToFunctionField _ u) P.val = 0 at hz
    rw [hu, Scheme.ord_div _ t.ne s.ne, sub_eq_zero] at hz
    rw [Nat.cast_one,one_mul,ord,hz]
    exact s.eq P (X.S.basicOpen_le u hp)
  · rintro ⟨hs,ht⟩
    obtain ⟨v,hv,he⟩ := Session1.germ_unit_of_order_zero hx
      (V := s.nv ⊓ t.nv) ⟨hs,ht⟩ (t.f/s.f) (div_ne_zero t.ne s.ne)
      (fun P hp => by
        rw [ord,Scheme.ord_div _ t.ne s.ne,sub_eq_zero]
        exact_mod_cast add_right_cancel ((t.eq P hp.2).trans (s.eq P hp.1).symm))
    have he' := (FaithfulSMul.algebraMap_injective (X.S.presheaf.stalk x) X.S.functionField)
      ((X.S.algebraMap_germ_eq_germToFunctionField hs u).trans (hu.trans he.symm))
    exact ⟨hs,he'.symm ▸ hv⟩

open Stacks.ProjectiveFromSections Stacks.SectionsToProjectiveSpace

theorem resGerm {V W : X.S.Opens} (h : V ≤ W) [Nonempty V] [Nonempty W]
    (u : Γ(X.S,W)) :
    X.S.germToFunctionField V (resO h u) = X.S.germToFunctionField W u :=
  TopCat.Presheaf.germ_res_apply _ (homOfLE h) _ _ u

theorem basicRatioOn (hx : IsNormal X.S) (s t : GlobalFrame D) {V : X.S.Opens}
    [Nonempty V] (hV : V ≤ s.nv) {u : Γ(X.S,V)}
    (hu : X.S.germToFunctionField _ u = t.f / s.f) :
    X.S.basicOpen u = V ⊓ t.nv := by
  obtain ⟨v,hv⟩ := ratioSection hx s t
  have he : u = X.S.presheaf.map (homOfLE hV).op v :=
    X.S.germToFunctionField_injective V (hu.trans (hv.symm.trans (resGerm hV v).symm))
  rw [he,Scheme.basicOpen_res,s.basicRatio hx t hv,← inf_assoc,inf_eq_left.mpr hV]

variable {n : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra

theorem projectiveFamily (hx : IsNormal X.S) (π : X.S ⟶ U.S)
    (s : Fin (n+1) → GlobalFrame D) (hc : ∀ x : X.S, ∃ i, x ∈ (s i).nv) :
    ∃ h : X.S ⟶ projectiveSpaceOver n U.S, h ≫ (projectiveSpaceOver n U.S ↘ U.S) = π ∧
      ∀ i, h ⁻¹ᵁ coordChart n U.S i = (s i).nv := by
  let W := fun i => (s i).nv
  choose u hu using fun i j => ratioSection hx (s i) (s j)
  have hu' (i j) : X.S.germToFunctionField (W i) (u i j) = (s j).f / (s i).f := hu i j
  have h1 (i) : u i i = 1 := by
    apply X.S.germToFunctionField_injective _
    rw [hu,map_one,div_self (s i).ne]
  let v (i j) := (W i).topIso.inv (u i j)
  have hv (i) : Ideal.span (Set.range (v i)) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨i,by unfold v; rw [h1,map_one]⟩
  have hagree (i j) : ∃ a : Γ((W i ⊓ W j : X.S.Opens).toScheme,⊤)ˣ, ∀ l,
      resOfLE (inf_le_left : W i ⊓ W j ≤ W i) (v i l) =
        a.val * resOfLE (inf_le_right : W i ⊓ W j ≤ W j) (v j l) := by
    have : Nonempty (W i ⊓ W j : X.S.Opens) := ⟨⟨_,(s i).live,(s j).live⟩⟩
    let a := resOfLE (inf_le_left : W i ⊓ W j ≤ W i) (v i j)
    let b := resOfLE (inf_le_right : W i ⊓ W j ≤ W j) (v j i)
    have h (l) : resOfLE (inf_le_left : W i ⊓ W j ≤ W i) (v i l) =
        a * resOfLE (inf_le_right : W i ⊓ W j ≤ W j) (v j l) := by
      simp only [resOfLE,a,v,homOfLE_appTop_topIso_inv,← map_mul]
      apply congrArg
      apply X.S.germToFunctionField_injective _
      rw [map_mul,resGerm,resGerm,resGerm,hu',hu',hu',mul_comm,div_mul_div_cancel₀ (s j).ne]
    have hab : a*b = 1 := by
      rw [show a*b = _ from (h i).symm]
      simp [resOfLE,v,h1]
    exact ⟨⟨a,b,hab,(mul_comm _ _).trans hab⟩,h⟩
  have hcov : IsOpenCover W := top_unique fun x _ => Opens.mem_iSup.mpr (hc x)
  obtain ⟨f,hf⟩ := exists_hom_of_cover Stacks.ProjGlobalSectionsAppTop.hasPullbackNaturality
    Stacks.ProjGlobalSectionsAppTop.hasUnitInvariance W hcov v hv hagree
  refine ⟨Stacks.AmpleProjectiveImmersion.liftOver π f,
    Stacks.AmpleProjectiveImmersion.liftOver_fst _ _,fun j => ?_⟩
  unfold coordChart chart
  rw [← Scheme.Hom.comp_preimage, Stacks.AmpleProjectiveImmersion.liftOver_snd]
  let B : (projectiveSpaceAtUniverse.{u} n).Opens := standardOpen n (MvPolynomial.X j)
  have hh (i) : W i ⊓ (f ⁻¹ᵁ B) = W i ⊓ W j := by
    have h₁ : (W i).ι ''ᵁ ((W i).ι ⁻¹ᵁ (f ⁻¹ᵁ B)) = W i ⊓ (f ⁻¹ᵁ B) := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    rw [← h₁,← Scheme.Hom.comp_preimage,hf]
    exact (congrArg (fun A => (W i).ι ''ᵁ A)
        (Stacks.SectionsToProjectiveSpace.preimage_basicOpen (v i) (hv i) j)).trans
      ((Scheme.Opens.ι_image_basicOpen_topIso_inv (W i) (u i j)).trans
        (basicRatio hx (s i) (s j) (hu i j)))
  apply Opens.ext
  ext x
  obtain ⟨i,hi⟩ := hc x
  exact ⟨fun h => (show x ∈ W i ⊓ W j from (hh i) ▸ (show x ∈ W i ⊓ f ⁻¹ᵁ B from ⟨hi,h⟩)).2,
    fun h => (show x ∈ W i ⊓ f ⁻¹ᵁ B from (hh i).symm ▸ (show x ∈ W i ⊓ W j from ⟨hi,h⟩)).2⟩

end BCHM.Session5.GlobalFrame

end

/-! The Stein target of a finite system has affine charts over the base
with prescribed inverse images. Use the integral image as the intermediate
target so this also works over a nonnormal base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open Stacks.AlgebraicGeometry.ProjectiveSpaceCharts
open scoped Classical
universe u
namespace BCHM.Session5
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S} {n : ℕ}

private theorem integralImage {A B : Scheme.{u}} [AlgebraicGeometry.IsIntegral A]
    (i : A ⟶ B) [QuasiCompact i] : AlgebraicGeometry.IsIntegral i.image := by
  have : IrreducibleSpace i.image := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set i.image)
    rw [← i.toImage.denseRange.closure_range]
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ A).image i.toImage
        i.toImage.continuous.continuousOn).closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem frameStein (hπ : ProjectiveOver π) (hx : IsNormal X.S) {D : Divisor X}
    (s : Fin (n+1) → GlobalFrame D) (hc : ∀ x : X.S, ∃ i, x ∈ (s i).nv) :
    ∃ (Z : Variety k) (g : X.S ⟶ Z.S) (q : Z.S ⟶ U.S) (V : Fin (n+1) → Z.S.Opens),
      Contraction g ∧ ProjectiveOver q ∧ g ≫ q = π ∧
      (∀ i, g ⁻¹ᵁ V i = (s i).nv) ∧
      ∀ i, ∀ O : U.S.affineOpens, IsAffineOpen (V i ⊓ q ⁻¹ᵁ O.val) := by
  obtain ⟨f,hf,he⟩ := GlobalFrame.projectiveFamily hx π s hc
  let p := (projectiveSpaceOver n U.S ↘ U.S)
  have hp : IsProper p := isProper_projectiveSpaceOver n U.S
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have hf' : IsProjectiveMorphism f := IsProjectiveMorphism.of_comp f p
    (by change IsProjectiveMorphism (f ≫ (projectiveSpaceOver n U.S ↘ U.S)); rw [hf]; exact hπ.1)
  have := isProper_of_isProjectiveMorphism f hf'
  have := integralImage f
  let j := f.imageι ≫ p
  have hj : IsProjectiveMorphism j := ⟨n,f.imageι,inferInstance,rfl⟩
  have := isProper_of_isProjectiveMorphism j hj
  have := LocallyOfFiniteType.isLocallyNoetherian j
  let T : Variety k := ⟨f.image,j ≫ U.toSpec,Resolution.quasiProjective_comp (X := U) j hj⟩
  have hcomp : f.toImage ≫ j = π := by
    unfold j
    rw [← Category.assoc,Scheme.Hom.toImage_imageι]
    exact hf
  have ht : ProjectiveOver (X := X) (U := T) f.toImage :=
    ⟨IsProjectiveMorphism.of_comp f.toImage j (by rw [hcomp]; exact hπ.1),
      by change f.toImage ≫ j ≫ U.toSpec = X.toSpec; rw [← Category.assoc,hcomp,hπ.2]⟩
  obtain ⟨Z,g,b,hg,hb,hfin,h⟩ := Applications.projectiveStein _ ht hx
  refine ⟨Z,g,b ≫ j,fun i => b ⁻¹ᵁ f.imageι ⁻¹ᵁ coordChart n U.S i,hg,
    ⟨IsProjectiveMorphism.comp hb.1 hj,by rw [Category.assoc]; exact hb.2⟩,
    by rw [← Category.assoc,h,hcomp],fun i => ?_,fun i O => ?_⟩
  · rw [← Scheme.Hom.comp_preimage,h,← Scheme.Hom.comp_preimage,
      Scheme.Hom.toImage_imageι,he]
  · let W := coordChart n U.S i
    have hW : IsAffineHom (W.ι ≫ p) := isAffineHom_coordChart_structureMorphism n U.S i
    have ha : IsAffineOpen (W ⊓ p ⁻¹ᵁ O.val) := by
      have H := (O.property.preimage (W.ι ≫ p)).image_of_isOpenImmersion W.ι
      rwa [Scheme.Hom.comp_preimage,Scheme.Hom.image_preimage_eq_opensRange_inf,
        Scheme.Opens.opensRange_ι] at H
    exact (ha.preimage f.imageι).preimage b

end BCHM.Session5

end

/-!
For a single factor of a product of sections, the ratios are regular on
the inverse images of the Stein charts. Descend these functions to the
target, then form the divisor of a rational frame there.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session5
variable {k : Type u} [Field k] {X Z : Variety k} {g : X.S ⟶ Z.S}
variable {D : Divisor X}

theorem restrictGenericSection (g : X.S ⟶ Z.S) (V : Z.S.Opens)
    [Nonempty V] [Nonempty (g ⁻¹ᵁ V)] (s : Γ(Z.S,V)) :
    RestrictsFunction g (Z.S.germToFunctionField V s)
      (X.S.germToFunctionField _ (g.app V s)) := by
  have h : genericPoint X.S ∈ g ⁻¹ᵁ V :=
    ((genericPoint_spec X.S).mem_open_set_iff (g ⁻¹ᵁ V).isOpen).mpr (by simpa using
      (inferInstance : Nonempty (g ⁻¹ᵁ V)))
  exact ⟨Z.S.presheaf.germ V _ h s,Z.S.algebraMap_germ_eq_germToFunctionField h s,
    g.germ_stalkMap_apply V _ h s⟩

private theorem frameRatioDown (hx : IsNormal X.S) (hg : Contraction g)
    (s t : GlobalFrame D) (V : Z.S.Opens) [Nonempty (g ⁻¹ᵁ V)]
    (hs : g ⁻¹ᵁ V ≤ s.nv) :
    ∃ u : Γ(Z.S,V), X.S.germToFunctionField _ (g.app V u) = t.f / s.f := by
  obtain ⟨v,hv⟩ := s.ratioSection hx t
  have := hg.2.2.2 V
  obtain ⟨u,hu⟩ := (ConcreteCategory.bijective_of_isIso (g.app V)).2
    (X.S.presheaf.map (homOfLE hs).op v)
  exact ⟨u,by rw [hu]; exact (GlobalFrame.resGerm hs v).trans hv⟩

private theorem frameEquation {L : Divisor Z} {t : Z.F} {V : Z.S.Opens}
    (h : EquationOn L V t) (hη : genericPoint Z.S ∈ V)
    (hn : ∀ P : Prime Z, 0 ≤ (ord P t⁻¹ : ℝ) + L P) :
    ∃ s : GlobalFrame L, s.f = t⁻¹ ∧ V ≤ s.nv := by
  have hf (x : Z.S) (hx : x ∈ V) : GeneratesAt L 1 t⁻¹ x := by
    refine ⟨inv_ne_zero h.1,V,hx,fun P hp => ?_⟩
    simp [h.2 P hp,ord]
  exact ⟨⟨_,inv_ne_zero h.1,hn,hf _ hη⟩,rfl,fun _ hx => hf _ hx⟩

theorem descendFrame {n : ℕ} (hx : IsNormal X.S) (hg : Contraction g)
    (V : Fin (n+1) → Z.S.Opens) (hc : ∀ z : Z.S, ∃ i, z ∈ V i)
    (hη : ∀ i, g (genericPoint X.S) ∈ V i) (s : Fin (n+1) → GlobalFrame D)
    (hs : ∀ i, g ⁻¹ᵁ V i ≤ (s i).nv) :
    ∃ (L : Divisor Z) (r : Fin (n+1) → GlobalFrame L),
      RestrictsCartier g L D ∧ ∀ i, g ⁻¹ᵁ (r i).nv = (s i).nv := by
  have hn (i) : Nonempty (V i) := ⟨⟨_,hη i⟩⟩
  have hn' (i) : Nonempty (g ⁻¹ᵁ V i) := ⟨⟨_,hη i⟩⟩
  choose u hu using fun i j => frameRatioDown hx hg (s i) (s j) (V i) (hs i)
  let a (i j) := Z.S.germToFunctionField _ (u i j)
  have hr (i j) : RestrictsFunction g (a i j) ((s j).f/(s i).f) :=
    (hu i j) ▸ restrictGenericSection g (V i) (u i j)
  obtain ⟨φ,hφ,_⟩ := NV.inducedFieldMap hg.2.2.1
  have he (i j) := hφ _ _ (hr i j)
  have h0 (i j) : a i j ≠ 0 := by
    apply (map_ne_zero_iff _ φ.injective).mp
    rw [he]
    exact div_ne_zero (s j).ne (s i).ne
  let d (i) := a i 0
  have hratio (i j) : d i / d j = a i j := by
    apply φ.injective
    rw [map_div₀,show φ (d i) = _ from he i 0,show φ (d j) = _ from he j 0,he,
      div_div_div_cancel_left₀ _ _ (s 0).ne]
  have hpos (i j) (P : Prime Z) (hp : P.val ∈ V i) : 0 ≤ ord P (d i/d j) := by
    rw [hratio]
    have hne : u i j ≠ 0 := fun h => h0 i j (by simp [a,h])
    exact Scheme.ord_algebraMap_section_nonneg ⟨P.val,hp⟩ hne
  have hzero (P : Prime Z) (i j) (hi : P.val ∈ V i) (hj : P.val ∈ V j) :
      ord P (d i / d j) = 0 := by
    have h := hpos j i P hj
    rw [← inv_div,ord,Scheme.ord_inv,neg_nonneg] at h
    exact le_antisymm h (hpos i j P hi)
  obtain ⟨L,hL,hv⟩ := divisorOfEquations V d hc (fun i => h0 i 0) hzero
  have hnn (i) (P : Prime Z) : 0 ≤ (ord P (d i)⁻¹ : ℝ) + L P := by
    obtain ⟨j,hj⟩ := hc P.val
    have h := hpos j i P hj
    rw [ord,Scheme.ord_div _ (h0 _ _) (h0 _ _)] at h
    rw [(hv j).2 P hj,ord,ord,Scheme.ord_inv,Int.cast_neg,add_comm,← sub_eq_add_neg]
    exact_mod_cast h
  choose r hr' hr'' using fun i => frameEquation (hv i)
    (((genericPoint_spec Z.S).specializes trivial).mem_open (V i).isOpen (hη i)) (hnn i)
  have hd : Cartier D := by
    intro x
    obtain ⟨i,hi⟩ := hc (g x)
    refine ⟨_,(s i).f⁻¹,hs i hi,inv_ne_zero (s i).ne,fun P h => ?_⟩
    rw [ord,Scheme.ord_inv,Int.cast_neg]
    exact eq_neg_of_add_eq_zero_right ((s i).eq P h)
  refine ⟨L,r,⟨hL,hd,d 0,(s 0).f⁻¹,⟨_,hη 0,hv 0⟩,inv_ne_zero (s 0).ne,
    fun P => ?_⟩,fun j => ?_⟩
  · obtain ⟨i,hi⟩ := hc (g P.val)
    refine ⟨d i,(s 0).f/(s i).f,⟨_,hi,hv i⟩,by rw [hratio]; exact hr i 0,
      div_ne_zero (s 0).ne (s i).ne,?_⟩
    rw [← mul_div_assoc, inv_mul_cancel₀ (s 0).ne,one_div,ord,Scheme.ord_inv,Int.cast_neg]
    exact eq_neg_of_add_eq_zero_right ((s i).eq P (hs i hi))
  · have h (i) : (g ⁻¹ᵁ V i) ⊓ g ⁻¹ᵁ (r j).nv = (g ⁻¹ᵁ V i) ⊓ (s j).nv := by
      have hv' : Z.S.germToFunctionField _ (u i j) = (r j).f/(r i).f := by
        rw [hr',hr',inv_div_inv,hratio]
      rw [← Scheme.Hom.preimage_inf,← GlobalFrame.basicRatioOn hg.2.1 _ _ (hr'' i) hv',
        Scheme.Hom.preimage_basicOpen]
      exact GlobalFrame.basicRatioOn hx _ _ (hs i) (hu i j)
    ext x
    obtain ⟨i,hi⟩ := hc (g x)
    exact ⟨fun h' => (show x ∈ (g ⁻¹ᵁ V i) ⊓ (s j).nv from
      (h i) ▸ (show x ∈ (g ⁻¹ᵁ V i) ⊓ g ⁻¹ᵁ (r j).nv from ⟨hi,h'⟩)).2,
      fun h' => (show x ∈ (g ⁻¹ᵁ V i) ⊓ g ⁻¹ᵁ (r j).nv from
      (h i).symm ▸ (show x ∈ (g ⁻¹ᵁ V i) ⊓ (s j).nv from ⟨hi,h'⟩)).2⟩

end BCHM.Session5

end

/-! Positive weights on the joint target. Multiplying each joint generator
by a power of any one of its factors leaves the affine chart unchanged. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session5
variable {k : Type u} [Field k] {X U : Variety k} {r n : ℕ}
variable {q : X.S ⟶ U.S} {H : Divisor X}

theorem frameAmple (s : Fin (n+1) → GlobalFrame H) (hc : ∀ x : X.S, ∃ j, x ∈ (s j).nv)
    (ha : ∀ j, ∀ O : U.S.affineOpens, IsAffineOpen ((s j).nv ⊓ q ⁻¹ᵁ O.val)) :
    AmpleCartier q H := by
  constructor
  · intro x
    obtain ⟨j,hj⟩ := hc x
    refine ⟨(s j).nv,(s j).f⁻¹,hj,inv_ne_zero (s j).ne,fun P h => ?_⟩
    rw [ord,Scheme.ord_inv,Int.cast_neg]
    exact eq_neg_of_add_eq_zero_right ((s j).eq P h)
  · intro O x hx
    obtain ⟨j,hj⟩ := hc x
    refine ⟨1,(s j).f,(s j).nv ⊓ q ⁻¹ᵁ O.val,one_pos,?_,⟨hj,hx⟩,ha j O,fun _ => and_comm⟩
    apply (unroundedSectionTest _ _ _ _ (s j).ne).mpr
    exact fun P _ => by simpa only [Nat.cast_one,one_mul] using (s j).nn P

private theorem lowerWeight (c : Fin r → ℝ) (hc : ∀ i, 0 < c i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ < c i := by
  let S := insert 1 (Finset.univ.image c)
  have hS : S.Nonempty := Finset.insert_nonempty ..
  have hp : ∀ x ∈ S, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact one_pos
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact hc i
  obtain ⟨δ,hδ,hle⟩ := exists_between (hp _ (Finset.min'_mem S hS))
  exact ⟨δ,hδ,fun i => hle.trans_le (Finset.min'_le S _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i))))⟩

private theorem weightedAmple (L : Fin r → Divisor X)
    (ha : AmpleCartier q (∑ i, L i))
    (hb : ∀ m : ℕ, ∀ i, AmpleCartier q ((∑ j, L j) + m • L i))
    (c : Fin r → ℝ) (hc : ∀ i, 0 < c i) : Ample q (∑ i, c i • L i) := by
  obtain ⟨δ,hδ,hlt⟩ := lowerWeight c hc
  obtain ⟨m,hm⟩ := exists_nat_gt ((∑ i, (c i - δ)) / δ)
  have hm' : (0 : ℝ) < m :=
    lt_of_le_of_lt (div_nonneg (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hlt i).le) hδ.le) hm
  let d (i) := (c i - δ) / m
  let b := δ - ∑ i, d i
  have hb' : 0 < b := by
    unfold b
    apply sub_pos.mpr
    unfold d
    rw [← Finset.sum_div,div_lt_iff₀ hm',mul_comm]
    exact (div_lt_iff₀ hδ).mp hm
  let M := ∑ j, L j
  let A (i) := M + m • L i
  refine ⟨r,Fin.cons b d,Fin.cons M A,?_,?_⟩
  · intro i
    cases i using Fin.cases
    · exact ⟨hb',ha⟩
    · rename_i i
      exact ⟨div_pos (sub_pos.mpr (hlt i)) hm', hb m i⟩
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,A,smul_add,Finset.sum_add_distrib,
      ← Finset.sum_smul,← add_assoc,← add_smul]
    rw [show b + ∑ i, d i = δ from sub_add_cancel _ _]
    unfold M
    rw [Finset.smul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,← add_smul,show d i * m = c i - δ
      from div_mul_cancel₀ _ hm'.ne',add_sub_cancel]

theorem jointFrameAmple (L : Fin r → Divisor X)
    (s : ∀ i, Fin (n+1) → GlobalFrame (L i))
    (V : Fin (n+1) → X.S.Opens) (hc : ∀ x : X.S, ∃ j, x ∈ V j)
    (hv : ∀ j, ∀ x : X.S, x ∈ V j ↔ ∀ i, x ∈ (s i j).nv)
    (ha : ∀ j, ∀ O : U.S.affineOpens, IsAffineOpen (V j ⊓ q ⁻¹ᵁ O.val))
    (c : Fin r → ℝ) (hp : ∀ i, 0 < c i) : Ample q (∑ i, c i • L i) := by
  choose t ht using fun j => GlobalFrame.family Finset.univ L (fun i => s i j)
  have he (j) : (t j).nv = V j := by
    ext x
    change x ∈ (t j).nv ↔ x ∈ V j
    simpa only [Finset.mem_univ,forall_true_left,hv] using ht j x
  apply weightedAmple L _ _ c hp
  · exact frameAmple t (by simpa only [he] using hc) (by simpa only [he] using ha)
  · intro m i
    choose u hu using fun j => (s i j).power m
    choose w hw using fun j => (t j).product (u j)
    have he' (j) : (w j).nv = V j := by
      rw [hw,he]
      exact inf_eq_left.mpr fun x h => hu j ((hv j x).mp h i)
    apply frameAmple w
    · simpa only [he'] using hc
    · simpa only [he'] using ha

end BCHM.Session5

end

/-! One product system suffices for the joint map. On the Stein target
descend the factors separately and then undo the auxiliary twists. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session5
open Session1
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S} {r : ℕ}

private theorem finiteJoint (D : Fin r → Divisor X) (h : ∀ i, Spanned (D i)) :
    ∃ (n : ℕ) (s : ∀ i, Fin (n+1) → GlobalFrame (D i))
      (t : Fin (n+1) → GlobalFrame (∑ i, D i)),
      (∀ x : X.S, ∃ j, x ∈ (t j).nv) ∧
      ∀ j, ∀ x : X.S, x ∈ (t j).nv ↔ ∀ i, x ∈ (s i j).nv := by
  choose s hs using fun i x => h i x
  choose t ht using fun x => GlobalFrame.family Finset.univ D (fun i => s i x)
  have hf (x) : x ∈ (t x).nv := (ht _ _).mpr (fun i _ => hs i x)
  have := X.compact
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun x => ((t x).nv : Set X.S))
    (fun x => (t x).nv.isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hf x⟩)
  let n := Fintype.card I - 1
  have hI' : Nonempty I := by
    obtain ⟨i,hi,_⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ (genericPoint X.S)))
    exact ⟨⟨i,hi⟩⟩
  let e : Fin (n+1) ≃ I := (finCongr (Nat.sub_add_cancel (Fintype.card_pos (α := I)))).trans
    (Fintype.equivFin I).symm
  refine ⟨n,fun i j => s i (e j).val,fun j => t (e j).val,fun x => ?_,fun j x => ?_⟩
  · obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ x))
    exact ⟨e.symm ⟨i,hi⟩,by simpa using hx⟩
  · simpa only [Finset.mem_univ,forall_true_left] using ht (e j).val x

theorem spannedStein (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (D : Fin r → Divisor X) (h : ∀ i, Spanned (D i)) :
    ∃ (Z : Variety k) (g : X.S ⟶ Z.S) (q : Z.S ⟶ U.S) (L : Fin r → Divisor Z),
      Contraction g ∧ ProjectiveOver q ∧ g ≫ q = π ∧
      (∀ i, RestrictsCartier g (L i) (D i)) ∧
      ∀ c : Fin r → ℝ, (∀ i, 0 < c i) → Ample q (∑ i, c i • L i) := by
  obtain ⟨n,s,t,hc,ht⟩ := finiteJoint D h
  obtain ⟨Z,g,q,V,hg,hq,he,hv,ha⟩ := frameStein hπ hx t hc
  have hm (j) (x : X.S) : g x ∈ V j ↔ x ∈ (t j).nv :=
    show x ∈ g ⁻¹ᵁ V j ↔ _ by rw [hv]
  have hcov (z : Z.S) : ∃ j, z ∈ V j := by
    obtain ⟨x,rfl⟩ := hg.2.2.1 z
    obtain ⟨j,hj⟩ := hc x
    exact ⟨j,(hm j x).mpr hj⟩
  have hη (j) : g (genericPoint X.S) ∈ V j := (hm j _).mpr (t j).live
  have hs (i j) : g ⁻¹ᵁ V j ≤ (s i j).nv := fun x h => (ht j x).mp ((hm j x).mp h) i
  choose L b hr hb using fun i => descendFrame hx hg V hcov hη (s i) (hs i)
  refine ⟨Z,g,q,L,hg,hq,he,hr,jointFrameAmple L b V hcov ?_ ha⟩
  intro j z
  obtain ⟨x,rfl⟩ := hg.2.2.1 z
  rw [hm,ht]
  change (∀ i, x ∈ (s i j).nv) ↔ ∀ i, x ∈ g ⁻¹ᵁ (b i j).nv
  simp only [hb]

theorem semiampleStein [IsAlgClosed k] (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (A : Fin r → Divisor X) (ha : ∀ i, SemiampleQ π (A i)) :
    ∃ (Z : Variety k) (g : X.S ⟶ Z.S) (q : Z.S ⟶ U.S) (L : Fin r → Divisor Z),
      Contraction g ∧ ProjectiveOver q ∧ g ≫ q = π ∧
      (∀ i, QCartier (L i) ∧ Restricts g (L i) (A i)) ∧
      ∀ c : Fin r → ℝ, (∀ i, 0 < c i) → Ample q (∑ i, c i • L i) := by
  choose m hm hgen using ha
  choose M N hM hs using fun i => generatedTwist hx (hgen i)
  obtain ⟨Z,g,q,H,hg,hq,he,hr,hA⟩ := spannedStein hπ hx _ hs
  rw [← he] at hM
  choose F hF hf using fun i => descendTwist g q hg.2.2.1 (hM i)
  let B (i) := H i - N i • F i
  have hb (i) : RestrictsCartier g (B i) (m i • A i) := by
    have h := restrict_add (hr i) (restrict_neg (restrict_nat (hf i) (N i)))
    rw [add_neg_cancel_right] at h
    exact h
  let L (i) := (m i : ℝ)⁻¹ • B i
  have hmn (i) : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm i).ne'
  refine ⟨Z,g,q,L,hg,hq,he,fun i => ?_,fun c hc => ?_⟩
  · refine ⟨⟨m i,hm i,?_⟩,1,fun _ => (m i : ℝ)⁻¹,fun _ => B i,fun _ => m i • A i,
      fun _ => hb i,by simp [L],?_⟩
    · unfold L
      rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ (hmn i)]
      exact (hb i).1
    · rw [Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (hmn i)]
  · let d (i) := c i / (m i : ℝ)
    have hd (i) : 0 < d i := div_pos (hc i) (Nat.cast_pos.mpr (hm i))
    apply ampleTransfer hq hg.2.1 (hA d hd)
    apply RelLinEq.sum
    intro i
    have h : RelLinEq q (B i) (H i) := by
      simpa only [B,Nat.cast_smul_eq_nsmul,smul_zero,sub_zero] using
        (RelLinEq.refl q (H i)).sub ((RelLinEq.ofTwist (hF i)).smul (N i : ℝ))
    simpa only [L,d,div_eq_mul_inv,smul_smul] using h.smul (d i)

end BCHM.Session5
