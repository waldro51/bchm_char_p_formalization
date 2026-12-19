module

public import BCHM.Intersection
public import BCHM.Session1.BBApproximate
public import BCHM.Session1.BBGround
public import BCHM.Session1.BBVeryAmple
public import BCHM.Session1.BoundedPairing
public import BCHM.Session1.BoundedProducts
public import BCHM.Session1.MultiSystem
public import BCHM.Session1.TopContinuity
public import BCHM.Session5.AmpleSums
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero
public import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens

/-! Generation, affine charts and the homogeneous coordinates of an
embedding after extension of the ground field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Line
open Session1 Bounded
attribute [local instance] Variety.scalars

def base (k : Type u) [Field k] : Variety k where
  S := Spec (.of k)
  toSpec := 𝟙 _
  quasiProjective := IsHProjective.isHQuasiProjective
    ⟨0,(projectiveSpaceOver.zeroIsoBase _).inv,inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
    {X : Variety k} {Y : Variety Ω} {D : Divisor X}

theorem pointProjective (hp : IsHProjective X.toSpec) :
    ProjectiveOver (X := X) (U := base k) X.toSpec := ⟨hp,Category.comp_id _⟩

theorem pointIso (k : Type u) [Field k] : IsIso (base k).toSpec := inferInstanceAs (IsIso (𝟙 _))

theorem amplePower (h : WithAffinePower D) (hd : Cartier D) :
    AmpleCartier (X := X) (U := base k) X.toSpec D := by
  obtain ⟨m,hm,_,hf⟩ := h
  refine ⟨hd,fun V x hx => ?_⟩
  obtain ⟨s,U,hx',hs,hs',hu,hg⟩ := hf x
  have hv (y : X.S) : X.toSpec y ∈ V.val := by
    rw [Subsingleton.elim (X.toSpec y) (X.toSpec x)]
    exact hx
  refine ⟨m,s,U,hm,(unroundedSectionTest _ _ _ _ hs).mpr ?_,hx',hu,fun y => ?_⟩
  · intro P _
    simpa only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul] using
      (unroundedSectionTest _ _ _ _ hs).mp hs' P trivial
  rw [hg]
  erw [and_iff_right (hv y)]
  simp only [GeneratesAt,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul]

private theorem genUnit (hx : IsNormal X.S) {x : X.S} {t s : X.F}
    (ht : LocalEquation D x t) (hg : GeneratesAt D 1 s x) :
    ∃ u : X.S.presheaf.stalk x, IsUnit u ∧ algebraMap _ X.S.functionField u = t*s := by
  obtain ⟨hs,U,hU,h⟩ := hg
  have hs' : LocalEquation D x s⁻¹ := by
    refine ⟨U,hU,inv_ne_zero hs,fun P hP => ?_⟩
    have h₁ := h P hP
    rw [Nat.cast_one,one_mul] at h₁
    rw [ord,Scheme.ord_inv,Int.cast_neg]
    exact eq_neg_of_add_eq_zero_right h₁
  simpa only [div_inv_eq_mul] using Session1.ratio_unit hx ht hs'

namespace Extension
variable (C : Extension X Y)

theorem chart (hd : Cartier D) {s : X.F} {U : X.S.Opens} (hs : Chart D s U) :
    Chart (C.pull D) (C.i s) (C.f ⁻¹ᵁ U) := by
  have hs' : C.i s ≠ 0 := (map_ne_zero_iff _ C.i.injective).mpr hs.1
  have germ (y : Y.S) (w : X.F) (hw : LocalEquation D (C.f y) w) :
      ∃ u : X.S.presheaf.stalk (C.f y), algebraMap _ X.S.functionField u = w*s ∧
      algebraMap _ Y.S.functionField (C.f.stalkMap y u) = C.i w * C.i s := by
    obtain ⟨u,hu⟩ := Pairing.section_germ C.sourceNormal hw hs.2.1
    exact ⟨u,hu,by rw [← C.generic.germ,hu,map_mul]⟩
  refine ⟨hs',(unroundedSectionTest _ _ _ _ hs').mpr (fun Q _ => ?_),?_,fun y => ?_⟩
  · obtain ⟨w,hw⟩ := frames_of_cartier hd (C.f Q.val)
    obtain ⟨W,hW,hw',hW'⟩ := C.pull_frames D Q.val w hw
    obtain ⟨u,_,hu⟩ := germ _ _ hw
    rw [Nat.cast_one,one_mul,hW' Q hW,add_comm,ord,ord,← Int.cast_add,
      ← Scheme.ord_mul hw' hs',← hu]
    have hu' : C.f.stalkMap Q.val u ≠ 0 := fun he => (mul_ne_zero hw' hs') (by rw [← hu,he,map_zero])
    exact_mod_cast Scheme.ord_algebraMap_nonneg (X := Y.S) (x := Q.val) hu'
  · exact IsAffineOpen.inf_preimage_of_isPullback C.square (isAffineOpen_top _) hs.2.2.1
      (by simp) (isAffineOpen_top _) (by simp) (by simp)
  · change C.f y ∈ U ↔ _
    rw [hs.2.2.2]
    obtain ⟨w,hw⟩ := frames_of_cartier hd (C.f y)
    have hw' := C.pull_frames D y w hw
    constructor
    · intro hg
      obtain ⟨u,hu,h'⟩ := genUnit C.sourceNormal hw hg
      exact Pairing.unit_generates hw' _ (hu.map (C.f.stalkMap y).hom)
        (by rw [← C.generic.germ,h',map_mul])
    intro hg
    obtain ⟨u,hu,hu'⟩ := germ _ _ hw
    obtain ⟨v,hv,hv'⟩ := genUnit C.normal hw' hg
    have e : C.f.stalkMap y u = v :=
      FaithfulSMul.algebraMap_injective _ Y.S.functionField (hu'.trans hv'.symm)
    exact Pairing.unit_generates hw u
      (isUnit_of_map_unit (C.f.stalkMap y).hom u (e.symm ▸ hv)) hu

theorem affinePower (h : WithAffinePower D) : WithAffinePower (C.pull D) := by
  obtain ⟨m,hm,hd,h⟩ := h
  refine ⟨m,hm,?_⟩
  rw [← map_nsmul]
  refine ⟨C.pull_cartier hd,fun y => ?_⟩
  obtain ⟨s,U,hy,hs⟩ := h (C.f y)
  exact ⟨_,_,hy,C.chart hd hs⟩

theorem ampleCartier {U : Variety k} {π : X.S ⟶ U.S} (hu : IsIso U.toSpec)
    (ha : AmpleCartier π D) :
    AmpleCartier (X := Y) (U := base Ω) Y.toSpec (C.pull D) :=
  amplePower (C.affinePower (BB.affinePower hu ha)) (C.pull_cartier ha.1)

theorem ample (ha : AbsAmple D) : AbsAmple (C.pull D) := by
  obtain ⟨U,π,hu,_,r,c,A,hA,rfl⟩ := ha
  exact ⟨base Ω,Y.toSpec,pointIso Ω,pointProjective C.projective,
    r,c,(fun i => C.pull (A i)),fun i => ⟨(hA i).1,C.ampleCartier hu (hA i).2⟩,by simp⟩

theorem surjective : Surjective C.f := by
  let q := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  have : Surjective q := ⟨fun x => ⟨Classical.arbitrary _,Subsingleton.elim _ _⟩⟩
  exact MorphismProperty.of_isPullback C.square.flip this

set_option maxHeartbeats 1200000 in
theorem generators {U : X.S.Opens} [Nonempty U] (hu : IsAffineOpen U)
    [Nonempty (C.f ⁻¹ᵁ U)] {n : ℕ} (s : Fin n → X.F)
    (hs : Set.range (fun y : Γ(X.S,U) => X.S.germToFunctionField U y) =
      ↑(Algebra.adjoin k (Set.range s))) :
    Set.range (fun y : Γ(Y.S,C.f ⁻¹ᵁ U) => Y.S.germToFunctionField (C.f ⁻¹ᵁ U) y) =
      ↑(Algebra.adjoin Ω (Set.range fun j => C.i (s j))) := by
  let V := C.f ⁻¹ᵁ U
  obtain ⟨y,hy⟩ := Classical.arbitrary V
  let A := Algebra.adjoin Ω (Set.range fun j => C.i (s j))
  let r := (Y.S.germToFunctionField V).hom
  have he (b : Γ(X.S,U)) : r (C.f.app U b) = C.i (X.S.germToFunctionField U b) := by
    unfold r
    rw [← Y.S.algebraMap_germ_eq_germToFunctionField hy,← C.f.germ_stalkMap_apply U y hy,
      ← C.generic.germ]
    exact congrArg C.i (X.S.algebraMap_germ_eq_germToFunctionField (x := C.f y) hy _)
  have h : V = C.f ⁻¹ᵁ U ⊓ Y.toSpec ⁻¹ᵁ ⊤ := by simp [V]
  have hp := isPushout_appLE_of_isPullback C.square (isAffineOpen_top _) hu
    (by simp) (isAffineOpen_top _) (by simp) h
  let e := Scheme.ΓSpecIso (.of Ω)
  let j := Y.toSpec.appLE ⊤ V (h.le.trans inf_le_right)
  have he' (c : Ω) : r (j (e.inv c)) = algebraMap Ω Y.F c := by
    unfold r j
    rw [← Y.S.algebraMap_germ_eq_germToFunctionField hy,Scheme.Hom.appLE,
      CommRingCat.comp_apply,TopCat.Presheaf.germ_res_apply]
    exact Y.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top y) _
  apply Set.Subset.antisymm
  · rintro _ ⟨b,rfl⟩
    refine pushout_mem hp r A.toSubring ?_ ?_ b
    · intro c
      change r (C.f.appLE U (C.f ⁻¹ᵁ U) le_rfl c) ∈ A
      erw [Scheme.Hom.appLE_eq_app,he]
      have hmem : X.S.germToFunctionField U c ∈ Algebra.adjoin k (Set.range s) :=
        Set.mem_of_mem_of_subset (Set.mem_range_self c) hs.le
      generalize X.S.germToFunctionField U c = t at hmem ⊢
      induction hmem using Algebra.adjoin_induction with
      | mem z hz =>
        obtain ⟨l,rfl⟩ := hz
        exact Algebra.subset_adjoin ⟨l,rfl⟩
      | algebraMap c => rw [C.scalars];exact A.algebraMap_mem _
      | add x y _ _ hx hy => rw [map_add];exact A.add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul];exact A.mul_mem hx hy
    · intro b
      obtain ⟨c,rfl⟩ : ∃ c, e.inv c = b := ⟨e.hom b,by simp⟩
      change r (j (e.inv c)) ∈ A
      rw [he']
      exact A.algebraMap_mem _
  intro a ha
  change a ∈ Algebra.adjoin Ω _ at ha
  change a ∈ r.range
  induction ha using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨l,rfl⟩ := hz
    have hh : s l ∈ Set.range (fun y : Γ(X.S,U) => X.S.germToFunctionField U y) := by
      rw [hs]
      exact Algebra.subset_adjoin ⟨l,rfl⟩
    obtain ⟨b,hb⟩ := hh
    exact ⟨_,(he b).trans (congrArg C.i hb)⟩
  | algebraMap c => exact ⟨_,he' c⟩
  | add x y _ _ hx hy => exact r.range.add_mem hx hy
  | mul x y _ _ hx hy => exact r.range.mul_mem hx hy

theorem embedding {n : ℕ} {s : Fin n → X.F} (h : Embedding D s) :
    Embedding (C.pull D) (fun i => C.i (s i)) := by
  have chart' (i) : ∃ (U : X.S.Opens) (_ : Nonempty U), Chart D (s i) U ∧
      Set.range (fun y : Γ(X.S,U) => X.S.germToFunctionField U y) =
        ↑(Algebra.adjoin k (Set.range fun j => s j / s i)) := by
    obtain ⟨U,hn,hu,hg,he⟩ := h.2.2.2 i
    exact ⟨U,hn,⟨(h.2.1 i).1,(h.2.1 i).2,hu,hg⟩,he⟩
  refine ⟨C.pull_cartier h.1,fun i => ?_,fun y => ?_,fun i => ?_⟩
  · obtain ⟨U,_,hs,_⟩ := chart' i
    exact ⟨(C.chart h.1 hs).1,(C.chart h.1 hs).2.1⟩
  · obtain ⟨i,hi⟩ := h.2.2.1 (C.f y)
    obtain ⟨U,_,hs,_⟩ := chart' i
    exact ⟨i,((C.chart h.1 hs).2.2.2 y).mp ((hs.2.2.2 _).mpr hi)⟩
  · obtain ⟨U,hn,hs,he⟩ := chart' i
    obtain ⟨x,hx⟩ := Classical.arbitrary U
    obtain ⟨y,rfl⟩ := C.surjective.surj x
    have hne : Nonempty (C.f ⁻¹ᵁ U) := ⟨⟨y,hx⟩⟩
    refine ⟨_,hne,(C.chart h.1 hs).2.2.1,(C.chart h.1 hs).2.2.2,?_⟩
    simpa only [map_div₀] using C.generators hs.2.2.1 (fun j => s j / s i) he

end Extension
end BCHM.BB.Line
end

/-! Comparing top intersections by bounding the homogeneous pieces of an
embedding after scalar extension. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology Pointwise
universe u
namespace BCHM.BB.Line.Extension
open Session1 Bounded
attribute [local instance] Variety.scalars
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
    {X : Variety k} {Y : Variety Ω} (C : Extension X Y)
    {D : Divisor X} {n : ℕ}

private def extendedSections (D : Divisor X) (m : ℕ) : Submodule Ω Y.F :=
  Submodule.span Ω (C.i '' (sections D m : Set X.F))

private theorem sectionRank (hp : IsHProjective X.toSpec) (D : Divisor X) (m : ℕ)
    {V : Submodule Ω Y.F} (h : V ≤ C.extendedSections D m) :
    Module.finrank Ω V ≤ Module.finrank k (sections D m) := by
  letI : Algebra k Y.F := ((algebraMap Ω Y.F).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω Y.F := IsScalarTower.of_algebraMap_eq' rfl
  let f : X.F →ₐ[k] Y.F := { C.i with commutes' := C.scalars }
  let A := (sections D m).map f.toLinearMap
  have hs := sections_finite C.sourceNormal (pointIso k) (pointProjective hp) D m
  have : Module.Finite k (sections D m) := Module.Finite.of_fg hs
  have ha : A.FG := hs.map _
  have : Module.Finite Ω (Submodule.span Ω (A : Set Y.F)) := Module.Finite.of_fg ha.span
  exact (Submodule.finrank_mono (show V ≤ Submodule.span Ω (A : Set Y.F) from h)).trans
    ((Submodule.finrank_span_le_finrank A ha).trans (Submodule.finrank_map_le _ _))

theorem sections_bound (hp : IsHProjective X.toSpec) {r : ℕ} {s : Fin r → X.F}
    (he : Embedding D s) :
    ∀ᶠ m : ℕ in atTop, hZero (m • C.pull D) ≤ hZero (m • D) := by
  let A := C.extendedSections D
  let V (m : ℕ) : Set Y.F := A m
  have hg : Multiplicative V := by
    constructor
    · apply Submodule.subset_span
      refine ⟨1,Submodule.subset_span ?_,map_one _⟩
      exact Or.inr fun P _ => by simp [ord]
    · intro a b x hx y hy
      have hm : A a * A b ≤ A (a+b) := by
        unfold A extendedSections
        rw [Submodule.span_mul_span]
        apply Submodule.span_mono
        rintro _ ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩
        exact ⟨_,sections_mul D a b (Submodule.mul_mem_mul hu hv),map_mul _ u v⟩
      exact hm (Submodule.mul_mem_mul hx hy)
  have hh : CanEmbed (V 1) (C.pull D) := by
    refine ⟨_,_,C.embedding he,?_⟩
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨s j,Submodule.subset_span (he.2.1 j).2,rfl⟩
  have hv := embeddingProductsNormal V 1 C.normal hg
    (fun m x hx y hy => ⟨(A m).add_mem hx hy,fun a => (A m).smul_mem a hx⟩) _ hh
  filter_upwards [hv] with m hm
  rw [Nat.mul_one] at hm
  change Module.finrank Ω (sections (m • C.pull D) 1) ≤ Module.finrank k (sections (m • D) 1)
  rw [section_scale,section_scale]
  exact C.sectionRank hp D m (Submodule.span_le.mpr hm)

variable (I : IntersectionForm X n) (J : IntersectionForm Y n)

private theorem compare_embedding (hp : IsHProjective X.toSpec)
    (ha : AbsAmple D) {r : ℕ} {s : Fin r → X.F} (he : Embedding D s) :
    J.value (fun _ => C.pull D) ≤ I.value (fun _ => D) := by
  apply le_of_tendsto_of_tendsto
    (J.normalized _ (C.pull_cartier he.1) (C.ample ha)) (I.normalized _ he.1 ha)
  filter_upwards [C.sections_bound hp he] with m hm
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (Nat.cast_nonneg _)) (by positivity)

theorem compare_cartier (hp : IsHProjective X.toSpec) {U : Variety k} {π : X.S ⟶ U.S}
    (hu : IsIso U.toSpec) (hπ : ProjectiveOver π) (ha : AmpleCartier π D) :
    J.value (fun _ => C.pull D) ≤ I.value (fun _ => D) := by
  obtain ⟨m,hm,hc,r,s,hs⟩ := veryAmplePower C.sourceNormal hp (BB.affinePower hu ha)
  have ha' : AbsAmple (m • D) :=
    ⟨_,_,hu,hπ,ampleOfCartier (Session5.natAmpleCartier ha hm)⟩
  have h := C.compare_embedding I J hp ha' (show Embedding _ s from ⟨hc,hs⟩)
  have hI : Degree.LinearSlots I.value := I.linear
  have hJ : Degree.LinearSlots J.value := J.linear
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,
    hI.smul _ (fun _ => realCartier ha.1),
    hJ.smul _ (fun _ => realCartier (C.pull_cartier ha.1))] at h
  exact (mul_le_mul_iff_right₀ (show 0 < (m : ℝ)^n by positivity)).mp h

theorem compare_ample (hp : IsHProjective X.toSpec) (ha : AbsAmple D) :
    J.value (fun _ => C.pull D) ≤ I.value (fun _ => D) := by
  obtain ⟨U,π,hu,hπ,r,c,A,hA,rfl⟩ := ha
  let z := fun (m : ℕ) (i) => ⌊c i * (m : ℝ)⌋₊
  let a := fun (m : ℕ) (i) => (z m i : ℝ) / m
  have ht (i) : Tendsto (fun m => a m i) atTop (𝓝 (c i)) :=
    (tendsto_nat_floor_mul_div_atTop (hA i).1.le).comp tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ m in atTop, ∀ i, 0 < z m i := eventually_all.mpr fun i =>
    (tendsto_nat_floor_mul_atTop _ (hA i).1).eventually (eventually_gt_atTop 0)
  have hI : Degree.LinearSlots I.value := I.linear
  have hJ : Degree.LinearSlots J.value := J.linear
  have h₁ := Top.sum_tendsto hI realZero A (fun i => realCartier (hA i).2.1) c a ht
  have h₂ := Top.sum_tendsto hJ realZero (fun i => C.pull (A i))
    (fun i => realCartier (C.pull_cartier (hA i).2.1)) c a ht
  simp only [zero_add] at h₁ h₂
  rw [map_sum]
  simp only [map_smul]
  apply le_of_tendsto_of_tendsto h₂ h₁
  filter_upwards [hpos] with m hm
  let B := ∑ i, z m i • A i
  have hb : AmpleCartier π B := Session5.sumAmpleCartier _ _
    (fun i => Session5.natAmpleCartier (hA i).2 (hm i)) Finset.univ_nonempty
  have he : (∑ i, a m i • A i) = (m : ℝ)⁻¹ • B := by
    simp only [a,B,div_eq_inv_mul,Finset.smul_sum,smul_smul,← Nat.cast_smul_eq_nsmul ℝ]
  have he' : (∑ i, a m i • C.pull (A i)) = (m : ℝ)⁻¹ • C.pull B := by
    simpa only [map_sum,map_smul] using congrArg C.pull he
  rw [he,he',hI.smul _ (fun _ => realCartier hb.1),
    hJ.smul _ (fun _ => realCartier (C.pull_cartier hb.1))]
  exact mul_le_mul_of_nonneg_left (C.compare_cartier I J hp hu hπ hb) (by positivity)

variable [IsAlgClosed k] [IsAlgClosed Ω] {A : Divisor X}

include C in
theorem ampleRay (hn : AbsNef D) (ha : AbsAmple A) (m : ℕ) :
    AbsAmple (m • D + A) := by
  obtain ⟨U,π,hu,hπ,hA⟩ := ha
  have hh : RCartier (m • D) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ];exact realSmul hn.1 _
  rw [add_comm]
  refine ⟨U,π,hu,hπ,ampleAddNef π hπ C.sourceNormal _ _ hA
    ((nefCurveCriterion _ hπ C.sourceNormal _ hh).mpr (fun R _ => ?_))⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ,degree_smul C.sourceNormal R hn.1]
  exact mul_nonneg (Nat.cast_nonneg _) (hn.2 R)

theorem pull_nef (hn : AbsNef D) (ha : AbsAmple A) : AbsNef (C.pull D) := by
  refine ⟨C.pull_real hn.1,fun R => ?_⟩
  by_contra! h
  have hl : RCartier (C.pull A) := by
    obtain ⟨_,_,_,_,ha⟩ := C.ample ha; exact ampleReal ha
  obtain ⟨m,hm⟩ := exists_nat_gt (degree R (C.pull A) / -degree R (C.pull D))
  have hh := positiveAmple C.normal (C.ample (C.ampleRay hn ha m)) R
  rw [map_add,map_nsmul,add_comm,← Nat.cast_smul_eq_nsmul ℝ,
    linearDegree C.normal R _ _ _ hl (C.pull_real hn.1)] at hh
  rw [div_lt_iff₀ (neg_pos.mpr h)] at hm
  linarith

theorem compare_nef (hp : IsHProjective X.toSpec) (hn : AbsNef D) (ha : AbsAmple A) :
    J.value (fun _ => C.pull D) ≤ I.value (fun _ => D) := by
  have hI : Degree.LinearSlots I.value := I.linear
  have hJ : Degree.LinearSlots J.value := J.linear
  have hA : RCartier A := by
    obtain ⟨_,_,_,_,ha⟩ := ha; exact ampleReal ha
  apply le_of_tendsto_of_tendsto (hJ.ray (C.pull_real hn.1) (C.pull_real hA)) (hI.ray hn.1 hA)
  filter_upwards with m
  have h := C.compare_ample I J hp (C.ampleRay hn ha m)
  rw [map_add,map_nsmul] at h
  exact div_le_div_of_nonneg_right h (by positivity)

theorem pull_not_big (hp : IsHProjective X.toSpec) (hd : topologicalKrullDim X.S = n)
    (hn : AbsNef D) (ha : AbsAmple A) (hnb : ¬ AbsBig D) : ¬ AbsBig (C.pull D) := by
  obtain ⟨I⟩ := intersectionExists C.sourceNormal hp n hd
  obtain ⟨J⟩ := intersectionExists C.normal C.projective n (C.dimension.trans hd)
  rw [nefBigTop C.sourceNormal hp I _ hn] at hnb
  rw [nefBigTop C.normal C.projective J _ (C.pull_nef hn ha)]
  exact fun h => hnb (h.trans_le (C.compare_nef I J hp hn ha))

end BCHM.BB.Line.Extension
end
