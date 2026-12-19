module

public import BCHM.Session1.BBPlaces
public import BCHM.Session1.ExtendCurve
public import BCHM.Session1.RealDegree
public import BCHM.Session3.Frames
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.AlgebraicGeometry.Stalk
public import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary.PrincipalCycle

/-! Specialization using finitely many affine coordinates. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Line
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Variety.scalars

theorem liftRing {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (i : B →+* C) (hi : Function.Injective i) (f : A →+* C)
    (hf : ∀ x, f x ∈ Set.range i) : ∃ g : A →+* B, i.comp g = f := by
  choose g hg using hf
  let e : A →+* B :=
    { toFun := g
      map_zero' := hi (by rw [hg,map_zero,map_zero])
      map_one' := hi (by rw [hg,map_one,map_one])
      map_add' := fun x y => hi (by rw [hg,map_add,map_add,hg,hg])
      map_mul' := fun x y => hi (by rw [hg,map_mul,map_mul,hg,hg]) }
  exact ⟨e,RingHom.ext hg⟩

section
variable {k : Type u} [Field k] {X U : Variety k} {R T : Type u} [CommRing R] [CommRing T]

def chartPoint {X : Scheme.{u}} (V : X.affineOpens) (f : Γ(X,V.val) →+* R) :
    Spec (.of R) ⟶ X := Spec.map (CommRingCat.ofHom f) ≫ V.property.fromSpec

theorem chartPoint_injective {X : Scheme.{u}} (V : X.affineOpens) :
    Function.Injective (chartPoint (R := R) V) := by
  intro f g he
  have hV : IsAffineOpen V.val := V.property
  exact congrArg CommRingCat.Hom.hom
    (Spec.map_injective ((cancel_mono hV.fromSpec).mp he))

theorem chartPoint_mem {X : Scheme.{u}} (V : X.affineOpens)
    (f : Γ(X,V.val) →+* R) (p : Spec (.of R)) : chartPoint V f p ∈ V.val := by
  rw [← SetLike.mem_coe,← V.property.range_fromSpec]
  exact ⟨_,rfl⟩

theorem chartPoint_pre {X : Scheme.{u}} (V : X.affineOpens)
    (f : Γ(X,V.val) →+* R) (i : R →+* T) :
    chartPoint V (i.comp f) = Spec.map (CommRingCat.ofHom i) ≫ chartPoint V f := by
  unfold chartPoint
  rw [← Spec.map_comp_assoc]
  rfl

theorem chartPoint_post {X U : Scheme.{u}} (V : X.affineOpens) (W : U.affineOpens)
    (π : X ⟶ U) (h : V.val ≤ π ⁻¹ᵁ W.val) (f : Γ(X,V.val) →+* R) :
    chartPoint W (f.comp (π.appLE _ _ h).hom) = chartPoint V f ≫ π := by
  unfold chartPoint
  rw [Category.assoc,← IsAffineOpen.SpecMap_appLE_fromSpec π W.property V.property h,
    ← Spec.map_comp_assoc]
  rfl

def scalarMap (X : Variety k) (V : X.S.affineOpens) : k →+* Γ(X.S,V.val) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appLE ⊤ V.val (by simp)).hom

theorem chartPoint_scalar (X : Variety k) (V : X.S.affineOpens)
    (f : Γ(X.S,V.val) →+* R) :
    chartPoint V f ≫ X.toSpec = Spec.map (CommRingCat.ofHom (f.comp (scalarMap X V))) := by
  conv_lhs =>
    rw [show X.toSpec = X.S.toSpecΓ ≫ Spec.map X.toSpec.appTop ≫
      Spec.map (Scheme.ΓSpecIso (.of k)).inv by
        rw [← Scheme.toSpecΓ_naturality_assoc]; simp]
  unfold chartPoint
  rw [Category.assoc,← Category.assoc V.property.fromSpec,V.property.fromSpec_toSpecΓ,
    ← Spec.map_comp,← Spec.map_comp,← Spec.map_comp]
  rfl

variable {Ω : Type u} [Field Ω] {Y : Variety Ω} (g : Y.S ⟶ X.S) (V : X.S.affineOpens)
  (hv : g (genericPoint Y.S) ∈ V.val)

def coords : Γ(X.S,V.val) →+* Y.F :=
  (X.S.presheaf.germ V.val _ hv ≫ g.stalkMap (genericPoint Y.S)).hom

theorem chartPoint_coords :
    chartPoint V (coords g V hv) = Y.S.fromSpecStalk (genericPoint Y.S) ≫ g := by
  unfold chartPoint coords
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk,← V.property.fromSpecStalk_eq_fromSpecStalk hv,
    ]
  unfold IsAffineOpen.fromSpecStalk
  rw [← Spec.map_comp_assoc]
  rfl

theorem mem_of_chartPoint {f : Γ(X.S,V.val) →+* Y.F}
    (he : chartPoint V f = Y.S.fromSpecStalk (genericPoint Y.S) ≫ g) :
    g (genericPoint Y.S) ∈ V.val := by
  have h := chartPoint_mem V f (IsLocalRing.closedPoint (Y.S.presheaf.stalk (genericPoint Y.S)))
  rw [he] at h
  change g (Y.S.fromSpecStalk (genericPoint Y.S) (IsLocalRing.closedPoint _)) ∈ V.val at h
  rwa [Scheme.fromSpecStalk_closedPoint] at h

theorem coords_regular (hy : IsNormal Y.S) (P : Prime Y) (hp : g P.val ∈ V.val)
    (a : Γ(X.S,V.val)) : 0 ≤ ord P (coords g V hv a) := by
  have := primeStalkDVR hy P
  apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := P.val) _).mp
  let z := g.app V.val a
  have : Nonempty (g ⁻¹ᵁ V.val) := ⟨P.val,hp⟩
  refine ⟨Y.S.presheaf.germ _ _ hp z,?_⟩
  rw [Y.S.algebraMap_germ_eq_germToFunctionField (U := g ⁻¹ᵁ V.val) hp]
  exact (g.germ_stalkMap_apply V.val (genericPoint Y.S) hv a).symm

theorem regular_coords (hy : IsNormal Y.S) (P : Prime Y)
    (h : ∀ a, 0 ≤ ord P (coords g V hv a)) : g P.val ∈ V.val := by
  let A := Y.S.presheaf.stalk P.val
  let i := algebraMap A Y.F
  have := primeStalkDVR hy P
  obtain ⟨q,hq⟩ := liftRing i (IsFractionRing.injective _ _) (coords g V hv)
    (fun a => (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := P.val) _).mpr (h a))
  have := separated X
  have := dominantStalk Y P.val
  let b := Y.S.presheaf.stalkSpecializes (genericPoint_specializes P.val)
  have he : chartPoint V q = Y.S.fromSpecStalk P.val ≫ g := by
    apply ext_of_isDominant (Spec.map b)
    rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
    exact ((chartPoint_pre V q i).symm.trans (congrArg (chartPoint V) hq)).trans
      (chartPoint_coords g V hv)
  have hh := chartPoint_mem V q (IsLocalRing.closedPoint A)
  rw [he] at hh
  change g (Y.S.fromSpecStalk P.val (IsLocalRing.closedPoint _)) ∈ V.val at hh
  rwa [Scheme.fromSpecStalk_closedPoint] at hh

end

variable {k Ω : Type u} [Field k] [Field Ω] {X U T : Variety k} {Y : Variety Ω}

def spans (X : Variety k) (V : X.S.affineOpens) (s : Finset Γ(X.S,V.val)) : Prop :=
  ∀ {F : Type u} [Field F] [Algebra k F] (f : Γ(X.S,V.val) →+* F),
    (∀ c, f (scalarMap X V c) = algebraMap k F c) →
    ∀ (A : Subalgebra k F), (∀ z ∈ s, f z ∈ A) → ∀ z, f z ∈ A

theorem hasSpanning (X : Variety k) (V : X.S.affineOpens) :
    ∃ s, spans X V s := by
  have := X.locallyFiniteType
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let : Algebra k Γ(X.S,V.val) := (scalarMap X V).toAlgebra
  have he : e.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso e).2
  have hf : Algebra.FiniteType k Γ(X.S,V.val) :=
    (X.toSpec.finiteType_appLE (isAffineOpen_top _) V.property (by simp)).comp he
  obtain ⟨s,hs⟩ := hf.1
  refine ⟨s,?_⟩
  intro F _ _ f hc A ha z
  have h : z ∈ Algebra.adjoin k (s : Set Γ(X.S,V.val)) := by rw [hs]; trivial
  induction h using Algebra.adjoin_induction with
  | mem z hz => exact ha _ hz
  | algebraMap c => exact (hc c).symm ▸ A.algebraMap_mem c
  | add x y _ _ hx hy => rw [map_add]; exact A.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact A.mul_mem hx hy

def localScalars (T : Variety k) (P : Prime T) : Subalgebra k T.F where
  carrier := Set.range (algebraMap (T.S.presheaf.stalk P.val) T.S.functionField)
  zero_mem' := ⟨0,map_zero _⟩
  one_mem' := ⟨1,map_one _⟩
  add_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩;exact ⟨_,map_add _ a b⟩
  mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩;exact ⟨_,map_mul _ a b⟩
  algebraMap_mem' c := ⟨_,T.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top P.val)
    (T.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c))⟩

theorem inChart (ht : IsNormal T.S) (g : T.S ⟶ X.S) (hg : g ≫ X.toSpec = T.toSpec)
    {V : X.S.affineOpens} (hv : g (genericPoint T.S) ∈ V.val)
    {s} (hs : spans X V s) (P : Prime T)
    (h : ∀ a ∈ s, 0 ≤ ord P (coords g V hv a)) : g P.val ∈ V.val := by
  have hc : Spec.map (CommRingCat.ofHom ((coords g V hv).comp (scalarMap X V))) =
      Spec.map (CommRingCat.ofHom (algebraMap k T.F)) := by
    rw [← chartPoint_scalar,chartPoint_coords,Category.assoc,hg,genericScalars]
  have he (c) := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hc)) c
  have := primeStalkDVR ht P
  apply regular_coords g V hv ht
  intro a
  apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := P.val) _).mp
  exact hs _ he (localScalars T P)
    (fun b hb => (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := P.val) _).mpr (h b hb)) a

variable [Algebra k Ω] [Algebra k Y.F] [IsScalarTower k Ω Y.F]

def OverField (g : Y.S ⟶ X.S) : Prop :=
  g ≫ X.toSpec = Y.toSpec ≫ Spec.map (CommRingCat.ofHom (algebraMap k Ω))

theorem coords_linear {g : Y.S ⟶ X.S} (hg : OverField g)
    {V : X.S.affineOpens} (hv : g (genericPoint Y.S) ∈ V.val) (c) :
    coords g V hv (scalarMap X V c) = algebraMap k Y.F c := by
  have hc : Spec.map (CommRingCat.ofHom ((coords g V hv).comp (scalarMap X V))) =
      Spec.map (CommRingCat.ofHom (algebraMap k Y.F)) := by
    unfold OverField at hg
    rw [← chartPoint_scalar,chartPoint_coords,Category.assoc,hg,← Category.assoc,
      genericScalars,← Spec.map_comp,IsScalarTower.algebraMap_eq k Ω Y.F]
    rfl
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hc)) c

theorem compatible_chart {g : Y.S ⟶ X.S} {W : X.S.affineOpens}
    (hw : g (genericPoint Y.S) ∈ W.val) {V : U.S.affineOpens}
    (π : X.S ⟶ U.S) (h : W.val ≤ π ⁻¹ᵁ V.val)
    (hv : (g ≫ π) (genericPoint Y.S) ∈ V.val) :
    (coords g W hw).comp (π.appLE _ _ h).hom = coords (g ≫ π) V hv := by
  apply chartPoint_injective
  rw [chartPoint_post,chartPoint_coords,chartPoint_coords,Category.assoc]

theorem compatible_open {g : Y.S ⟶ X.S} {W : X.S.affineOpens}
    (hw : g (genericPoint Y.S) ∈ W.val) {V : X.S.affineOpens}
    (h : W.val ≤ V.val) (hv : g (genericPoint Y.S) ∈ V.val) :
    (coords g W hw).comp (Scheme.Hom.appLE (𝟙 X.S) _ _ h).hom = coords g V hv := by
  apply chartPoint_injective
  rw [chartPoint_post _ _ (𝟙 X.S),chartPoint_coords,chartPoint_coords,Category.comp_id]

theorem chooseSpecialized {g : Y.S ⟶ X.S} (hg : OverField g)
    {W : X.S.affineOpens} (hw : g (genericPoint Y.S) ∈ W.val)
    {s} (hs : spans X W s) (h : Partial k Y.F T.F)
    (hm : ∀ a ∈ s, coords g W hw a ∈ h.B) :
    ∃ f : Γ(X.S,W.val) →+* T.F, ∀ a, h.Rel (coords g W hw a) (f a) := by
  obtain ⟨q,hq⟩ := liftRing h.B.val.toRingHom Subtype.val_injective (coords g W hw)
    (fun a => ⟨⟨_,hs _ (coords_linear hg hw) h.B hm a⟩,rfl⟩)
  exact ⟨h.φ.toRingHom.comp q,fun a => ⟨q a,DFunLike.congr_fun hq a,rfl⟩⟩

theorem extendSpecialization [IsAlgClosed Ω] {g : Y.S ⟶ X.S} (hg : OverField g)
    (hy : IsNormal Y.S) (hpy : IsHProjective Y.toSpec)
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (hv : ∀ x y, π (g x) = π (g y))
    (ht : IsNormal T.S) (hpt : IsHProjective T.toSpec) (hdt : topologicalKrullDim T.S = 1)
    {W : X.S.affineOpens} (hw : g (genericPoint Y.S) ∈ W.val)
    {V : U.S.affineOpens} (hle : W.val ≤ π ⁻¹ᵁ V.val)
    (hv' : (g ≫ π) (genericPoint Y.S) ∈ V.val)
    (h : Partial k Y.F T.F) (f : Γ(X.S,W.val) →+* T.F)
    (hf : ∀ a, h.Rel (coords g W hw a) (f a))
    {s} (hs : spans U V s)
    (hconst : ∀ a ∈ s, ∀ y, h.Rel (coords (g ≫ π) V hv' a) y →
      coords (g ≫ π) V hv' a ∈ Set.range (algebraMap Ω Y.F) →
      y ∈ Set.range (algebraMap k T.F)) :
    ∃ q : T.S ⟶ X.S, q ≫ X.toSpec = T.toSpec ∧ (∀ x y, π (q x) = π (q y)) ∧
      T.S.fromSpecStalk (genericPoint T.S) ≫ q = chartPoint W f := by
  let d := f.comp (π.appLE V.val W.val hle).hom
  have hd (a) : h.Rel (coords (g ≫ π) V hv' a) (d a) := by
    rw [← compatible_chart hw π hle hv']
    exact hf _
  have hgp : OverField (g ≫ π) := by
    unfold OverField
    rw [Category.assoc,hπ.2]
    exact hg
  have he (c) : d (scalarMap U V c) = algebraMap k T.F c := by
    apply h.single (hd _)
    rw [coords_linear hgp]
    exact h.scalar c
  have hs' (a) : d a ∈ Set.range (algebraMap k T.F) := by
    apply hs d he ⊥ _ a
    intro b hb
    apply hconst _ hb _ (hd b)
    apply Dimension.CurveTheory.constantOfRegular hpy hy
    intro P
    apply coords_regular _ _ _ hy
    change π (g P.val) ∈ V.val
    rw [hv P.val (genericPoint Y.S)]
    exact hv'
  obtain ⟨u,hu⟩ := liftRing (algebraMap k T.F) (RingHom.injective _) d hs'
  have hul : u.comp (scalarMap U V) = RingHom.id k := by
    ext c
    apply (algebraMap k T.F).injective
    exact (DFunLike.congr_fun hu _).trans (he c)
  have hφ : chartPoint V u ≫ U.toSpec = 𝟙 _ := by
    rw [chartPoint_scalar,hul]
    exact Spec.map_id _
  obtain ⟨q,hq,hq'⟩ := Session1.extendCurve hπ ht hdt hpt (chartPoint V u) hφ
    (chartPoint W f) (by
      rw [← Category.assoc,genericScalars,← chartPoint_pre,hu]
      exact (chartPoint_post _ _ _ _ _).symm)
  refine ⟨q,?_,?_,hq⟩
  · rw [← hπ.2,← Category.assoc,hq',Category.assoc,hφ,Category.comp_id]
  intro x y
  change (q ≫ π) x = (q ≫ π) y
  rw [hq',Scheme.Hom.comp_apply,Scheme.Hom.comp_apply]
  exact congrArg _ (Subsingleton.elim _ _)

end BCHM.BB.Line
end

/-! Specialization of a rational map while preserving charts and marked orders. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Line
attribute [local instance] Variety.scalars
variable {k Ω : Type u} [Field k] [Field Ω] {X U T : Variety k} {Y : Variety Ω}
    [Algebra k Ω] [Algebra k Y.F] [IsScalarTower k Ω Y.F]
    [IsAlgClosed k] [IsAlgClosed Ω]

set_option maxHeartbeats 1500000 in
theorem specializeMap {g : Y.S ⟶ X.S} (hg : OverField g)
    (hy : IsNormal Y.S) (hpy : IsHProjective Y.toSpec) (hdy : topologicalKrullDim Y.S = 1)
    {t : Y.F} (hyt : Parameter Y t)
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (hc : ∀ x y, π (g x) = π (g y))
    (ht : IsNormal T.S) (hpt : IsHProjective T.toSpec) (hdt : topologicalKrullDim T.S = 1)
    {s : T.F} (hts : Parameter T s)
    (S : Finset (Prime Y)) (V : Option S → X.S.affineOpens)
    (hV : ∀ j, g (genericPoint Y.S) ∈ (V j).val)
    (hV₀ : ∀ P ∉ S, g P.val ∈ (V none).val)
    (hV₁ : ∀ P : S, g P.val.val ∈ (V (some P)).val)
    (W : X.S.affineOpens) (hw : g (genericPoint Y.S) ∈ W.val) (hWV : ∀ j, W.val ≤ (V j).val)
    (O : U.S.affineOpens) (hWO : W.val ≤ π ⁻¹ᵁ O.val)
    (D : Finset Γ(X.S,W.val)) :
    ∃ (q : T.S ⟶ X.S) (ι : S ↪ Prime T) (hw' : q (genericPoint T.S) ∈ W.val),
      q ≫ X.toSpec = T.toSpec ∧ (∀ x y, π (q x) = π (q y)) ∧
      (∀ Q ∉ Set.range ι, q Q.val ∈ (V none).val) ∧
      (∀ P : S, q (ι P).val ∈ (V (some P)).val) ∧
      ∀ a ∈ D, (coords g W hw a ≠ 0 → coords q W hw' a ≠ 0) ∧
        ∀ P : S, ord P.val (coords g W hw a) = ord (ι P) (coords q W hw' a) := by
  choose A hA using fun j => hasSpanning X (V j)
  obtain ⟨B,hB⟩ := hasSpanning X W
  obtain ⟨C,hC⟩ := hasSpanning U O
  have ho : (g ≫ π) (genericPoint Y.S) ∈ O.val := hWO hw
  let V' := fun j => (A j).image (coords g (V j) (hV j))
  let F := (B ∪ D).image (coords g W hw) ∪
    (C.image (coords (g ≫ π) O ho) ∪ Finset.univ.biUnion V')
  have hA' (j) (a) (ha : a ∈ A j) : coords g (V j) (hV j) a ∈ F :=
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_univ _,Finset.mem_image_of_mem _ ha⟩))
  obtain ⟨h,ι,hm,hval⟩ := specializeFunctions hyt hts ht hpt hdt hy hpy hdy
    (hasPrime hdt).some (hasPrime hdy).some S F
  obtain ⟨f,hf⟩ := chooseSpecialized hg hw hB h (fun a ha => hm _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ ha))))
  obtain ⟨q,hq,hvert,hq'⟩ := extendSpecialization hg hy hpy π hπ hc ht hpt hdt hw hWO ho h f hf hC
    (by
      rintro a ha _ ⟨p,hp,rfl⟩
      rw [← hp]
      exact (hval p (by
        rw [hp]
        exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)))).2.1)
  have hw' := mem_of_chartPoint q W hq'.symm
  have he : coords q W hw' = f :=
    chartPoint_injective _ ((chartPoint_coords _ _ _).trans hq')
  have hr (a) : h.Rel (coords g W hw a) (coords q W hw' a) := he.symm ▸ hf a
  have hv (j) : q (genericPoint T.S) ∈ (V j).val := hWV j hw'
  have hv' (j) (a) : h.Rel (coords g (V j) (hV j) a) (coords q (V j) (hv j) a) := by
    rw [← compatible_open hw (hWV j),← compatible_open hw' (hWV j)]
    exact hr _
  refine ⟨q,ι,hw',hq,hvert,?_,?_,?_⟩
  · intro Q hQ
    apply inChart ht q hq (hv none) (hA none)
    intro a ha
    obtain ⟨p,hp,hp'⟩ := hv' none a
    rw [← hp']
    apply (hval _ (hp.symm ▸ hA' _ _ ha)).2.2.2 _ Q hQ
    intro P hP
    rw [hp]
    exact coords_regular _ _ _ hy P (hV₀ _ hP) _
  · intro P
    apply inChart ht q hq (hv (some P)) (hA (some P))
    intro a ha
    obtain ⟨p,hp,hp'⟩ := hv' (some P) a
    rw [← hp',← (hval _ (hp.symm ▸ hA' _ _ ha)).2.2.1 P,hp]
    exact coords_regular _ _ _ hy _ (hV₁ P) _
  intro a ha
  obtain ⟨p,hp,hp'⟩ := hr a
  have hu := hval p (by
    rw [hp]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ ha)))
  rw [← hp,← hp']
  exact ⟨hu.1,hu.2.2.1⟩

end BCHM.BB.Line
end

/-! Computing the degree on a curve by local equations relative to a chosen
generic frame, allowing a dominant change of ground field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Line
open Session1
variable {k Ω : Type u} [Field k] [Field Ω] {X T : Variety k} {Y : Variety Ω}

theorem awayFinite {O : Y.S.Opens} (h : genericPoint Y.S ∈ O) :
    ∃ S : Finset (Prime Y), ∀ P ∉ S, P.val ∈ O := by
  have := Y.compact
  have : AlgebraicGeometry.IsNoetherian Y.S := ⟨⟩
  have : Nonempty O := ⟨⟨_,h⟩⟩
  have hfin := (Stacks.Chow.finite_notMem_coheight_eq_one O).preimage
    (Subtype.val_injective (p := fun x : Y.S => Order.coheight x = 1)).injOn
  exact ⟨hfin.toFinset,fun P hp => by
    by_contra hn
    exact hp (hfin.mem_toFinset.mpr ⟨hn,P.property⟩)⟩

variable {f : Y.S ⟶ X.S} {i : X.F →+* Y.F}

def Compatible (f : Y.S ⟶ X.S) (i : X.F →+* Y.F) : Prop :=
  Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
    Spec.map (CommRingCat.ofHom i) ≫ X.S.fromSpecStalk (genericPoint X.S)

theorem Compatible.germ (h : Compatible f i) (y : Y.S) (a : X.S.presheaf.stalk (f y)) :
    i (algebraMap (X.S.presheaf.stalk (f y)) X.S.functionField a) =
      algebraMap (Y.S.presheaf.stalk y) Y.S.functionField (f.stalkMap y a) := by
  let φ : X.S.presheaf.stalk (genericPoint X.S) ⟶ Y.S.presheaf.stalk (genericPoint Y.S) :=
    CommRingCat.ofHom i
  have he : X.S.presheaf.stalkSpecializes (genericPoint_specializes (f y)) ≫ φ =
      f.stalkMap y ≫ Y.S.presheaf.stalkSpecializes (genericPoint_specializes y) := by
    apply Spec.map_injective
    apply (cancel_mono (X.S.fromSpecStalk (f y))).mp
    simp only [Spec.map_comp,Category.assoc,Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk,Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
    exact Eq.symm h
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) a

def ExtendedFrames (f : Y.S ⟶ X.S) (i : X.F →+* Y.F) (M : Divisor X) (B : Divisor Y) : Prop :=
  ∀ (y : Y.S) (a : X.F), LocalEquation M (f y) a → LocalEquation B y (i a)

theorem MixedCartier (hx : IsNormal X.S) (hi : Compatible f i)
    {M : Divisor X} (hm : Cartier M) :
    ∃ B, Cartier B ∧ ExtendedFrames f i M B := by
  choose a ha using fun y => frames_of_cartier hm (f y)
  let d := fun P : Prime Y => (ord P (i (a P.val)) : ℝ)
  have he (P : Prime Y) (b : X.F) (hb : LocalEquation M (f P.val) b) :
      d P = (ord P (i b) : ℝ) := by
    obtain ⟨u,hu,hu'⟩ := ratio_unit hx (ha P.val) hb
    obtain ⟨_,_,ha0,_⟩ := ha P.val
    obtain ⟨_,_,hb0,_⟩ := hb
    have h := hi.germ P.val u
    rw [hu',map_div₀] at h
    have ho := Scheme.ord_algebraMap_eq_zero_of_isUnit (hu.map (f.stalkMap P.val).hom)
    rw [← h,Scheme.ord_div _ ((map_ne_zero_iff _ i.injective).mpr ha0)
      ((map_ne_zero_iff _ i.injective).mpr hb0),sub_eq_zero] at ho
    exact congrArg Int.cast ho
  have hfin : (Function.support d).Finite := by
    obtain ⟨V,hv,hv'⟩ := ha (genericPoint Y.S)
    obtain ⟨S,hS⟩ := awayFinite (O := f ⁻¹ᵁ V) hv
    refine (S.finite_toSet.union (finiteOrderSupport (X := Y) (i (a (genericPoint Y.S))))).subset ?_
    intro P hp
    by_cases h : P ∈ S
    · exact Or.inl h
    right
    intro hz
    change ord P (i (a (genericPoint Y.S))) = 0 at hz
    exact hp ((he _ _ ⟨V,hS P h,hv'⟩).trans (by rw [hz,Int.cast_zero]))
  let B := Finsupp.ofSupportFinite d hfin
  have hb : ExtendedFrames f i M B := by
    rintro y b ⟨V,hv,hb⟩
    exact ⟨f ⁻¹ᵁ V,hv,(map_ne_zero_iff _ i.injective).mpr hb.1,fun P hP =>
      he P b ⟨V,hP,hb⟩⟩
  exact ⟨B,cartier_of_frames fun y => ⟨_,hb y _ (ha y)⟩,hb⟩

theorem Compatible.restrict (h : Compatible f i) {T : Variety Ω}
    (g : T.S ⟶ Y.S) {V : X.S.affineOpens} [Nonempty V.val]
    (hv : (g ≫ f) (genericPoint T.S) ∈ V.val) (a : Γ(X.S,V.val)) :
    RestrictsFunction g (i (X.S.germToFunctionField V.val a)) (coords (g ≫ f) V hv a) := by
  let x := g (genericPoint T.S)
  let b := X.S.presheaf.germ V.val (f x) hv a
  refine ⟨f.stalkMap x b,?_,?_⟩
  · rw [← h.germ]
    exact congrArg i (X.S.algebraMap_germ_eq_germToFunctionField hv a)
  · unfold coords
    rw [Scheme.Hom.stalkMap_comp]
    rfl

variable {q : T.S ⟶ X.S} {D : Divisor X}

theorem assembleRestriction (hx : IsNormal X.S) (hd : Cartier D)
    {t} (ht : LocalEquation D (q (genericPoint T.S)) t)
    {E : Divisor T} (h : ∀ P : Prime T, ∃ a b, LocalEquation D (q P.val) a ∧
      RestrictsFunction q (a/t) b ∧ b ≠ 0 ∧ E P = (ord P b : ℝ)) :
    RestrictsCartier q D E ∧ ((∀ x y, q x = q y) → E = 0) := by
  have ht0 := ht.choose_spec.2.1
  refine ⟨⟨hd,?_,t,1,ht,one_ne_zero,fun P => ?_⟩,?_⟩
  · intro y
    obtain ⟨V,a,hv,ha⟩ := hd (q y)
    have hη : q (genericPoint T.S) ∈ V :=
      (genericPoint_specializes y).mem_open (q ⁻¹ᵁ V).isOpen hv
    obtain ⟨b,hb,hb0⟩ := restrict_ratio hx (f := q) ⟨V,hη,ha⟩ ht
    refine ⟨q ⁻¹ᵁ V,b,hv,hb0,fun P hP => ?_⟩
    obtain ⟨c,d,hc,hd,_,he⟩ := h P
    exact he.trans (congrArg Int.cast (order_agreement hx P hc ⟨V,hP,ha⟩ ha.1 hd hb hb0))
  · obtain ⟨a,b,ha,hb,hb0,he⟩ := h P
    exact ⟨a,b,ha,hb,hb0,by rwa [one_mul]⟩
  intro he
  ext P
  obtain ⟨a,b,ha,hb,hb0,hP⟩ := h P
  have hr : RestrictsFunction q (t/t) 1 :=
    ⟨1,by rw [map_one,div_self ht0],map_one (q.stalkMap _).hom⟩
  have ht' : LocalEquation D (q P.val) t := by rw [he P.val (genericPoint T.S)];exact ht
  rw [hP,order_agreement hx P ha ht' ht0 hb hr one_ne_zero]
  simp [ord]

theorem restrictOrders (hx : IsNormal X.S) (hd : Cartier D)
    {t} (ht : LocalEquation D (q (genericPoint T.S)) t)
    {J : Type u} [Fintype J] (ι : J ↪ Prime T)
    (h₀ : ∀ P ∉ Set.range ι, LocalEquation D (q P.val) t)
    (r : J → ℤ)
    (h : ∀ j, ∃ a b, LocalEquation D (q (ι j).val) a ∧
      RestrictsFunction q (a/t) b ∧ b ≠ 0 ∧ r j = ord (ι j) b) :
    ∃ E, RestrictsCartier q D E ∧ total T E = ∑ j, (r j : ℝ) ∧
      ((∀ x y, q x = q y) → E = 0) := by
  let E := ∑ j, Finsupp.single (ι j) (r j : ℝ)
  have e : RestrictsCartier q D E ∧ ((∀ x y, q x = q y) → E = 0) := by
    apply assembleRestriction hx hd ht
    intro P
    by_cases hp : P ∈ Set.range ι
    · obtain ⟨j,rfl⟩ := hp
      obtain ⟨a,b,ha,hb,hb0,hj⟩ := h j
      refine ⟨a,b,ha,hb,hb0,?_⟩
      simp [E,Finset.sum_apply',Finsupp.single_apply,ι.injective.eq_iff,hj]
    have ht0 := ht.choose_spec.2.1
    refine ⟨t,1,h₀ P hp,⟨1,by rw [map_one,div_self ht0],map_one (q.stalkMap _).hom⟩,one_ne_zero,?_⟩
    have he (j) : ι j ≠ P := fun h => hp ⟨j,h⟩
    simp [E,Finset.sum_apply',Finsupp.single_apply,he,ord]
  refine ⟨E,e.1,?_,e.2⟩
  unfold E
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [total_eq]

end BCHM.BB.Line
end

/-! Simultaneous specialization with prescribed Cartier degrees. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Line
open Session1
attribute [local instance] Variety.scalars
variable {k Ω : Type u} [Field k] [Field Ω] {X T U : Variety k} {Y : Variety Ω}

theorem frameChart {J : Type*} [Fintype J] {M : J → Divisor X} (hm : ∀ j, Cartier (M j))
    (x : X.S) :
    ∃ (V : X.S.affineOpens) (a : J → X.F), x ∈ V.val ∧ ∀ j, EquationOn (M j) V.val (a j) := by
  choose O t hx ht using fun j => hm j x
  let U : X.S.Opens := ⟨⋂ j, (O j : Set X.S),isOpen_iInter_of_finite fun j => (O j).isOpen⟩
  obtain ⟨V,hv,hx',h⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ U from Set.mem_iInter.mpr hx)
  exact ⟨⟨V,hv⟩,t,hx',fun j => ⟨(ht j).1,fun P hp => (ht j).2 P (Set.mem_iInter.mp (h hp) j)⟩⟩

theorem transitionValue (hx : IsNormal X.S) (g : Y.S ⟶ X.S)
    {W : X.S.affineOpens} [Nonempty W.val] (hw : g (genericPoint Y.S) ∈ W.val)
    {D : Divisor X} {a b : X.F} (ha : EquationOn D W.val a) (hb : EquationOn D W.val b) :
    ∃ z : Γ(X.S,W.val), X.S.germToFunctionField W.val z = a/b ∧ coords g W hw z ≠ 0 := by
  have ho (P : Prime X) (hp : P.val ∈ W.val) : 0 ≤ ord P (a/b) := by
    have he := Int.cast_injective (α := ℝ) ((ha.2 P hp).symm.trans (hb.2 P hp))
    rw [ord,Scheme.ord_div _ ha.1 hb.1]
    exact sub_nonneg.mpr he.ge
  obtain ⟨z,hz,_⟩ := regularInCodimensionOne hx W.val (a/b) ho
  obtain ⟨u,hu,hu'⟩ := ratio_unit hx (show LocalEquation D _ a from ⟨_,hw,ha⟩) ⟨_,hw,hb⟩
  have he : X.S.presheaf.germ W.val _ hw z = u :=
    (IsFractionRing.injective _ X.S.functionField)
      (((X.S.algebraMap_germ_eq_germToFunctionField hw z).trans hz).trans hu'.symm)
  refine ⟨z,hz,?_⟩
  change (g.stalkMap _ (X.S.presheaf.germ W.val _ hw z)) ≠ 0
  rw [he]
  exact (hu.map (g.stalkMap _).hom).ne_zero

def MatchesDegree (f : Y.S ⟶ X.S) (i : X.F →+* Y.F) (R : Curve Y)
    (q : T.S ⟶ X.S) (M : Divisor X) : Prop :=
  ∃ (B : Divisor Y) (E : Divisor R.T) (F : Divisor T),
    ExtendedFrames f i M B ∧ RestrictsCartier R.f B E ∧ RestrictsCartier q M F ∧
    total R.T E = total T F ∧ ((∀ x y, q x = q y) → F = 0)

set_option maxHeartbeats 1200000 in
theorem matchByFrames (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {f : Y.S ⟶ X.S} {i : X.F →+* Y.F} (hi : Compatible f i) (R : Curve Y) (q : T.S ⟶ X.S)
    {M : Divisor X} (hm : Cartier M)
    (S : Finset (Prime R.T)) (ι : S ↪ Prime T) (V : Option S → X.S.affineOpens)
    (a : Option S → X.F) (ha : ∀ j, EquationOn M (V j).val (a j))
    (hV₀ : ∀ P ∉ S, f (R.f P.val) ∈ (V none).val)
    (hV₁ : ∀ P : S, f (R.f P.val.val) ∈ (V (some P)).val)
    (hV₀' : ∀ P ∉ Set.range ι, q P.val ∈ (V none).val)
    (hV₁' : ∀ P : S, q (ι P).val ∈ (V (some P)).val)
    {W : X.S.affineOpens} [Nonempty W.val]
    (hw : (R.f ≫ f) (genericPoint R.T.S) ∈ W.val)
    (hw' : q (genericPoint T.S) ∈ W.val)
    (hn : W.val ≤ (V none).val)
    (z : S → Γ(X.S,W.val))
    (hz : ∀ P : S, X.S.germToFunctionField W.val (z P) = a (some P)/a none)
    (hz0 : ∀ P, coords (R.f ≫ f) W hw (z P) ≠ 0)
    (hz0' : ∀ P, coords q W hw' (z P) ≠ 0)
    (ho : ∀ P : S, ord P.val (coords (R.f ≫ f) W hw (z P)) =
      ord (ι P) (coords q W hw' (z P))) :
    MatchesDegree f i R q M := by
  obtain ⟨B,hB,hB'⟩ := MixedCartier hx hi hm
  let r := fun P : S => ord P.val (coords (R.f ≫ f) W hw (z P))
  let u : S ↪ Prime R.T := ⟨Subtype.val,Subtype.val_injective⟩
  have h₀ (P) (hp : P ∉ Set.range u) : LocalEquation B (R.f P.val) (i (a none)) :=
    hB' _ _ ⟨_,hV₀ _ (fun h => hp ⟨⟨P,h⟩,rfl⟩),ha none⟩
  have hη : LocalEquation B (R.f (genericPoint R.T.S)) (i (a none)) :=
    hB' _ _ ⟨_,hn hw,ha none⟩
  obtain ⟨E,hE,hE',_⟩ := restrictOrders hy hB hη u h₀ r (fun P => by
    have h := hi.restrict R.f hw (z P)
    rw [hz,map_div₀] at h
    exact ⟨_,_,hB' _ _ ⟨_,hV₁ P,ha _⟩,h,hz0 P,rfl⟩)
  have h₀' (P) (hp : P ∉ Set.range ι) : LocalEquation M (q P.val) (a none) :=
    ⟨_,hV₀' P hp,ha none⟩
  have hη' : LocalEquation M (q (genericPoint T.S)) (a none) := ⟨_,hn hw',ha none⟩
  obtain ⟨F,hF,hF',hc⟩ := restrictOrders hx hm hη' ι h₀' r (fun P =>
    ⟨_,_,⟨_,hV₁' P,ha _⟩,
      ⟨_,(X.S.algebraMap_germ_eq_germToFunctionField hw' (z P)).trans (hz P),rfl⟩,
      hz0' P,ho P⟩)
  exact ⟨B,E,F,hB',hE,hF,hE'.trans hF'.symm,hc⟩

variable [IsAlgClosed k] [IsAlgClosed Ω] [Algebra k Ω]

set_option maxHeartbeats 1800000 in
theorem specializeFamily (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {f : Y.S ⟶ X.S} {i : X.F →+* Y.F} (hi : Compatible f i) (hf : OverField f)
    (R : Curve Y) (hrat : R.Rational)
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (hv : ∀ x y, π (f (R.f x)) = π (f (R.f y)))
    {t : T.F} (ht : IsNormal T.S) (hp : IsHProjective T.toSpec) (hd : topologicalKrullDim T.S = 1)
    (hparam : Parameter T t)
    {J : Type*} [Fintype J] {M : J → Divisor X} (hm : ∀ j, Cartier (M j)) :
    ∃ q : T.S ⟶ X.S, q ≫ X.toSpec = T.toSpec ∧ (∀ x y, π (q x) = π (q y)) ∧
      ∀ j, MatchesDegree f i R q (M j) := by
  letI : Algebra k R.T.F := (algebraMap Ω R.T.F).comp (algebraMap k Ω) |>.toAlgebra
  have : IsScalarTower k Ω R.T.F := IsScalarTower.of_algebraMap_eq' rfl
  let g := R.f ≫ f
  have hg : OverField g := by
    unfold OverField at hf ⊢
    unfold g
    rw [Category.assoc,hf,← Category.assoc,R.overK]
  let η := genericPoint R.T.S
  choose A b hA hb using fun y => frameChart hm (g y)
  obtain ⟨S,hS⟩ := awayFinite (O := g ⁻¹ᵁ (A η).val) (hA η)
  let y := fun j : Option S => Option.elim j η (fun P => P.val.val)
  let V := fun j => A (y j)
  have hV (j) : g η ∈ (V j).val :=
    (genericPoint_specializes (y j)).mem_open (g ⁻¹ᵁ (V j).val).isOpen (hA _)
  obtain ⟨O,hO,ho,_⟩ := exists_isAffineOpen_mem_and_subset
    (show π (g η) ∈ (⊤ : U.S.Opens) from trivial)
  let B : X.S.Opens := ⟨⋂ j, ((V j).val : Set X.S),
    isOpen_iInter_of_finite fun j => (V j).val.isOpen⟩
  obtain ⟨Z,hZ,hw,hZ'⟩ := exists_isAffineOpen_mem_and_subset
    (show g η ∈ B ⊓ π ⁻¹ᵁ O from ⟨Set.mem_iInter.mpr hV,ho⟩)
  let W : X.S.affineOpens := ⟨Z,hZ⟩
  have : Nonempty W.val := ⟨⟨_,hw⟩⟩
  have hWV (j) : W.val ≤ (V j).val := fun _ h => Set.mem_iInter.mp (hZ' h).1 j
  have eq (j) (m) : EquationOn (M m) W.val (b (y j) m) :=
    ⟨(hb _ _).1,fun P hP => (hb _ _).2 P (hWV j hP)⟩
  choose z hz hz0 using fun (m : J) (P : S) =>
    transitionValue hx g (W := W) hw (eq (some P) m) (eq none m)
  let D := Finset.univ.biUnion (fun m : J => Finset.univ.image (z m))
  have hD (m) (P) : z m P ∈ D := Finset.mem_biUnion.mpr
    ⟨m,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨s,hs⟩ := hrat
  obtain ⟨q,ι,hw',hq,hv',h₀,h₁,hord⟩ := specializeMap hg R.normal R.proper R.dim
    (show Parameter R.T s from hs) π hπ hv ht hp hd hparam S V hV hS
    (fun P => hA _) W hw hWV ⟨O,hO⟩ (hZ'.trans inf_le_right) D
  refine ⟨q,hq,hv',fun m => ?_⟩
  exact matchByFrames hx hy hi R q (hm m) S ι V (fun j => b (y j) m) (fun j => hb _ _)
    hS (fun P => hA _) h₀ h₁ hw hw' (hWV none) (z m) (hz m) (hz0 m)
    (fun P => (hord _ (hD m P)).1 (hz0 m P)) (fun P => (hord _ (hD m P)).2 P)

end BCHM.BB.Line
end
