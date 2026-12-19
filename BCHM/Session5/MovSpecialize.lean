module

public import BCHM.Session5.MovAtlas
public import BCHM.Session5.MovGeneral
public import BCHM.Session5.MovPoint
import StacksFrontier.AlgebraicGeometry.Etale.FpqcDescentApplication.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Tactic.Positivity

/-! The action of automorphisms of the ground field transports all
linear relations at a marked very general fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.Specialize
open Session1 NR.Projection
variable {k : Type u} [Field k] {X Y W : Variety k}
attribute [local instance] Variety.scalars
variable {π : X.S ⟶ Y.S} {f : W.S ⟶ X.S}

theorem oneChart (t : X.F) :
    ∃ (U : X.S.Opens) (_ : Nonempty U) (s : Γ(X.S,U)),
      genericPoint X.S ∈ U ∧ X.S.germToFunctionField U s = t := by
  obtain ⟨U,hU,s,hs⟩ := X.S.presheaf.exists_germ_eq (x := genericPoint X.S) t
  exact ⟨U,⟨⟨_,hU⟩⟩,s,hU,hs⟩

theorem baseRegular {α : Y.F →ₐ[k] X.F} (hα : NR.FieldMap π α) (z : X.S)
    (h : π z = genericPoint Y.S) (t : Y.F) :
    α t ∈ (algebraMap (X.S.presheaf.stalk z) X.F).range := by
  obtain ⟨U,_,s,hU,rfl⟩ := oneChart t
  have hz : z ∈ π ⁻¹ᵁ U := show π z ∈ U from h.symm ▸ hU
  have : Nonempty (π ⁻¹ᵁ U) := ⟨⟨_,hz⟩⟩
  exact ⟨X.S.presheaf.germ _ _ hz (π.app U s),
    (X.S.algebraMap_germ_eq_germToFunctionField hz _).trans (NR.fieldRestriction hα _).symm⟩

theorem regularAll (E : Subfield X.F) [Countable E] :
    VeryGeneral X fun x => ∀ {W : Variety k} (f : W.S ⟶ X.S), x ∈ Set.range f →
      ∃ φ : E →+* W.F, ∀ t : E, RestrictsFunction f t.val (φ t) := by
  choose U hU s hU' hs using fun t : E => oneChart t.val
  refine (VeryGeneral.ofCountable (fun t : E => fun x : X.S => x ∈ U t)
    (fun t => VeryGeneral.ofOpen _ ⟨_,hU' t⟩)).imp ?_
  rintro x hx W f ⟨w,rfl⟩
  let z := f (genericPoint W.S)
  have hz (t : E) : z ∈ U t :=
    ((genericPoint_specializes w).map f.continuous).mem_open (U t).isOpen (hx t)
  let g (t : E) := X.S.presheaf.germ (U t) z (hz t) (s t)
  have hg (t : E) : algebraMap _ X.F (g t) = t.val :=
    (X.S.algebraMap_germ_eq_germToFunctionField (hz t) (s t)).trans (hs t)
  have hi : Function.Injective (algebraMap (X.S.presheaf.stalk z) X.F) :=
    FaithfulSMul.algebraMap_injective _ _
  let ψ : E →+* X.S.presheaf.stalk z :=
    { toFun := g
      map_one' := hi (by rw [hg,map_one];rfl)
      map_zero' := hi (by rw [hg,map_zero];rfl)
      map_add' := fun t u => hi (by rw [hg,map_add,hg,hg];rfl)
      map_mul' := fun t u => hi (by rw [hg,map_mul,hg,hg];rfl) }
  exact ⟨(f.stalkMap (genericPoint W.S)).hom.comp ψ,fun t => ⟨g t,hg t,rfl⟩⟩

theorem scalarRestrict (hf : f ≫ X.toSpec = W.toSpec) (c : k) :
    RestrictsFunction f (algebraMap k X.F c) (algebraMap k W.F c) := by
  let := (Row.scalar X ⊤).toAlgebra
  have : Nonempty (f ⁻¹ᵁ (⊤ : X.S.Opens)) := ⟨⟨genericPoint W.S,trivial⟩⟩
  have h := onModel_restrict hf (U := ⊤) trivial (algebraMap k Γ(X.S,⊤) c)
  rw [(intoField X ⊤).commutes,(onModel hf ⊤).commutes] at h
  exact h

theorem restrictCompute (hf : f ≫ X.toSpec = W.toSpec)
    {E : Subfield X.F} {φ : E →+* W.F} (hφ : ∀ t : E, RestrictsFunction f t.val (φ t))
    {ι : Type u} [Fintype ι] (a : ι → k) (b : ι → E) :
    RestrictsFunction f (compute a (E.subtype ∘ b)) (compute a (φ ∘ b)) := by
  choose d hd hd' using fun i =>
    restrict_mul (scalarRestrict hf (a i)) (hφ (b i))
  refine ⟨∑ i, d i,?_,?_⟩
  · exact (map_sum _ d _).trans (Finset.sum_congr rfl fun i _ => hd i)
  exact (map_sum (f.stalkMap _).hom d _).trans (Finset.sum_congr rfl fun i _ => hd' i)

theorem restrictSub {a b : X.F} {s t : W.F}
    (h : RestrictsFunction f a s) (h' : RestrictsFunction f b t) :
    RestrictsFunction f (a-b) (s-t) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨v,rfl,rfl⟩ := h'
  exact ⟨u-v,map_sub _ _ _,map_sub (f.stalkMap _).hom _ _⟩

theorem transportZero (hf : f ≫ X.toSpec = W.toSpec)
    {σ : k ≃+* k} (A : FieldAction σ X) (h : A.f (f (genericPoint W.S)) = f (genericPoint W.S))
    {t : X.F} (ht : RestrictsFunction f t 0) : RestrictsFunction f (A.τ t) 0 := by
  obtain ⟨u,rfl,hu⟩ := ht
  obtain ⟨U,hU,s,rfl⟩ := X.S.presheaf.exists_germ_eq u
  let z := f (genericPoint W.S)
  have hz : z ∈ A.f ⁻¹ᵁ U := show A.f z ∈ U from h.symm ▸ hU
  have : Nonempty U := ⟨⟨_,hU⟩⟩
  have : Nonempty (A.f ⁻¹ᵁ U) := ⟨⟨_,hz⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨_,show genericPoint W.S ∈ f ⁻¹ᵁ U from hU⟩⟩
  have : Nonempty (f ⁻¹ᵁ A.f ⁻¹ᵁ U) := ⟨⟨_,show genericPoint W.S ∈ f ⁻¹ᵁ A.f ⁻¹ᵁ U from hz⟩⟩
  have hzero : onModel hf U s = 0 := by
    rw [f.germ_stalkMap_apply] at hu
    exact hu
  have huz : z ∉ X.S.basicOpen s := fun h => ((onModel_nonzero hf hU s).mpr h) hzero
  have hzero' : onModel hf (A.f ⁻¹ᵁ U) (A.f.app U s) = 0 := by
    by_contra hn
    have hm := (onModel_nonzero hf hz _).mp hn
    rw [← A.f.preimage_basicOpen] at hm
    change A.f z ∈ X.S.basicOpen s at hm
    rwa [show A.f z = z from h,iff_false_intro huz] at hm
  rw [X.S.algebraMap_germ_eq_germToFunctionField]
  have he := onModel_restrict hf hz (A.f.app U s)
  rw [hzero'] at he
  exact (show A.τ (X.S.germToFunctionField U s) = _ from NR.fieldRestriction A.generic s).symm ▸ he

theorem invariant (hf : f ≫ X.toSpec = W.toSpec)
    {E : Subfield X.F} {φ : E →+* W.F} (hφ : ∀ t : E, RestrictsFunction f t.val (φ t))
    {K : Subfield k} (h : ∀ σ : k ≃ₐ[K] k, ∃ A : FieldAction σ.toRingEquiv X,
      (∀ t : E, A.τ t = t) ∧ A.f (f (genericPoint W.S)) = f (genericPoint W.S)) :
    Invariant K φ := by
  intro σ ι κ _ _ a b s t he
  obtain ⟨A,hA,hA'⟩ := h σ
  have hu {J : Type u} [Fintype J] (a : J → k) (s : J → E) :
      A.τ (compute a (E.subtype ∘ s)) = compute (σ ∘ a) (E.subtype ∘ s) := by
    simp only [compute,map_sum,map_mul,Function.comp_apply,A.comm,Subfield.coe_subtype,hA]
    rfl
  have hz := restrictSub (restrictCompute hf hφ a s) (restrictCompute hf hφ b t)
  rw [he,sub_self] at hz
  have hz' := transportZero hf A hA' hz
  rw [map_sub,hu,hu] at hz'
  exact sub_eq_zero.mp (restrict_unique (restrictSub (restrictCompute hf hφ (σ ∘ a) s)
    (restrictCompute hf hφ (σ ∘ b) t)) hz')

end BCHM.NV.Specialize
end

/-! Horizontal functions regular at a very general fibre and all
coordinates of the base point can be marked simultaneously. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.Specialize
open Session1 NR.Projection
variable {k : Type u} [Field k] {X Y W : Variety k}
attribute [local instance] Variety.scalars Coordinates.scalars
variable {π : X.S ⟶ Y.S} {f : W.S ⟶ X.S}

theorem valueAtBase (hf : f ≫ X.toSpec = W.toSpec)
    {α : Y.F →ₐ[k] X.F} (hα : NR.FieldMap π α) (C : Coordinates Y)
    (e : Γ(Y.S,C.U) →ₐ[k] k) (he : C.affine.fromSpec (pointEval e) = π (f (genericPoint W.S)))
    (hy : π (f (genericPoint W.S)) ∈ C.U)
    (t : Γ(Y.S,C.U)) : RestrictsFunction f (α (C.germ t)) (algebraMap k W.F (e t)) := by
  let s := t - algebraMap k Γ(Y.S,C.U) (e t)
  have hzero : π (f (genericPoint W.S)) ∉ Y.S.basicOpen s := by
    rw [← he,C.basicEquivalence]
    simp [s,e.commutes]
  let U := π ⁻¹ᵁ C.U
  have : Nonempty U := ⟨⟨f (genericPoint W.S),hy⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint W.S,hy⟩⟩
  have h : onModel hf U (π.app C.U s) = 0 := by
    by_contra hn
    have hh := (onModel_nonzero hf (show f (genericPoint W.S) ∈ U from hy) _).mp hn
    rw [← π.preimage_basicOpen] at hh
    exact hzero hh
  have hres := onModel_restrict hf (show f (genericPoint W.S) ∈ U from hy) (π.app C.U s)
  rw [h] at hres
  have hres' : RestrictsFunction f (α (C.germ s)) 0 := by
    change RestrictsFunction f (α.toRingHom (Y.S.germToFunctionField C.U s)) 0
    rw [NR.fieldRestriction hα]
    exact hres
  rw [show s = _ from rfl,map_sub,C.germ_map,map_sub,α.commutes] at hres'
  have h' := restrictSub (scalarRestrict hf (e t)) (by
    obtain ⟨r,hr,hr'⟩ := hres'
    exact (show RestrictsFunction f (-(α (C.germ t)-algebraMap k X.F (e t))) 0 from
      ⟨-r,by rw [map_neg,hr],by rw [map_neg,hr',neg_zero]⟩))
  simpa using h'

theorem onFibre (x : X.S) (hr : Set.range f = π ⁻¹' {π x})
    {σ : k ≃+* k} (A : FieldAction σ X) (B : FieldAction σ Y)
    (h : A.f ≫ π = π ≫ B.f) (hb : B.f (π x) = π x) :
    A.f (f (genericPoint W.S)) = f (genericPoint W.S) := by
  let z := f (genericPoint W.S)
  have hz : π z = π x := hr.le (Set.mem_range_self _)
  have hh (y : X.S) (hy : π y = π x) : z ⤳ y := by
    obtain ⟨w,rfl⟩ := hr.ge (show y ∈ π ⁻¹' {π x} from hy)
    exact (genericPoint_specializes w).map f.continuous
  have ha : z ⤳ A.f z := hh _ (by
    rw [← Scheme.Hom.comp_apply,h,Scheme.Hom.comp_apply,hz,hb])
  have ha' : z ⤳ inv A.f z := hh _ (by
    apply B.f.isOpenEmbedding.injective
    rw [hb,← Scheme.Hom.comp_apply π B.f,← h,← Scheme.Hom.comp_apply,← Category.assoc,IsIso.inv_hom_id,Category.id_comp,hz])
  have h' := ha'.map A.f.continuous
  rw [← Scheme.Hom.comp_apply (inv A.f) A.f,IsIso.inv_hom_id] at h'
  exact (h'.antisymm ha).eq

theorem markedActions (hπ : π ≫ Y.toSpec = X.toSpec) (C : Coordinates Y)
    (R : Set X.F) (hR : R.Countable) :
    ∃ (E : Subfield X.F) (S : Set k), Countable E ∧ R ⊆ E ∧
      (∀ c ∈ S, algebraMap k X.F c ∈ E) ∧
      ∀ σ : k ≃+* k, (∀ c ∈ S, σ c = c) →
      ∃ (A : FieldAction σ X) (B : FieldAction σ Y), (∀ t : E, A.τ t = t) ∧
        (∀ z ∈ C.functions, B.τ z = z) ∧ A.f ≫ π = π ≫ B.f := by
  obtain ⟨T,V,hT,hV,h⟩ := markMorphism π hπ
  obtain ⟨S₁,hS₁,h₁⟩ := actionWithMarks X (R ∪ T) (hR.union hT)
  obtain ⟨S₂,hS₂,h₂⟩ := actionWithMarks Y (C.functions ∪ V)
    ((C.S.countable_toSet.image _).union hV)
  let S := S₁ ∪ S₂
  let L := R ∪ algebraMap k X.F '' S
  let E := Subfield.closure L
  obtain ⟨E',hE',hE⟩ := countableFieldOfDefinition L
    (hR.union ((hS₁.union hS₂).image _))
  have : Countable E := ((Set.countable_coe_iff.mp hE).mono
    (show (E : Set X.F) ⊆ E' from Subfield.closure_le.mpr hE')).to_subtype
  refine ⟨E,S,inferInstance,fun _ ht => Subfield.subset_closure (.inl ht),
    fun c hc => Subfield.subset_closure (.inr (Set.mem_image_of_mem _ hc)),fun σ hσ => ?_⟩
  obtain ⟨A,hA⟩ := h₁ σ fun c hc => hσ c (.inl hc)
  obtain ⟨B,hB⟩ := h₂ σ fun c hc => hσ c (.inr hc)
  have hl : E ≤ A.τ.toRingHom.eqLocusField (RingHom.id _) := by
    apply Subfield.closure_le.mpr
    rintro x (hx|⟨c,hc,rfl⟩)
    · exact hA x (.inl hx)
    exact (A.comm c).trans (congrArg _ (hσ c hc))
  exact ⟨A,B,fun t => hl t.property,fun z hz => hB _ (.inl hz),
    h σ A B (fun z hz => hA _ (.inr hz)) (fun z hz => hB _ (.inr hz))⟩

theorem dataAt [IsAlgClosed k] {n : ℕ} {D : Fin n → Divisor X} (A : Atlas D)
    (hπ : π ≫ Y.toSpec = X.toSpec) (hs : Function.Surjective π) :
    VeryGeneral X fun x => IsClosed ({x} : Set X.S) → ∀ {W : Variety k} (f : W.S ⟶ X.S),
      f ≫ X.toSpec = W.toSpec → Set.range f = π ⁻¹' {π x} → Nonempty (Data A π f) := by
  obtain ⟨C,hC⟩ := coordinatesAtPoint (X := Y) (genericPoint Y.S)
  obtain ⟨α,hα⟩ := NR.genericFieldMap hπ hs.denseRange
  obtain ⟨E,S,_,hr,hs',ha⟩ := markedActions hπ C (A.marks ∪ α '' C.functions)
    (A.countableMarks.union ((C.S.countable_toSet.image _).image _))
  have hu := VeryGeneral.ofCountable (fun i x => x ∈ A.U i)
    (fun i => VeryGeneral.ofOpen _ (Set.nonempty_coe_sort.mp (A.nonempty i)))
  have hv := (VeryGeneral.ofOpen C.U ⟨_,hC⟩).pull π hπ hs.denseRange
  refine (((regularAll E).inter hu).inter hv).imp ?_
  rintro x ⟨⟨hx,hU⟩,hy⟩ hc W f hf hh
  have hr' := hh.ge (show x ∈ π ⁻¹' {π x} from rfl)
  obtain ⟨φ,hφ⟩ := hx f hr'
  let y := π (f (genericPoint W.S))
  have he : y = π x := hh.le (Set.mem_range_self _)
  have hy' : y ∈ C.U := he.symm ▸ hy
  have hc' : IsClosed ({y} : Set Y.S) := by rw [he]; exact NR.closedImage π hπ x hc
  obtain ⟨e,he'⟩ := C.pointInChart y hc' hy'
  let B := α.toRingHom.fieldRange.comap E.subtype
  let K := (B.map φ).comap (algebraMap k W.F)
  have hk (c : k) (hc : c ∈ S) : c ∈ K := by
    let d : E := ⟨_,hs' c hc⟩
    exact Subfield.mem_comap.mpr (Subfield.mem_map.mpr ⟨d,
      Subfield.mem_comap.mpr (RingHom.mem_fieldRange.mpr ⟨algebraMap k Y.F c,α.commutes c⟩),
      restrict_unique (hφ d) (scalarRestrict hf c)⟩)
  have ht (i : C.S) : e (C.generators i) ∈ K := by
    let d : E := ⟨_,hr (.inr (Set.mem_image_of_mem α
      (show C.germ (C.generators i) ∈ C.functions from ⟨_,i.property,rfl⟩)))⟩
    exact Subfield.mem_comap.mpr (Subfield.mem_map.mpr ⟨d,
      Subfield.mem_comap.mpr (RingHom.mem_fieldRange.mpr ⟨C.germ (C.generators i),rfl⟩),
      restrict_unique (hφ d) (valueAtBase hf hα C e he' hy' _)⟩)
  refine ⟨⟨E,K,φ,B,fun z hz => hr (.inl hz),hφ,?_,
    fun _ h => Subfield.mem_map.mp (Subfield.mem_comap.mp h),?_,?_⟩⟩
  · apply invariant hf hφ
    intro σ
    obtain ⟨U,V,hU,hV,heq⟩ := ha σ.toRingEquiv (fun c hc => σ.commutes ⟨c,hk c hc⟩)
    have hh' := C.transportedPoint (σ := σ.symm) V hV e e
      (fun i => σ.symm.commutes ⟨_,ht i⟩)
    rw [he',he] at hh'
    exact ⟨U,hU,onFibre x hh U V heq hh'⟩
  · intro P hp d hd
    obtain ⟨b,hb⟩ := RingHom.mem_fieldRange.mp (Subfield.mem_comap.mp hd)
    change α b = d.val at hb
    rw [← hb]
    exact baseRegular hα _ hp _
  intro i
  obtain ⟨w,rfl⟩ := hr'
  exact ((genericPoint_specializes w).map f.continuous).mem_open (A.U i).isOpen (hU i)

end BCHM.NV.Specialize
end
