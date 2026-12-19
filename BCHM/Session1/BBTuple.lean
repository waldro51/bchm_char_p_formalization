module

public import BCHM.Session1.BBFamily
public import BCHM.Session1.BBGeneration
public import BCHM.Session1.BBPlaces
public import BCHM.Session1.BBProduct
public import BCHM.Session1.BoundedPairing
public import Mathlib.AlgebraicGeometry.Birational.RationalMap

/-! A rational map regular on all local rings extends to a morphism. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Products
variable {k : Type u} [Field k] {X V : Variety k}

theorem extendAll (f : Spec V.S.functionField ⟶ X.S)
    (hf : f ≫ X.toSpec = V.S.fromSpecStalk (genericPoint V.S) ≫ V.toSpec)
    (hl : ∀ y, ∃ t : Spec (V.S.presheaf.stalk y) ⟶ X.S,
      Spec.map (V.S.presheaf.stalkSpecializes (genericPoint_specializes y)) ≫ t = f) :
    ∃ g : V.S ⟶ X.S, g ≫ X.toSpec = V.toSpec ∧
      V.S.fromSpecStalk (genericPoint V.S) ≫ g = f := by
  have := X.locallyFiniteType
  have := Line.separated X
  let r := Scheme.RationalMap.ofFunctionField V.toSpec X.toSpec f hf
  have : r.IsOver V.toSpec X.toSpec :=
    (Scheme.RationalMap.equivFunctionFieldOver V.toSpec X.toSpec ⟨f,hf⟩).property
  let p := r.toPartialMap
  have hp : p.IsOver V.toSpec X.toSpec := inferInstance
  have ht : p.domain = ⊤ := by
    refine top_unique fun y _ => ?_
    obtain ⟨t,he⟩ := hl y
    let i := Spec.map (V.S.presheaf.stalkSpecializes (genericPoint_specializes y))
    have := Line.dominantStalk V y
    have hb : t ≫ X.toSpec = V.S.fromSpecStalk y ≫ V.toSpec := by
      apply ext_of_isDominant i
      rw [← Category.assoc,show i ≫ t = f from he,hf,← Category.assoc,
        show i ≫ V.S.fromSpecStalk y = _ from Scheme.SpecMap_stalkSpecializes_fromSpecStalk _]
    let q := Scheme.PartialMap.ofFromSpecStalk V.toSpec X.toSpec t hb
    have hy : y ∈ q.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk _ _ _ _
    have hq : q.fromSpecStalkOfMem hy = t :=
      Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk _ _ _ _
    have hq' : q.toRationalMap = r := by
      apply Scheme.RationalMap.eq_of_fromFunctionField_eq
      rw [Scheme.RationalMap.fromFunctionField_toRationalMap,
        show r.fromFunctionField = f from
        Scheme.RationalMap.fromFunctionField_ofFunctionField _ _ _ _]
      rw [← he,← hq]
      unfold Scheme.PartialMap.fromFunctionField Scheme.PartialMap.fromSpecStalkOfMem
      rw [← Category.assoc]
      apply congrArg (· ≫ q.hom)
      apply (cancel_mono q.domain.ι).mp
      rw [Category.assoc,Scheme.Opens.fromSpecStalkOfMem_ι,Scheme.Opens.fromSpecStalkOfMem_ι,
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact Scheme.RationalMap.mem_domain.mpr ⟨q,hy,hq'⟩
  let e := V.S.isoOfEq ht ≪≫ V.S.topIso
  let g := e.inv ≫ p.hom
  have he : e.inv ≫ p.domain.ι = 𝟙 V.S := by simp [e]
  have hg : p = g.toPartialMap := by
    refine Scheme.PartialMap.ext p g.toPartialMap ht ?_
    change p.hom = e.hom ≫ e.inv ≫ p.hom
    simp only [Iso.hom_inv_id_assoc]
  refine ⟨g,?_,?_⟩
  · change e.inv ≫ p.hom ≫ X.toSpec = V.toSpec
    rw [p.over V.toSpec X.toSpec,← Category.assoc,he,Category.id_comp]
  have heq := (congrArg Scheme.PartialMap.toRationalMap hg).symm.trans
    (Scheme.RationalMap.toRationalMap_toPartialMap r)
  have hh := congrArg Scheme.RationalMap.fromFunctionField heq
  exact (Scheme.PartialMap.fromSpecStalkOfMem_toPartialMap g (genericPoint V.S)).symm.trans
    (hh.trans (Scheme.RationalMap.fromFunctionField_ofFunctionField _ _ _ _))

end BCHM.BB.Products
end

/-! Lifting homogeneous coordinates through the affine patches of the target. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective MvPolynomial
open scoped Classical
universe u
namespace BCHM.BB.Products
open Line Bounded
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {H : Divisor X} {N : ℕ}
  {s : Fin N → X.F} {i : Fin N}

structure Patch (H : Divisor X) (s : Fin N → X.F) (i : Fin N) where
  U : X.S.affineOpens
  ne : Nonempty U.val
  gen : ∀ x, x ∈ U.val ↔ GeneratesAt H 1 (s i) x
  w : Fin N → Γ(X.S,U.val)
  quot : ∀ j, X.S.germToFunctionField U.val (w j) = s j / s i
  surj : Function.Surjective (eval₂Hom (scalarMap X U) w)

theorem patch (h : Embedding H s) (i : Fin N) : Nonempty (Patch H s i) := by
  obtain ⟨U,hne,ha,hg,h⟩ := h.2.2.2 i
  obtain ⟨w,hw,hs⟩ := chartCoordinates (s := s) i U h
  exact ⟨⟨⟨U,ha⟩,hne,hg,w,hw,hs⟩⟩

theorem genInv {x : X.S} {t : X.F} (h : GeneratesAt H 1 t x) :
    LocalEquation H x t⁻¹ := by
  obtain ⟨hn,U,hu,h⟩ := h
  refine ⟨U,hu,inv_ne_zero hn,fun P hP => ?_⟩
  have ht := h P hP
  rw [Nat.cast_one,one_mul] at ht
  rw [ord,Scheme.ord_inv,Int.cast_neg]
  exact eq_neg_of_add_eq_zero_right ht

variable {F : Type u} [Field F] [Algebra k F] {v : Fin N → F}

def OnImage (s : Fin N → X.F) (v : Fin N → F) : Prop :=
  ∀ (i : Fin N), v i ≠ 0 → ∀ p : MvPolynomial (Fin N) k,
    aeval (fun j => s j / s i) p = 0 → aeval (fun j => v j / v i) p = 0

namespace Patch
variable (C : Patch H s i)

theorem germ {x} (hx : x ∈ C.U.val) (j) :
    algebraMap _ X.S.functionField (X.S.presheaf.germ C.U.val x hx (C.w j)) =
      s j / s i := by
  have : Nonempty C.U.val := C.ne
  rw [X.S.algebraMap_germ_eq_germToFunctionField hx,C.quot]

theorem point (h : OnImage s v) (hi : v i ≠ 0) :
    ∃ φ : Γ(X.S,C.U.val) →+* F, φ.comp (scalarMap X C.U) = algebraMap k F ∧
      ∀ j, φ (C.w j) = v j / v i := by
  have : Nonempty C.U.val := C.ne
  let R := Γ(X.S,C.U.val)
  let τ := scalarMap X C.U
  letI := τ.toAlgebra
  let r := (X.S.germToFunctionField C.U.val).hom
  let t := aeval (R := k) C.w
  let a := aeval (R := k) (fun j => v j / v i)
  have hf : Function.Surjective t := C.surj
  have hr : r.comp (algebraMap k R) = algebraMap k X.F := by
    ext c
    change r (algebraMap k Γ(X.S,C.U.val) c) = _
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have hk : RingHom.ker t.toRingHom ≤ RingHom.ker a.toRingHom := by
    intro p hp
    apply RingHom.mem_ker.mpr
    apply h i hi
    have he := congrArg r (show t p = 0 from RingHom.mem_ker.mp hp)
    unfold t at he
    rw [map_zero,aeval_def,eval₂_comp_left,hr,show r ∘ C.w = _ from funext C.quot] at he
    exact he
  let f := AlgHom.liftOfSurjective t hf a hk
  refine ⟨f.toRingHom,RingHom.ext (fun c => f.commutes c),fun j => ?_⟩
  have hx := DFunLike.congr_fun (AlgHom.liftOfSurjective_comp t hf a hk) (MvPolynomial.X j)
  simpa [a,t,f] using hx

theorem regular {R : Type u} [CommRing R] (φ : Γ(X.S,C.U.val) →+* F)
    (hφ : φ.comp (scalarMap X C.U) = algebraMap k F) (r : R →+* F)
    (hs : ∀ c, algebraMap k F c ∈ Set.range r)
    (hv : ∀ j, φ (C.w j) ∈ Set.range r) (w : Γ(X.S,C.U.val)) : φ w ∈ Set.range r := by
  obtain ⟨p,rfl⟩ := C.surj w
  change φ (eval₂ _ C.w p) ∈ Set.range r
  rw [eval₂_comp_left,hφ]
  induction p using MvPolynomial.induction_on with
  | C c => rw [eval₂_C];exact hs c
  | add p q hp hq =>
    obtain ⟨x,hx⟩ := hp
    obtain ⟨y,hy⟩ := hq
    exact ⟨x+y,by rw [map_add,hx,hy,eval₂_add]⟩
  | mul_X p j hp =>
    obtain ⟨x,hx⟩ := hp
    obtain ⟨y,hy⟩ := hv j
    exact ⟨x*y,by rw [map_mul,hx,hy,eval₂_mul,eval₂_X];rfl⟩

end Patch
end BCHM.BB.Products
end

/-! The projective point with given homogeneous coordinates is read in
every patch indexed by a nonzero coordinate. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective MvPolynomial IsLocalRing
open scoped Classical
universe u
namespace BCHM.BB.Products
set_option backward.isDefEq.respectTransparency false
open Line Bounded
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {H : Divisor X} {N : ℕ}
  {s : Fin N → X.F} {i : Fin N} {V : Variety k} {w : Fin N → V.F}

def Reads (H : Divisor X) (s : Fin N → X.F) (w : Fin N → V.F)
    (q : Spec (.of V.F) ⟶ X.S) (i : Fin N) : Prop :=
  ∃ (C : Patch H s i) (φ : Γ(X.S,C.U.val) →+* V.F),
    q = chartPoint C.U φ ∧ φ.comp (scalarMap X C.U) = algebraMap k V.F ∧
      ∀ j, φ (C.w j) = w j / w i

private theorem factor {x : X.S} (b : X.S.presheaf.stalk x →+* V.F)
    (W : X.S.affineOpens) (hx : x ∈ W.val) :
    chartPoint W (b.comp (X.S.presheaf.germ _ _ hx).hom) =
      Spec.map (CommRingCat.ofHom b) ≫ X.S.fromSpecStalk x := by
  unfold chartPoint
  rw [← W.property.fromSpecStalk_eq_fromSpecStalk hx]
  unfold IsAffineOpen.fromSpecStalk
  rw [← Spec.map_comp_assoc]
  rfl

theorem allPatches (he : Embedding H s) {i : Fin N} (hi : w i ≠ 0)
    (C : Patch H s i) (φ : Γ(X.S,C.U.val) →+* V.F)
    (hφ : φ.comp (scalarMap X C.U) = algebraMap k V.F)
    (hv : ∀ j, φ (C.w j) = w j / w i) :
    ∀ j, w j ≠ 0 → Reads H s w (chartPoint C.U φ) j := by
  let q := chartPoint C.U φ
  have hk : q ≫ X.toSpec = Spec.map (CommRingCat.ofHom (algebraMap k V.F)) :=
    (chartPoint_scalar X _ _).trans (by rw [hφ])
  intro j hj
  let x := q (closedPoint V.F)
  let b := (Scheme.stalkClosedPointTo q).hom
  have hb : Spec.map (CommRingCat.ofHom b) ≫ X.S.fromSpecStalk x = q :=
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk _
  have hx : x ∈ C.U.val := chartPoint_mem _ _ _
  let u := fun a => X.S.presheaf.germ _ _ hx (C.w a)
  have hb' : b.comp (X.S.presheaf.germ _ _ hx).hom = φ :=
    chartPoint_injective _ ((factor b C.U hx).trans hb)
  have huet (a) : b (u a) = w a / w i :=
    (DFunLike.congr_fun hb' (C.w a)).trans (hv a)
  have hu : IsUnit (u j) := isUnit_of_map_unit b _
    (isUnit_iff_ne_zero.mpr (by rw [huet];exact div_ne_zero hj hi))
  obtain ⟨D⟩ := patch he j
  have hd : x ∈ D.U.val := (D.gen x).mpr (Pairing.unit_generates
    (genInv ((C.gen x).mp hx)) _ hu (by rw [← div_eq_inv_mul];exact C.germ hx _))
  let v := fun a => X.S.presheaf.germ _ _ hd (D.w a)
  let ψ := b.comp (X.S.presheaf.germ _ _ hd).hom
  have hq : chartPoint D.U ψ = q := (factor b _ hd).trans hb
  refine ⟨D,ψ,hq.symm,?_,fun a => ?_⟩
  · have e := (chartPoint_scalar X D.U ψ).symm.trans ((congrArg (· ≫ X.toSpec) hq).trans hk)
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  have hva : v a * u j = u a := by
    apply IsFractionRing.injective _ X.S.functionField
    rw [map_mul,D.germ hd,C.germ hx,C.germ hx,
      div_mul_div_cancel₀ (he.2.1 j).1]
  change b (v a) = w a / w j
  apply mul_right_cancel₀ (div_ne_zero hj hi)
  rw [← huet j,← map_mul,hva,huet,huet,div_mul_div_cancel₀ hj]

theorem readPoint (he : Embedding H s) (h : OnImage s w) (hw : ∃ i, w i ≠ 0) :
    ∃ q : Spec (.of V.F) ⟶ X.S, q ≫ X.toSpec =
      V.S.fromSpecStalk (genericPoint V.S) ≫ V.toSpec ∧
      ∀ i, w i ≠ 0 → Reads H s w q i := by
  obtain ⟨i,hi⟩ := hw
  obtain ⟨C⟩ := patch he i
  obtain ⟨φ,hφ,hv⟩ := C.point h hi
  exact ⟨chartPoint C.U φ,(chartPoint_scalar X _ _).trans
    ((by rw [hφ] : Spec.map (CommRingCat.ofHom (φ.comp (scalarMap X C.U))) =
      Spec.map (CommRingCat.ofHom (algebraMap k V.F))).trans (genericScalars V).symm),
    allPatches he hi C φ hφ hv⟩

end BCHM.BB.Products
end

/-! A base-point-free tuple satisfying the equations of the embedding gives a
map to the target whose line bundle has the specified local equations. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Products
open Line Bounded
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {H : Divisor X} {N : ℕ}
  {s : Fin N → X.F} {V : Variety k} {w : Fin N → V.F} {D : Divisor V}

theorem mapOfPoint (hv : IsNormal V.S) (he : Embedding H s) (q : Spec (.of V.F) ⟶ X.S)
    (hq : q ≫ X.toSpec = V.S.fromSpecStalk (genericPoint V.S) ≫ V.toSpec)
    (read : ∀ i, w i ≠ 0 → Reads H s w q i)
    (hd : Cartier D) (hs : ∀ i, IsSection D ⊤ 1 (w i))
    (hg : ∀ y, ∃ i, GeneratesAt D 1 (w i) y) :
    ∃ g : V.S ⟶ X.S, g ≫ X.toSpec = V.toSpec ∧ V.S.fromSpecStalk (genericPoint V.S) ≫ g = q ∧ RestrictsCartier g H D ∧
      (∀ y i, GeneratesAt D 1 (w i) y → GeneratesAt H 1 (s i) (g y)) ∧
      ∀ i, w i ≠ 0 → ∀ j, RestrictsFunction g (s j / s i) (w j / w i) := by
  obtain ⟨i,hi⟩ := hg (genericPoint V.S)
  have atPoint (y j) (hj : GeneratesAt D 1 (w j) y) :
      ∃ t : Spec (V.S.presheaf.stalk y) ⟶ X.S,
        Spec.map (V.S.presheaf.stalkSpecializes (genericPoint_specializes y)) ≫ t = q ∧
        GeneratesAt H 1 (s j) (t (IsLocalRing.closedPoint _)) := by
    obtain ⟨C,φ,hφ,hc,hw⟩ := read j hj.1
    let R := V.S.presheaf.stalk y
    let r := algebraMap R V.F
    have hscalar (c : k) : algebraMap k V.F c ∈ Set.range r :=
      ⟨V.S.presheaf.germ ⊤ _ trivial (V.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c)),
        V.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _⟩
    have hr (l) : φ (C.w l) ∈ Set.range r := by
      obtain ⟨u,hu⟩ := Pairing.section_germ hv (genInv hj) (hs l)
      exact ⟨u,hu.trans (by rw [hw,div_eq_inv_mul])⟩
    obtain ⟨ψ,hψ⟩ := liftRing r (IsFractionRing.injective _ _) φ (C.regular φ hc r hscalar hr)
    exact ⟨chartPoint C.U ψ,(chartPoint_pre _ _ r).symm.trans (by rw [hψ,hφ]),
      (C.gen _).mp (chartPoint_mem _ _ _)⟩
  obtain ⟨g,hg',heq⟩ := extendAll q hq (fun y => by
    obtain ⟨j,hj⟩ := hg y
    obtain ⟨t,ht,_⟩ := atPoint y j hj
    exact ⟨t,ht⟩)
  have gen (y j) (hj : GeneratesAt D 1 (w j) y) :
      GeneratesAt H 1 (s j) (g y) := by
    obtain ⟨t,ht,ht'⟩ := atPoint y j hj
    have := Line.dominantStalk V y
    have := Line.separated X
    have ht'' : t = V.S.fromSpecStalk y ≫ g := by
      apply ext_of_isDominant (Spec.map (V.S.presheaf.stalkSpecializes (genericPoint_specializes y)))
      rw [ht,← Category.assoc,Scheme.SpecMap_stalkSpecializes_fromSpecStalk,heq]
    rw [ht''] at ht'
    change GeneratesAt H 1 (s j) (g (V.S.fromSpecStalk y (IsLocalRing.closedPoint _))) at ht'
    rw [Scheme.fromSpecStalk_closedPoint] at ht'
    exact ht'
  have ratio (a) (ha : w a ≠ 0) (b) :
      RestrictsFunction g (s b / s a) (w b / w a) := by
    obtain ⟨C,φ,hφ,hc,hw⟩ := read a ha
    have hmem := mem_of_chartPoint g C.U (hφ.symm.trans heq.symm)
    have hc' : coords g C.U hmem = φ :=
      chartPoint_injective C.U ((chartPoint_coords g C.U hmem).trans (heq.trans hφ))
    exact ⟨_,C.germ hmem b,(DFunLike.congr_fun hc' _).trans (hw b)⟩
  refine ⟨g,hg',heq,⟨he.1,hd,(s i)⁻¹,(w i)⁻¹,genInv (gen _ i hi),
    inv_ne_zero hi.1,fun Q => ?_⟩,gen,ratio⟩
  obtain ⟨j,hj⟩ := hg Q.val
  refine ⟨(s j)⁻¹,w i / w j,genInv (gen _ j hj),?_,div_ne_zero hi.1 hj.1,?_⟩
  · rw [inv_div_inv]
    exact ratio j hj.1 i
  obtain ⟨W,hW,_,h⟩ := genInv hj
  rw [div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ hi.1,one_mul]
  exact h Q hW

theorem tupleMap (hv : IsNormal V.S) (he : Embedding H s) (h : OnImage s w)
    (hd : Cartier D) (hs : ∀ i, IsSection D ⊤ 1 (w i))
    (hg : ∀ y, ∃ i, GeneratesAt D 1 (w i) y) :
    ∃ g : V.S ⟶ X.S, g ≫ X.toSpec = V.toSpec ∧ RestrictsCartier g H D ∧
      (∀ y i, GeneratesAt D 1 (w i) y → GeneratesAt H 1 (s i) (g y)) ∧
      ∀ i, w i ≠ 0 → ∀ j, RestrictsFunction g (s j / s i) (w j / w i) := by
  obtain ⟨i,hi⟩ := hg (genericPoint V.S)
  obtain ⟨q,hq,read⟩ := readPoint he h ⟨i,hi.1⟩
  obtain ⟨g,hg',_,h⟩ := mapOfPoint hv he q hq read hd hs hg
  exact ⟨g,hg',h⟩

end BCHM.BB.Products
end
