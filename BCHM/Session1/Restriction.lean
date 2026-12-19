module

public import BCHM.Divisors
public import BCHM.Session1.Linear
import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary.PrincipalCycle
import Mathlib.Tactic.FieldSimp

/-! Restricting Cartier frames along a map with arbitrary generic image. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session1

variable {k : Type u} [Field k] {X Y : Variety k} {f : Y.S ⟶ X.S}
  {D : Divisor X} {a b t : X.F} {s r : Y.F}

theorem germ_of_order_nonneg (hx : IsNormal X.S) {V : X.S.Opens} {x : X.S} (h : x ∈ V)
    (a : X.F) (ha : ∀ P : Prime X, P.val ∈ V → 0 ≤ ord P a) :
    ∃ u : X.S.presheaf.stalk x, algebraMap (X.S.presheaf.stalk x) X.S.functionField u = a := by
  have : Nonempty V := ⟨⟨x, h⟩⟩
  obtain ⟨u, hu, _⟩ := regularInCodimensionOne hx V a ha
  exact ⟨X.S.presheaf.germ V x h u, (X.S.algebraMap_germ_eq_germToFunctionField h _).trans hu⟩

theorem germ_unit_of_order_zero (hx : IsNormal X.S) {V : X.S.Opens} {x : X.S} (h : x ∈ V)
    (a : X.F) (hne : a ≠ 0) (ha : ∀ P : Prime X, P.val ∈ V → ord P a = 0) :
    ∃ u : X.S.presheaf.stalk x, IsUnit u ∧
      algebraMap (X.S.presheaf.stalk x) X.S.functionField u = a := by
  obtain ⟨u, hu⟩ := germ_of_order_nonneg hx h a (fun P hP => (ha P hP).ge)
  obtain ⟨v, hv⟩ := germ_of_order_nonneg hx h a⁻¹ (fun P hP => by
    rw [ord, Scheme.ord_inv, show Scheme.ord a P.val = 0 from ha P hP, neg_zero])
  refine ⟨u, isUnit_iff_exists_inv.mpr ⟨v, ?_⟩, hu⟩
  apply FaithfulSMul.algebraMap_injective _ X.S.functionField
  rw [map_mul, hu, hv, mul_inv_cancel₀ hne, map_one]

theorem ratio_unit (hx : IsNormal X.S) {x : X.S}
    (ha : LocalEquation D x a) (hb : LocalEquation D x b) :
    ∃ u : X.S.presheaf.stalk x, IsUnit u ∧
      algebraMap (X.S.presheaf.stalk x) X.S.functionField u = a/b := by
  obtain ⟨V, hv, ha0, hea⟩ := ha
  obtain ⟨W, hw, hb0, heb⟩ := hb
  refine germ_unit_of_order_zero hx (V := V ⊓ W) ⟨hv, hw⟩ _ (div_ne_zero ha0 hb0)
    (fun P hP => ?_)
  rw [ord, Scheme.ord_div _ ha0 hb0, sub_eq_zero]
  exact Int.cast_injective (α := ℝ) ((hea P hP.1).symm.trans (heb P hP.2))

theorem restrict_unique (h : RestrictsFunction f a s) (h' : RestrictsFunction f a r) : s = r := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨v, hv, rfl⟩ := h'
  rw [FaithfulSMul.algebraMap_injective _ _ (hu.trans hv.symm)]

theorem restrict_mul (h : RestrictsFunction f a s) (h' : RestrictsFunction f b r) :
    RestrictsFunction f (a*b) (s*r) := by
  obtain ⟨u, rfl, rfl⟩ := h
  obtain ⟨v, rfl, rfl⟩ := h'
  exact ⟨u*v, map_mul _ _ _, map_mul (f.stalkMap _).hom _ _⟩

/-- Restriction of a germ is compatible with generization to the generic point. -/
theorem restrict_germ (f : Y.S ⟶ X.S) (y : Y.S) (u : X.S.presheaf.stalk (f y)) :
    RestrictsFunction f (algebraMap (X.S.presheaf.stalk (f y)) X.S.functionField u)
      (algebraMap (Y.S.presheaf.stalk y) Y.S.functionField (f.stalkMap y u)) := by
  have h : genericPoint Y.S ⤳ y := (genericPoint_spec Y.S).specializes trivial
  have h' : genericPoint X.S ⤳ f (genericPoint Y.S) := (genericPoint_spec X.S).specializes trivial
  refine ⟨X.S.presheaf.stalkSpecializes (f.base.hom.map_specializes h) u, ?_,
    f.stalkSpecializes_stalkMap_apply _ _ h u⟩
  exact congrArg (fun g => (g : X.S.presheaf.stalk (f y) ⟶ X.S.functionField) u)
    (X.S.presheaf.stalkSpecializes_comp h' (f.base.hom.map_specializes h))

theorem restrict_ratio (hx : IsNormal X.S)
    (ha : LocalEquation D (f (genericPoint Y.S)) a)
    (ht : LocalEquation D (f (genericPoint Y.S)) t) :
    ∃ s : Y.F, RestrictsFunction f (a/t) s ∧ s ≠ 0 := by
  obtain ⟨u, hu, he⟩ := ratio_unit hx ha ht
  exact ⟨_, ⟨u, he, rfl⟩, (hu.map (f.stalkMap _).hom).ne_zero⟩

theorem order_agreement (hx : IsNormal X.S) (Q : Prime Y)
    (ha : LocalEquation D (f Q.val) a) (hb : LocalEquation D (f Q.val) b)
    (hb0 : b ≠ 0)
    (hs : RestrictsFunction f (a/t) s) (hr : RestrictsFunction f (b/t) r)
    (hr0 : r ≠ 0) : ord Q s = ord Q r := by
  obtain ⟨u, hu, he⟩ := ratio_unit hx ha hb
  have hg := restrict_germ f Q.val u
  rw [he] at hg
  have h := restrict_mul hg hr
  rw [div_mul_div_cancel₀ hb0] at h
  have hv := hu.map (f.stalkMap Q.val).hom
  rw [restrict_unique hs h, ord, Scheme.ord_mul
    (Scheme.algebraMap_functionField_ne_zero hv.ne_zero) hr0,
    Scheme.ord_algebraMap_eq_zero_of_isUnit hv, zero_add]
  rfl

theorem restrictCartier_exists (hx : IsNormal X.S) (f : Y.S ⟶ X.S) (hd : Cartier D) :
    ∃ G, RestrictsCartier f D G := by
  obtain ⟨U, t, hU, ht⟩ := hd (f (genericPoint Y.S))
  have ht' : LocalEquation D (f (genericPoint Y.S)) t := ⟨U, hU, ht⟩
  have loc (y : Y.S) : ∃ (V : X.S.Opens) (a : X.F) (b : Y.F), f y ∈ V ∧
      EquationOn D V a ∧ RestrictsFunction f (a/t) b ∧ b ≠ 0 := by
    obtain ⟨V, a, hv, ha⟩ := hd (f y)
    have hη : f (genericPoint Y.S) ∈ V :=
      ((genericPoint_spec Y.S).specializes (Set.mem_univ y)).mem_open (f ⁻¹ᵁ V).isOpen hv
    obtain ⟨b, hr, hb⟩ := restrict_ratio hx ⟨V, hη, ha⟩ ht'
    exact ⟨V, a, b, hv, ha, hr, hb⟩
  choose V a b hv ha hr hb using loc
  let g := fun Q : Prime Y => (ord Q (b Q.val) : ℝ)
  have eq (y : Y.S) (Q : Prime Y) (hQ : f Q.val ∈ V y) : g Q = (ord Q (b y) : ℝ) :=
    congrArg Int.cast (order_agreement hx Q ⟨V _, hv _, ha _⟩ ⟨V y, hQ, ha y⟩
      (ha _).1 (hr _) (hr y) (hb y))
  have fin : (Function.support g).Finite := by
    have := Y.compact
    have : AlgebraicGeometry.IsNoetherian Y.S := ⟨⟩
    have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint Y.S, hU⟩⟩
    refine ((Stacks.Chow.finite_notMem_coheight_eq_one (f ⁻¹ᵁ U)).preimage
      (Subtype.val_injective (p := fun x : Y.S => Order.coheight x = 1)).injOn).subset ?_
    intro Q hQ
    refine ⟨fun hm => hQ ?_, Q.property⟩
    have h1 : RestrictsFunction f (t/t) 1 :=
      ⟨1, by rw [map_one, div_self ht.1], map_one (f.stalkMap _).hom⟩
    have hz := order_agreement hx Q ⟨V _, hv _, ha _⟩ ⟨U, hm, ht⟩
      ht.1 (hr _) h1 one_ne_zero
    simp [g, hz, show ord Q 1 = 0 by simp [ord]]
  refine ⟨Finsupp.ofSupportFinite g fin, hd, ?_, t, 1, ht', one_ne_zero, fun Q => ?_⟩
  · exact fun y => ⟨f ⁻¹ᵁ V y, b y, hv y, hb y, fun Q hQ => eq y Q hQ⟩
  · exact ⟨a _, b _, ⟨V _, hv _, ha _⟩, hr _, hb _, by rw [one_mul]; rfl⟩

end BCHM.Session1
end
end
