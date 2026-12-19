module

public import BCHM.Session5.DesFreePull
import BCHM.Session1.FrameRelations
import BCHM.Session1.Restriction
import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary.PrincipalCycle
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Restriction with a specified rational frame. Taking the frame to
be the inverse of a nonvanishing section gives an effective divisor. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.GeneralFibre
open Session1
variable {k : Type u} [Field k] {X Y : Variety k}
variable {f : Y.S ⟶ X.S} {D : Divisor X} {E : Divisor Y} {t : X.F}

def InFrame (f : Y.S ⟶ X.S) (D : Divisor X) (t : X.F) (E : Divisor Y) : Prop :=
  Cartier D ∧ Cartier E ∧ LocalEquation D (f (genericPoint Y.S)) t ∧
    ∀ P : Prime Y, ∀ a : X.F, LocalEquation D (f P.val) a →
      ∃ b, RestrictsFunction f (a/t) b ∧ b ≠ 0 ∧ E P = (ord P b : ℝ)

lemma InFrame.restrict (h : InFrame f D t E) : RestrictsCartier f D E := by
  refine ⟨h.1,h.2.1,t,1,h.2.2.1,one_ne_zero,fun P => ?_⟩
  obtain ⟨a,ha⟩ := frames_of_cartier h.1 (f P.val)
  obtain ⟨b,hb,hb',he⟩ := h.2.2.2 P _ ha
  exact ⟨a,b,ha,hb,hb',by rwa [one_mul]⟩

lemma InFrame.exists (hx : IsNormal X.S) (hd : Cartier D)
    (ht' : LocalEquation D (f (genericPoint Y.S)) t) :
    ∃ E, InFrame f D t E := by
  obtain ⟨U,hU,ht⟩ := ht'
  have ht' : LocalEquation D (f (genericPoint Y.S)) t := ⟨U,hU,ht⟩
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
  refine ⟨Finsupp.ofSupportFinite g fin,hd,?_,ht',fun Q u hu => ?_⟩
  · exact fun y => ⟨f ⁻¹ᵁ V y,b y,hv y,hb y,fun Q hQ => eq y Q hQ⟩
  obtain ⟨O,ho,hu⟩ := hu
  have hη : f (genericPoint Y.S) ∈ O :=
    ((genericPoint_specializes Q.val).map f.continuous).mem_open O.isOpen ho
  obtain ⟨v,hr',hv'⟩ := restrict_ratio hx (f := f) ⟨O,hη,hu⟩ ht'
  refine ⟨v,hr',hv',?_⟩
  exact congrArg Int.cast (order_agreement hx Q ⟨V _,hv _,ha _⟩ ⟨O,ho,hu⟩ hu.1 (hr _) hr' hv')

lemma inverseFrame {s : X.F} {x : X.S} (h : GeneratesAt D 1 s x) :
    LocalEquation D x s⁻¹ := by
  obtain ⟨hs,V,hv,h⟩ := h
  refine ⟨V,hv,inv_ne_zero hs,fun P hp => ?_⟩
  simpa only [Nat.cast_one,one_mul,ord,Scheme.ord_inv,Int.cast_neg] using
    eq_neg_of_add_eq_zero_right (by simpa using h P hp : (ord P s : ℝ) + D P = 0)

lemma InFrame.order (hx : IsNormal X.S) (h : InFrame f D t E)
    {x : Y.S} {a : X.F} (ha : LocalEquation D (f x) a)
    {z : Y.F} (hz : RestrictsFunction f (a/t) z) (hz' : z ≠ 0) :
    LocalEquation E x z := by
  obtain ⟨V,hv,hv'⟩ := ha
  refine ⟨f ⁻¹ᵁ V,hv,hz',fun P hp => ?_⟩
  obtain ⟨w,hw,_,he⟩ := h.2.2.2 P a ⟨V,hp,hv'⟩
  rwa [restrict_unique hw hz] at he

lemma InFrame.nonneg (hx : IsNormal X.S) (h : InFrame f D t E)
    {U : X.S.Opens} (hu : ∀ y : Y.S, f y ∈ U)
    {s : X.F} (hs : IsSection D U 1 s) {z : Y.F} (hz : RestrictsFunction f (s⁻¹/t) z)
    (hz' : z ≠ 0) (hs' : s ≠ 0) (P : Prime Y) : (ord P z : ℝ) ≤ E P := by
  obtain ⟨a,ha⟩ := frames_of_cartier h.1 (f P.val)
  obtain ⟨b,hb,hb',he⟩ := h.2.2.2 P _ ha
  obtain ⟨w,hw⟩ := multiplyGerm hx (hu P.val) (by simpa using ha : LocalEquation (1 • D) _ a) hs
  let u := algebraMap (Y.S.presheaf.stalk P.val) Y.S.functionField (f.stalkMap P.val w)
  have hwu : RestrictsFunction f (a*s) u := hw ▸ restrict_germ f P.val w
  have h' := restrict_mul hwu hz
  rw [← mul_div_assoc,mul_assoc,mul_inv_cancel₀ hs',mul_one] at h'
  have hb'' := restrict_unique hb h'
  have hn := left_ne_zero_of_mul (hb'' ▸ hb' : u*z ≠ 0)
  have hw' : f.stalkMap P.val w ≠ 0 := fun h0 => hn (by unfold u; rw [h0,map_zero])
  have hnn : 0 ≤ ord P u := Scheme.ord_algebraMap_nonneg hw'
  rw [he,hb'',ord,ord,Scheme.ord_mul hn hz',Int.cast_add]
  exact le_add_of_nonneg_left (by exact_mod_cast hnn)

lemma InFrame.actual (hx : IsNormal X.S) {s : X.F} (h : InFrame f D s⁻¹ E)
    {U : X.S.Opens} (hu : ∀ y : Y.S, f y ∈ U)
    (hs : IsSection D U 1 s) (hs' : s ≠ 0) : 0 ≤ E := by
  have hh : RestrictsFunction f (s⁻¹/s⁻¹) 1 :=
    ⟨1,by rw [map_one,div_self (inv_ne_zero hs')],map_one _⟩
  intro P
  simpa [ord] using h.nonneg hx hu hs hh one_ne_zero hs' P

lemma InFrame.generated (hx : IsNormal X.S) (h : InFrame f D t E)
    {U : X.S.Opens} (hu : ∀ y : Y.S, f y ∈ U)
    (hg : ∀ x : Y.S, ∃ s, IsSection D U 1 s ∧ GeneratesAt D 1 s (f x))
    (x : Y.S) : ∃ z, IsSection E ⊤ 1 z ∧ GeneratesAt E 1 z x := by
  obtain ⟨s,hs,hs'⟩ := hg x
  obtain ⟨A,ha,hA⟩ := inverseFrame hs'
  have hη : f (genericPoint Y.S) ∈ A :=
    ((genericPoint_specializes x).map f.continuous).mem_open A.isOpen ha
  obtain ⟨z,hz,hz'⟩ := restrict_ratio hx (f := f) ⟨A,hη,hA⟩ h.2.2.1
  obtain ⟨V,hV,_,he⟩ := h.order hx (inverseFrame hs') hz hz'
  refine ⟨z⁻¹,(unroundedSectionTest _ _ _ _ (inv_ne_zero hz')).mpr ?_,
    inv_ne_zero hz',V,hV,fun P hp => ?_⟩
  · intro P _
    rw [Nat.cast_one,one_mul,ord,Scheme.ord_inv,Int.cast_neg,neg_add_eq_sub,sub_nonneg]
    exact h.nonneg hx hu hs hz hz' hs'.1 P
  simp [he P hp,ord]

end BCHM.NV.GeneralFibre
end
