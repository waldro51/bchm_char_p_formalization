module

public import BCHM.Types.BendBreak
public import BCHM.Session1.RealDegree
import BCHM.Session1.BBRegularFrame
import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary.PrincipalCycle
import Mathlib.Tactic.Linarith

/-! Restricting the canonical class along a curve in the regular locus. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BB
open Session1
variable {k : Type u} [Field k] {X : Variety k} {K B : Divisor X}

private theorem unitEquation {x : X.S} (h : x ∉ support K) : LocalEquation K x 1 := by
  refine equationOfOrder K x 1 one_ne_zero fun P hp => ?_
  have hz : K P = 0 := by
    by_contra hn
    exact h (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hn,
      specializes_iff_mem_closure.mp hp⟩)
  simp [hz,ord]

private def Frames (C : Curve X) (D : Divisor X) (G : Divisor C.T) : Prop :=
  ∀ Q : Prime C.T, ∃ a b, LocalEquation D (C.f Q.val) a ∧ RestrictsFunction C.f a b ∧
    b ≠ 0 ∧ G Q = (ord Q b : ℝ)

/-- Local equations along the image suffice when the generic image avoids
the support, even if the divisor is not Cartier elsewhere on the variety. -/
private theorem framesExist (hx : IsNormal X.S) (C : Curve X) (D : Divisor X)
    (hl : ∀ y, ∃ a, LocalEquation D (C.f y) a)
    (ht : LocalEquation D (C.f (genericPoint C.T.S)) 1) :
    ∃ G, Cartier G ∧ Frames C D G := by
  have loc (y : C.T.S) : ∃ (V : X.S.Opens) (a : X.F) (b : C.T.F), C.f y ∈ V ∧
      EquationOn D V a ∧ RestrictsFunction C.f (a/1) b ∧ b ≠ 0 := by
    obtain ⟨a,V,hv,ha⟩ := hl y
    have hη : C.f (genericPoint C.T.S) ∈ V :=
      (genericPoint_specializes y).mem_open (C.f ⁻¹ᵁ V).isOpen hv
    obtain ⟨b,hr,hb⟩ := restrict_ratio hx ⟨V,hη,ha⟩ ht
    exact ⟨V,a,b,hv,ha,hr,hb⟩
  choose V a b hv ha hr hb using loc
  let g := fun Q : Prime C.T => (ord Q (b Q.val) : ℝ)
  have eq (y : C.T.S) (Q : Prime C.T) (hQ : C.f Q.val ∈ V y) : g Q = (ord Q (b y) : ℝ) :=
    congrArg Int.cast (order_agreement hx Q ⟨V _,hv _,ha _⟩ ⟨V y,hQ,ha y⟩
      (ha _).1 (hr _) (hr y) (hb y))
  have fin : (Function.support g).Finite := by
    obtain ⟨U,hU,hU'⟩ := ht
    have := C.T.compact
    have : AlgebraicGeometry.IsNoetherian C.T.S := ⟨⟩
    have : Nonempty (C.f ⁻¹ᵁ U) := ⟨⟨genericPoint C.T.S,hU⟩⟩
    refine ((Stacks.Chow.finite_notMem_coheight_eq_one (C.f ⁻¹ᵁ U)).preimage
      (Subtype.val_injective (p := fun x : C.T.S => Order.coheight x = 1)).injOn).subset ?_
    intro Q hQ
    refine ⟨fun hm => hQ ?_,Q.property⟩
    have h1 : RestrictsFunction C.f (1/1) 1 :=
      ⟨1,by simp, map_one (C.f.stalkMap _).hom⟩
    have hz := order_agreement hx Q ⟨V _,hv _,ha _⟩ ⟨U,hm,hU'⟩
      one_ne_zero (hr _) h1 one_ne_zero
    simp [g,hz,show ord Q 1 = 0 by simp [ord]]
  refine ⟨Finsupp.ofSupportFinite g fin, ?_,fun Q => ?_⟩
  · exact fun y => ⟨C.f ⁻¹ᵁ V y,b y,hv y,hb y,fun Q hQ => eq y Q hQ⟩
  exact ⟨a _,b _,⟨V _,hv _,ha _⟩,by simpa using hr Q.val,hb _,rfl⟩

private theorem frameInequality (hx : IsNormal X.S) (C : Curve X) (hb : 0 ≤ B)
    (m : ℕ) (D E : Divisor C.T) (hd : Frames C K D) (he : Frames C (m • (K+B)) E) :
    (m : ℝ) * total C.T D ≤ total C.T E := by
  suffices h : 0 ≤ total C.T (E - (m : ℝ) • D) by
    simpa [map_sub,map_smul,sub_nonneg] using h
  rw [total_eq,Finsupp.sum]
  refine Finset.sum_nonneg fun Q _ => ?_
  obtain ⟨a,b,⟨V,hv,ha,hk⟩,hr,hb',hD⟩ := hd Q
  obtain ⟨s,t,⟨U,hu,hs,he⟩,ht,ht',hE⟩ := he Q
  have hlo (P : Prime X) (hp : P.val ∈ U ⊓ V) : 0 ≤ ord P (s/a^m) := by
    have h := he P hp.1
    rw [Finsupp.smul_apply,nsmul_eq_mul,Finsupp.add_apply,hk P hp.2] at h
    have h' : (m : ℝ) * ord P a ≤ ord P s := by
      rw [← h]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hb P)) (Nat.cast_nonneg _)
    rw [ord,Scheme.ord_div _ hs (pow_ne_zero _ ha),Scheme.ord_pow,sub_nonneg]
    exact_mod_cast h'
  obtain ⟨u,hu'⟩ := germ_of_order_nonneg hx (V := U ⊓ V) ⟨hu,hv⟩ _ hlo
  have hu'' := restrict_germ C.f Q.val u
  rw [hu'] at hu''
  have hbp : RestrictsFunction C.f (a^m) (b^m) := by
    obtain ⟨w,rfl,rfl⟩ := hr
    exact ⟨w^m,map_pow _ _ _,map_pow (C.f.stalkMap _).hom _ _⟩
  have heq := restrict_mul hu'' hbp
  rw [div_mul_cancel₀ _ (pow_ne_zero _ ha)] at heq
  let v := C.f.stalkMap Q.val u
  have heq' : t = algebraMap _ C.T.S.functionField v * b^m := restrict_unique ht heq
  have hv' : v ≠ 0 := fun h => ht' (by rw [heq',h,map_zero,zero_mul])
  rw [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,hD,hE,heq',ord,
    Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero hv') (pow_ne_zero _ hb'),
    Scheme.ord_pow, Int.cast_add,Int.cast_mul, Int.cast_natCast,ord,add_sub_cancel_right]
  exact_mod_cast Scheme.ord_algebraMap_nonneg hv'

theorem canonicalEstimate [IsAlgClosed k] (hx : IsNormal X.S)
    (C : Curve X) (hk : IsCanonical K) (hb : 0 ≤ B) (hq : QCartier (K+B))
    (hr : RCartier (K+B)) (hs : ∀ x, IsRegularLocalRing (X.S.presheaf.stalk (C.f x)))
    (hK : C.f (genericPoint C.T.S) ∉ support K)
    (hB : C.f (genericPoint C.T.S) ∉ support B) :
    ∃ d : ℝ, CanonicalDegree C K (-d) ∧ -degree C (K+B) ≤ d := by
  have hi : IntegralDiv K := by
    obtain ⟨_,_,_,_,h⟩ := hk
    intro P
    obtain ⟨z,hz,_⟩ := h P
    exact ⟨z,hz⟩
  obtain ⟨D,_,hd⟩ := framesExist hx C K (fun y => equationAtRegular hx (hs y) K hi) (unitEquation hK)
  refine ⟨-(total C.T D),⟨hk,hs,1,D,unitEquation hK,neg_neg _,?_⟩,?_⟩
  · intro Q
    obtain ⟨a,b,ha,hr,hb',he⟩ := hd Q
    exact ⟨a,b,ha,by simpa using hr,hb',he⟩
  obtain ⟨m,hm,hm'⟩ := hq
  have hη : LocalEquation (m • (K+B)) (C.f (genericPoint C.T.S)) 1 := by
    obtain ⟨U,hu,_,h₁⟩ := unitEquation hK
    obtain ⟨V,hv,_,h₂⟩ := unitEquation hB
    exact ⟨U ⊓ V,⟨hu,hv⟩,one_ne_zero,fun P hp => by simp [h₁ P hp.1,h₂ P hp.2,ord]⟩
  obtain ⟨E,hE,he⟩ := framesExist hx C (m • (K+B)) (fun y => by
    obtain ⟨V,a,hv,ha⟩ := hm' (C.f y)
    exact ⟨a,V,hv,ha⟩) hη
  have hres : RestrictsCartier C.f (m • (K+B)) E := by
    refine ⟨hm',hE,1,1,hη,one_ne_zero,fun Q => ?_⟩
    obtain ⟨a,b,ha,hr,hb',hf⟩ := he Q
    exact ⟨a,b,ha,by simpa using hr,hb',by simpa using hf⟩
  have heq : degree C (m • (K+B)) = total C.T E :=
    (degreeRestriction C _ (realCartier hm') hx).2 E
      ⟨1,fun _ => 1,fun _ => _,fun _ => _,fun _ => hres,by simp,by simp⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ,degree_smul hx C hr] at heq
  have hle := frameInequality hx C hb m D E hd he
  rw [← heq] at hle
  exact neg_le_neg ((mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hm : 0 < (m : ℝ))).mp hle)

end BCHM.BB
