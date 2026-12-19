module

public import BCHM.Session5.CurveRestrictions
public import BCHM.Session5.Completion
import BCHM.Session1.FrameRelations
import BCHM.Session1.BBRestriction
import BCHM.Session2.Sections
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.FunctionFieldMap
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Boundary ambiguity for a curve family. Over the open parameter curve,
two classes have the same restriction precisely up to twisting by a
principal divisor and a divisor on its finite boundary. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.NR.Family
open Completion NV Session1
variable {k : Type u} [Field k] {X Y T C : Variety k}

def Takes (Q : Product X C) (D : Divisor Q.W) (i : T.S ⟶ C.S) (x : X.S)
    (E : Divisor T) : Prop :=
  ∃ j : T.S ⟶ Q.W.S, j ≫ Q.snd = i ∧ (∀ t, Q.fst (j t) = x) ∧ RestrictsCartier j D E

theorem restriction [IsAlgClosed k] (Q : Product X C) {D : Divisor Q.W}
    {i : T.S ⟶ C.S} {x : X.S} (hx : IsClosed ({x} : Set X.S))
    {j : T.S ⟶ Q.W.S} (hj : j ≫ Q.snd = i) (hj' : ∀ t, Q.fst (j t) = x)
    {E : Divisor T} (he : Takes Q D i x E) : RestrictsCartier j D E := by
  obtain ⟨l,hl,hl',h⟩ := he
  exact overUnique Q hx hl hl' hj hj' ▸ h

theorem openRestriction [IsAlgClosed k] (Q : Product X C) {D : Divisor Q.W}
    {i : T.S ⟶ C.S} {x : X.S} (hx : IsClosed ({x} : Set X.S))
    {A : Divisor C} {E : Divisor T} (ha : Q.atFirst D x A) (he : Takes Q D i x E) :
    RestrictsCartier i A E := by
  obtain ⟨j,hj,hj',h⟩ := ha
  exact restrictCartierThrough Q.normal h
    (restriction Q hx (by rw [Category.assoc,hj,Category.comp_id]) (fun t => hj' (i t)) he)

theorem takesOfOpen (Q : Product X C) (hn : IsNormal C.S) {D : Divisor Q.W}
    {i : T.S ⟶ C.S} {x : X.S} {A : Divisor C} {E : Divisor T}
    (ha : Q.atFirst D x A) (he : RestrictsCartier i A E) : Takes Q D i x E := by
  obtain ⟨j,hj,hj',h⟩ := ha
  exact ⟨i ≫ j,by rw [Category.assoc,hj,Category.comp_id],fun t => hj' (i t),
    along Q.normal hn h he⟩

theorem openSurj (i : T.S ⟶ C.S) [IsOpenImmersion i] [IsDominant i] :
    Function.Surjective (dominantFunctionFieldMap i) := by
  let x := genericPoint T.S
  have h (y : C.S) (e : i x = y) : Function.Surjective
      (e ▸ i.stalkMap x : C.S.presheaf.stalk y ⟶ T.S.presheaf.stalk x).hom := by
    subst y
    exact (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv.surjective
  exact h _ (genericPoint_eq_of_isOpenImmersion i)

theorem onOpen (i : T.S ⟶ C.S) [IsOpenImmersion i] (hn : IsNormal C.S)
    {D : Divisor C} {E : Divisor T} (he : RestrictsCartier i D E) :
    ∃ g : C.F, g ≠ 0 ∧ ∀ P : Prime T,
      D (primeInclusion i P) - (ord (primeInclusion i P) g : ℝ) = E P := by
  have : IsDominant i := ⟨i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty i)⟩
  obtain ⟨f,hf⟩ := linear hn (openCartier i he.1) he
  obtain ⟨g,rfl⟩ := openSurj i f
  refine ⟨g,(map_ne_zero _).mp hf.1,fun P => ?_⟩
  have h := hf.2 P
  rw [Finsupp.sub_apply,openDiv_apply,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion] at h
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))

theorem primeAbove (i : T.S ⟶ C.S) [IsOpenImmersion i] (P : Prime C) (hp : P.val ∈ Set.range i) :
    ∃ Q, primeInclusion i Q = P := by
  obtain ⟨x,hx⟩ := hp
  have h : Order.coheight x = 1 := by rw [← coheight_eq_of_isOpenImmersion i,hx,P.property]
  exact ⟨⟨x,h⟩,Subtype.ext hx⟩

private lemma subSwap {a b c d : ℝ} (h : a - b = c - d) : a - c = b - d := by linarith

theorem linearOnBig (i : T.S ⟶ C.S) [IsOpenImmersion i] (hn : IsNormal C.S)
    (hb : ∀ P : Prime C, P.val ∈ Set.range i) {D G : Divisor C}
    {E : Divisor T} (he : RestrictsCartier i D E) (hg : RestrictsCartier i G E) :
    LinEq D G := by
  obtain ⟨a,ha,he⟩ := onOpen i hn he
  obtain ⟨b,hb',hg⟩ := onOpen i hn hg
  refine ⟨a / b,div_ne_zero ha hb',fun P => ?_⟩
  obtain ⟨Q,rfl⟩ := primeAbove i P (hb P)
  rw [Finsupp.sub_apply,ord,Scheme.ord_div _ ha hb',Int.cast_sub]
  exact subSwap ((he Q).trans (hg Q).symm)

theorem countable [IsAlgClosed k] (i : T.S ⟶ C.S) [IsOpenImmersion i]
    (hn : IsNormal C.S) (J : Jacobian C) (E : Divisor T) :
    {z : J.J.S | IsClosed ({z} : Set J.J.S) ∧ Takes J.P J.D i z E}.Countable := by
  let S := {z : J.J.S | IsClosed ({z} : Set J.J.S) ∧ Takes J.P J.D i z E}
  let B := {P : Prime C | P.val ∉ Set.range i}
  have hB : B.Finite := by
    have := C.compact
    have : AlgebraicGeometry.IsNoetherian C.S := {}
    have : Nonempty i.opensRange := Set.nonempty_coe_sort.mpr (Set.range_nonempty i)
    exact ((finite_notMem_coheight_eq_one i.opensRange).preimage
      (Subtype.val_injective (p := fun x : C.S => Order.coheight x = 1)).injOn).subset
      (fun P h => ⟨h,P.property⟩)
  have : Fintype B := hB.fintype
  choose D hD hd using fun z : S => J.zero z.val z.property.1
  have hh (z : S) := openRestriction J.P z.property.1 (hD z) z.property.2
  choose g hg he using fun z : S => onOpen i hn (hh z)
  choose m hm using fun (z : S) => Comparison.integralOfCartier (hh z).1
  let r (z : S) (P : B) := m z P.val - ord P.val (g z)
  have hr : Function.Injective r := by
    intro x y h
    have hl : LinEq (D x) (D y) := by
      refine ⟨g x / g y,div_ne_zero (hg x) (hg y),fun P => ?_⟩
      rw [Finsupp.sub_apply,ord,Scheme.ord_div _ (hg x) (hg y),Int.cast_sub]
      apply subSwap
      by_cases hp : P.val ∈ Set.range i
      · obtain ⟨Q,rfl⟩ := primeAbove i P hp
        exact (he x Q).trans (he y Q).symm
      have e := congrArg (Int.cast (R := ℝ)) (congrFun h ⟨P,hp⟩)
      simp only [r,Int.cast_sub,← hm] at e
      exact e
    obtain ⟨j,hj,hj',h'⟩ := hD y
    exact Subtype.ext ((J.points (D x) (hh x).1 (hd x)).unique
      ⟨x.property.1,hD x⟩ ⟨y.property.1,j,hj,hj',transfer h' hl⟩)
  exact Set.countable_coe_iff.mp (Function.Injective.countable hr)

end BCHM.NR.Family
end
