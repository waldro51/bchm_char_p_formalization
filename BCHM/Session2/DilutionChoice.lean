module

public import BCHM.Session1.FrameRelations
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-!
# Simultaneous choice of general members

At each step avoid finitely many generic points of earlier intersections.
Thus a point on the next member has strictly larger codimension than a
generization on all the earlier members passing through it.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Dilution
variable {k : Type u} [Field k] {X : Variety k} {ι : Type*}
attribute [local instance] Variety.scalars

private def vanish (x : X.S) (t : X.F) : Submodule k X.F where
  carrier := {s | ∃ a : X.S.presheaf.stalk x, a ∈ IsLocalRing.maximalIdeal _ ∧
    algebraMap (X.S.presheaf.stalk x) X.S.functionField a = t*s}
  zero_mem' := ⟨0,zero_mem _,by simp⟩
  add_mem' := by
    rintro s r ⟨a,ha,h⟩ ⟨b,hb,h'⟩
    exact ⟨a+b,add_mem ha hb,by rw [map_add,h,h',mul_add]⟩
  smul_mem' := by
    rintro c s ⟨a,ha,h⟩
    let e := (Scheme.ΓSpecIso (.of k)).inv
    let b := X.S.presheaf.germ ⊤ x (Opens.mem_top _) (X.toSpec.appTop (e c))
    have he : algebraMap (X.S.presheaf.stalk x) X.S.functionField b =
        algebraMap k X.F c := X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _
    exact ⟨b*a,Ideal.mul_mem_left _ _ ha,by rw [map_mul,he,h,Algebra.smul_def,mul_left_comm]⟩

private theorem unitOfGeneration {D : Divisor X} {s t : X.F} {x : X.S}
    (hx : IsNormal X.S) (ht : LocalEquation D x t) (hs : GeneratesAt D 1 s x) :
    s ∉ vanish x t := by
  obtain ⟨V,hv,ht0,he⟩ := ht
  obtain ⟨hs0,U,hu,hh⟩ := hs
  obtain ⟨a,ha,ha'⟩ := Session1.germ_unit_of_order_zero hx (V := V ⊓ U)
    (x := x) ⟨hv,hu⟩ (t*s) (mul_ne_zero ht0 hs0) (fun P hp => by
      have h := hh P hp.2
      rw [Nat.cast_one, one_mul,he P hp.1,add_comm] at h
      rw [ord,Scheme.ord_mul ht0 hs0]
      exact_mod_cast h)
  rintro ⟨b,hb,hb'⟩
  have h : b = a := IsFractionRing.injective _ X.S.functionField (hb'.trans ha'.symm)
  exact hb (h.symm ▸ ha)

theorem avoidFinite [IsAlgClosed k] (hx : IsNormal X.S)
    (D : Divisor X) (hd : Cartier D) (V : Submodule k X.F)
    (hs : ∀ s ∈ V, IsSection D ⊤ 1 s)
    (hf : ∀ x : X.S, ∃ s ∈ V, GeneratesAt D 1 s x) (S : Finset X.S) :
    ∃ H : Divisor X, 0 ≤ H ∧ (∃ s ∈ V, Principal (H-D) s) ∧
      ∀ x ∈ S, x ∉ support H := by
  choose t ht using Session1.frames_of_cartier hd
  let T := insert (genericPoint X.S) S
  let G (x : T) := (vanish x.val (t x.val)).comap V.subtype
  have hG (x : T) : G x ≠ ⊤ := by
    intro h
    obtain ⟨s,hv,hgen⟩ := hf x.val
    exact unitOfGeneration hx (ht _) hgen
      (show (⟨s,hv⟩ : V) ∈ G x by rw [h]; trivial)
  obtain ⟨s,hs'⟩ := Submodule.exists_forall_notMem_of_forall_ne_top G hG
  have hn : s.val ≠ 0 := by
    intro h
    exact hs' ⟨genericPoint X.S,Finset.mem_insert_self ..⟩
      (by rw [show s = 0 from Subtype.ext h]; exact zero_mem _)
  obtain ⟨A,hA,_⟩ := principalExists s.val hn
  refine ⟨A+D,?_,⟨s.val,s.property,by rwa [add_sub_cancel_right]⟩,?_⟩
  · intro P
    have h := (unroundedSectionTest D ⊤ 1 _ hn).mp (hs s.val s.property) P trivial
    simpa [hA.2] using h
  intro x hxS
  obtain ⟨U,hu,ht0,he⟩ := ht x
  obtain ⟨a,ha⟩ := Session1.germ_of_order_nonneg hx hu (t x * s.val) (fun P hp => by
    have h := (unroundedSectionTest D ⊤ 1 _ hn).mp (hs s.val s.property) P trivial
    rw [Nat.cast_one,one_mul,he P hp,add_comm] at h
    rw [ord,Scheme.ord_mul ht0 hn]
    exact_mod_cast h)
  have ha' : IsUnit a := by
    by_contra hua
    exact hs' ⟨x,Finset.mem_insert_of_mem hxS⟩ (show s.val ∈ vanish x (t x) from ⟨a,hua,ha⟩)
  intro hm
  obtain ⟨P,hP,hP'⟩ := Set.mem_iUnion₂.mp hm
  have hp : P.val ⤳ x := specializes_iff_mem_closure.mpr hP'
  have hpu := ha'.map (X.S.presheaf.stalkSpecializes hp).hom
  have h0 := Scheme.ord_algebraMap_eq_zero_of_isUnit (X := X.S) (x := P.val) hpu
  have heq : algebraMap (X.S.presheaf.stalk P.val) X.S.functionField
      (X.S.presheaf.stalkSpecializes hp a) = t x * s.val :=
    (congrArg (fun g => (g : X.S.presheaf.stalk x ⟶ X.S.functionField) a)
      (X.S.presheaf.stalkSpecializes_comp (genericPoint_specializes P.val) hp)).trans ha
  change Scheme.ord (algebraMap (X.S.presheaf.stalk P.val) X.S.functionField
    (X.S.presheaf.stalkSpecializes hp a)) P.val = 0 at h0
  rw [heq,Scheme.ord_mul ht0 hn,add_comm] at h0
  apply Finsupp.mem_support_iff.mp hP
  rw [Finsupp.add_apply,hA.2,he P (hp.mem_open U.isOpen hu),← Int.cast_add]
  exact_mod_cast h0

private theorem finiteGenerizations (A : ι → Divisor X) (s : Finset ι) :
    ∃ S : Finset X.S, ∀ x : X.S, ∃ y ∈ S, y ⤳ x ∧
      ∀ i ∈ s, x ∈ support (A i) → y ∈ support (A i) := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  let I (J : Finset ι) : Set X.S := ⋂ i ∈ J, support (A i)
  have hcl (J) : IsClosed (I J) := isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_biUnion_finset fun _ _ => isClosed_closure
  have sob (J) : QuasiSober (I J) := (hcl J).isClosedEmbedding_subtypeVal.quasiSober
  let F (J : Finset ι) :=
    Set.range (fun C : irreducibleComponents (I J) => (genericPoints.ofComponent C).val.val)
  have hf (J) : (F J).Finite := by
    have : Finite (irreducibleComponents (I J)) :=
      NoetherianSpace.finite_irreducibleComponents.to_subtype
    exact Set.finite_range _
  let S := s.powerset.finite_toSet.biUnion (fun J _ => hf J)
  refine ⟨S.toFinset,fun x => ?_⟩
  let J := s.filter fun i => x ∈ support (A i)
  let w : I J := ⟨x,Set.mem_iInter₂.mpr fun _ h => (Finset.mem_filter.mp h).2⟩
  let C : irreducibleComponents (I J) :=
    ⟨irreducibleComponent w, irreducibleComponent_mem_irreducibleComponents w⟩
  let t := (genericPoints.ofComponent C).val
  have ht : t ⤳ w := (genericPoints.isGenericPoint_ofComponent C).specializes
    mem_irreducibleComponent
  exact ⟨t.val,S.mem_toFinset.mpr (Set.mem_iUnion₂.mpr
    ⟨J,Finset.mem_powerset.mpr (Finset.filter_subset _ _),C,rfl⟩),
    ht.map continuous_subtypeVal, fun i hi h =>
      Set.mem_iInter₂.mp t.property i (Finset.mem_filter.mpr ⟨hi,h⟩)⟩

theorem boundedIncidence [Fintype ι] {d : ℕ} (hd : topologicalKrullDim X.S = d)
    (p : ι → Divisor X → Prop)
    (h : ∀ i, ∀ S : Finset X.S, ∃ A, p i A ∧ ∀ x ∈ S, x ∉ support A) :
    ∃ A : ι → Divisor X, (∀ i, p i (A i)) ∧ ∀ x : X.S,
      ((Finset.univ : Finset ι).filter fun i => x ∈ support (A i)).card ≤ d := by
  have aux (s : Finset ι) : ∃ A : ι → Divisor X, (∀ i ∈ s, p i (A i)) ∧ ∀ x : X.S,
      (((s.filter fun i => x ∈ support (A i)).card : ℕ) : ℕ∞) ≤ Order.coheight x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨A,ha,hb⟩ := ih
      obtain ⟨S,hs⟩ := finiteGenerizations A s
      obtain ⟨B,hB,hS⟩ := h i S
      let A' := Function.update A i B
      have he (j) (hj : j ∈ s) : A' j = A j :=
        Function.update_of_ne (fun he : j = i => hi (he ▸ hj)) _ _
      refine ⟨A',?_,fun x => ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · simpa [A'] using hB
        rw [he j hj]
        exact ha j hj
      have heq : (s.filter fun j => x ∈ support (A' j)) =
          s.filter fun j => x ∈ support (A j) := Finset.filter_congr fun j hj => by rw [he j hj]
      rw [Finset.filter_insert,heq,show A' i = B from Function.update_self ..]
      split
      · rename_i hx
        obtain ⟨y,hy,hxy,h⟩ := hs x
        have hlt := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hxy) (fun hle =>
          hS y hy (by rwa [(hxy.antisymm (Scheme.le_iff_specializes.mp hle)).eq]))
        have hsub : (s.filter fun i => x ∈ support (A i)) ⊆
            s.filter fun i => y ∈ support (A i) := by
          intro j hj
          obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨hj,h j hj hj'⟩
        rw [Finset.card_insert_of_notMem (fun h => hi (Finset.mem_filter.mp h).1),
          Nat.cast_add,Nat.cast_one]
        exact (add_le_add_left ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hb y)) _).trans
          (Order.coheight_add_one_le hlt)
      exact hb x
  obtain ⟨A,ha,hb⟩ := aux Finset.univ
  refine ⟨A,fun i => ha i (Finset.mem_univ _),fun x => ?_⟩
  have hd' : Order.coheight x ≤ (d : ℕ∞) := by
    have hdim : Order.krullDim X.S = d := by
      rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X.S))]
      exact hd
    apply WithBot.coe_le_coe.mp
    rw [WithBot.coe_natCast]
    exact (Order.coheight_le_krullDim x).trans hdim.le
  exact_mod_cast (hb x).trans hd'

end BCHM.Dilution
end
end
