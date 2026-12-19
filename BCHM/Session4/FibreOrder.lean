module

public import BCHM.Session4.FrameOrders
public import BCHM.Session4.FibrePropagation
public import BCHM.Session4.NormalStalk
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Data.Finset.Max
import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary.PrincipalCycle

/-! A local parameter at a codimension-one point of an integral
base gives positive vanishing orders along its inverse image. Taking
the maximum normalized order over that fibre gives a dual section
which is regular there and nonzero somewhere. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
open scoped Classical
universe u
namespace BCHM.BPF.RationalFrames
variable {S T Z : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T]
    [IsIntegral Z] [IsLocallyNoetherian Z]
    {L : Line S} {g : T ⟶ S} {q : T ⟶ Z} {m : ℕ}

omit [IsLocallyNoetherian Z] in
theorem generic_or_eq {z w : Z} (hz : coheight z = 1) (h : w ⤳ z) :
    w = genericPoint Z ∨ w = z := by
  by_cases hw : w = z
  · exact .inr hw
  left
  have ht : z < w := lt_iff_le_not_ge.mpr
    ⟨h,fun he => hw (h.antisymm he).eq⟩
  have hh := coheight_add_one_le ht
  rw [hz] at hh
  have hzero : coheight w = 0 := by
    by_contra hn
    have hpos : 1 ≤ coheight w := Order.one_le_iff_pos.mpr (pos_of_ne_zero hn)
    exact absurd ((add_le_add hpos le_rfl).trans hh) (by decide)
  exact ((Scheme.le_iff_specializes.mp ((coheight_eq_zero.mp hzero)
    (Scheme.le_iff_specializes.mpr (genericPoint_specializes w)))).antisymm
      (genericPoint_specializes w)).eq

omit [IsLocallyNoetherian T] [IsLocallyNoetherian Z] in
theorem parameter (q : T ⟶ Z) (hs : Function.Surjective q) {z : Z} (hz : coheight z = 1) :
    ∃ A : T.functionField, A ≠ 0 ∧
      (∀ x : T, q x = z → ∃ a : T.presheaf.stalk x, ¬ IsUnit a ∧
        algebraMap _ T.functionField a = A) ∧
      ∀ x : T, q x = genericPoint Z → ∃ a : T.presheaf.stalk x, IsUnit a ∧
        algebraMap _ T.functionField a = A := by
  have hd : ringKrullDim (Z.presheaf.stalk z) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight,hz]
    rfl
  obtain ⟨a,ha,hn⟩ : ∃ a : Z.presheaf.stalk z, a ≠ 0 ∧ ¬ IsUnit a := by
    by_contra! h
    have hh : IsField (Z.presheaf.stalk z) :=
      ⟨⟨0,1,zero_ne_one⟩,mul_comm,fun {a} ha => isUnit_iff_exists_inv.mp (h a ha)⟩
    exact zero_ne_one ((ringKrullDim_eq_zero_of_isField hh) ▸ hd)
  obtain ⟨i,hi⟩ := NormalCoefficients.fieldMap q hs
  let b := algebraMap (Z.presheaf.stalk z) Z.functionField a
  have hb : b ≠ 0 := Scheme.algebraMap_functionField_ne_zero ha
  refine ⟨i b,(map_ne_zero i).mpr hb,fun x hx => ?_,fun x hx => ?_⟩
  · subst z
    exact ⟨q.stalkMap x a,fun h => hn ((isUnit_map_iff (q.stalkMap x).hom _).mp h),hi x a⟩
  · obtain ⟨v,hv,hv'⟩ : ∃ v : Z.presheaf.stalk (q x), IsUnit v ∧
        algebraMap (Z.presheaf.stalk (q x)) Z.functionField v = b := by
      rw [hx]
      refine ⟨Z.presheaf.stalkSpecializes (genericPoint_specializes z) a,?_,specialize _ a⟩
      exact (show IsUnit (b : Z.functionField) from isUnit_iff_ne_zero.mpr hb)
    exact ⟨_,hv.map (q.stalkMap x).hom,(hi x v).trans (congrArg i hv')⟩

theorem orderPos (hT : IsNormal T) {A : T.functionField} (hA : A ≠ 0)
    {x : T} (hx : coheight x = 1)
    (h : ∃ a : T.presheaf.stalk x, ¬ IsUnit a ∧ algebraMap _ T.functionField a = A) :
    0 < T.ord A x := by
  have := discrete hT hx
  obtain ⟨a,hu,rfl⟩ := h
  have ha : a ≠ 0 := fun h => hA (by rw [h,map_zero])
  have := (Scheme.mem_maximalIdeal_iff_one_le_ord ha).mp hu
  omega

theorem orderUnit (hT : IsNormal T) {A : T.functionField} (hA : A ≠ 0)
    {x : T} (hx : coheight x = 1) (h : T.ord A x = 0)
    (v : T.presheaf.stalk x) (hv : algebraMap _ T.functionField v = A) : IsUnit v := by
  by_contra hu
  exact (orderPos hT hA hx ⟨v,hu,hv⟩).ne' h

omit [IsLocallyNoetherian Z] in
theorem finiteFibrePrimes [CompactSpace T] (q : T ⟶ Z) (hs : Function.Surjective q)
    {z : Z} (hz : coheight z = 1) :
    {x : T | q x = z ∧ coheight x = 1}.Finite := by
  have : AlgebraicGeometry.IsNoetherian T := ⟨⟩
  let V : Z.Opens := ⟨(closure {z})ᶜ,isClosed_closure.isOpen_compl⟩
  obtain ⟨x,hx⟩ := hs (genericPoint Z)
  have : Nonempty (q ⁻¹ᵁ V) := by
    refine ⟨⟨x,?_⟩⟩
    change q x ∈ V
    rw [hx]
    intro h
    have he := ((specializes_iff_mem_closure.mpr h).antisymm (genericPoint_specializes z)).eq
    rw [he,show coheight (genericPoint Z) = 0 from coheight_top _] at hz
    exact zero_ne_one hz
  exact (Stacks.Chow.finite_notMem_coheight_eq_one (q ⁻¹ᵁ V)).subset
    (fun x hx => ⟨fun h => h (subset_closure (Set.mem_singleton_iff.mpr hx.1)),hx.2⟩)

private theorem maximize {α : Type*} (D : Set α) (hf : D.Finite) (hne : D.Nonempty)
    (u v : α → ℤ) (hv : ∀ x ∈ D, 0 < v x) :
    ∃ (a : ℤ) (b : ℕ), 0 < b ∧ (∀ x ∈ D, (b : ℤ)*u x ≤ a*v x) ∧
      ∃ x ∈ D, (b : ℤ)*u x = a*v x := by
  let t (x : α) := (u x : ℚ) / v x
  obtain ⟨x,hx,he⟩ := Finset.exists_max_image hf.toFinset t (by simpa using hne)
  have hx' := hf.mem_toFinset.mp hx
  have hc : ((v x).toNat : ℤ) = v x := Int.toNat_of_nonneg (hv x hx').le
  refine ⟨u x,(v x).toNat,by have := hv x hx'; omega,fun y hy => ?_,x,hx',by rw [hc,mul_comm]⟩
  have h := (div_le_div_iff₀ (Int.cast_pos.mpr (hv y hy) : (0 : ℚ) < v y)
    (Int.cast_pos.mpr (hv x hx'))).mp (he y (hf.mem_toFinset.mpr hy))
  rw [hc,mul_comm (v x)]
  exact_mod_cast h

omit [IsLocallyNoetherian Z] in
/-- A single integer scale and a single power of a parameter work
uniformly at all points above the given codimension-one point. -/
theorem fibreProportional [CompactSpace T] (hT : IsNormal T) (q : T ⟶ Z)
    [IsProper q] (hs : Function.Surjective q) {z : Z} (hz : coheight z = 1)
    [PreconnectedSpace (q.fiber z)] (hprime : ∃ x, q x = z ∧ coheight x = 1)
    (r : RationalFrames L g m)
    (hη : ∀ x : T, q x = genericPoint Z → r.RegularAt x)
    {n : ℕ} (hn : 0 < n) (hgen : Generates L (q.fiberι z ≫ g) n ⊤) :
    ∃ (A : T.functionField) (a : ℤ) (b : ℕ), A ≠ 0 ∧ 0 < b ∧
      (∀ x : T, q x = z → ∃ t : T.presheaf.stalk x, ¬ IsUnit t ∧
        algebraMap _ T.functionField t = A) ∧
      (∀ x : T, q x = genericPoint Z → ∃ t : T.presheaf.stalk x, IsUnit t ∧
        algebraMap _ T.functionField t = A) ∧
      ∀ x : T, q x = z → ∀ i, g x ∈ L.V i →
        ∃ u : T.presheaf.stalk x, IsUnit u ∧
          algebraMap _ T.functionField u = A ^ a / r.weight i ^ b := by
  obtain ⟨A,hA,hzero,hunit⟩ := parameter q hs hz
  let D := {x : T | q x = z ∧ coheight x = 1}
  have hD : D.Nonempty := hprime
  have hpos (x : T) (hx : x ∈ D) : 0 < T.ord A x := orderPos hT hA hx.2 (hzero x hx.1)
  have cover (x : T) : ∃ i, g x ∈ L.V i :=
    Opens.mem_iSup.mp (L.cover.symm ▸ Opens.mem_top _)
  choose c hc using cover
  obtain ⟨a,b,hb,hmax,w,hw,heq⟩ := maximize D (finiteFibrePrimes q hs hz) hD
    (fun x => T.ord (r.weight (c x)) x) (T.ord A) hpos
  refine ⟨A,a,b,hA,hb,hzero,hunit,?_⟩
  have hreg (x : T) (hx : q x = z) (i : L.I) (hi : g x ∈ L.V i) :
      ∃ u : T.presheaf.stalk x, algebraMap _ T.functionField u = A ^ a / r.weight i ^ b := by
    refine regularGerm hT _ x fun y hy hcod => ?_
    have hy' : q y ⤳ z := hx ▸ hy.map q.continuous
    have hi' := (hy.map g.continuous).mem_open (L.V i).isOpen hi
    rw [Scheme.ord_div _ (zpow_ne_zero _ hA) (pow_ne_zero _ (r.ne i)),
      Scheme.ord_zpow,Scheme.ord_pow]
    rcases generic_or_eq hz hy' with hg|hv
    · obtain ⟨t,ht,ht'⟩ := hunit y hg
      rw [← ht',Scheme.ord_algebraMap_eq_zero_of_isUnit ht,order_zero (hη y hg) i hi',
        mul_zero,mul_zero,sub_zero]
    · rw [r.eq_order i (c y) y hi' (hc y)]
      exact sub_nonneg.mpr (hmax y ⟨hv,hcod⟩)
  have hw' : w ∈ Set.range (q.fiberι z) := by rw [q.range_fiberι]; exact hw.1
  obtain ⟨t,rfl⟩ := hw'
  have hx (i : L.I) (hi : g (q.fiberι z t) ∈ L.V i) :
      ∀ u : T.presheaf.stalk (q.fiberι z t),
        algebraMap _ T.functionField u = A ^ a / r.weight i ^ b → IsUnit u := by
    refine orderUnit hT (div_ne_zero (zpow_ne_zero a hA) (pow_ne_zero b (r.ne i))) hw.2 ?_
    rw [Scheme.ord_div _ (zpow_ne_zero _ hA) (pow_ne_zero _ (r.ne i)),
      Scheme.ord_zpow,Scheme.ord_pow,r.eq_order i _ _ hi (hc _)]
    exact sub_eq_zero.mpr heq.symm
  have hp : IsProper (q.fiberToSpecResidueField z) := by
    exact inferInstanceAs (IsProper (Limits.pullback.snd q (Z.fromSpecResidueField z)))
  have hu := propagate (K := Z.residueField z) (q.fiberToSpecResidueField z) (q.fiberι z) r (A^a) b hn hgen
    (fun y => hreg _ ((q.fiberHomeo z y).property)) t hx
  intro x hx
  obtain ⟨y,rfl⟩ : x ∈ Set.range (q.fiberι z) := by rw [q.range_fiberι]; exact hx
  exact hu y

end BCHM.BPF.RationalFrames
end
