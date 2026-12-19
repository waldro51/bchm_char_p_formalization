module

public import BCHM.Types.Graphs
import BCHM.Session1.BBAffine
import BCHM.Session1.BBSections
import Mathlib.Algebra.Module.Submodule.Union
import BCHM.Session1.BBValuation
import BCHM.Session1.EffectiveDegree
import BCHM.Session1.Restriction
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Affine nonvanishing loci for an ample Cartier system. The rational
coefficients are recovered from a positive linear functional, as in
Session1.EffectiveDegree. The valuative argument for the criterion on a
cover by principal opens adapts Session1.BBValuation and Session1.BBLocal. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {M : Divisor X}

private theorem affine_power_ample (hp : IsHProjective X.toSpec)
    (hc : Cartier M) (ha : AbsAmple M) : BB.WithAffinePower M := by
  obtain ⟨Y,π,hy,_,r,c,A,hA,he⟩ := ha
  obtain ⟨l,hl⟩ := sign_functional _ ((Set.finite_range c).insert 1)
  have hl1 := hl 1 (by simp) one_pos
  let φ := (l 1)⁻¹ • l
  have hφ1 : φ 1 = 1 := inv_mul_cancel₀ hl1.ne'
  obtain ⟨m,z,hm,hz⟩ := clear_values c φ
  have hpos (i) : 0 < z i := by
    have h := hl _ (Set.mem_insert_of_mem _ (Set.mem_range_self i)) (hA i).1
    apply (Int.cast_pos (R := ℚ)).mp
    rw [← hz]
    exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) (mul_pos (inv_pos.mpr hl1) h)
  let n (i) := (z i).toNat
  have hn (i) : 0 < n i := by
    have := hpos i
    unfold n
    omega
  have heq : m • M = ∑ i, n i • A i := by
    ext P
    have h := clear_eval hz (fun i => A i P) (fun i => coeff_integer (hA i).2.1 P)
    have hp : M P = ∑ i, c i * A i P := by simp [he,Finset.sum_apply']
    rw [← hp] at h
    obtain ⟨a,ha⟩ := coeff_integer hc P
    have hφ : φ (a : ℝ) = (a : ℚ) := by
      simpa [hφ1,zsmul_eq_mul] using (map_zsmul φ a (1:ℝ))
    rw [ha,hφ] at h
    rw [Finsupp.smul_apply,ha,nsmul_eq_mul,Finset.sum_apply']
    push_cast at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.smul_apply,nsmul_eq_mul,zsmul_eq_mul]
    exact congrArg (· * A i P) (by exact_mod_cast (Int.toNat_of_nonneg (hpos i).le).symm)
  have hpower (s : Finset (Fin (r+1))) (hs : s.Nonempty) :
      BB.WithAffinePower (∑ i ∈ s, n i • A i) := by
    induction s using Finset.induction_on with
    | empty => simp at hs
    | insert i s hi ih =>
      have hb := (BB.affinePower hy (hA i).2).power (hn i)
      rw [Finset.sum_insert hi]
      by_cases h : s.Nonempty
      · exact BB.WithAffinePower.add hp hb (ih h)
      simpa [Finset.not_nonempty_iff_eq_empty.mp h] using hb
  obtain ⟨d,hd,h⟩ := hpower _ Finset.univ_nonempty
  exact ⟨d*m,Nat.mul_pos hd (Nat.pos_of_ne_zero hm),by rw [mul_smul,heq]; exact h⟩

private theorem centre_of_valuation (hp : IsHProjective X.toSpec) (V : ValuationSubring X.F)
    (hk : ∀ a : k, algebraMap k X.F a ∈ V) :
    ∃ x : X.S, ∀ a : X.S.presheaf.stalk x, algebraMap _ X.S.functionField a ∈ V := by
  let α := (algebraMap k X.F).codRestrict V.toSubring hk
  let i : Spec (.of X.F) ⟶ X.S := X.S.fromSpecStalk (genericPoint X.S)
  let j := Spec.map (CommRingCat.ofHom α)
  let v := CommRingCat.ofHom (algebraMap V X.F)
  have h : CommSq i (Spec.map v) X.toSpec j := by
    constructor
    rw [show X.toSpec = X.S.toSpecΓ ≫ Spec.map X.toSpec.appTop ≫
      Spec.map (Scheme.ΓSpecIso (.of k)).inv by
        rw [← Scheme.toSpecΓ_naturality_assoc]; simp]
    unfold i j
    rw [← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp, ← Spec.map_comp,
      ← Spec.map_comp]
    rfl
  have hc : UniversallyClosed X.toSpec := by
    have := isProper_of_isProjectiveMorphism X.toSpec hp
    infer_instance
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  obtain ⟨⟨⟨f, hf, _⟩⟩⟩ := hc.1 ⟨V, X.F, i, j, h⟩
  let x := f (IsLocalRing.closedPoint V)
  have he : Scheme.stalkClosedPointTo f ≫ v =
      X.S.presheaf.stalkSpecializes ((genericPoint_spec X.S).specializes (Set.mem_univ x)) := by
    apply Spec.map_injective
    rw [← cancel_mono (X.S.fromSpecStalk x), Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact hf
  refine ⟨x, fun a => ?_⟩
  change X.S.presheaf.stalkSpecializes ((genericPoint_spec X.S).specializes (Set.mem_univ x)) a ∈ V
  rw [← he]
  exact (Scheme.stalkClosedPointTo f a).property


private theorem ratio_basic (hx : IsNormal X.S) {s u : X.F} (hs : s ≠ 0) (hu : u ≠ 0)
    {U V : X.S.Opens} [Nonempty U] (hU : ∀ x : X.S, x ∈ U ↔ GeneratesAt M 1 s x)
    (hV : ∀ x : X.S, x ∈ V ↔ GeneratesAt M 1 u x)
    (t : Γ(X.S,U)) (ht : X.S.germToFunctionField U t = u/s) : X.S.basicOpen t = U ⊓ V := by
  ext x
  constructor
  · intro hx'
    have hxU := X.S.basicOpen_le _ hx'
    obtain ⟨_, B, hv, he⟩ := (hU x).mp hxU
    refine ⟨hxU,(hV x).mpr ⟨hu, B ⊓ X.S.basicOpen t, ⟨hv, hx'⟩, fun P hP => ?_⟩⟩
    obtain ⟨hP', hz⟩ := (X.S.mem_basicOpen'' t P.val).mp hP.2
    have h := Scheme.ord_algebraMap_eq_zero_of_isUnit hz
    rw [X.S.algebraMap_germ_eq_germToFunctionField hP', ht, Scheme.ord_div _ hu hs] at h
    rw [ord, sub_eq_zero.mp h]
    exact he P hP.1
  · rintro ⟨hxu,hxv⟩
    obtain ⟨_, B, hb, he⟩ := (hV x).mp hxv
    obtain ⟨_, A, ha, hq⟩ := (hU x).mp hxu
    obtain ⟨v, hv', hv⟩ := germ_unit_of_order_zero hx (V := B ⊓ A) ⟨hb,ha⟩ _
      (div_ne_zero hu hs) (fun P hP => by
        rw [ord, Scheme.ord_div _ hu hs, sub_eq_zero]
        change ord P u = ord P s
        exact Int.cast_injective (α := ℝ) (by linarith [he P hP.1, hq P hP.2]))
    have hh := FaithfulSMul.algebraMap_injective _ _ (hv.trans
      ((X.S.algebraMap_germ_eq_germToFunctionField hxu t).trans ht).symm)
    exact (X.S.mem_basicOpen t x hxu).mpr (hh ▸ hv')

private theorem ratio_section (hx : IsNormal X.S) {s u : X.F} (hs : s ≠ 0) (hu : u ≠ 0)
    (hu' : IsSection M ⊤ 1 u) {U : X.S.Opens} [Nonempty U]
    (hU : ∀ x : X.S, x ∈ U ↔ GeneratesAt M 1 s x) :
    ∃ t : Γ(X.S,U), X.S.germToFunctionField U t = u/s := by
  obtain ⟨t,ht,_⟩ := regularInCodimensionOne hx U (u/s) (fun P hP => by
    obtain ⟨_,_,hV,he⟩ := (hU P.val).mp hP
    exact BB.ratioOrder hs hu hu' P (he P hV))
  exact ⟨t,ht⟩

set_option maxHeartbeats 800000 in
private theorem affine_of_system (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hsys : BB.AffineSystem M) {s : X.F} (hs : s ≠ 0) (hs' : IsSection M ⊤ 1 s)
    {U : X.S.Opens} [Nonempty U] (hU : ∀ x : X.S, x ∈ U ↔ GeneratesAt M 1 s x) :
    IsAffineOpen U := by
  choose f V hv hf using hsys.2
  choose t ht using fun x => ratio_section hx hs (hf x).1 (hf x).2.1 hU
  apply isAffineOpen_of_isAffineOpen_basicOpen U (Set.range t)
  · let g := (X.S.germToFunctionField U).hom
    let e := RingEquiv.ofLeftInverse (f := g)
      (Function.leftInverse_invFun (X.S.germToFunctionField_injective U))
    let I := Ideal.span (Set.range t)
    by_contra hn
    have hne : I.comap e.symm.toRingHom ≠ ⊤ :=
      fun h => hn (Ideal.comap_eq_top_iff.mp h)
    obtain ⟨W,hA,hW⟩ := Ideal.image_subset_nonunits_valuationSubring (I.comap e.symm.toRingHom) hne
    have hk (c : k) : algebraMap k X.F c ∈ W := by
      apply hA
      let a := X.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c)
      exact ⟨X.S.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op a,
        TopCat.Presheaf.germ_res_apply _ _ _ _ _⟩
    obtain ⟨x,hx'⟩ := centre_of_valuation hp W hk
    obtain ⟨hn,_,hV,he⟩ := ((hf x).2.2.2 x).mp (hv x)
    obtain ⟨r,hr⟩ := germ_of_order_nonneg hx hV (s/f x)
      (fun P hP => BB.ratioOrder hn hs hs' P (he P hP))
    have hnu : f x / s ∈ W.nonunits := by
      refine hW ⟨e (t x),?_,ht x⟩
      change e.symm (e (t x)) ∈ I
      rw [RingEquiv.symm_apply_apply]
      exact Ideal.subset_span (Set.mem_range_self x)
    have hi := hx' r
    rw [hr] at hi
    exact (W.inv_mem_nonunits_iff.mp (by rw [inv_div]; exact hnu)).elim
      (div_ne_zero hs hn) (fun h => h hi)
  · rintro _ ⟨x,rfl⟩
    have : Nonempty (V x) := ⟨⟨_,hv x⟩⟩
    obtain ⟨r,hr⟩ := ratio_section hx (hf x).1 hs hs' (hf x).2.2.2
    rw [ratio_basic hx hs (hf x).1 hU (hf x).2.2.2 _ (ht x),inf_comm,
      ← ratio_basic hx (hf x).1 hs (hf x).2.2.2 hU r hr]
    exact (hf x).2.2.1.basicOpen r

private def genOpen (M : Divisor X) (f : X.F) : X.S.Opens :=
  ⟨{x | GeneratesAt M 1 f x}, isOpen_iff_forall_mem_open.mpr fun x hx => by
    obtain ⟨h,V,hV,he⟩ := (show GeneratesAt M 1 f x from hx)
    exact ⟨V,fun y hy => ⟨h,V,hy,he⟩,V.isOpen,hV⟩⟩

private theorem affine_generator (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hm : GeneratedAmple M) {s : X.F} (hs : s ≠ 0) (hs' : IsSection M ⊤ 1 s)
    [Nonempty (genOpen M s)] : IsAffineOpen (genOpen M s) := by
  obtain ⟨n,hn,h⟩ := affine_power_ample hp hm.1 hm.2.1
  have he (P : Prime X) :
      (ord P (s^n) : ℝ) + (↑(1:ℕ) : ℝ) * (n • M) P =
        n * ((ord P s : ℝ) + (↑(1:ℕ) : ℝ) * M P) := by
    simp [ord, Scheme.ord_pow, Finsupp.smul_apply, nsmul_eq_mul]
    ring
  have hs0 := pow_ne_zero n hs
  have hs'' : IsSection (n • M) ⊤ 1 (s^n) := by
    apply (unroundedSectionTest _ _ _ _ hs0).mpr
    intro P _
    rw [he]
    exact mul_nonneg (Nat.cast_nonneg _) ((unroundedSectionTest M ⊤ 1 _ hs).mp hs' P trivial)
  refine affine_of_system hx hp h hs0 hs'' fun x => ?_
  change GeneratesAt M 1 s x ↔ _
  constructor
  · rintro ⟨_, V, hv, h⟩
    exact ⟨hs0, V, hv, fun P hP => by rw [he, h P hP, mul_zero]⟩
  · rintro ⟨_, V, hv, h⟩
    refine ⟨hs, V, hv, fun P hP => ?_⟩
    have ht := h P hP
    rw [he] at ht
    exact (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

private def baseSpace (hx : IsNormal X.S) (M : Divisor X) (x : X.S) (s : X.F) :
    Submodule k (BB.sectionSpace hx M) where
  carrier := {u | ∃ z : X.S.presheaf.stalk x, z ∈ IsLocalRing.maximalIdeal _ ∧
    algebraMap _ X.S.functionField z = u.val / s}
  zero_mem' := ⟨0,Ideal.zero_mem _,by simp⟩
  add_mem' := by
    rintro u v ⟨a,ha,he⟩ ⟨b,hb,hf⟩
    refine ⟨a+b,Ideal.add_mem _ ha hb,?_⟩
    rw [map_add,he,hf,← add_div]
    rfl
  smul_mem' := by
    rintro c u ⟨a,ha,he⟩
    let b := X.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c)
    let t := X.S.presheaf.germ ⊤ x trivial b
    have ht : algebraMap _ X.S.functionField t = algebraMap k X.F c :=
      X.S.algebraMap_germ_eq_germToFunctionField trivial b
    refine ⟨t*a,Ideal.mul_mem_left _ _ ha,?_⟩
    rw [map_mul,ht,he,← mul_div_assoc]
    change _ = (c • u.val) / s
    rw [Algebra.smul_def]

private theorem simultaneous_generation [Infinite k] (hx : IsNormal X.S)
    (hm : GeneratedAmple M) {ι : Type*} [Finite ι] (a : ι → X.S) :
    ∃ u : X.F, IsSection M ⊤ 1 u ∧ ∀ i, GeneratesAt M 1 u (a i) := by
  choose s hs hg using fun i => hm.2.2 (a i)
  have hp (i) : baseSpace hx M (a i) (s i) ≠ ⊤ := by
    intro h
    obtain ⟨z,hz,he⟩ := (show (⟨s i,hs i⟩ : BB.sectionSpace hx M) ∈
      baseSpace hx M (a i) (s i) from h.symm ▸ Submodule.mem_top)
    change algebraMap _ X.S.functionField z = s i / s i at he
    rw [div_self (hg i).1, ← map_one (algebraMap (X.S.presheaf.stalk (a i)) X.S.functionField)] at he
    have h1 := FaithfulSMul.algebraMap_injective _ _ he
    rw [h1] at hz
    exact (show ¬ IsUnit (1 : X.S.presheaf.stalk (a i)) from hz) isUnit_one
  obtain ⟨u,hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hp
  refine ⟨u.val,u.property,fun i => ?_⟩
  have hne : u.val ≠ 0 := by
    intro h
    exact hu i ⟨0,Ideal.zero_mem _,by rw [h,zero_div,map_zero]⟩
  let U := genOpen M (s i)
  have hi : a i ∈ U := hg i
  have : Nonempty U := ⟨⟨_,hi⟩⟩
  obtain ⟨t,ht⟩ := ratio_section hx (hg i).1 hne
    (show IsSection M ⊤ 1 u.val from u.property) (U := U) (fun _ => Iff.rfl)
  have ht' : IsUnit (X.S.presheaf.germ U (a i) hi t) := by
    by_contra hn
    refine hu i ⟨_,hn,?_⟩
    exact (X.S.algebraMap_germ_eq_germToFunctionField hi t).trans ht
  have hb := (X.S.mem_basicOpen t _ hi).mpr ht'
  rw [ratio_basic hx (hg i).1 hne (fun _ => Iff.rfl)
    (V := genOpen M u.val) (fun _ => Iff.rfl) t ht] at hb
  exact hb.2

/-- No characteristic restriction is needed. Infinite fields suffice to
avoid the finitely many component conditions at every cut. -/
theorem projectionCoverOfInfinite [Infinite k] (hn : IsNormal X.S) (hx : IsHProjective X.toSpec)
    (s : ℕ) (hd : topologicalKrullDim X.S = s) (M : Divisor X) (hm : GeneratedAmple M) :
    ∃ (f : Fin (s+1) → X.F) (V : Fin (s+1) → X.S.Opens), iSup V = ⊤ ∧
      ∀ i, IsAffineOpen (V i) ∧ f i ≠ 0 ∧ IsSection M ⊤ 1 (f i) ∧
        ∀ x : X.S, x ∈ V i ↔ GeneratesAt M 1 (f i) x := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  have step (n : ℕ) : ∃ f : Fin n → X.F,
      (∀ i, f i ≠ 0 ∧ IsSection M ⊤ 1 (f i) ∧ GeneratesAt M 1 (f i) (genericPoint X.S)) ∧
      ∀ x : X.S, (∀ i, x ∉ genOpen M (f i)) → n ≤ Order.coheight x := by
    induction n with
    | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun _ _ => by simp⟩
    | succ n ih =>
      obtain ⟨f,hf,hl⟩ := ih
      let V := ⨆ i, genOpen M (f i)
      obtain ⟨S,hs,hcl,hir,hcov⟩ :=
        NoetherianSpace.exists_finite_set_isClosed_irreducible V.isOpen.isClosed_compl
      have : Finite S := hs.to_subtype
      let a : Option S → X.S
        | none => genericPoint X.S
        | some t => (hir t t.property).genericPoint
      obtain ⟨u,hu,hg⟩ := simultaneous_generation hn hm a
      refine ⟨Fin.cons u f,?_,fun x h => ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact ⟨(hg none).1,hu,hg none⟩
        | succ i => exact hf i
      have hx' : x ∈ (V : Set X.S)ᶜ := by
        intro h'
        obtain ⟨i,hi⟩ := Opens.mem_iSup.mp h'
        exact h i.succ hi
      rw [hcov] at hx'
      obtain ⟨t,ht,hxt⟩ := hx'
      let y := a (some ⟨t,ht⟩)
      have hgen : IsGenericPoint y t := (hir t ht).isGenericPoint_genericPoint (hcl t ht)
      have hy : y ∈ (V : Set X.S)ᶜ := by
        rw [hcov]
        exact Set.mem_sUnion.mpr ⟨t,ht,hgen.mem⟩
      have hy' := hl y (fun i h => hy (Opens.mem_iSup.mpr ⟨i,h⟩))
      have hne : x ≠ y := by
        intro he
        apply h 0
        rw [he]
        exact hg (some ⟨t,ht⟩)
      have hlt : x < y := lt_of_le_not_ge
        (Scheme.le_iff_specializes.mpr (hgen.specializes hxt)) fun hge =>
          hne (((Scheme.le_iff_specializes.mp hge).antisymm (hgen.specializes hxt)).eq)
      rw [Nat.cast_succ]
      exact (add_le_add_left hy' 1).trans (Order.coheight_add_one_le hlt)
  obtain ⟨f,hf,h⟩ := step (s+1)
  refine ⟨f,fun i => genOpen M (f i),?_,fun i => ?_⟩
  · apply top_unique
    intro x _
    by_contra hn
    have hl := h x fun i hi => hn (Opens.mem_iSup.mpr ⟨i,hi⟩)
    have hu : (Order.coheight x : WithBot ℕ∞) ≤ s := by
      rw [← hd, topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
      exact Order.coheight_le_krullDim _
    have hu' : Order.coheight x ≤ s := by exact_mod_cast hu
    exact (Nat.not_succ_le_self s) (by exact_mod_cast hl.trans hu')
  · have : Nonempty (genOpen M (f i)) := ⟨⟨_,(hf i).2.2⟩⟩
    exact ⟨affine_generator hn hx hm (hf i).1 (hf i).2.1,(hf i).1,(hf i).2.1,fun _ => Iff.rfl⟩

end BCHM.Graphs
end
