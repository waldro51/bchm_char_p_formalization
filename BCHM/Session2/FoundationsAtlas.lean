module

public import BCHM.Numerical
public import BCHM.Session2.FoundationsCech
public import BCHM.Session1.BBAffine
import BCHM.Session1.BBSections
import BCHM.Session1.BBValuation
import BCHM.Session1.EffectiveDegree
import BCHM.Session1.Restriction
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-!
# An affine generating atlas without a cardinality hypothesis on the field

We adapt the affine locus argument from Session 3's GStepsProjection here.
We keep the entire finite subcover for the Čech computation and impose no
bound on the number of generators. The rational
coefficients are recovered from a positive linear functional, as in
Session1.EffectiveDegree. The valuative argument for the criterion on a
cover by principal opens adapts Session1.BBValuation and Session1.BBLocal. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Foundations.Projection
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
theorem affine_of_system (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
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
    obtain ⟨x,hx'⟩ := BB.valuationCenter hp W hk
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

def genOpen (M : Divisor X) (f : X.F) : X.S.Opens :=
  ⟨{x | GeneratesAt M 1 f x}, isOpen_iff_forall_mem_open.mpr fun x hx => by
    obtain ⟨h,V,hV,he⟩ := (show GeneratesAt M 1 f x from hx)
    exact ⟨V,fun y hy => ⟨h,V,hy,he⟩,V.isOpen,hV⟩⟩

private theorem affine_generator (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hc : Cartier M) (ha : AbsAmple M) {s : X.F} (hs : s ≠ 0) (hs' : IsSection M ⊤ 1 s)
    [Nonempty (genOpen M s)] : IsAffineOpen (genOpen M s) := by
  obtain ⟨n,hn,h⟩ := affine_power_ample hp hc ha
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

/-- A finite cover by exact generating loci. -/
theorem atlas (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hc : Cartier M) (ha : AbsAmple M)
    (hf : ∀ x : X.S, ∃ s, IsSection M ⊤ 1 s ∧ GeneratesAt M 1 s x) :
    ∃ r, ∃ (V : Rational.Atlas X r) (a : Fin r → X.F),
      ∀ i, BB.Chart M (a i) (V.U i) := by
  have := X.compact
  choose f hs hg using hf
  let U (x : X.S) := genOpen M (f x)
  have hxU (x : X.S) : x ∈ U x := hg x
  have hu (x : X.S) : IsAffineOpen (U x) := by
    have : Nonempty (genOpen M (f x)) := ⟨⟨_,hxU x⟩⟩
    exact affine_generator hx hp hc ha (hg x).1 (hs x)
  obtain ⟨s, hs'⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (U x : Set X.S)) (fun x => (U x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  let e : Fin s.card ≃ s := (Finset.equivFin s).symm
  have hcov (x : X.S) : ∃ j, x ∈ U (e j) := by
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hs' (Set.mem_univ x))
    obtain ⟨j,hj⟩ := e.surjective ⟨y,hy⟩
    exact ⟨j,by rw [hj]; exact hxy⟩
  exact ⟨s.card,⟨fun j => U (e j),fun _ => hu _,fun j => ⟨⟨_,hxU (e j)⟩⟩,hcov⟩,
    fun j => f (e j),fun j => ⟨(hg _).1,hs _,hu _,fun _ => Iff.rfl⟩⟩

end BCHM.Foundations.Projection
