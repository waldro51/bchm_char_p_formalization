module

public import BCHM.Types.Valuations
public import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Uniqueness of the center of a divisorial valuation on a separated variety. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k}

private theorem liftToPrime (a : Modification W X) (P : Prime W)
    (hn : IsNormal W.S) (r : ℝ) (hr : 0 < r) (v : X.F → ℝ)
    (hv : ∀ f, v f = r * (ord P (a.pull f) : ℝ))
    (x : X.S) (hx : Center X v x) :
    ∃ φ : X.S.presheaf.stalk x ⟶ W.S.presheaf.stalk P.val, IsLocalHom φ.hom ∧
      ∀ t, germ W P.val (φ t) = a.pull (germ X x t) := by
  have := primeStalkDVR hn P
  have h (t : X.S.presheaf.stalk x) : 0 ≤ ord P (a.pull (germ X x t)) := by
    by_cases ht : t = 0
    · simp [ht, germ, ord]
    have hu := (hx t ht).1
    rw [hv] at hu
    exact_mod_cast nonneg_of_mul_nonneg_right hu hr
  choose f hf using fun t => (Scheme.exists_algebraMap_eq_iff_ord_nonneg
    (x := P.val) _).mpr (h t)
  have hi : Function.Injective (germ W P.val) := IsFractionRing.injective _ _
  change ∀ t, germ W P.val (f t) = _ at hf
  let g : X.S.presheaf.stalk x →+* W.S.presheaf.stalk P.val := {
    toFun := f
    map_one' := hi (by simp [hf])
    map_zero' := hi (by simp [hf])
    map_mul' := fun x y => hi (by simp [hf])
    map_add' := fun x y => hi (by simp [hf])
  }
  refine ⟨CommRingCat.ofHom g, ?_, hf⟩
  change IsLocalHom g
  constructor
  intro t ht
  by_contra hnu
  have ht0 : t ≠ 0 := fun e => ht.ne_zero (by rw [e, map_zero])
  have hu := (hx t ht0).2.mpr hnu
  rw [hv, ← hf, ord, germ, Scheme.ord_algebraMap_eq_zero_of_isUnit
    (show IsUnit (f t) from ht)] at hu
  simp at hu

private theorem centerMap (a : Modification W X) (P : Prime W)
    (hn : IsNormal W.S) (r : ℝ) (hr : 0 < r) (v : X.F → ℝ)
    (hv : ∀ f, v f = r * (ord P (a.pull f) : ℝ))
    (x : X.S) (hx : Center X v x) :
    ∃ f : Spec (W.S.presheaf.stalk P.val) ⟶ X.S,
      f (IsLocalRing.closedPoint (W.S.presheaf.stalk P.val)) = x ∧
      Spec.map (CommRingCat.ofHom (germ W P.val)) ≫ f =
        Spec.map (CommRingCat.ofHom a.pull.toRingHom) ≫ X.S.fromSpecStalk (genericPoint X.S) := by
  obtain ⟨φ, hφ, he⟩ := liftToPrime a P hn r hr v hv x hx
  refine ⟨Spec.map φ ≫ X.S.fromSpecStalk x, ?_, ?_⟩
  · erw [Scheme.Hom.comp_apply, Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
  · have hx' : genericPoint X.S ⤳ x := (genericPoint_spec X.S).specializes trivial
    let g : X.S.presheaf.stalk (genericPoint X.S) ⟶ W.S.functionField :=
      CommRingCat.ofHom a.pull.toRingHom
    have heq : φ ≫ CommRingCat.ofHom (germ W P.val) =
        X.S.presheaf.stalkSpecializes hx' ≫ g :=
      CommRingCat.hom_ext (RingHom.ext he)
    rw [← Spec.map_comp_assoc]
    refine (congrArg (fun t : X.S.presheaf.stalk x ⟶ W.S.functionField =>
      Spec.map t ≫ X.S.fromSpecStalk x) heq).trans ?_
    rw [Spec.map_comp_assoc]
    exact congrArg (Spec.map g ≫ ·) (Scheme.SpecMap_stalkSpecializes_fromSpecStalk hx')

theorem Divisorial.center_unique {v : X.F → ℝ} (hv : Divisorial X v)
    {x y : X.S} (hx : Center X v x) (hy : Center X v y) : x = y := by
  obtain ⟨W, hn, a, P, r, hr, h⟩ := hv
  obtain ⟨f, hf, hfx⟩ := centerMap a P hn r hr v h x hx
  obtain ⟨g, hg, hgy⟩ := centerMap a P hn r hr v h y hy
  have hsep : X.S.IsSeparated := by
    obtain ⟨n, i, _, hi, e⟩ := X.quasiProjective
    have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
    rw [Scheme.isSeparated_iff, ← CategoryTheory.Limits.terminal.comp_from X.toSpec, ← e]
    infer_instance
  have hd : IsDominant (Spec.map (CommRingCat.ofHom (germ W P.val))) := by
    constructor
    change DenseRange (PrimeSpectrum.comap (germ W P.val))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective _ _)]
    exact bot_le
  have he : f = g := ext_of_isDominant _ (hfx.trans hgy.symm)
  exact hf.symm.trans ((congrArg (fun m : Spec (W.S.presheaf.stalk P.val) ⟶ X.S =>
    m (IsLocalRing.closedPoint (W.S.presheaf.stalk P.val))) he).trans hg)

theorem center_of_prime_order (hn : IsNormal X.S) (P : Prime X)
    {r : ℝ} (hr : 0 < r) {v : X.F → ℝ} (hv : ∀ f, v f = r * (ord P f : ℝ)) :
    Center X v P.val := by
  have := primeStalkDVR hn P
  intro a ha
  rw [hv, ord, germ]
  have hnn : 0 ≤ (Scheme.ord (germ X P.val a) P.val : ℝ) := by
    exact_mod_cast Scheme.ord_algebraMap_nonneg ha
  refine ⟨mul_nonneg hr.le hnn, ?_⟩
  rw [mul_pos_iff_of_pos_left hr, Int.cast_pos, ← mem_nonunits_iff,
    ← IsLocalRing.mem_maximalIdeal, Scheme.mem_maximalIdeal_iff_one_le_ord ha]
  omega

theorem value_of_prime_order (hn : IsNormal X.S) (P : Prime X)
    {r : ℝ} (hr : 0 < r) {v : X.F → ℝ} (hv : ∀ f, v f = r * (ord P f : ℝ))
    {D : Divisor X} {d : ℝ} (h : Value v D d) : d = r * D P := by
  obtain ⟨x, V, n, c, f, hc, hx, _, hD, hd⟩ := h
  have hdiv : Divisorial X v := ⟨X, hn, .identity X, P, r, hr, hv⟩
  have he := hdiv.center_unique hc (center_of_prime_order hn P hr hv)
  rw [he] at hx
  rw [hd, hD P hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hv, mul_left_comm]

private theorem identityPullback {D : Divisor X} (hc : RCartier D) :
    PullsTo (Modification.identity X) D D := by
  intro P
  obtain ⟨n, c, A, hA, rfl⟩ := hc
  choose V f hv hf he using fun i => hA i P.val
  let U : X.S.Opens := ⟨⋂ i, (V i : Set X.S),
    isOpen_iInter_of_finite (fun i => (V i).isOpen)⟩
  have hm : P.val ∈ U := Set.mem_iInter.mpr hv
  have hd (E : Prime X) (hE : E.val ∈ U) :
      (∑ i, c i • A i) E = ∑ i, c i * (ord E (f i) : ℝ) := by
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, he i E (Set.mem_iInter.mp hE i)]
  exact ⟨U, n, c, f, hm, hf, hd, hd P hm⟩

/-- The identity model at the generic point of a prime gives the lower
bound for discrepancy needed to normalize a proportional valuation. -/
theorem discrepancy_ge_prime_order (hx : Regular X) (P : Prime X)
    {r : ℝ} (hr : 0 < r) {v : X.F → ℝ} (hv : ∀ f, v f = r * (ord P f : ℝ))
    {a : ℝ} (h : Discrepancy X v a) : r ≤ a := by
  obtain ⟨K, ⟨hn, hk, hc⟩, _, hl⟩ := h
  have := primeStalkDVR hn P
  have hcenter := center_of_prime_order hn P hr hv
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  have hp : PushesTo (Modification.identity X) K K := by
    intro Q E h
    rw [show E = Q from Subtype.ext h]
  have hh : ringKrullDim (X.S.presheaf.stalk P.val) = (↑(1:ℕ)) := by
    simpa using IsDiscreteValuationRing.ringKrullDim_eq_one (X.S.presheaf.stalk P.val)
  have hzero : Value v (K - (K+0)) 0 := by
    rw [add_zero, sub_self]
    exact ⟨P.val, ⊤, 0, Fin.elim0, Fin.elim0, hcenter, trivial,
      fun i => Fin.elim0 i, by simp, by simp⟩
  apply hl.1
  refine ⟨X, hx, .identity X, K, K+0, hk, hp, identityPullback hc, P.val, 1,
    fun _ => t, 0, hcenter, hh, ?_, hzero, ?_⟩
  · simpa only [Set.range_const] using ht.maximalIdeal_eq.symm
  · change r = 0 + ∑ _ : Fin 1, v (germ X P.val t)
    simp [hv, ord, germ, Scheme.ord_algebraMap_irreducible ht]

end BCHM.Graphs
end
end
