module

public import BCHM.Types.Steps
public import BCHM.Session4.ExDimension
import BCHM.Session2.ResolutionStalk
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Data.Set.Finite.Range

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] {X Y : Variety k}

/-- Equal normalized orders identify the two DVRs. Separatedness identifies
the centres of their maps to the variety. -/
theorem centreOfEqualOrder (hy : IsNormal Y.S) (w : Place Y)
    (P : Prime Y) (h : ∀ t, w.value t = ord P t) : w.center = P.val := by
  have := primeStalkDVR hy P
  have := primeStalkDVR w.normal w.E
  let A := Y.S.presheaf.stalk P.val
  let B := w.T.S.presheaf.stalk w.E.val
  let j := algebraMap A Y.F
  let i := algebraMap B w.T.F
  have lift (s : A) : ∃ t : B, i t = w.a.pull (j s) := by
    apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := w.E.val) _).mpr
    change 0 ≤ w.value (j s)
    rw [h]
    by_cases hs : s = 0
    · simp [j, hs, ord]
    exact Scheme.ord_algebraMap_nonneg hs
  choose f hf using lift
  have hi : Function.Injective i := IsFractionRing.injective B w.T.F
  let φ : A →+* B :=
    { toFun := f
      map_zero' := hi (by simp [hf])
      map_one' := hi (by simp [hf])
      map_add' := fun a b => hi (by simp [hf])
      map_mul' := fun a b => hi (by simp [hf]) }
  have hlocal : IsLocalHom φ := by
    constructor
    intro s hu
    by_contra hs
    have hs' : s ≠ 0 := fun e => hu.ne_zero (by rw [e, map_zero])
    have hpos : 1 ≤ ord P (j s) :=
      (Scheme.mem_maximalIdeal_iff_one_le_ord hs').mp hs
    rw [← h, Place.value, ← hf, ord, Scheme.ord_algebraMap_eq_zero_of_isUnit
      (show IsUnit (f s) from hu)] at hpos
    omega
  let m : A ⟶ B := CommRingCat.ofHom φ
  let b : B ⟶ w.T.S.functionField := CommRingCat.ofHom i
  let c : Y.S.functionField ⟶ w.T.S.functionField := CommRingCat.ofHom w.a.pull.toRingHom
  have e : m ≫ b = Y.S.presheaf.stalkSpecializes (genericPoint_specializes P.val) ≫ c :=
    CommRingCat.hom_ext (RingHom.ext hf)
  have hsep : Y.S.IsSeparated := by
    obtain ⟨n, a, _, ha, eq⟩ := Y.quasiProjective
    have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
    rw [Scheme.isSeparated_iff, ← CategoryTheory.Limits.terminal.comp_from Y.toSpec, ← eq]
    infer_instance
  have hd : IsDominant (Spec.map b) := by
    constructor
    change DenseRange (PrimeSpectrum.comap i)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp hi]
    exact bot_le
  have heq : Spec.map m ≫ Y.S.fromSpecStalk P.val = w.T.S.fromSpecStalk w.E.val ≫ w.a.f := by
    apply ext_of_isDominant (Spec.map b)
    rw [← Spec.map_comp_assoc, e, Spec.map_comp_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    change _ = Spec.map (w.T.S.presheaf.stalkSpecializes (genericPoint_specializes w.E.val)) ≫ _
    rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
    exact w.a.generic.symm
  have he' := congrArg (fun q : Spec B ⟶ Y.S => q (IsLocalRing.closedPoint B)) heq
  have hm : IsLocalHom m.hom := hlocal
  change Y.S.fromSpecStalk P.val (Spec.map m (IsLocalRing.closedPoint B)) =
    w.a.f (w.T.S.fromSpecStalk w.E.val (IsLocalRing.closedPoint B)) at he'
  erw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint, Scheme.fromSpecStalk_closedPoint] at he'
  exact he'.symm

/-- An exceptional place cannot have the same normalized order as a prime on the base. -/
theorem exceptionalOrder (hy : IsNormal Y.S) (w : Place Y)
    (he : Exceptional w.a w.E) (P : Prime Y) (h : ∀ t, w.value t = ord P t) : False := by
  have hCentre := centreOfEqualOrder hy w P h
  change Order.coheight w.center ≠ 1 at he
  exact he (hCentre.symm ▸ P.property)

def overBase (a : Modification Y X) (w : Place Y) : Place X :=
  ⟨w.T, w.normal, composeModification w.a a, w.E⟩

theorem lowOverBase [IsAlgClosed k] {K B : Divisor X} {L G : Divisor Y}
    (a : Modification Y X) (hx : SubPair K B) (hy : SubPair L G)
    (hk : PushesTo a L K) (hp : PullsTo a (K+B) (L+G)) (w : Place Y)
    (hw : LowPlace L G w) : LowPlace K B (overBase a w) := by
  obtain ⟨he, d, hd, hb⟩ := hw
  refine ⟨fun h => he (Resolution.coheight_one a hx.1 w.center h), d, ?_, hb⟩
  exact (crepantDiscrepancy a w.a (composeModification w.a a) rfl w.normal
    K B L G hx hy hk hp w.E d).mp hd

theorem finiteRepresentatives {K B : Divisor X}
    (h : (Place.value '' {v | LowPlace K B v}).Finite) :
    ∃ F : Finset (Place X), (∀ v ∈ F, LowPlace K B v) ∧
      ∀ w, LowPlace K B w → ∃ v ∈ F, v.value = w.value := by
  obtain ⟨s, hs, hf, he⟩ := h.exists_subset_finite_image_eq (Set.Subset.refl _)
  refine ⟨hf.toFinset, fun v hv => hs (hf.mem_toFinset.mp hv), fun w hw => ?_⟩
  have hm : w.value ∈ Place.value '' s := by rw [he]; exact ⟨w, hw, rfl⟩
  obtain ⟨v, hv, heq⟩ := hm
  exact ⟨v, hf.mem_toFinset.mpr hv, heq⟩

end BCHM.Session4
end
end
