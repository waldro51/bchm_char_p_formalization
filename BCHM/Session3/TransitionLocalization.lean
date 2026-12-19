module

public import BCHM.Session3.CharacterCharts
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Localization of the complement after a graph transition. One
principal affine open on the new chart already bounds the set of old
primes at which the new complement can have poles. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session3.Descent
variable {k L : Type u} [Field k] [Field L] {W : Variety k}
  {j : k →+* L} {R C A : Subring L}

/-- A subalgebra of the coordinate ring of a nonempty open affine
chart is contained in a finitely generated subalgebra. -/
theorem Charts.finite_hull (h : Charts j R C) :
    ∃ E : Finset L, C ≤ Subring.closure (Set.range j ∪ (E : Set L)) := by
  obtain ⟨E,hE⟩ := h.finite
  obtain ⟨U,⟨d,hd⟩,hn,hu⟩ := h.opens
  let B := Subring.closure (Set.range j ∪ (↑(insert d⁻¹ E : Finset L) : Set L))
  have hr : R ≤ B := by
    rw [SetLike.coe_injective hE]
    exact Subring.closure_mono (Set.union_subset_union Set.Subset.rfl
      (show (E : Set L) ⊆ (↑(insert d⁻¹ E : Finset L) : Set L)
       from fun _ hy => Finset.mem_insert_of_mem hy))
  have hi : d⁻¹ ∈ B := Subring.subset_closure (.inr (Finset.mem_insert_self ..))
  refine ⟨insert d⁻¹ E,fun x hx => ?_⟩
  obtain ⟨m,hm⟩ := (hu x).mp hx d hd
  have he := B.mul_mem (B.pow_mem hi m) (hr hm)
  rwa [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ (hn d hd))] at he

def discarded (e : W.F ≃+* L) (D : Prime W) (C : Subring L) : Set (Prime W) :=
  {P | P ≠ D ∧ ∃ t ∈ C, ord P (e.symm t) < 0}

theorem finite_discarded (hw : IsNormal W.S) (e : W.F ≃+* L) (D : Prime W)
    (h : Charts j R C) (hc : Set.range j ⊆ poleRingSet e D) :
    (discarded e D C).Finite := by
  obtain ⟨E,hE⟩ := h.finite_hull
  refine (E.finite_toSet.biUnion (fun t _ => finiteOrderSupport (X := W) (e.symm t))).subset ?_
  rintro P ⟨hp,t,ht,hn⟩
  by_contra hh
  have := primeStalkDVR hw P
  let B := (algebraMap (W.S.presheaf.stalk P.val) W.S.functionField).range.comap e.symm.toRingHom
  have hm (x : L) : x ∈ B ↔ 0 ≤ ord P (e.symm x) :=
    Scheme.exists_algebraMap_eq_iff_ord_nonneg _
  have hb : Subring.closure (Set.range j ∪ (E : Set L)) ≤ B := by
    apply Subring.closure_le.mpr
    intro x hx
    apply (hm x).mpr
    rcases hx with h₁|h₂
    · rcases hc h₁ with rfl|he
      · simp [ord]
      exact he P hp
    have hz : ord P (e.symm x) = 0 := by
      by_contra hn
      exact hh (Set.mem_iUnion₂.mpr ⟨x,h₂,hn⟩)
    exact hz.ge
  exact hn.not_ge ((hm t).mp (hb (hE ht)))

private theorem product_units (e : W.F ≃+* L) (D : Prime W) (B : Finset (Prime W))
    (hs : ∀ P ∈ B, ∃ s ∈ poleRingSet e D, s ≠ 0 ∧ s ∈ A ∧ s⁻¹ ∈ A ∧
      0 < ord P (e.symm s)) (hb : ∀ P ∈ B, P ≠ D) :
    ∃ s ∈ poleRingSet e D, s ≠ 0 ∧ s ∈ A ∧ s⁻¹ ∈ A ∧ ∀ P ∈ B, 0 < ord P (e.symm s) := by
  induction B using Finset.induction_on with
  | empty => exact ⟨1,.inr (by simp [ord]),one_ne_zero,A.one_mem,by simp,by simp⟩
  | @insert P B _ ih =>
    obtain ⟨x,hx,hx0,hxA,hxi,hpos⟩ := hs P (Finset.mem_insert_self ..)
    obtain ⟨y,hy,hy0,hyA,hyi,hy'⟩ := ih (fun Q hQ => hs Q (Finset.mem_insert_of_mem hQ))
      (fun Q hQ => hb Q (Finset.mem_insert_of_mem hQ))
    have hmul (Q : Prime W) : ord Q (e.symm (x*y)) = ord Q (e.symm x) + ord Q (e.symm y) := by
      rw [map_mul,ord,Scheme.ord_mul ((map_ne_zero_iff _ e.symm.injective).mpr hx0)
        ((map_ne_zero_iff _ e.symm.injective).mpr hy0)]
      rfl
    have hx' := hx.resolve_left hx0
    have hy'' := hy.resolve_left hy0
    refine ⟨x*y,.inr (fun Q hQ => by rw [hmul]; exact add_nonneg (hx' Q hQ) (hy'' Q hQ)),
      mul_ne_zero hx0 hy0,A.mul_mem hxA hyA,by rw [mul_inv_rev]; exact A.mul_mem hyi hxi,?_⟩
    intro Q hQ
    rw [hmul]
    have hn := hb Q hQ
    rcases Finset.mem_insert.mp hQ with rfl|hQ
    · exact add_pos_of_pos_of_nonneg hpos (hy'' _ hn)
    exact add_pos_of_nonneg_of_pos (hx' _ hn) (hy' _ hQ)

/-- If every discarded prime admits a function in the old complement
which vanishes there and is a unit on the new chart, a single
localization suffices. The finite set is determined by the two charts. -/
theorem localization (hw : IsNormal W.S) (e : W.F ≃+* L) (D : Prime W)
    (h : Charts j A C) (hc : Set.range j ⊆ poleRingSet e D)
    (hle : poleRingSet e D ⊆ (C : Set L))
    (hu : ∀ P ∈ discarded e D C, ∃ s ∈ poleRingSet e D, s ≠ 0 ∧ s ∈ A ∧ s⁻¹ ∈ A ∧
      0 < ord P (e.symm s)) :
    ∃ s ∈ poleRingSet e D, s ≠ 0 ∧ s ∈ A ∧ s⁻¹ ∈ A ∧
      (C : Set L) = PrincipalOpen (poleRingSet e D) s := by
  let F := finite_discarded hw e D h hc
  obtain ⟨s,hs,hs0,hA,hi,hpos⟩ := product_units e D F.toFinset
    (fun P hP => hu P (F.mem_toFinset.mp hP)) (fun P hP => (F.mem_toFinset.mp hP).1)
  refine ⟨s,hs,hs0,hA,hi,Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    by_cases hx0 : x = 0
    · exact ⟨0,.inl (by simp [hx0])⟩
    let m := F.toFinset.sup (fun P => (-ord P (e.symm x)).toNat)
    refine ⟨m,.inr fun P hp => ?_⟩
    rw [map_mul,map_pow,ord,Scheme.ord_mul
      (pow_ne_zero _ ((map_ne_zero_iff _ e.symm.injective).mpr hs0))
      ((map_ne_zero_iff _ e.symm.injective).mpr hx0),Scheme.ord_pow]
    change 0 ≤ (m:ℤ) * ord P (e.symm s) + ord P (e.symm x)
    rcases le_or_gt 0 (ord P (e.symm x)) with he|he
    · exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (hs.resolve_left hs0 P hp)) he
    have hP := F.mem_toFinset.mpr (show P ∈ discarded e D C from ⟨hp,x,hx,he⟩)
    have h₁ : 1 ≤ ord P (e.symm s) := hpos P hP
    have h₂ : (-ord P (e.symm x)).toNat ≤ m :=
      Finset.le_sup (f := fun Q => (-ord Q (e.symm x)).toNat) hP
    have h₃ := mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg m)
    omega
  · rintro x ⟨m,hm⟩
    have he := C.mul_mem (C.pow_mem (h.contains hi) m) (hle hm)
    rwa [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hs0)] at he

open Graphs
variable {X : Variety k}

private theorem chart_rings (Z : Chart X) :
    ∃ A C : Subring X.F, (A : Set X.F) = Z.A ∧ (C : Set X.F) = Z.C ∧
      ∃ i : k →+* X.F, (∀ t, i t = scalar X t) ∧ Charts i A C := by
  have := Z.affine
  have hw : IsNormal Z.W.S := Z.data.2.2.2.2.2.2.1.2.1
  let e := Z.a.pull.trans Z.ι.symm
  let j := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop ≫ X.S.germToFunctionField ⊤
  have hj (t : k) : e (scalar Z.W t) = j.hom t :=
    Z.ι.symm_apply_eq.mpr ((Z.a.pull_constants t).trans (Z.const t).symm)
  obtain ⟨C,hC,h,_⟩ := complement_charts hw e j.hom hj Z.D
  refine ⟨(coord e).range,C,?_,?_,j.hom,fun _ => rfl,h⟩
  · ext x
    change (∃ a, coord e a = x) ↔ IsSection (0 : Divisor Z.W) ⊤ 1 (e.symm x)
    constructor
    · rintro ⟨a,rfl⟩
      change IsSection _ _ _ (e.symm (e (Z.W.S.germToFunctionField ⊤ a)))
      rw [RingEquiv.symm_apply_apply]
      by_cases ha : a = 0
      · exact .inl (by simp [ha])
      refine .inr fun P hp => ?_
      simp only [Finsupp.zero_apply,mul_zero,Int.floor_zero,add_zero]
      exact Scheme.ord_algebraMap_section_nonneg (U := ⊤)
        (⟨P.val,hp⟩ : (⊤ : Z.W.S.Opens)) ha
    · intro hx
      obtain ⟨a,ha,_⟩ := regularInCodimensionOne hw ⊤ (e.symm x) (by
        intro P hp
        rcases hx with hx|hx
        · simp [hx,ord]
        · simpa using hx P hp)
      exact ⟨a,e.toEquiv.eq_symm_apply.mp ha⟩
  · rw [hC]
    ext x
    change (x = 0 ∨ _) ↔ (Z.ι x = 0 ∨ _)
    rw [map_eq_zero_iff _ Z.ι.injective]
    rfl

theorem finite_old_poles (a : Modification X W) (hw : IsNormal W.S)
    (D : Prime W) (Z : Chart X) :
    {P : Prime W | P ≠ D ∧ ∃ t ∈ Z.C, ord P (a.pull.symm t) < 0}.Finite := by
  obtain ⟨A,C,hA,hC,j,hj,h⟩ := chart_rings Z
  have hc : Set.range j ⊆ poleRingSet a.pull D := by
    rintro _ ⟨t,rfl⟩
    refine .inr fun P _ => ?_
    have he : a.pull (scalar W t) = scalar X t := a.pull_constants t
    rw [hj,← he,RingEquiv.symm_apply_apply]
    let g := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ W.toSpec.appTop
    change 0 ≤ Scheme.ord (W.S.germToFunctionField ⊤ (g t)) P.val
    by_cases hg : g t = 0
    · simp [hg]
    exact Scheme.ord_algebraMap_section_nonneg (U := ⊤) ⟨P.val,trivial⟩ hg
  rw [← hC]
  exact finite_discarded hw a.pull D h hc

/-- The localization component of an unmarked transition. Unit data are
required only at old primes that actually acquire a pole. -/
theorem transition_localization (a : Modification X W) (hw : IsNormal W.S)
    (D : Prime W) (Z : Chart X) (hle : Complement a D ⊆ Z.C)
    (hu : ∀ P : Prime W, P ≠ D → ∀ t ∈ Z.C, ord P (a.pull.symm t) < 0 →
      ∃ s ∈ Complement a D, s ≠ 0 ∧ s ∈ Z.A ∧ s⁻¹ ∈ Z.A ∧ 0 < ord P (a.pull.symm s)) :
    ∃ s ∈ Complement a D, s ≠ 0 ∧ s ∈ Z.A ∧ s⁻¹ ∈ Z.A ∧ Z.C = Invert (Complement a D) s := by
  obtain ⟨A,C,hA,hC,j,hj,h⟩ := chart_rings Z
  have hc : Set.range j ⊆ poleRingSet a.pull D := by
    rintro _ ⟨t,rfl⟩
    refine .inr fun P _ => ?_
    have he : a.pull (scalar W t) = scalar X t := a.pull_constants t
    rw [hj,← he,RingEquiv.symm_apply_apply]
    let g := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ W.toSpec.appTop
    change 0 ≤ Scheme.ord (W.S.germToFunctionField ⊤ (g t)) P.val
    by_cases hg : g t = 0
    · simp [hg]
    exact Scheme.ord_algebraMap_section_nonneg (U := ⊤) ⟨P.val,trivial⟩ hg
  rw [← hA,← hC] at hu ⊢
  rw [← hC] at hle
  exact localization hw a.pull D h hc hle fun P hP => by
    obtain ⟨hp,t,ht,hn⟩ := hP
    exact hu P hp t ht hn

end BCHM.Session3.Descent
end
