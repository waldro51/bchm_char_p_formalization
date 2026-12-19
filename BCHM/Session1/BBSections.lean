module

public import BCHM.Types.BendBreak
public import BCHM.Session2.Sections
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith

/-! Finiteness of rational functions on a curve with prescribed pole bounds.
At a closed point the leading coefficient takes values in the base field,
so allowing one extra order of pole adds at most one generator. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k}

/-- The space of sections in the rational trivialization. -/
def sectionSpace (hx : IsNormal X.S) (D : Divisor X) : Submodule k X.F where
  carrier := Bounded.complete D 1
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y h g
    by_cases hz : x+y = 0
    · exact Or.inl hz
    rcases (show IsSection D ⊤ 1 x from h) with rfl | h
    · simpa using g
    rcases (show IsSection D ⊤ 1 y from g) with rfl | g
    · rw [add_zero]; exact Or.inr h
    refine Or.inr fun P hp => ?_
    have := Comparison.primeDVR hx P
    have hmin := Scheme.ord_add (x := P.val) hz
    have h₁ := h P hp
    have h₂ := g P hp
    unfold ord at *
    omega
  smul_mem' := by
    intro c x h
    by_cases hc : c = 0
    · exact Or.inl (by simp [hc])
    by_cases hz : x = 0
    · exact Or.inl (by simp [hz])
    refine Or.inr fun P hp => ?_
    let f := (Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop
    have hu := (isUnit_iff_ne_zero.mpr hc).map f.hom
    have he : Scheme.ord (algebraMap k X.F c) P.val = 0 :=
      Scheme.ord_of_isUnit hu (Opens.mem_top _)
    rw [Algebra.smul_def, ord, Scheme.ord_mul ((map_ne_zero (algebraMap k X.F)).mpr hc) hz,
      he, zero_add]
    exact ((show IsSection D ⊤ 1 x from h).resolve_left hz) P hp

variable [IsAlgClosed k]

omit [IsAlgClosed k] in
private theorem closedPrime (hd : topologicalKrullDim X.S = 1) (P : Prime X) :
    IsClosed ({P.val} : Set X.S) := by
  apply isClosed_of_closure_subset
  intro x hx
  have hle := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hx)
  by_contra hne
  have hlt : x < P.val := ⟨hle, fun hg => hne
    ((Scheme.le_iff_specializes.mp hg).antisymm (Scheme.le_iff_specializes.mp hle)).eq⟩
  have hu : (Order.coheight x : WithBot ℕ∞) ≤ 1 := by
    rw [← hd, topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
    exact Order.coheight_le_krullDim _
  have h := (Order.coheight_add_one_le hlt).trans (show Order.coheight x ≤ 1 by exact_mod_cast hu)
  rw [P.property] at h
  norm_num at h

omit [IsAlgClosed k] in
private theorem stalkScalar (f : Spec (.of k) ⟶ X.S) (hf : f ≫ X.toSpec = 𝟙 _)
    (a : X.S.presheaf.stalk (f (IsLocalRing.closedPoint k))) :
    ∃ c : k, ∃ b : X.S.presheaf.stalk (f (IsLocalRing.closedPoint k)),
      algebraMap _ X.S.functionField b = algebraMap k X.F c ∧
      a-b ∈ IsLocalRing.maximalIdeal _ := by
  let ρ := Scheme.stalkClosedPointTo f
  let c : k := ρ a
  let t := (Scheme.ΓSpecIso (.of k)).inv c
  let x := IsLocalRing.closedPoint k
  let b := X.S.presheaf.germ ⊤ (f x) (Opens.mem_top _) (X.toSpec.appTop t)
  have hb : ρ b = c := by
    change (stalkClosedPointIso (.of k)).hom (f.stalkMap x b) = c
    unfold b
    refine (congrArg (stalkClosedPointIso (.of k)).hom
      (f.germ_stalkMap_apply ⊤ x (Opens.mem_top _) (X.toSpec.appTop t))).trans ?_
    change (stalkClosedPointIso (.of k)).hom ((Spec (.of k)).presheaf.germ ⊤ x
      (Opens.mem_top _) ((f ≫ X.toSpec).appTop t)) = c
    rw [hf]
    change ((Spec (.of k)).presheaf.germ ⊤ x trivial ≫
      (stalkClosedPointIso (.of k)).hom) t = c
    rw [germ_stalkClosedPointIso_hom]
    exact (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.apply_symm_apply c
  refine ⟨c, b, X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _, ?_⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  apply (hu.map ρ.hom).ne_zero
  rw [map_sub, show ρ.hom b = c from hb]
  exact sub_self _

private theorem subtractScalar (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (P : Prime X) (f : X.F) (hf : 0 ≤ ord P f) :
    ∃ c : k, f = algebraMap k X.F c ∨ 1 ≤ ord P (f - algebraMap k X.F c) := by
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  have h := Comparison.primeDVR hx P
  let i := pointOfClosedPoint X.toSpec P.val (closedPrime hd P)
  have he : i (IsLocalRing.closedPoint k) = P.val := pointOfClosedPoint_apply ..
  unfold ord at *
  rw [← he] at hf h ⊢
  obtain ⟨a, rfl⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr hf
  obtain ⟨c, b, hb, hmem⟩ := stalkScalar i (pointOfClosedPoint_comp ..) a
  refine ⟨c, ?_⟩
  rw [← hb, ← map_sub]
  by_cases hab : a = b
  · exact .inl (by rw [hab])
  exact .inr ((Scheme.mem_maximalIdeal_iff_one_le_ord (sub_ne_zero.mpr hab)).mp hmem)

private theorem step (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (P : Prime X) (D : Divisor X)
    (hD : (sectionSpace hx D).FG) : (sectionSpace hx (D+P.divisor)).FG := by
  let U := sectionSpace hx D
  let V := sectionSpace hx (D+P.divisor)
  by_cases h : V ≤ U
  · exact hD.of_le h
  obtain ⟨t, ht, hn⟩ := Set.not_subset.mp (show ¬ (V : Set X.F) ⊆ U from h)
  have ht0 : t ≠ 0 := fun h => hn (h.symm ▸ U.zero_mem)
  have bound (f : X.F) (hf : f ∈ V) (hf0 : f ≠ 0) (Q : Prime X) :
      0 ≤ ord Q f + ⌊D Q⌋ + if P = Q then 1 else 0 := by
    have h' := (show IsSection _ ⊤ 1 f from hf).resolve_left hf0 Q trivial
    by_cases he : P = Q <;> simp [Prime.divisor, he, add_assoc] at h' ⊢ <;> exact h'
  have improve (f : X.F) (hf : f ∈ V) (ho : 0 ≤ ord P f + ⌊D P⌋) : f ∈ U := by
    by_cases hz : f = 0
    · exact hz.symm ▸ U.zero_mem
    refine Or.inr fun Q _ => ?_
    by_cases he : P = Q
    · simpa [← he] using ho
    simpa [he] using bound f hf hz Q
  have htneg : ord P t + ⌊D P⌋ < 0 := lt_of_not_ge fun he => hn (improve t ht he)
  have ht' := bound t ht ht0 P
  simp only [ite_true] at ht'
  apply (hD.sup (Submodule.fg_span_singleton t)).of_le
  intro y hy
  by_cases hz : y = 0
  · rw [hz]; exact zero_mem _
  have hy' := bound y hy hz P
  simp only [ite_true] at hy'
  have hratio : 0 ≤ ord P (y/t) := by
    rw [ord, Scheme.ord_div _ hz ht0]
    unfold ord at *
    omega
  obtain ⟨c, hc⟩ := subtractScalar hx hp hd P _ hratio
  let u := y - c • t
  have hu : u ∈ U := by
    have heq : u = (y/t - algebraMap k X.F c) * t := by
      rw [sub_mul, div_mul_cancel₀ _ ht0, ← Algebra.smul_def]
    rcases hc with he | he
    · rw [heq, he, sub_self, zero_mul]; exact U.zero_mem
    apply improve _ (V.sub_mem hy (V.smul_mem c ht))
    change 0 ≤ ord P u + ⌊D P⌋
    have hne : y/t - algebraMap k X.F c ≠ 0 := by
      intro h
      rw [h] at he
      simp [ord] at he
    rw [heq, ord, Scheme.ord_mul hne ht0]
    unfold ord at *
    omega
  exact Submodule.mem_sup.mpr ⟨u, hu, c • t, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩,
    sub_add_cancel _ _⟩

theorem sectionFinite (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (D : Divisor X) :
    Module.Finite k (sectionSpace hx D) := by
  have hz : (sectionSpace hx 0).FG := by
    have := isProper_of_isProjectiveMorphism X.toSpec hp
    let f := (Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop
    have hsurj : Function.Bijective f.hom := by
      apply IsAlgClosed.ringHom_bijective_of_isIntegral
      apply RingHom.isIntegral_respectsIso.2
        (e := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv)
      exact isIntegral_appTop_of_universallyClosed X.toSpec
    apply (Submodule.fg_span_singleton (R := k) (1 : X.F)).of_le
    intro a ha
    rcases (show IsSection 0 ⊤ 1 a from ha) with rfl | ha
    · exact zero_mem _
    obtain ⟨s, hs, _⟩ := regularInCodimensionOne hx ⊤ a (fun P hP => by simpa using ha P hP)
    obtain ⟨b, hb⟩ := hsurj.2 s
    refine Submodule.mem_span_singleton.mpr ⟨b, ?_⟩
    rw [Algebra.smul_def, mul_one]
    exact (congrArg (X.S.germToFunctionField ⊤) hb).trans hs
  let F := fun P => ⌈D P⌉₊ • P.divisor
  have hs (s : Finset (Prime X)) : (sectionSpace hx (∑ i ∈ s, F i)).FG := by
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | @insert P s hP ih =>
      rw [Finset.sum_insert hP, add_comm]
      suffices ∀ n : ℕ, (sectionSpace hx ((∑ i ∈ s, F i) + n • P.divisor)).FG from this _
      intro n
      induction n with
      | zero => simpa using ih
      | succ n ihn =>
        rw [succ_nsmul, ← add_assoc]
        exact step hx hp hd P _ ihn
  have hle (P : Prime X) : D P ≤ (∑ i ∈ D.support, F i) P := by
    rw [Finsupp.finsetSum_apply]
    by_cases h : P ∈ D.support
    · simpa [F, Prime.divisor, Finsupp.single_apply, h, nsmul_eq_mul] using Nat.le_ceil (D P)
    · simp [F, Prime.divisor, Finsupp.single_apply, h, Finsupp.notMem_support_iff.mp h]
  apply Module.Finite.iff_fg.mpr
  refine (hs D.support).of_le ?_
  intro a ha
  rcases (show IsSection D ⊤ 1 a from ha) with rfl | ha
  · exact zero_mem _
  exact Or.inr fun P hP => (ha P hP).trans (add_le_add le_rfl
    (Int.floor_mono (mul_le_mul_of_nonneg_left (hle P) (by simp))))

end BCHM.BB
