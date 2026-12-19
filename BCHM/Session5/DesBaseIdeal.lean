module

public import BCHM.Session5.DesIdeal
public import BCHM.Session5.DesModels
import BCHM.Applications
import BCHM.Session2.ResolutionGraph
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! The complete system, its base ideal, and a principal generator at
each point of the normalized blowup, chosen among the given sections. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Y : Variety k}

abbrev SystemSection (D : Divisor X) (m : ℕ) :=
  {s : X.F // s ≠ 0 ∧ IsSection D ⊤ m s}

private lemma systemZeroDivisor (D : Divisor X) (m : ℕ) (s : SystemSection D m) :
    ∃ H : Divisor X, 0 ≤ H ∧ ∀ x t, LocalEquation (m • D) x t →
      LocalEquation H x (t * s.val) := by
  obtain ⟨J, hj, _⟩ := principalExists s.val s.property.1
  refine ⟨m • D + J, ?_, fun x t ht =>
    Session1.frame_mul ht ⟨⊤, trivial, hj.1, fun P _ => hj.2 P⟩⟩
  intro P
  have h := (unroundedSectionTest D ⊤ m _ hj.1).mp s.property.2 P trivial
  simpa only [Finsupp.zero_apply, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul,
    hj.2 P, add_comm] using h

lemma indexedBaseIdeal {ι : Type*} (hx : IsNormal X.S) (D : Divisor X) (m : ℕ)
    (v : ι → SystemSection D m) :
    ∃ I : X.S.IdealSheafData, ∀ x t, LocalEquation (m • D) x t →
      ∃ z : ι → X.S.presheaf.stalk x,
        (∀ s, algebraMap (X.S.presheaf.stalk x) X.S.functionField (z s) = t * (v s).val) ∧
        IdealSheafData.stalk I x = ⨆ s, Ideal.span {z s} := by
  choose H hh hH using fun i => systemZeroDivisor D m (v i)
  refine ⟨⨆ s, vanishingSheaf hx (H s), fun x t ht => ?_⟩
  choose z hz he using fun s => vanishingStalk hx (hh s) (hH s x t ht)
  refine ⟨z, hz, ?_⟩
  rw [stalkSup (X := X)]
  exact iSup_congr he

lemma systemBaseIdeal (hx : IsNormal X.S) (D : Divisor X) (m : ℕ) :
    ∃ I : X.S.IdealSheafData, ∀ x t, LocalEquation (m • D) x t →
      ∃ z : SystemSection D m → X.S.presheaf.stalk x,
        (∀ s, algebraMap (X.S.presheaf.stalk x) X.S.functionField (z s) = t * s.val) ∧
        IdealSheafData.stalk I x = ⨆ s, Ideal.span {z s} := by
  exact indexedBaseIdeal hx D m id

private lemma oneGenerator {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    {ι : Type*} [Nonempty ι] (z : ι → R)
    (h : (⨆ i, Ideal.span {z i} : Ideal R).IsPrincipal) :
    ∃ i, ∀ j, z i ∣ z j := by
  obtain ⟨a, ha⟩ := h
  change (⨆ i, Ideal.span {z i} : Ideal R) = Ideal.span {a} at ha
  have hle (i : ι) : Ideal.span {z i} ≤ Ideal.span {a} := by
    rw [← ha]
    exact le_iSup (fun j => Ideal.span {z j}) i
  choose b hb using fun i => Ideal.mem_span_singleton.mp
    ((Ideal.span_singleton_le_iff_mem _).mp (hle i))
  by_cases h0 : a = 0
  · exact ⟨Classical.arbitrary _, fun j => by simp [hb, h0]⟩
  have hu : ∃ i, IsUnit (b i) := by
    by_contra! hn
    have hle' : (⨆ i, Ideal.span {z i} : Ideal R) ≤
        Ideal.span {a} * IsLocalRing.maximalIdeal R := by
      refine iSup_le fun i => (Ideal.span_singleton_le_iff_mem _).mpr ?_
      exact Ideal.mem_span_singleton_mul.mpr ⟨b i, hn i, (hb i).symm⟩
    rw [ha] at hle'
    obtain ⟨v, hv, he⟩ := Ideal.mem_span_singleton_mul.mp
      ((Ideal.span_singleton_le_iff_mem _).mp hle')
    exact hv ((mul_left_cancel₀ h0 (he.trans (mul_one _).symm)).symm ▸ isUnit_one)
  obtain ⟨i, hi⟩ := hu
  exact ⟨i, fun j => by rw [hb i, hb j]; exact mul_dvd_mul_left _ hi.dvd⟩

lemma normalizePrincipalIdeal (I : X.S.IdealSheafData) (hi : genericPoint X.S ∉ I.support) :
    ∃ (Y : Variety k) (a : Modification Y X), IsNormal Y.S ∧
      ∀ y : Y.S, (IdealSheafData.stalk (I.comap a.f) y).IsPrincipal := by
  obtain ⟨T, b, hb, _⟩ := Applications.blowupModification (X := X) I hi
  obtain ⟨Y, c, hy, _⟩ := Resolution.normalization T
  refine ⟨Y, chainMod c b, hy, fun y => ?_⟩
  obtain ⟨A, ha, t, _, he⟩ := hb.1 (c.f y)
  change (IdealSheafData.stalk (I.comap (c.f ≫ b.f)) y).IsPrincipal
  rw [Scheme.IdealSheafData.comap_comp, stalk_comap,
    IdealSheafData.stalk_eq_map_germ _ _ A ha, he, Ideal.map_span, Set.image_singleton,
    Ideal.map_span, Set.image_singleton]
  exact ⟨_, rfl⟩

lemma dominatingIndexed {ι : Type*} [Nonempty ι] (hx : IsNormal X.S) (D : Divisor X) (m : ℕ)
    (hd : Cartier (m • D)) (tup : ι → SystemSection D m) :
    ∃ (Y : Variety k) (a : Modification Y X), IsNormal Y.S ∧ ∀ y : Y.S,
      ∃ s : ι, ∀ u : ι,
        ∃ v : Y.S.presheaf.stalk y, algebraMap (Y.S.presheaf.stalk y) Y.S.functionField v =
          a.pull (tup u).val / a.pull (tup s).val := by
  obtain ⟨I, hI⟩ := indexedBaseIdeal hx D m tup
  have hi : genericPoint X.S ∉ I.support := by
    apply (Stacks.Divisors.stalk_eq_top_iff_notMem_support _ _).mp
    obtain ⟨t, ht⟩ := Session1.frames_of_cartier hd (genericPoint X.S)
    obtain ⟨z, hz, he⟩ := hI _ _ ht
    obtain ⟨_, _, ht, _⟩ := ht
    let s := Classical.arbitrary ι
    have hn : z s ≠ 0 := by
      intro h0
      exact mul_ne_zero ht (tup s).property.1 (by rw [← hz, h0, map_zero])
    have hu : IsUnit (z s) := (isUnit_iff_ne_zero (G₀ := X.F)).mpr hn
    rw [he]
    exact top_unique ((Ideal.span_singleton_eq_top.mpr hu).ge.trans (le_iSup (fun j => Ideal.span {z j}) s))
  obtain ⟨Y, a, hy, ha⟩ := normalizePrincipalIdeal (X := X) I hi
  refine ⟨Y, a, hy, fun y => ?_⟩
  obtain ⟨t, ht⟩ := Session1.frames_of_cartier hd (a.f y)
  obtain ⟨z, hz, he⟩ := hI _ _ ht
  obtain ⟨_, _, ht, _⟩ := ht
  have hh := ha y
  rw [stalk_comap, he, Ideal.map_iSup] at hh
  simp only [Ideal.map_span, Set.image_singleton] at hh
  obtain ⟨s, hs⟩ := oneGenerator (fun i => a.f.stalkMap y (z i)) hh
  refine ⟨s, fun u => ?_⟩
  obtain ⟨v, hv⟩ := hs u
  refine ⟨v, (eq_div_iff ((map_ne_zero a.pull).mpr (tup s).property.1)).mpr ?_⟩
  have h := congrArg (algebraMap (Y.S.presheaf.stalk y) Y.S.functionField) hv
  rw [map_mul, a.pull_stalk, a.pull_stalk, hz, hz, map_mul, map_mul, mul_assoc] at h
  rw [mul_comm]
  exact (mul_left_cancel₀ ((map_ne_zero a.pull).mpr ht) h).symm

lemma dominatingSection (hx : IsNormal X.S) (D : Divisor X) (m : ℕ)
    (hd : Cartier (m • D)) (h : Nonempty (SystemSection D m)) :
    ∃ (Y : Variety k) (a : Modification Y X), IsNormal Y.S ∧ ∀ y : Y.S,
      ∃ s : SystemSection D m, ∀ u : SystemSection D m,
        ∃ v : Y.S.presheaf.stalk y, algebraMap (Y.S.presheaf.stalk y) Y.S.functionField v =
          a.pull u.val / a.pull s.val := by
  exact dominatingIndexed hx D m hd id

end BCHM.NV
end
end
