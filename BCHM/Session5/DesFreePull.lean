module

public import BCHM.Session5.DesDominant
public import BCHM.Session5.DesGenerated
import BCHM.Session4.DirAmple
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Pullback of generated systems, and products of their real combinations. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Y U : Variety k} {π : X.S ⟶ U.S}

lemma multiplyGerm (hx : IsNormal X.S) {D : Divisor X} {m : ℕ} {x : X.S} {s t : X.F}
    {V : X.S.Opens} (hxV : x ∈ V) (ht : LocalEquation (m • D) x t)
    (hs : IsSection D V m s) :
    ∃ z : X.S.presheaf.stalk x, algebraMap (X.S.presheaf.stalk x) X.S.functionField z = t * s := by
  by_cases h : s = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨O, ho, ht, he⟩ := ht
  apply Session1.germ_of_order_nonneg hx (V := O ⊓ V) ⟨ho,hxV⟩
  intro P hp
  have h₁ := (unroundedSectionTest _ _ _ _ h).mp hs P hp.2
  have h₂ := he P hp.1
  rw [Finsupp.smul_apply, nsmul_eq_mul] at h₂
  rw [ord, Scheme.ord_mul ht h, add_comm]
  rw [h₂] at h₁
  exact_mod_cast h₁

lemma generatedPull (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} {H : Divisor Y} (h : Generated π D) (hp : PullsTo a D H) :
    Generated (a.f ≫ π) H := by
  refine ⟨pullCartier hx hy h.1 hp, fun V y hyV => ?_⟩
  obtain ⟨s, hs, hs0, O, ho, hg⟩ := h.2 V (a.f y) hyV
  have hs' := (map_ne_zero a.pull).mpr hs0
  refine ⟨a.pull s, (unroundedSectionTest _ _ _ _ hs').mpr ?_, hs',
    a.f ⁻¹ᵁ O, ho, fun F hf => ?_⟩
  · intro P hP
    obtain ⟨t, ht⟩ := Session1.frames_of_cartier h.1 (a.f P.val)
    obtain ⟨A, hA, ht', he⟩ := pullEquation hx hy h.1 hp ht
    obtain ⟨z, hz⟩ := multiplyGerm hx (V := π ⁻¹ᵁ V.val) (x := a.f P.val) hP
      (m := 1) (by simpa only [one_smul] using ht) hs
    have heq := a.pull_stalk P.val z
    rw [hz, map_mul] at heq
    have hn : a.f.stalkMap P.val z ≠ 0 := fun h0 => mul_ne_zero ht' hs'
      (heq.symm.trans (by rw [h0, map_zero]))
    have h0 := Scheme.ord_algebraMap_nonneg hn
    rw [heq, Scheme.ord_mul ht' hs', add_comm] at h0
    rw [Nat.cast_one, one_mul, he P hA]
    exact_mod_cast h0
  · have ht : LocalEquation D (a.f F.val) s⁻¹ := by
      refine ⟨O, hf, inv_ne_zero hs0, fun P hP => ?_⟩
      simpa only [Nat.cast_one, one_mul, ord, Scheme.ord_inv, Int.cast_neg] using
        eq_neg_of_add_eq_zero_right (by simpa using hg P hP :
          (ord P s : ℝ) + D P = 0)
    obtain ⟨A,hA,_,he⟩ := pullEquation hx hy h.1 hp ht
    simp [he F hA, ord]

lemma semiampleAdd {D H : Divisor X} (hd : Semiample π D) (hh : Semiample π H) :
    Semiample π (D+H) := by
  obtain ⟨m, c, A, hc, r, e, C, he, hD⟩ := hd
  obtain ⟨n, d, B, hd, s, g, E, hg, hH⟩ := hh
  refine ⟨m+n, Fin.append c d, Fin.append A B, ?_, r+s, Fin.append e g, Fin.append C E, ?_, ?_⟩
  · intro i
    cases i using Fin.addCases
    · simpa using hc _
    · simpa using hd _
  · intro i
    cases i using Fin.addCases <;> simp [he,hg]
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, ← hD, ← hH]
  exact add_sub_add_comm _ _ _ _

lemma amplePullSemiample (_hπ : ProjectiveOver π) (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} {H : Divisor Y} (h : Ample π D) (hp : PullsTo a D H) :
    Semiample (a.f ≫ π) H := by
  obtain ⟨n, c, A, hc, rfl⟩ := h
  choose B hb hB _ using fun i => pullbackExists hx hy a _ (Session1.realCartier (hc i).2.1)
  have hd : RCartier (∑ i, c i • A i) := ⟨n+1,c,A,fun i => (hc i).2.1,rfl⟩
  rw [equalPulls hx hy hd hp (pullsSum a hb c Finset.univ)]
  refine ⟨n+1,c,B,fun i => ⟨(hc i).1, ?_⟩,0,0,0,fun i => Fin.elim0 i,by simp⟩
  obtain ⟨m,hm,hg⟩ := Directed.ample_multiple hx _ (hc i).2
  exact ⟨m, hm, generatedPull a hx hy hg (pullsMultiple a (hb i) m)⟩

end BCHM.NV
end
end
