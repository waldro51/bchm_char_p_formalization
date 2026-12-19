module

public import BCHM.Session5.DesIdealBound
import BCHM.Session5.DesContraction
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Transfer an individual nonzero section through a comparison of base
ideals, including a bound on its order on any common graph. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {V W X Y : Variety k}

lemma transferGenerator {f : W.S ⟶ V.S} {A D M L : Divisor W} {G B J : Divisor V}
    {d₀ d : ℕ} (hi : IdealComparison f A G d₀) (hd : d₀ ≤ d)
    (hs : Function.Surjective f) (hw : IsNormal W.S) (hv : IsNormal V.S)
    (hh : Cartier G) (hg : 0 ≤ G) (hm : ProperRestriction f G M)
    (hb : Cartier B) (hl : ProperRestriction f B L) (hc : Cartier D)
    (e : D = L + d • A) (e' : J = B + d • G) (x : W.S) (s : W.F) (h : IsSection D ⊤ 1 s) :
    ∃ (u v : W.F) (z : W.S.presheaf.stalk x), LocalEquation M x u ∧ LocalEquation D x v ∧
      algebraMap (W.S.presheaf.stalk x) W.S.functionField z = u^d * (v * s) ∧
      z ∈ Ideal.span (f.stalkMap x '' baseGenerators J (f x)) := by
  obtain ⟨φ,hφ,hmap⟩ := surjectiveFieldMap hs
  obtain ⟨t, ht⟩ := effectiveGerm hv hg hh (f x)
  obtain ⟨v, hv'⟩ := Session1.frames_of_cartier hc x
  obtain ⟨w, hw'⟩ := multiplyGerm hw (V := ⊤) (m := 1) (x := x) trivial
    (by simpa using hv') h
  refine ⟨_, v, (f.stalkMap x t)^d * w, properFrame hs hv hm φ hφ ht, hv', ?_, ?_⟩
  · rw [map_mul, map_pow, hw', hmap]
  · rw [e']
    apply hi B L hb (properRestricts hs hv hl hb) d hd x t ht
    rw [← e]
    exact ⟨v,s,hv',h,hw'⟩

lemma transferNonzero {f : W.S ⟶ V.S} {J : Divisor V} (x : W.S)
    {z : W.S.presheaf.stalk x} (hz : z ≠ 0)
    (h : z ∈ Ideal.span (f.stalkMap x '' baseGenerators J (f x))) :
    ∃ s, s ≠ 0 ∧ IsSection J ⊤ 1 s := by
  by_contra! hn
  have hle : Ideal.span (f.stalkMap x '' baseGenerators J (f x)) ≤ ⊥ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨v,⟨t,s,_,hs,he⟩,rfl⟩
    have h0 : s = 0 := by_contra fun h' => hn s h' hs
    have hv : v = 0 := by
      apply FaithfulSMul.algebraMap_injective _ V.S.functionField
      rw [he,h0,mul_zero,map_zero]
    simp [hv]
  exact hz (hle h)

lemma orderOfDivisibility {x : Prime Y} (b z : Y.S.presheaf.stalk x.val)
    (hb : b ∣ z) (hz : algebraMap (Y.S.presheaf.stalk x.val) Y.S.functionField z ≠ 0) :
    ord x (algebraMap (Y.S.presheaf.stalk x.val) Y.S.functionField b) ≤
      ord x (algebraMap (Y.S.presheaf.stalk x.val) Y.S.functionField z) := by
  obtain ⟨v, rfl⟩ := hb
  rw [map_mul] at hz ⊢
  rw [ord, ord, Scheme.ord_mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)]
  exact le_add_of_nonneg_right (Scheme.ord_algebraMap_nonneg (by
    intro e
    exact (right_ne_zero_of_mul hz) (by rw [e, map_zero])))

lemma transferBound {D : Divisor V} (hv : IsNormal V.S) (R : Parts D)
    (g : Y.S ⟶ R.Y.S) (hg : Function.Surjective g) (q : Modification Y W) (f : W.S ⟶ V.S)
    (h : g ≫ R.a.f = q.f ≫ f) {F : Divisor Y} (hf : ProperRestriction g R.F F)
    (y : Prime Y) (z : W.S.presheaf.stalk (q.f y.val)) (s : W.F)
    (he : algebraMap (W.S.presheaf.stalk (q.f y.val)) W.S.functionField z = s)
    (hs : s ≠ 0)
    (hz : z ∈ Ideal.span (f.stalkMap _ '' baseGenerators (R.m • D) (f (q.f y.val)))) :
    R.m * F y ≤ (ord y (q.pull s) : ℝ) := by
  obtain ⟨b,hb⟩ := effectiveGerm R.normal (nsmul_nonneg R.effective R.m) (fixedCartier hv R) (g y.val)
  obtain ⟨φ,hφ,hmap⟩ := surjectiveFieldMap hg
  obtain ⟨O,ho,_,heq⟩ := properFrame hg R.normal (properNat hf R.m) φ hφ hb
  have h0 := heq y ho
  rw [Finsupp.smul_apply, nsmul_eq_mul, hmap] at h0
  have hdiv := fixedDividesGraph hv R g q.f f h y.val b hb z hz
  have hp := q.pull_stalk y.val z
  rw [he] at hp
  have hb' := orderOfDivisibility (x := y) _ _ hdiv (hp.trans_ne ((map_ne_zero q.pull).mpr hs))
  rw [hp] at hb'
  exact h0.trans_le (Int.cast_le.mpr hb')

lemma surjectiveLift (a : Modification X V) (g : Y.S ⟶ X.S) (q : Modification Y W)
    (f : W.S ⟶ V.S) (hf : ProjectiveOver f) (hs : Function.Surjective f)
    (h : g ≫ a.f = q.f ≫ f) : Function.Surjective g := by
  have := a.projective.1.isSeparated
  have : IsProper (g ≫ a.f) := by
    rw [h]
    exact isProper_of_isProjectiveMorphism _ (IsProjectiveMorphism.comp q.projective.1 hf.1)
  have := IsProper.of_comp g a.f
  have hh : Function.Surjective (g ≫ a.f) := by
    rw [h]
    exact hs.comp (Resolution.surjective q)
  have hc := g.isClosedMap _ isClosed_univ
  rw [Set.image_univ] at hc
  intro x
  by_contra hx
  let O : X.S.Opens := ⟨(Set.range g)ᶜ,hc.isOpen_compl⟩
  have : Nonempty O := ⟨⟨x,hx⟩⟩
  obtain ⟨U,hU,hle⟩ := compatibleOpen a O
  obtain ⟨u,hu⟩ := Classical.choice hU
  obtain ⟨y,rfl⟩ := hh u
  exact hle (show g y ∈ a.f ⁻¹ᵁ U from hu) (Set.mem_range_self y)

lemma equationNonzero {D : Divisor W} {x : W.S} {u : W.F}
    (h : LocalEquation D x u) : u ≠ 0 := by
  obtain ⟨_,_,h,_⟩ := h
  exact h

end BCHM.NV
end
end
