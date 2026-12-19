module

public import BCHM.Session5.BigEffective
public import BCHM.Session5.DesProper
import BCHM.Session3.Rational
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Effectivity of a real pullback and compatibility of relative linear
equivalence with a surjective morphism. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace BCHM.NV
universe u
variable {k : Type u} [Field k] {X Z U : Variety k} {f : X.S ⟶ Z.S} {ζ : Z.S ⟶ U.S}
variable {M : Divisor Z} {D : Divisor X}

lemma properNonnegative (hs : Function.Surjective f) (hz : IsNormal Z.S)
    (h : ProperRestriction f M D) (he : 0 ≤ M) : 0 ≤ D := by
  intro P
  change 0 ≤ D P
  by_contra! hneg
  obtain ⟨r, c, A, _, hM, hD⟩ := h
  obtain ⟨a, b, hab, hP⟩ := hD P
  choose B hb hB using fun i => (hab i).1
  let V : Z.S.Opens := ⟨⋂ i, (B i : Set Z.S), isOpen_iInter_of_finite fun i => (B i).isOpen⟩
  have hv : f P.val ∈ V := Set.mem_iInter.mpr hb
  have : Nonempty V := ⟨⟨_, hv⟩⟩
  let S := insert (-D P) (M.support.image M)
  have hs' : ∀ t ∈ S, 0 < t := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact neg_pos.mpr hneg
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp ht
    exact lt_of_le_of_ne (he Q) (Finsupp.mem_support_iff.mp hQ).symm
  obtain ⟨φ, n, hp, hn⟩ := integerFunctional c S hs'
  let t := ∏ i, a i ^ n i
  have ht : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hB i).1
  have hreg (Q : Prime Z) (hQ : Q.val ∈ V) : 0 ≤ ord Q t := by
    have hpos : 0 ≤ φ (M Q) := by
      by_cases hm : M Q = 0
      · simp [hm]
      exact (hp _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem M (Finsupp.mem_support_iff.mpr hm)))).le
    have hq : M Q = ∑ i, c i * (ord Q (a i) : ℝ) := by
      rw [hM, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.smul_apply, smul_eq_mul, (hB i).2 Q (Set.mem_iInter.mp hQ i)]
    rw [hq, integerOrder c φ n hn a (fun i => (hB i).1) Q] at hpos
    exact_mod_cast hpos
  obtain ⟨s, heq, _⟩ := regularInCodimensionOne hz V t hreg
  obtain ⟨ψ, hψ, hc⟩ := inducedFieldMap hs
  have hprod : (∏ i, b i ^ n i) = ψ t := by
    simp only [t, map_prod, map_zpow₀]
    exact Finset.prod_congr rfl fun i _ => by rw [hψ _ _ (hab i).2.1]
  have hh := hc P.val (Z.S.presheaf.germ V _ hv s)
  rw [Z.S.algebraMap_germ_eq_germToFunctionField hv, heq] at hh
  have hu : ψ t ≠ 0 := (map_ne_zero ψ).mpr ht
  have hs0 : 0 ≤ φ (D P) := by
    rw [hP, integerOrder c φ n hn b (fun i => (hab i).2.2) P, hprod, hh]
    rw [hh] at hu
    have hne := ne_of_apply_ne (algebraMap (X.S.presheaf.stalk P.val) X.S.functionField)
      (show _ ≠ _ from hu.trans_eq (map_zero _).symm)
    unfold ord
    exact_mod_cast Scheme.ord_algebraMap_nonneg hne
  have := hp _ (Finset.mem_insert_self _ _)
  rw [map_neg, neg_pos] at this
  exact this.not_ge hs0

lemma liftBaseTwist (hs : Function.Surjective f) (hz : IsNormal Z.S) (h : BaseTwist ζ M) :
    ∃ D, BaseTwist (f ≫ ζ) D ∧ ProperRestriction f M D := by
  obtain ⟨hM, I, V, t, hout, ht, g, hg, hg'⟩ := h
  obtain ⟨D, hd, hp⟩ := properCartierExists hs hz hM
  obtain ⟨ψ, hψ, hc⟩ := surjectiveFieldMap hs
  refine ⟨D, ⟨hd, I, V, fun i => ψ (t i), hout, ?_, g, hg, ?_⟩, hp⟩
  · intro i
    refine ⟨(map_ne_zero ψ).mpr (ht i).1, fun P hP => ?_⟩
    obtain ⟨O, ho, _, he⟩ := properFrame hs hz hp ψ hψ (x := P.val)
      (show LocalEquation M (f P.val) (t i) from ⟨_, hP, ht i⟩)
    exact he P ho
  · intro i j h'
    let W := V i ⊓ V j
    obtain ⟨x, hx⟩ := Classical.arbitrary ((f ≫ ζ) ⁻¹ᵁ W)
    have : Nonempty (ζ ⁻¹ᵁ W) := ⟨⟨f x, hx⟩⟩
    have h := hc x (Z.S.presheaf.germ (ζ ⁻¹ᵁ W) (f x) hx (ζ.app W (g i j).val))
    have hfx : f x ∈ ζ ⁻¹ᵁ W := hx
    have h₁ := Z.S.algebraMap_germ_eq_germToFunctionField hfx (ζ.app W (g i j).val)
    have h₂ := Scheme.Hom.germ_stalkMap_apply f _ _ hfx (ζ.app W (g i j).val)
    have h₃ := X.S.algebraMap_germ_eq_germToFunctionField hx ((f ≫ ζ).app W (g i j).val)
    rw [← map_div₀, ← hg' i j]
    exact h₃.symm.trans ((congrArg (algebraMap (X.S.presheaf.stalk x) X.S.functionField)
      h₂.symm).trans (h.symm.trans (congrArg ψ h₁)))

lemma properRepresentative (hs : Function.Surjective f) (hz : IsNormal Z.S)
    (h : Restricts f M D) (π : X.S ⟶ U.S) :
    ∃ G, ProperRestriction f M G ∧ RelLinEq π D G := by
  obtain ⟨n, c, A, B, hab, rfl, rfl⟩ := h
  choose C hc hp using fun i => properCartierExists hs hz (hab i).1
  refine ⟨_, properSum hp c Finset.univ, RelLinEq.sum _ (fun i => ?_)⟩
  have he : RestrictsCartier f 0 (B i - C i) := by
    simpa only [← sub_eq_add_neg, sub_self] using Session1.restrict_add (hab i)
      (Session1.restrict_neg (properRestricts hs hz (hp i) (hab i).1))
  obtain ⟨t, ht⟩ := Session1.restrict_principal hz he
  have hlin : RelLinEq π (B i) (C i) :=
    (RelLinEq.ofTwist (Session5.principalTwist ht π)).congrDiff (by rw [sub_zero])
  exact hlin.smul (c i)

lemma effectiveRestriction (hs : Function.Surjective f) (hz : IsNormal Z.S)
    (hp : Restricts f M D) (h : EffectiveOver ζ M) : EffectiveOver (f ≫ ζ) D := by
  obtain ⟨G, hg, hDG⟩ := properRepresentative hs hz hp (f ≫ ζ)
  obtain ⟨N, hn, n, c, A, ha, hsum⟩ := h
  choose B hb hB using fun i => liftBaseTwist hs hz (ha i)
  let T := ∑ i, c i • B i
  have ht : ProperRestriction f (M-N) T := by
    rw [hsum]
    exact properSum hB _ _
  have hu : ProperRestriction f N (G-T) := by
    simpa only [sub_sub_cancel] using properSub hg ht
  exact ⟨G-T, properNonnegative hs hz hu hn,
    hDG.trans ⟨n, c, B, hb, sub_sub_cancel _ _⟩⟩

end BCHM.NV
