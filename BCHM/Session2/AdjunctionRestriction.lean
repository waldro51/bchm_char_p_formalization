module

public import BCHM.Session1.FrameRelations
import BCHM.Session2.Residues
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.FieldSimp

/-!
# Restriction of a real Cartier divisor meeting a prime properly

Subtract the same principal uniformizer, with integral multiplicities,
from all the Cartier summands. These corrections cancel because the
original real divisor has coefficient zero along the prime.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
variable {k : Type u} [Field k] {X Y : Variety k} {f : Y.S ⟶ X.S} {P : Prime X}

theorem principalCartier {D : Divisor X} {t : X.F} (h : Principal D t) : Cartier D :=
  fun _ => ⟨⊤, t, trivial, h.1, fun Q _ => h.2 Q⟩

theorem orderOfRestriction (hx : IsNormal X.S) (hp : f (genericPoint Y.S) = P.val)
    {t : X.F} {v : Y.F} (ht : RestrictsFunction f t v) (hv : v ≠ 0) : ord P t = 0 := by
  have ht0 : t ≠ 0 := by
    intro ht'
    rw [ht'] at ht
    exact hv (Session1.restrict_unique ht ⟨0, map_zero _, map_zero (f.stalkMap _).hom⟩)
  have hlt : ¬1 ≤ ord P t := fun h => hv (Session1.restrict_unique ht
    ((Comparison.restrictZeroAt hx f hp ht0).mpr h))
  have hge : 0 ≤ ord P t := by
    have := primeStalkDVR hx P
    apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg t).mp
    rw [← hp]
    obtain ⟨a,ha,_⟩ := ht
    exact ⟨a,ha⟩
  omega

theorem restrictionOfOrder (hx : IsNormal X.S) (hp : f (genericPoint Y.S) = P.val)
    {t : X.F} (ht : t ≠ 0) (ho : ord P t = 0) :
    ∃ v : Y.F, RestrictsFunction f t v ∧ v ≠ 0 := by
  have := primeStalkDVR hx P
  have h : ∃ a : X.S.presheaf.stalk P.val,
      algebraMap (X.S.presheaf.stalk P.val) X.S.functionField a = t :=
    (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr ho.ge
  rw [← hp] at h
  obtain ⟨a,ha⟩ := h
  refine ⟨_, ⟨a,ha,rfl⟩, fun hz => ?_⟩
  have := (Comparison.restrictZeroAt hx f hp ht).mp ⟨a,ha,hz⟩
  omega

private theorem properCartier (hx : IsNormal X.S) (hp : f (genericPoint Y.S) = P.val)
    {H : Divisor X} (hc : Cartier H) (hz : H P = 0) :
    ∃ G : Divisor Y, ∀ Q : Prime Y, ∃ (a : X.F) (b : Y.F),
      LocalEquation H (f Q.val) a ∧ RestrictsFunction f a b ∧ b ≠ 0 ∧ G Q = (ord Q b : ℝ) := by
  obtain ⟨G, _, _, t, s, ⟨V, hV, ht, he⟩, hs, hG⟩ :=
    Session1.restrictCartier_exists hx f hc
  have h0 : ord P t = 0 := by
    rw [he P (hp ▸ hV)] at hz
    exact_mod_cast hz
  obtain ⟨v, htv, hv⟩ := restrictionOfOrder hx hp ht h0
  obtain ⟨J, hj, _⟩ := principalExists s hs
  obtain ⟨L, hl, _⟩ := principalExists v hv
  refine ⟨G-J+L, fun Q => ?_⟩
  obtain ⟨a,b,ha,hb,hb',heq⟩ := hG Q
  refine ⟨a,b*v,ha,?_,mul_ne_zero hb' hv,?_⟩
  · simpa only [div_mul_cancel₀ _ ht] using Session1.restrict_mul hb htv
  · rw [Finsupp.add_apply, Finsupp.sub_apply, heq, hj.2, hl.2, ord, ord, ord, ord,
      Scheme.ord_mul hs hb', Scheme.ord_mul hb' hv, Int.cast_add, Int.cast_add, add_sub_cancel_left]

private theorem normalizeSummands (hx : IsNormal X.S) (P : Prime X) (D : Divisor X)
    (hd : RCartier D) (hz : D P = 0) :
    ∃ (r : ℕ) (c : Fin r → ℝ) (A : Fin r → Divisor X),
      (∀ i, Cartier (A i)) ∧ D = ∑ i, c i • A i ∧ ∀ i, A i P = 0 := by
  have := primeStalkDVR hx P
  obtain ⟨w,hw⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  let t := algebraMap (X.S.presheaf.stalk P.val) X.S.functionField w
  have ht : t ≠ 0 := Scheme.algebraMap_functionField_ne_zero hw.ne_zero
  obtain ⟨F,hF,_⟩ := principalExists t ht
  have hf : F P = 1 := by
    rw [hF.2, show ord P t = 1 from Scheme.ord_algebraMap_irreducible hw, Int.cast_one]
  obtain ⟨r,c,A,ha,h⟩ := hd
  have hcor (i) : Cartier (A i P • F) := by
    obtain ⟨_,z,hz',_,he⟩ := ha i P.val
    rw [he P hz']
    apply principalCartier (t := t^(ord P z))
    refine ⟨zpow_ne_zero _ ht, fun Q => ?_⟩
    rw [Finsupp.smul_apply, smul_eq_mul, hF.2, ord, ord, ord, Scheme.ord_zpow, Int.cast_mul]
  refine ⟨r,c,fun i => A i - A i P • F,
    fun i => by simpa only [sub_eq_add_neg] using Session1.cartier_add (ha i) (Session1.cartier_neg (hcor i)),
    ?_, fun i => by simp [hf]⟩
  have hsum : (∑ i, c i * A i P) = 0 := by
    rw [h, Finset.sum_apply'] at hz
    simpa only [Finsupp.smul_apply, smul_eq_mul] using hz
  simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum,
    zero_smul, sub_zero, h]

theorem properReal (hx : IsNormal X.S) (hp : f (genericPoint Y.S) = P.val)
    (D : Divisor X) (hd : RCartier D) (hz : D P = 0) :
    ∃ (G : Divisor Y) (r : ℕ) (c : Fin r → ℝ) (A : Fin r → Divisor X),
      (∀ i, Cartier (A i)) ∧ D = ∑ i, c i • A i ∧
      ∀ Q : Prime Y, ∃ (a : Fin r → X.F) (b : Fin r → Y.F),
        (∀ i, LocalEquation (A i) (f Q.val) (a i) ∧ RestrictsFunction f (a i) (b i) ∧ b i ≠ 0) ∧
        G Q = ∑ i, c i * (ord Q (b i) : ℝ) := by
  obtain ⟨r,c,A,ha,h,hz'⟩ := normalizeSummands hx P D hd hz
  choose H hh using fun i => properCartier hx hp (ha i) (hz' i)
  refine ⟨∑ i, c i • H i,r,c,A,ha,h,fun Q => ?_⟩
  choose a b ha hb hne he using fun i => hh i Q
  exact ⟨a,b,fun i => ⟨ha i, hb i, hne i⟩, by
    rw [Finset.sum_apply']
    simp only [Finsupp.smul_apply, smul_eq_mul, he]⟩

theorem properFrames (hx : IsNormal X.S) (hp : f (genericPoint Y.S) = P.val)
    (D : Divisor X) (hd : RCartier D) (hz : D P = 0) :
    ∃ (r : ℕ) (c : Fin r → ℝ) (A : Fin r → Divisor X) (H : Fin r → Divisor Y),
      (∀ i, Cartier (A i)) ∧ D = ∑ i, c i • A i ∧
      ∀ (y : Y.S) (i : Fin r), ∃ (a : X.F) (b : Y.F),
        LocalEquation (A i) (f y) a ∧ RestrictsFunction f a b ∧ LocalEquation (H i) y b := by
  obtain ⟨r,c,A,ha,h,hz'⟩ := normalizeSummands hx P D hd hz
  choose H hh using fun i => properCartier hx hp (ha i) (hz' i)
  refine ⟨r,c,A,H,ha,h,fun y i => ?_⟩
  obtain ⟨V,a,hV,ha0,he⟩ := ha i (f y)
  have h0 : ord P a = 0 := by
    have hP : P.val ∈ V := hp ▸ ((genericPoint_specializes y).map f.continuous).mem_open V.isOpen hV
    exact_mod_cast (he P hP).symm.trans (hz' i)
  obtain ⟨b,hb,hb0⟩ := restrictionOfOrder hx hp ha0 h0
  refine ⟨a,b,⟨V,hV,ha0,he⟩,hb,f ⁻¹ᵁ V,hV,hb0,fun Q hQ => ?_⟩
  obtain ⟨t,u,ht,hu,_,hH⟩ := hh i Q
  rw [hH]
  exact congrArg Int.cast (Session1.order_agreement (t := 1) hx Q ht ⟨V,hQ,ha0,he⟩
    ha0 (by simpa using hu) (by simpa using hb) hb0)

end BCHM.Adjunction
end
end
