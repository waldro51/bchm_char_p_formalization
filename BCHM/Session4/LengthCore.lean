module

public import BCHM.Applications
public import BCHM.Session4.PrimeStepCore
public import BCHM.Session4.Support
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.Tactic.Linarith

/-! The sharp and general length estimates from the prime step.
Separating the nonbig case keeps this reduction independent of the
unrestricted modification theorem. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] {X Y W U : Variety k}
variable [alg : IsAlgClosed k] {p n : ℕ} [ch : CharP k p] (hp : p.Prime) (hr : InRange p X)
variable {π : X.S ⟶ U.S} (hπ : ProjectiveOver π) (hd : topologicalKrullDim X.S = n)

def NonbigLength (k : Type u) [Field k] (p n : ℕ) : Prop :=
  ∀ {X U : Variety k} {π : X.S ⟶ U.S}, IsNormal X.S → Contraction π →
    InRange p X → topologicalKrullDim X.S = n → ∀ K B A : Divisor X, IsCanonical K →
    0 ≤ B → RationalDiv B → QCartier (K+B) → Ample π A →
    Nef π (K+B+A) → ¬ Big π (K+B+A) →
    ∃ R : Curve X, R.Rational ∧ R.Vertical π ∧ degree R (K+B+A) = 0 ∧
      0 < degree R A ∧ degree R A ≤ 2*n

def PrimeBound (p : ℕ) (U : Variety k) (n : ℕ) : Prop :=
  ∀ {T : Variety k} {v : T.S ⟶ U.S}, InRange p T → ProjectiveOver v →
    topologicalKrullDim T.S = n → ∀ K B : Divisor T, LC K B → QFactorial T →
    RationalDiv B → ∀ α : CurveClass T, Extremal v α → α (K+B) < 0 →
    ∀ P : Prime T, α P.divisor < 0 → RationalGenerator v (K+B) (n-1) α

include alg hr hπ hd

omit ch in
theorem effectiveGiven (modify : LengthModification k p n) (pr : PrimeBound p U n)
    (K B : Divisor X) (h : LC K B) (hb : RationalDiv B)
    (α : CurveClass X) (he : Extremal π α) (hn : α (K+B) < 0)
    (M : Divisor X) (hm : RCartier M) (heff : 0 ≤ M) (hs : α M < 0) :
    RationalGenerator π (K+B) (n-1) α := by
  have hx := h.2.1.1
  have hD := h.2.1.2.2
  have hq := rationalCartierOfReal hD (rationalAdjoint h.2.1.2.1 hb)
  obtain ⟨Y, a, L, G, F, hfac, hdlt, _, hg, hf, hLG, _, _, hzero⟩ :=
    modify hr hd K B h.2.1 ⟨h.1, h.2.bound⟩ hb hq (.inr h)
  rw [hzero h, add_zero] at hLG
  have hy := hdlt.1.2.1.1
  have hri : InRange p Y := ⟨hr.1, (dimensionOfModification a).trans_lt hr.2⟩
  have hpr : ProjectiveOver (a.f ≫ π) :=
    ⟨IsProjectiveMorphism.comp a.projective.1 hπ.1, by rw [Category.assoc, hπ.2, a.projective.2]⟩
  obtain ⟨β, hβ, hpush⟩ := liftRay hx hy π hπ a.f a.projective α he (by
    rw [Set.range_eq_univ.mpr (Resolution.surjective a)]
    exact he.1)
  have hn' : β (L + G) < 0 := by
    rw [hpush _ _ (restrictPull hx hy hD hLG)]
    exact hn
  obtain ⟨J, hj, _, _⟩ := pullbackExists hx hy a M hm
  have he' : 0 ≤ J := fun E => (hj E).nonneg hx heff
  have hs' : β J < 0 := by
    rw [hpush _ _ (restrictPull hx hy hm hj)]
    exact hs
  obtain ⟨P, hP⟩ := negativePrime hy hfac hβ.1 he' hs'
  exact pushGenerator hx hy hD hLG he.1 hpush
    (pr hri hpr ((dimensionOfModification a).trans hd) L G hdlt.1 hfac
      (rationalUpstairs hg hb hf) β hβ hn' P hP)

omit ch in
theorem exposedGiven (modify : LengthModification k p n) (nonbig : NonbigLength k p n)
    (pr : PrimeBound p U n)
    (K B : Divisor X) (h : LC K B) (hb : RationalDiv B)
    (α : CurveClass X) (he : Extremal π α) (hn : α (K+B) < 0)
    (L : Divisor X) (hs : SupportsRay π L α) : RationalGenerator π (K+B) n α := by
  have hx := h.2.1.1
  have hd' := h.2.1.2.2
  obtain ⟨Y, f, g, hf, _, hg, heq⟩ := Applications.projectiveStein π hπ hx
  have hv (C : Curve X) : C.Vertical f ↔ C.Vertical π := by
    rw [← heq]
    refine ⟨fun h x y => congrArg g (h x y), fun h x y => ?_⟩
    exact isPreconnected_univ.constant_of_mapsTo (g.isDiscrete_preimage_singleton (g (f (C.f x))))
      (f.continuous.comp C.f.continuous).continuousOn (fun z _ => h z x) trivial trivial
  have hc : Cone f = Cone π := by
    simp only [Cone, ConeOn, hv]
  have he' : Extremal f α := by rwa [Extremal, hc]
  have hs' : SupportsRay f L α := by
    refine ⟨(nefCurveCriterion f hf.1 hx _ hs.1.1).mpr (fun C hC =>
      (nefCurveCriterion π hπ hx _ hs.1.1).mp hs.1 C ((hv C).mp hC)), ?_⟩
    rw [hc]
    exact hs.2
  obtain ⟨N, hN, hA⟩ := scaleExposing hf.1 hx hd' he' hn hs'
  by_cases hbig : Big f N
  · obtain ⟨J,hJ,hJN⟩ := hbig
    have hj := Session1.ampleReal hJ
    have hneg : α (N-J) < 0 := by
      have hzero := (hN.2 α he'.1).mpr ⟨1, zero_le_one, (one_smul ℝ _).symm⟩
      have hp' := (ampleConeCriterion f hf.1 hx J hj).mp hJ α he'.1 he'.2.1
      have heval := Session1.cone_linear hx hN.1.1 hj (-1) he'.1
      simpa [neg_one_smul, ← sub_eq_add_neg, hzero] using
        heval.trans_lt (show α N + -1 * α J < 0 by rw [hzero]; linarith)
    obtain ⟨C, hC, hr', hray, hpos, hlen⟩ := effectiveGiven hr hπ hd modify pr K B h hb α he hn
      (N-J) (Session1.realSub hN.1.1 hj) (sub_nonneg.mpr hJN) hneg
    refine ⟨C, hC, hr', hray, hpos, hlen.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le n 1)) (by norm_num)
  let A := N - (K+B)
  have ha : Ample f A := hA
  have hadd : K+B+A = N := add_sub_cancel _ _
  have hq := rationalCartierOfReal hd' (rationalAdjoint h.2.1.2.1 hb)
  obtain ⟨C, hrat, hC, hzero, hpos, hlen⟩ := nonbig hx hf hr hd K B A
    h.2.1.2.1 h.1 hb hq ha (hadd.symm ▸ hN.1) (hadd.symm ▸ hbig)
  have hdA : degree C A = -degree C (K+B) := by
    have hlin : degree C (K+B+A) = degree C (K+B) + degree C A := by
      simpa using linearDegree hx C _ _ 1 hd' (Session1.ampleReal ha)
    linarith
  rw [hadd] at hzero
  refine ⟨C, (hv C).mp hC, hrat, (hN.2 _ (Session1.curve_mem hC)).mp ?_, ?_⟩
  · simpa [Curve.cls, hN.1.1] using hzero
  rw [← hdA]
  exact ⟨hpos, hlen⟩

omit ch in
theorem rationalGiven (modify : LengthModification k p n) (nonbig : NonbigLength k p n)
    (pr : PrimeBound p U n)
    (K B : Divisor X) (h : LC K B) (hb : RationalDiv B)
    (α : CurveClass X) (he : Extremal π α) (hn : α (K+B) < 0) :
    RationalGenerator π (K+B) n α := by
  exact fromExposed hπ h.2.1.1 h.2.1.2.2 n he hn
    (exposedGiven hr hπ hd modify nonbig pr K B h hb)

include ch hp in
theorem realGiven (modify : LengthModification k p n) (nonbig : NonbigLength k p n)
    (pr : PrimeBound p U n)
    (K B : Divisor X) (h : LC K B)
    (α : CurveClass X) (he : Extremal π α) (hn : α (K+B) < 0) :
    RationalGenerator π (K+B) n α ∧
    ((∃ M, 0 ≤ M ∧ RCartier M ∧ α M < 0) → RationalGenerator π (K+B) (n-1) α) := by
  obtain ⟨G, hG, hq, hle⟩ := rationalVertex h.2.1.1 he.1
    (rationalLcHull hp K B h)
  have hn' := hle.trans_lt hn
  refine ⟨compareLength h.2.1.2.2 hG.2.1.2.2 hle hn
    (rationalGiven hr hπ hd modify nonbig pr K G hG hq α he hn'), ?_⟩
  rintro ⟨M, heff, hm, hs⟩
  exact compareLength h.2.1.2.2 hG.2.1.2.2 hle hn
    (effectiveGiven hr hπ hd modify pr K G hG hq α he hn' M hm heff hs)

end BCHM.Session4
end
end
