module

public import BCHM.Session5.DesArithmetic
public import BCHM.Session5.DesFreePull
public import BCHM.Session5.DesTrace
import BCHM.Session2.DilutionRegular
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Source estimates for a trace system, recorded with the total divisor and
its fixed remainder pulled to the model carrying the semiample system. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {V W X Y U : Variety k} {π : W.S ⟶ U.S}

lemma sourceData (hπ : ProjectiveOver π) (hw : Regular W) (T : TraceSystem π)
    (D E : Divisor W) (hd : QCartier D) (he : 0 ≤ E)
    (h : Ample π (D - T.T - E)) :
    ∃ J I : Divisor T.Y, PullsTo T.a D J ∧ PullsTo T.a (E + T.T) (I + T.P) ∧
      QCartier J ∧ RCartier I ∧ 0 ≤ I ∧ Semiample (T.a.f ≫ π) (J-I) := by
  have hn := normalOfRegular hw
  have hc := Dilution.realCartierOnRegular hn hw
  obtain ⟨J, hJ, _, _⟩ := pullbackExists hn T.normal T.a D (hc D)
  obtain ⟨G, hG, hcG, _⟩ := pullbackExists hn T.normal T.a T.T (hc _)
  obtain ⟨F, hF, hcF, _⟩ := pullbackExists hn T.normal T.a E (hc _)
  have hle := semiampleTrace hn T.free T.trace G hG
  obtain ⟨n, c, L, hl, hL⟩ := generatedPresentation T.normal T.free
  have hcP : RCartier T.P := ⟨n,c,L,fun i => (hl i).2.1,hL⟩
  refine ⟨J,F+G-T.P,hJ,?_,?_,Session1.realSub (Session1.realAdd hcF hcG) hcP,
    sub_nonneg.mpr (hle.trans (le_add_of_nonneg_left ?_)),?_⟩
  · rw [sub_add_cancel]
    simpa only [one_smul] using pullbackLinear T.a _ _ _ _ hF hG 1
  · obtain ⟨r,hr,hD⟩ := hd
    exact ⟨r,hr,pullCartier hn T.normal hD (pullsMultiple T.a hJ r)⟩
  · exact fun Q => (hF Q).nonneg hn he
  · have hp : PullsTo T.a (D-T.T-E) (J-G-F) := by
      simpa only [neg_one_smul, ← sub_eq_add_neg] using
        pullbackLinear T.a _ _ _ _ (pullbackLinear T.a _ _ _ _ hJ hG (-1)) hF (-1)
    rw [show J - (F + G - T.P) = J - G - F + T.P by abel]
    exact semiampleAdd (amplePullSemiample hπ T.a hn T.normal h hp) T.free

lemma sourceUpper (hw : Regular W) (T : TraceSystem π)
    {D E M : Divisor W} {J I : Divisor T.Y}
    (hJ : PullsTo T.a D J) (hI : PullsTo T.a (E+T.T) (I+T.P))
    {m d : ℕ} (hc : Cartier (m • D)) {t : ℝ} (ht : (m : ℝ) * t = d)
    (a : Modification Y T.Y) (hy : IsNormal Y.S)
    {P N J' I' : Divisor Y} (hP : PullsTo a T.P P)
    (hN : ProperRestriction (a.f ≫ T.a.f) (E+T.T+t • M) N)
    (hJ' : PullsTo a J J') (hI' : PullsTo a I I')
    (Q : Prime Y) {s : T.Y.F} (hs : s ≠ 0)
    (h : (ord Q (a.pull s) : ℝ) + m * J' Q ≤ m * I' Q)
    {u v : W.F} (hu : LocalEquation M (T.a.f (a.f Q.val)) u)
    (hv : LocalEquation (m • D) (T.a.f (a.f Q.val)) v) :
    (ord Q ((chainMod a T.a).pull (u^d * (v * T.a.pull.symm s))) : ℝ) ≤
      m * ((N-P) Q) := by
  let q := chainMod a T.a
  have hn := normalOfRegular hw
  have hr := Dilution.realCartierOnRegular hn hw
  have hj := pullbackComposite T.a a q rfl hn T.normal hy D J J' (hr D) hJ hJ'
  have hi : PullsTo a (I+T.P) (I'+P) := by
    simpa only [one_smul] using pullbackLinear a _ _ _ _ hI' hP 1
  have he := pullbackComposite T.a a q rfl hn T.normal hy _ _ _ (hr _) hI hi
  obtain ⟨K,hK,_,_⟩ := pullbackExists hn hy q M (hr _)
  have hN' : N = I' + P + t • K := equalPulls hn hy (hr _) (properPull q hN)
    (pullbackLinear q _ _ _ _ he hK t)
  have hv' : LocalEquation (m • D) (q.f Q.val) v := hv
  obtain ⟨O, ho, hv0, heq⟩ := pullEquation hn hy hc (pullsMultiple q hj m) hv'
  have hz := heq Q ho
  rw [Finsupp.smul_apply, nsmul_eq_mul] at hz
  obtain ⟨V,hu',hu0,hh⟩ := hu
  have huq : K Q = (ord Q (q.pull u) : ℝ) :=
    (hK Q).unique (EquationOn.pullCoeff (V := V) ⟨hu0,hh⟩ q Q hu') hn
  have hs' : q.pull (T.a.pull.symm s) = a.pull s :=
    congrArg a.pull (T.a.pull.apply_symm_apply s)
  have hq0 := (map_ne_zero q.pull).mpr hu0
  have hs0 := (map_ne_zero a.pull).mpr hs
  change (ord Q (q.pull _) : ℝ) ≤ _
  rw [map_mul, map_pow, map_mul, hs', ord, Scheme.ord_mul (pow_ne_zero _ hq0)
    (mul_ne_zero hv0 hs0), Scheme.ord_pow, Scheme.ord_mul hv0 hs0, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, Int.cast_add, hN', Finsupp.sub_apply, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul]
  unfold ord at h hz huq
  rw [← ht, ← huq, ← hz]
  linarith

end BCHM.NV
end
end
