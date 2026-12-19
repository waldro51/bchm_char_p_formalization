module

public import BCHM.Session3.GStepsConductorLift
public import BCHM.Session3.GStepsPrepared
import BCHM.Session5.Vertices
import BCHM.Session1.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single complementary lift corrects the order error of every
strict row. The corrected normalized boundary is klt since the two
pullbacks on the comparison graph now agree. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Inversion Comparison Bounded Session1
variable {k : Type u} [Field k] {T : Variety k} {Y Z : Chart T} {B : Marks Z}
    {p n : ℕ} {C : ChartFrame Y} {V : Target C.setup} {I : Finset T.F}
    {u t : ℚ}

theorem residual_in_complement {f : T.F} {M : Divisor Y.Y}
    (hf : Residual Y f M) : f ∈ Y.C := by
  refine Or.inr fun P hp => ?_
  have hx := Y.data.2.1.1.2.1.1
  have hw := Y.data.2.2.2.2.2.2.1.2.1
  obtain ⟨Q,hQ,-⟩ := Y.a.primeOver hw P
  have hne : Y.S ≠ Q := fun e => hp (hQ.symm.trans ((congrArg
    (fun R : Prime Y.Y => Y.a.f R.val) e.symm).trans Y.image) |> Subtype.ext)
  rw [← Y.a.ord_pull hw hx Q P hQ,RingEquiv.apply_symm_apply]
  have h : (ord Q (Y.ι f):ℝ) = M Q := by
    simpa [Prime.divisor,hne] using (hf.2.2 Q).symm
  exact_mod_cast (show (0:ℝ) ≤ (ord Q (Y.ι f):ℝ) from h.trans_ge (hf.1 Q))

set_option maxHeartbeats 1200000 in
theorem correct_row [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hc : FullComparison p V) {Λ A : Divisor V.T} {D : Divisor Y.Y} {J : Divisor C.N.T}
    (hgraph : Related V (C.R.K+C.Δ) (V.K.K+Λ) Y.q)
    (invert : ∀ D, 0 ≤ D → RationalDiv D → D Y.S = 0 → ∀ Θ,
      IsDifferent C.N Y.K D C.R.K Θ → KltPair C.R.K Θ →
      Along Y.K (Y.S.divisor+D) Y.S.locus true)
    (hd : 0 ≤ D) (hratD : RationalDiv D) (hzD : D Y.S = 0)
    (hpD : ProperRestriction C.N.ν D J)
    {a : ℝ} (hrel : Related V J A (-a))
    (hk : KltPair V.K.K (Λ+A)) {θ : ℚ} (he : (θ:ℝ) = a-Y.q) (hs : (Y.q:ℝ) < a) :
    ∃ (f : T.F) (L : Divisor Y.Y) (b : ℚ), 0 < b ∧ f ∈ Y.C ∧ Y.v f < 0 ∧
      Residual Y f L ∧ a + (b:ℝ)*Y.v f = Y.q ∧
      Along Y.K (Y.S.divisor + D + (b:ℝ) • L) Y.S.locus true := by
  have hθ : 0 < θ := Rat.cast_pos.mp (he.symm ▸ sub_pos.mpr hs : (0:ℝ) < θ)
  obtain ⟨m,l,L,E,hm,ho,hle,hl,hE,_,hk'⟩ := lift_conductor hp hc C.equation hk hθ
  let b := θ / m
  let f := Y.ι.symm l
  have hf : Y.ι f = l := Y.ι.apply_symm_apply _
  have hv : Y.v f = -(m:ℝ) := by
    change (ord Y.S (Y.ι f):ℝ) = _
    rw [hf,show ord Y.S l = -(m:ℤ) from ho,Int.cast_neg,Int.cast_natCast]
  have hL : Residual Y f L := by
    refine ⟨hle,?_⟩
    rw [Chart.v,hf,Int.cast_smul_eq_zsmul]
    exact hl
  have hb : 0 < b := div_pos hθ (Nat.cast_pos.mpr hm)
  have hbe : (b:ℝ)*m = θ := by
    rw [show b = θ/m from rfl,Rat.cast_div,Rat.cast_natCast,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
  refine ⟨f,L,b,hb,residual_in_complement hL,hv.trans_lt (neg_neg_of_pos (Nat.cast_pos.mpr hm)),
    hL,by rw [hv,mul_neg,hbe,he]; ring,?_⟩
  let W := D + (b:ℝ) • L
  have hw : 0 ≤ W := add_nonneg hd (smul_nonneg (Rat.cast_nonneg.mpr hb.le) hle)
  have hrat : RationalDiv W := by
    intro P
    obtain ⟨q,hq⟩ := hratD P
    obtain ⟨z,hz⟩ := (residual_integral hL).2 P
    exact ⟨q+b*z,by simp [W,hq,hz]⟩
  have hz : W Y.S = 0 := by
    simp [W,hzD,(residual_integral hL).1]
  obtain ⟨F,hF,_,hr⟩ := restrict_effective Y.data.2.1.1.2.1.1 C.N
    (Y.data.1 _ (residual_integral hL).2) hle (residual_integral hL).1
  let S := J + (b:ℝ) • F
  have hpr : ProperRestriction C.N.ν W S := add_proper hpD hr (b:ℝ)
  rw [add_assoc]
  refine invert W hw hrat hz (C.Δ+S) (add_different C.different hz hpr) ?_
  have he' := hrel.add_smul (Related.shift hE hr) (b:ℝ)
  have hcmp := hgraph.add_smul he' 1
  have heq : (Y.q:ℝ)+1*(-a+(b:ℝ)*((m:ℚ):ℝ)) = 0 := by
    rw [Rat.cast_natCast,hbe,he]
    ring
  rw [heq,one_smul,one_smul,add_assoc,add_assoc] at hcmp
  obtain ⟨F',hF',hq',hp'⟩ := restrict_effective Y.data.2.1.1.2.1.1 C.N
    (Session5.qcOfRat Y.data.1 hrat) hw hz
  have heq' : F' = S := proper_unique Y.data.2.1.1.2.1.1 hp' hpr
  rw [heq'] at hF' hq'
  refine hcmp.balanced ⟨C.klt.1.1,C.klt.1.2.1,?_⟩ (add_nonneg C.klt.2.1 hF') ?_
  · rw [← add_assoc]
    exact realAdd C.klt.1.2.2 (qCartierReal hq')
  · rw [← add_assoc,show (b:ℝ) = (θ:ℝ)/m by simp [b]]
    exact hk'

set_option maxHeartbeats 1200000 in
theorem Prepared.correct [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hc : FullComparison p V) (R : Prepared C V B I)
    (invert : ∀ D, 0 ≤ D → RationalDiv D → D Y.S = 0 → ∀ Θ,
      IsDifferent C.N Y.K D C.R.K Θ → KltPair C.R.K Θ →
      Along Y.K (Y.S.divisor+D) Y.S.locus true)
    (ht : 0 < t) (hu : 0 < u)
    {g : Fin n → T.F} {G : Fin n → Divisor Y.Y} {J : Fin n → Divisor C.N.T}
    {A : Fin n → Divisor V.T} (hn : 0 < n)
    (hg : ∀ i, Y.v (g i) = idealOrder I Y.v ∧ Residual Y (g i) (G i))
    (hG : ∀ i, ProperRestriction C.N.ν (G i) (J i))
    (hA : ∀ i, Related V (J i) (A i) (-idealOrder I Y.v))
    (hk : KltPair V.K.K (R.Λ+(t:ℝ) • R.total A u))
    (hs : (Y.q:ℝ) < (t:ℝ)*(B.val Y.v + (u:ℝ)*idealOrder I Y.v)) :
    ∃ (f : T.F) (L : Divisor Y.Y) (b : ℚ), 0 < b ∧ f ∈ Y.C ∧ Y.v f < 0 ∧
      Residual Y f L ∧ (t:ℝ)*(B.val Y.v + (u:ℝ)*idealOrder I Y.v) + (b:ℝ)*Y.v f = Y.q ∧
      Along Y.K (Y.S.divisor +
        (t:ℝ) • ((∑ i, (B.e i:ℝ) • R.D i) + ((u:ℝ)/n) • ∑ i, G i) +
        (b:ℝ) • L) Y.S.locus true := by
  let θ : ℚ := t*((∑ i, B.e i*ord Y.S (Y.ι (B.f i)))+u*ord Y.S (Y.ι (g ⟨0,hn⟩)))-Y.q
  have he : (θ:ℝ) = (t:ℝ)*(B.val Y.v + (u:ℝ)*idealOrder I Y.v)-Y.q := by
    rw [← (hg ⟨0,hn⟩).1]
    simp [θ,Marks.val,Chart.v]
  have hrel := (R.row hn hA u).smul (t:ℝ)
  rw [mul_neg] at hrel
  refine correct_row hp hc R.graph invert ?_ ?_ ?_
    (proper_smul (add_proper R.proper (proper_sum hG _) ((u:ℝ)/n)) (t:ℝ)) hrel hk he hs
  · exact smul_nonneg (Rat.cast_nonneg.mpr ht.le) (add_nonneg
      (Finset.sum_nonneg fun i _ => smul_nonneg (Rat.cast_nonneg.mpr (B.effective i)) (R.residual i).1)
      (smul_nonneg (div_nonneg (Rat.cast_nonneg.mpr hu.le) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ => (hg i).2.1)))
  · intro P
    choose z hz using fun i => (residual_integral (R.residual i)).2 P
    choose w hw using fun i => (residual_integral (hg i).2).2 P
    exact ⟨t*((∑ i, B.e i*z i)+(u/n)*∑ i, (w i:ℚ)),by
      simp [Finsupp.add_apply,Finsupp.smul_apply,Finset.sum_apply',hz,hw,mul_add]⟩
  · simp only [Finsupp.add_apply,Finsupp.smul_apply,weighted_zero B.e R.residual,
      plain_zero (fun i => (hg i).2),smul_zero,add_zero]

end BCHM.Graphs.SystemGap
end
