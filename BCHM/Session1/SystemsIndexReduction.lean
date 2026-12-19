module

public import BCHM.Session1.SystemsIndexMissing
public import BCHM.Session1.SystemsIndexModel
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.BoundedHilbert
import BCHM.Session3.ValRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! A bounded polarization of a regular model suffices. The chosen
polarization may be enlarged before applying this criterion. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Index
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W T Z : Variety k}
    {a : Modification T X} {b : Modification T W}
    {S P : Divisor T} {K B M : Divisor X} {L H D A : Divisor W}
    {π : X.S ⟶ Z.S} {α : ℝ} {n m r s C : ℕ}


theorem scale_linear {Y : Variety k} {A D : Divisor Y} (h : LinEq A D) (l : ℕ) :
    LinEq (l • A) (l • D) := by
  obtain ⟨z,hz,he⟩ := h
  refine ⟨z^l,pow_ne_zero _ hz,fun Q => ?_⟩
  rw [← smul_sub l A D,Finsupp.smul_apply,nsmul_eq_mul,he Q]
  simp [ord]

/-- Input from one bounded regular model. -/
structure NumericalData (K : Divisor X) (n C : ℕ) where
  W : Variety k
  T : Variety k
  wreg : Graphs.Regular W
  tnorm : IsNormal T.S
  projective : IsHProjective W.toSpec
  a : Modification T X
  b : Modification T W
  S : Divisor T
  L : Divisor W
  canT : IsCanonical S
  canW : IsCanonical L
  pushX : PushesTo a S K
  pushW : PushesTo b S L
  E : Finset (Prime W)
  exceptional : ExceptionalSet a b E
  H : Divisor W
  embedded : ∃ (N : ℕ) (s : Fin N → W.F), Embedding H s
  form : IntersectionForm W (n+2)
  degree : form.value (fun _ => H) ≤ C
  adjoint : slice wreg form H (L+(n+3) • H) ≤ C
  cost : ∑ Q ∈ E, slice wreg form H Q.divisor ≤ C
  dominates : ∃ (r : ℕ) (M : Divisor X) (P J : Divisor T),
    0 < r ∧ r ≤ C ∧ LinEq M (r • (-K)) ∧ PushesTo a P M ∧ PullsTo b H J ∧ J ≤ P

def indexMatrixBound (n C : ℕ) (α : ℝ) :=
  max (gramBound n C) ⌈(((n+3+C)*C:ℕ):ℝ)/α⌉₊


set_option maxHeartbeats 1400000 in
theorem of_numerical_data {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (hX : IsHProjective X.toSpec)
    (hz : IsIso Z.toSpec) (hq : QFactorial X) (hk : IsCanonical K)
    {w : Divisor X →ₗ[ℝ] ℝ} (h : PrimitiveDegree π w) (hpos : 0 < w (-K))
    (hα : ∀ V : Divisor X, 0 ≤ V → RationalDiv V → QRel π V (-K) → LC K (α • V))
    (ha : 0 < α) (R : NumericalData K n C) :
    w (-K) ≤ bound C (indexMatrixBound n C α) := by
  obtain ⟨W,T,hw,ht,hW,a,b,S,L,hS,hL,hX',hW',E,he,H,⟨N,s,hg⟩,I,hv,had,hcost,
    r,M,P,J,hr,hr',he',hm,hj,hle⟩ := R
  obtain ⟨hs,hb,hh,hE⟩ := model_estimates hp hw hW I hg hL hv had E hcost
  obtain ⟨f,hf⟩ := pull_map hw ht b
  have heq : J = f H := Finsupp.ext fun Q => (hj Q).unique (hf H Q) hw.normal
  subst J
  let c := n+3+C
  let m := c*r-1
  have hcr : 2 ≤ c*r := le_trans (by unfold c;omega) (Nat.le_mul_of_pos_right c hr)
  have hm' : 0 < m := by unfold m;omega
  have hmr : m+1 = c*r := by unfold m;omega
  have he'' : LinEq (c • M) ((m+1) • (-K)) := by
    rw [hmr,mul_smul]
    exact scale_linear he' _
  have hm'' : PushesTo a (c • P) (c • M) := fun R Q hQ => by
    rw [Finsupp.smul_apply,Finsupp.smul_apply,hm R Q hQ]
  have hle' : f (c • H) ≤ c • P := by rw [map_nsmul]; exact nsmul_le_nsmul_right hle _
  have hbound : (gramBound n C:ℝ) ≤ indexMatrixBound n C α :=
    Nat.cast_le.mpr (le_max_left _ _)
  have huv (t : ℝ) (hu : α * t ≤ (m+1:ℕ)) : t ≤ indexMatrixBound n C α := by
    rw [hmr] at hu
    exact ((le_div_iff₀' ha).mpr (hu.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left c hr')))).trans
      ((Nat.le_ceil (((c*C:ℕ):ℝ)/α)).trans (Nat.cast_le.mpr (le_max_right _ _)))
  have hq' (Q : Missing a b) :=
    missing_bounds hx hw ht hk hL hS hX' hW' hα ha hm' hm'' he'' hf hle' hh Q.val Q.property.1
  refine compare hx hw ht hX hW hz hq hX' hW' he h hpos hf hs
    (tests hw hW I (GrowthBound.ample hW hg) hg.1 (integralCanonical hL) E)
    (fun j => (hb _ j.property L (by simp)).trans hbound)
    (fun j i => (hb _ j.property i.val.divisor
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.property))).trans hbound)
    (fun Q => huv _ ((hq' Q).1.trans (Nat.cast_le.mpr (Nat.le_succ _))))
    (fun Q i => huv _ ((hq' Q).2 _ (hE _ i.property)))

end BCHM.Bounded.Index
end
