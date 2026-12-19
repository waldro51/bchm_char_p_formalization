module

public import BCHM.Session1.SystemsIndexPair
import BCHM.Session1.SystemsOrders
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.SystemsTwists
public import BCHM.Types.Bounded
import BCHM.Session5.Principal
import BCHM.Session3.ValCanonical
import BCHM.Session3.ValRegular
import BCHM.Divisors
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! The order bounds needed on the missing rows follow directly
from the alpha bound on the source. No marking on a regular model
or description of the centres of the valuations is required. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Index
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W T Z : Variety k}
    {a : Modification T X} {b : Modification T W}
    {S P : Divisor T} {K B M : Divisor X} {L H D : Divisor W}
    {π : X.S ⟶ Z.S} {α : ℝ} {m r : ℕ}
    {f : Divisor W →ₗ[ℝ] Divisor T}

theorem effective_ramification (hw : Graphs.Regular W) (ht : IsNormal T.S)
    (hL : IsCanonical L) (hS : IsCanonical S) (hp : PushesTo b S L)
    (hf : ∀ M, PullsTo b M (f M)) : f L ≤ S := by
  intro Q
  obtain ⟨d,hd,_,h⟩ := crossingBound L 0
    ⟨hw.normal,hL,hw.realCartier _⟩ hw.snc_zero (fun _ => zero_le_one) b ht S hS hp Q
  obtain ⟨z,hz⟩ := integral_pull hw (hf L) (integralCanonical hL) Q
  obtain ⟨u,hu⟩ := integralCanonical hS Q
  rw [add_zero] at hd
  specialize h (fun _ => zero_lt_one)
  rw [hd.unique (hf L Q) hw.normal,hz,hu] at h
  rw [hz,hu]
  have he : z < 1 + u := by exact_mod_cast h
  exact_mod_cast (show z ≤ u by omega)

omit [IsAlgClosed k] in
private theorem principal_div
    {V : Divisor X} (hd : LinEq V (m • (-K))) (hm : 0 < m) :
    QRel π (((((m:ℚ)⁻¹):ℚ):ℝ) • V) (-K) := by
  obtain ⟨s,hs⟩ := hd
  refine ⟨m,hm,?_⟩
  rw [smul_sub,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,Rat.cast_inv,Rat.cast_natCast,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),one_smul]
  exact Session5.principalTwist hs π

omit [IsAlgClosed k] in
private theorem alpha_bound (hk : IsCanonical K)
    (hα : ∀ V : Divisor X, 0 ≤ V → RationalDiv V → QRel π V (-K) → LC K (α • V))
    {V : Divisor X} (hd : LinEq V (m • (-K))) (hm : 0 < m) (hV : 0 ≤ V)
    (Q : Prime X) : α * V Q ≤ m := by
  let c := ((((m:ℚ)⁻¹):ℚ):ℝ)
  have hc : c = (m:ℝ)⁻¹ := by simp [c]
  have hr : RationalDiv (c • V) := by
    intro R
    obtain ⟨s,hs⟩ := hd
    obtain ⟨z,hz⟩ := integralNegative (integralCanonical hk) R
    have he := hs.2 R
    rw [Finsupp.sub_apply,Finsupp.nsmul_apply,nsmul_eq_mul,hz] at he
    refine ⟨(m:ℚ)⁻¹*((ord R s:ℚ)+m*z),?_⟩
    rw [Finsupp.smul_apply,smul_eq_mul,sub_eq_iff_eq_add.mp he,hc]
    push_cast
    rfl
  have h := (hα _ (smul_nonneg (show 0 ≤ c by rw [hc]; positivity) hV) hr
    (principal_div hd hm)).2.bound Q
  rw [Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,hc] at h
  have hu := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg m)
  rw [one_mul,mul_assoc,mul_right_comm _ (V Q),inv_mul_cancel₀
    (Nat.cast_ne_zero.mpr hm.ne'),one_mul] at hu
  exact hu

omit [IsAlgClosed k] in
private theorem pull_effective (hw : Graphs.Regular W) (ht : IsNormal T.S)
    (hf : PullsTo b D P) (hd : ∃ s ∈ complete D 1, s ≠ 0) :
    ∃ t : T.F, t ≠ 0 ∧ ∀ Q, 0 ≤ P Q + (ord Q t:ℝ) := by
  obtain ⟨s,hs,hs'⟩ := hd
  obtain ⟨U,hU,_⟩ := principalExists s hs'
  have he : 0 ≤ D+U := by
    intro R
    have h := (unroundedSectionTest D ⊤ 1 s hs').mp hs R trivial
    simpa [hU.2,add_comm] using h
  exact ⟨b.pull s,(map_ne_zero _).mpr hs',fun Q =>
    coeffNonneg hw.normal ht (hw.realCartier _) he (coeffAdd (hf Q) (coeffPrincipal hU))⟩

private theorem compare_effective (hx : IsNormal X.S) (ht : IsNormal T.S)
    (hk : IsCanonical K)
    (hα : ∀ V : Divisor X, 0 ≤ V → RationalDiv V → QRel π V (-K) → LC K (α • V))
    (ha : 0 < α) (hm : 0 < m)
    (hp : PushesTo a P M) (he : LinEq M (m • (-K))) {G : Divisor T}
    (hg : ∃ t : T.F, t ≠ 0 ∧ ∀ Q, 0 ≤ G Q + (ord Q t:ℝ))
    (hle : G ≤ P) (Q : Prime T) (hQ : ¬Exceptional a Q) :
    α * (P Q - G Q) ≤ m := by
  obtain ⟨t,ht',hg'⟩ := hg
  obtain ⟨s,rfl⟩ := a.pull.surjective t
  have hs := (map_ne_zero_iff a.pull a.pull.injective).mp ht'
  obtain ⟨U,hU,_⟩ := principalExists s hs
  have hn : 0 ≤ M+U := by
    intro R
    obtain ⟨T,hT,_⟩ := a.primeOver hx R
    rw [Finsupp.add_apply,← hp R T hT,hU.2,← a.ord_pull hx ht T R hT]
    exact (hg' T).trans (add_le_add_left (hle T) _)
  have hp' : LinEq (M+U) (m • (-K)) := by
    obtain ⟨u,hu,hu'⟩ := he
    refine ⟨u*s,mul_ne_zero hu hs,fun R => ?_⟩
    rw [add_sub_right_comm,Finsupp.add_apply,hu',hU.2,ord,ord,ord,Scheme.ord_mul hu hs,Int.cast_add]
  let R : Prime X := ⟨_,not_not.mp hQ⟩
  have h := alpha_bound hk hα hp' hm hn R
  rw [Finsupp.add_apply,← hp R Q rfl,hU.2,← a.ord_pull hx ht Q R rfl] at h
  exact (mul_le_mul_of_nonneg_left (by linarith only [hg' Q] :
    P Q - G Q ≤ P Q + (ord Q (a.pull s):ℝ)) ha.le).trans h

theorem missing_bounds (hx : IsNormal X.S) (hw : Graphs.Regular W) (ht : IsNormal T.S)
    (hk : IsCanonical K) (hL : IsCanonical L) (hS : IsCanonical S)
    (ha : PushesTo a S K) (hb : PushesTo b S L)
    (hα : ∀ V : Divisor X, 0 ≤ V → RationalDiv V → QRel π V (-K) → LC K (α • V))
    (ha' : 0 < α) (hr : 0 < r)
    (hp : PushesTo a P M) (he : LinEq M ((r+1) • (-K)))
    (hf : ∀ D, PullsTo b D (f D)) (hle : f H ≤ P)
    (hh : ∃ s ∈ complete (L+H) 1, s ≠ 0)
    (Q : Prime T) (hQ : ¬Exceptional a Q) :
    α * |f L Q - S Q| ≤ r ∧ ∀ E : Prime W,
      (∃ s ∈ complete (H-E.divisor) 1, s ≠ 0) → α * |f E.divisor Q| ≤ (r+1:ℕ) := by
  have hs := effective_ramification hw ht hL hS hb hf
  constructor
  · have he' : LinEq (K+M) (r • (-K)) := by
      rw [LinEq,succ_nsmul,smul_neg] at he
      rw [LinEq,smul_neg]
      exact (show K+M - -(r • K) = M - (-(r • K) + -K) by abel).symm ▸ he
    have hp' : PushesTo a (S+P) (K+M) := by
      intro R T hT
      rw [Finsupp.add_apply,Finsupp.add_apply,ha R T hT,hp R T hT]
    have hh := pull_effective hw ht (hf _) hh
    rw [map_add] at hh
    have h := compare_effective hx ht hk hα ha' hr hp' he' hh (add_le_add hs hle) Q hQ
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hs Q))]
    rw [Finsupp.add_apply,Finsupp.add_apply] at h
    exact (mul_le_mul_of_nonneg_left (by linarith only [hle Q] :
      S Q - f L Q ≤ S Q + P Q - (f L Q + f H Q)) ha'.le).trans h
  intro E hE
  have h0 : 0 ≤ E.divisor := by
    intro R
    simp [Prime.divisor,Finsupp.single_apply]
    split <;> simp
  have h1 : 0 ≤ f E.divisor := fun R =>
    coeffNonneg hw.normal ht (hw.realCartier _) h0 (hf _ R)
  have hh' := pull_effective hw ht (hf _) hE
  rw [map_sub] at hh'
  have h := compare_effective hx ht hk hα ha' (Nat.succ_pos _) hp he hh'
    ((sub_le_self _ h1).trans hle) Q hQ
  rw [abs_of_nonneg (h1 Q)]
  rw [Finsupp.sub_apply] at h
  exact (mul_le_mul_of_nonneg_left (by linarith only [hle Q] :
    f E.divisor Q ≤ P Q - (f H Q - f E.divisor Q)) ha'.le).trans h
end BCHM.Bounded.Index
end
