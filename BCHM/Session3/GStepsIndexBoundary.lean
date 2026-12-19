module

public import BCHM.Types.Graphs
public import BCHM.Session3.GStepsExceptional
public import BCHM.Session3.GStepsSupport
public import BCHM.Session4.ExRationalLC
public import BCHM.Session5.Vertices
import BCHM.Session1.CurveBounds
import BCHM.Session2.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The boundary at a component of maximal discrepancy ratio.
On the inverse image of the local base all exceptional primes belong
to the fixed divisor. An effective Cartier correction supported away
from the chosen fibre makes adjunction applicable on the whole graph. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Index
open Session1 Session4 Session5
variable {k : Type u} [Field k] {X Y : Variety k} {K B G : Divisor X} {V : Set X.F}
    {x : X.S} {g : Modification Y X} {D L A : Divisor Y} {P : Prime Y}

theorem in_support {D : Divisor X} (P : Prime X) :
    P.val ∈ support D ↔ D P ≠ 0 := by
  refine ⟨fun h => ?_, support_of_coeff⟩
  obtain ⟨Q,hQ,hPQ⟩ := Set.mem_iUnion₂.mp h
  have hpq : P.val ≤ Q.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hPQ)
  have he : P = Q := by
    apply Subtype.ext
    by_contra hn
    have hne : ¬ Q.val ≤ P.val := fun hqp => hn
      (((Scheme.le_iff_specializes.mp hqp).antisymm (Scheme.le_iff_specializes.mp hpq)).eq)
    have hlt := Order.coheight_strictAnti (lt_of_le_not_ge hpq hne)
      (show Order.coheight Q.val < ⊤ by rw [Q.property]; exact WithTop.coe_lt_top 1)
    rw [P.property,Q.property] at hlt
    exact (lt_irrefl _ hlt)
  exact he.symm ▸ Finsupp.mem_support_iff.mp hQ

theorem real_index {D : Divisor X} (h : QCartier D) : RCartier D := by
  obtain ⟨m,hm,hc⟩ := h
  have h' := realSmul (realCartier hc) ((m:ℝ)⁻¹)
  rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')] at h'
  exact h'

theorem scale_sum {D E : Divisor X} (hd : QCartier D) (he : QCartier E) (r : ℚ) :
    QCartier (D + (r:ℝ) • E) := by
  apply rationalCartierOfReal (realAdd (real_index hd) (realSmul (real_index he) _))
  refine ratAdd (ratOfQC hd) fun P => ?_
  obtain ⟨s,hs⟩ := ratOfQC he P
  exact ⟨r*s,by simp [hs]⟩

private theorem graph_members {G : Divisor X} {M : Divisor X} {f : X.F}
    (h : Member G f M) (hq : QCartier G) : QCartier M := by
  have hc : Cartier (M-G) := fun _ => ⟨⊤,f,trivial,h.1.1,fun P _ => h.1.2 P⟩
  simpa using scale_sum hq (show QCartier (M-G) from ⟨1,one_pos,by simpa using hc⟩) 1

theorem free_graph_part (hx : IsNormal X.S) (hs : LinearSystem G V)
    (hg : GraphModel G V g D) (P : Prime Y) :
    ∃ (H : Divisor X) (M : Divisor Y), QCartier H ∧ PullsTo g H (D+M) ∧
      AmpleCartier g.f M ∧ 0 ≤ M ∧ P.val ∉ support M ∧
      ∀ y : Y.S, ∃ M' : Divisor Y, Cartier M' ∧ 0 ≤ M' ∧ y ∉ support M' ∧ LinEq M' M := by
  obtain ⟨_,_,_,M,hM,hfree⟩ := hg
  obtain ⟨f,hf,hf0,hp⟩ := hfree P.val
  obtain ⟨H,hH⟩ := hs.2.2 f hf hf0
  obtain ⟨he,ha,hpull⟩ := hM f hf H hH
  refine ⟨H,M f,graph_members hH hs.1,hpull,ha,he,hp,fun y => ?_⟩
  obtain ⟨u,hu,hu0,hy⟩ := hfree y
  obtain ⟨F,hF⟩ := hs.2.2 u hu hu0
  obtain ⟨he',ha',hpull'⟩ := hM u hu F hF
  have hlin : EquationOn (F-H) ⊤ (u/f) := by
    refine ⟨div_ne_zero hu0 hf0,fun Q _ => ?_⟩
    rw [ord,Scheme.ord_div _ hu0 hf0,Int.cast_sub]
    change _ = (ord Q u : ℝ) - (ord Q f : ℝ)
    rw [← hF.1.2,← hH.1.2,Finsupp.sub_apply,Finsupp.sub_apply,Finsupp.sub_apply]
    ring
  refine ⟨M u,ha'.1,he',hy,g.pull (u/f),(map_ne_zero g.pull).mpr hlin.1,fun Q => ?_⟩
  have h := (pullsSub g hpull' hpull Q).unique (hlin.pullCoeff g Q trivial) hx
  simpa only [add_sub_add_left_eq_sub] using h

private theorem exceptional_weight [IsAlgClosed k] (hx : IsNormal X.S)
    (hs : LinearSystem G V) (hg : GraphModel G V g D)
    (Q : Prime Y) (hex : Exceptional g Q) : 0 < D Q := by
  by_contra! h
  have hzero := le_antisymm h (hg.2.2.1 Q)
  let O : Y.S.Opens := ⟨_,(support_closed D).isOpen_compl⟩
  obtain ⟨C,hv,_,hC⟩ := covered_by_curves g hx Q hex O
    (show Q.val ∉ support D from fun he => (in_support Q).mp he hzero)
  obtain ⟨H,M,hH,hp,ha,-⟩ := free_graph_part hx hs hg Q
  have h1 := effective_degree hg.1 C (real_index hg.2.1) hg.2.2.1 hC
  have h2 := ample_degree hg.1 ha hv
  have h3 := degreePullConstant g hx hg.1 C hv (real_index hH) hp
  have h4 := linearDegree hg.1 C D M 1 (real_index hg.2.1) (realCartier ha.1)
  rw [one_smul,one_mul,h3] at h4
  exact (add_pos_of_nonneg_of_pos h1 h2).ne h4

private theorem correct (hx : IsNormal X.S) (hy : IsNormal Y.S) (g : Modification Y X)
    (x : X.S) (N : Divisor Y) (hN : ∀ Q : Prime Y, g.f Q.val ⤳ x → 0 ≤ N Q)
    (cover : ∀ S : Closeds X.S, x ∉ S →
      ∃ E : Divisor X, Cartier E ∧ 0 ≤ E ∧ x ∉ support E ∧ (S : Set X.S) ⊆ support E) :
    ∃ F : Divisor Y, Cartier F ∧ 0 ≤ N+F ∧ ∀ Q : Prime Y, g.f Q.val ⤳ x → F Q = 0 := by
  let J := N.support.filter (fun Q => N Q < 0)
  let S : Closeds X.S := ⟨⋃ Q ∈ J, closure {g.f Q.val},
    isClosed_biUnion_finset (fun _ _ => isClosed_closure)⟩
  have hS : x ∉ S := by
    intro h
    obtain ⟨Q,hQ,h⟩ := Set.mem_iUnion₂.mp h
    exact (Finset.mem_filter.mp hQ).2.not_ge (hN Q (specializes_iff_mem_closure.mpr h))
  obtain ⟨E,hE,hpos,haway,hsub⟩ := cover S hS
  obtain ⟨F,hF,hc⟩ := hE.pull hx g
  have hn (Q : Prime Y) : 0 ≤ F Q := (hF Q).nonneg hx hpos
  have hs := pull_support_eq hx hy (show QCartier E from ⟨1,one_pos,by simpa using hE⟩) hpos hF
  have hj (Q : Prime Y) (h : Q ∈ J) : 0 < F Q := by
    refine lt_of_le_of_ne (hn Q) (Ne.symm ((in_support Q).mp ?_))
    rw [hs]
    exact hsub (Set.mem_iUnion₂.mpr ⟨Q,h,subset_closure rfl⟩)
  obtain ⟨m,hm⟩ := exists_nat_gt (∑ Q ∈ J, -N Q / F Q)
  refine ⟨m • F,Comparison.cartierNat hc _,fun Q => ?_,fun Q hQ => ?_⟩
  · rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,Finsupp.zero_apply]
    by_cases h : N Q < 0
    · have hi : Q ∈ J := Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h.ne,h⟩
      have hbound := Finset.single_le_sum (f := fun Q => -N Q / F Q)
        (fun R hR => div_nonneg (neg_nonneg.mpr (Finset.mem_filter.mp hR).2.le) (hn R)) hi
      linarith only [(div_lt_iff₀ (hj Q hi)).mp (hbound.trans_lt hm)]
    exact add_nonneg (le_of_not_gt h) (mul_nonneg (Nat.cast_nonneg _) (hn Q))
  · have hz : F Q = 0 := by
      by_contra hne
      have hh := support_of_coeff hne
      rw [hs] at hh
      exact haway (hQ.mem_closed (support_closed E) hh)
    simp [hz]

theorem make_boundary [IsAlgClosed k] (hx : IsNormal X.S) (he : 0 ≤ B)
    (hc : QCartier (K+B)) (hs : LinearSystem G V) (h : Component (BaseSet G V) x)
    (hg : GraphModel G V g D) (hp : g.f P.val = x) {t : ℚ}
    (ht : LogDiscrepancy g K B P ((t:ℝ)*D P))
    (hm : ∀ Q : Prime Y, g.f Q.val = x → 0 < D Q → ∀ d,
      LogDiscrepancy g K B Q d → d ≤ (t:ℝ)*D Q)
    (cover : ∀ S : Closeds X.S, x ∉ S →
      ∃ E : Divisor X, Cartier E ∧ 0 ≤ E ∧ x ∉ support E ∧ (S : Set X.S) ⊆ support E) :
    ∃ L A F : Divisor Y, IsCanonical L ∧ 0 ≤ F ∧ RationalDiv F ∧ F P = 0 ∧
      QCartier (L+P.divisor+F) ∧ PullsTo g (K+B) A ∧
      ∀ Q : Prime Y, g.f Q.val ⤳ x → (L+P.divisor+F) Q = A Q + (t:ℝ)*D Q := by
  obtain ⟨L,hL,hpush,hP⟩ := ht
  obtain ⟨A,hA,-⟩ := pullbackExists hx hg.1 g _ (real_index hc)
  have hq : QCartier A := by
    obtain ⟨m,hm,hc⟩ := hc
    refine ⟨m,hm,cartierPull g hx hg.1 hc ?_⟩
    simpa only [Nat.cast_smul_eq_nsmul] using pullsSmul g hA (m:ℝ)
  let N := (A+(t:ℝ) • D)-(L+P.divisor)
  have hzero : N P = 0 := by
    have hEq := (hA P).unique hP hx
    simp only [N,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
      Prime.divisor,Finsupp.single_eq_same]
    linarith
  have hN (Q : Prime Y) (hQ : g.f Q.val ⤳ x) : 0 ≤ N Q := by
    by_cases e : P = Q
    · subst Q; rw [hzero]
    simp only [N,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
      Prime.divisor,Finsupp.single_apply,ite_eq_right e,add_zero]
    by_cases hw : 0 < D Q
    · have hbase : g.f Q.val ∈ BaseSet G V := by
        intro f hf H hH
        obtain ⟨M,hM,-⟩ := hg.2.2.2
        obtain ⟨hpos,_,hp⟩ := hM f hf H hH
        exact pull_support_subset hx hp (support_of_coeff (show (D+M f) Q ≠ 0 from
          by rw [Finsupp.add_apply]; exact (add_pos_of_pos_of_nonneg hw (hpos Q)).ne'))
      have hxQ := h.2 _ hbase (specializes_iff_mem_closure.mp hQ)
      have hcmp := hm Q hxQ hw (1+L Q-A Q) ⟨L,hL,hpush,by simpa using hA Q⟩
      linarith only [hcmp]
    have hne : Order.coheight (g.f Q.val) = 1 := by
      by_contra hne
      exact hw (exceptional_weight hx hs hg Q hne)
    let R : Prime X := ⟨g.f Q.val,hne⟩
    have hz := le_antisymm (le_of_not_gt hw) (hg.2.2.1 Q)
    rw [hz,mul_zero,add_zero,hA.pushesTo hx hg.1 R Q rfl,hpush R Q rfl,Finsupp.add_apply,
      add_sub_cancel_left]
    exact he R
  obtain ⟨J,hJ,hpos,haway⟩ := correct hx hg.1 g x N hN cover
  have hJq : QCartier J := ⟨1,one_pos,by simpa using hJ⟩
  have htotal : L+P.divisor+(N+J) = A+(t:ℝ) • D+J := by unfold N; abel
  have hqc : QCartier (L+P.divisor+(N+J)) := by
    rw [htotal]
    simpa using scale_sum (scale_sum hq hg.2.1 t) hJq 1
  refine ⟨L,A,N+J,hL,hpos,?_,?_,hqc,hA,?_⟩
  · have hr := ratOfQC hqc
    intro Q
    obtain ⟨r,hr⟩ := hr Q
    obtain ⟨s,hs⟩ := ratOfCanonical hL Q
    simp only [Finsupp.add_apply,hs,Prime.divisor,Finsupp.single_apply] at hr
    by_cases e : P = Q
    · refine ⟨r-(s+1),?_⟩
      rw [ite_eq_left e] at hr
      rw [Finsupp.add_apply]
      push_cast
      linarith
    · refine ⟨r-s,?_⟩
      rw [ite_eq_right e] at hr
      rw [Finsupp.add_apply]
      push_cast
      linarith
  · rw [Finsupp.add_apply,hzero,haway P (by rw [hp]),zero_add]
  · intro Q hQ
    rw [htotal,Finsupp.add_apply,haway Q hQ,add_zero,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]

end BCHM.Graphs.Index
end
