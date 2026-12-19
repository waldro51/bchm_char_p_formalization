module

public import BCHM.Session3.GStepsInversionEndpoint
public import BCHM.Session3.GStepsIndexLocalization
import BCHM.Session2.AdjunctionRelation
import BCHM.Session2.AdjunctionRestriction
import BCHM.Session4.StageRestrict
import BCHM.Session4.DirRepresentative
import Mathlib.Tactic.Linarith

/-! Restriction of the free part of the graph and of a principal
multiple of its adjoint to the normalization of a graph component. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Index
open Inversion
variable {k : Type u} [Field k] {X Y T : Variety k} {g : Modification Y X}
    {P : Prime Y} {N : PrimeNormalization P}

private theorem restrict_order {f : T.S ⟶ Y.S} {D : Divisor Y} {H : Divisor T}
    (hy : IsNormal Y.S) (hr : ProperRestriction f D H) (m : ℕ) (Q : Prime T)
    {u : Y.F} {v : T.F} (hu : LocalEquation (m • D) (f Q.val) u)
    (hv : RestrictsFunction f u v) (hn : v ≠ 0) : (m • H) Q = (ord Q v : ℝ) := by
  obtain ⟨r,c,A,_,hD,h⟩ := hr
  obtain ⟨a,b,hf,hH⟩ := h Q
  obtain ⟨V,hV,hne,h⟩ := hu
  have hp := Adjunction.compareOrder hy (fun i => (m:ℝ)*c i) (fun _ : Fin 1 => (1:ℝ))
    Q a b (fun _ => u) (fun _ => v) (f := f) (fun i => by
      obtain ⟨⟨_,_,ha,_⟩,hres,hb⟩ := hf i
      exact ⟨ha,hres,hb⟩)
    (fun _ => ⟨hne,hv,hn⟩) (by
      intro R hR
      rw [Fin.sum_univ_one,one_mul,← h R (hR.mem_open V.isOpen hV),hD]
      simp only [Finsupp.smul_apply,nsmul_eq_mul,Finset.sum_apply',Finset.mul_sum,
        mul_assoc,smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨U,hU,_,he⟩ := (hf i).1
      rw [he R (hR.mem_open U.isOpen hU)])
  rw [Finsupp.smul_apply,nsmul_eq_mul,hH,Finset.mul_sum]
  simpa only [Fin.sum_univ_one,one_mul,mul_assoc] using hp

theorem restrict_principal {f : T.S ⟶ Y.S} {D : Divisor Y} {H : Divisor T}
    (hy : IsNormal Y.S) (hr : ProperRestriction f D H)
    {u : Y.F} {v : T.F} (hu : Principal D u)
    (hv : RestrictsFunction f u v) (hn : v ≠ 0) : Principal H v := by
  refine ⟨hn,fun Q => ?_⟩
  simpa using restrict_order hy hr 1 Q
    (by rw [one_smul]; exact ⟨⊤,trivial,hu.1,fun R _ => hu.2 R⟩) hv hn

theorem moving_part [IsAlgClosed k] (N : PrimeNormalization P) (hy : IsNormal Y.S) {M : Divisor Y}
    (ha : AmpleCartier g.f M) (he : 0 ≤ M) (hp : P.val ∉ support M)
    (hgen : ∀ y : Y.S, ∃ M' : Divisor Y, Cartier M' ∧ 0 ≤ M' ∧ y ∉ support M' ∧ LinEq M' M) :
    ∃ J : Divisor N.T, ProperRestriction N.ν M J ∧ AmpleCartier (N.ν ≫ g.f) J ∧
      ∀ y : N.T.S, ∃ f, IsSection J ⊤ 1 f ∧ GeneratesAt J 1 f y := by
  have hη := (generic_prime N).1
  have hn : N.ν (genericPoint N.T.S) ∉ support M := hη.symm ▸ hp
  obtain ⟨J,hJ,hr,-⟩ := BPF.properEffectiveCartier N.normal hy ha.1 he hn
  have := N.closed
  have := N.finite
  have : IsAffineHom N.ν := by unfold PrimeNormalization.ν; infer_instance
  refine ⟨J,hr,Directed.ample_finite_cartier hy N.normal ha hJ,fun y => ?_⟩
  obtain ⟨M',hc,he',hy',u,hu⟩ := hgen (N.ν y)
  have hn' : N.ν (genericPoint N.T.S) ∉ support M' := fun hh =>
    hy' (((genericPoint_specializes y).map N.ν.continuous).mem_closed (support_closed M') hh)
  obtain ⟨J',_,hr',hpos,hsupp⟩ := BPF.properEffectiveCartier N.normal hy hc he' hn'
  have hu0 : ord P u = 0 := by
    have h0 : M P = 0 := by_contra fun h => hp (support_of_coeff h)
    have h0' : M' P = 0 := by_contra fun h => hn' (by rw [hη]; exact support_of_coeff h)
    have he := hu.2 P
    rw [Finsupp.sub_apply,h0,h0',sub_zero] at he
    exact_mod_cast he.symm
  obtain ⟨v,hv,hv'⟩ := Adjunction.restrictionOfOrder hy hη hu.1 hu0
  have hres : ProperRestriction N.ν (M'-M) (J'-J) := by
    simpa only [neg_one_smul,sub_eq_add_neg] using add_proper hr' hr (-1)
  have hlin := restrict_principal hy hres hu hv hv'
  have hcoe (Q : Prime N.T) : (ord Q v : ℝ) + (1:ℕ) * J Q = J' Q := by
    rw [← hlin.2,Finsupp.sub_apply,Nat.cast_one,one_mul,sub_add_cancel]
  refine ⟨v,(unroundedSectionTest _ _ _ _ hv').mpr fun Q _ => ?_,hv',
    ⟨(support J')ᶜ,(support_closed J').isOpen_compl⟩,?_,fun Q hQ => ?_⟩
  · rw [hcoe]; exact hpos Q
  · change y ∉ support J'
    rw [hsupp]
    exact hy'
  · rw [hcoe]
    exact by_contra fun h => hQ (support_of_coeff h)

theorem equation_over_centre (N : PrimeNormalization P) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) {x : X.S} (hP : g.f P.val = x)
    {A : Divisor X} (hq : QCartier A) {D H : Divisor Y} (hD : PullsTo g A D)
    (hz : H P = 0) {v : Y.F} (hv : v ≠ 0)
    (he : ∀ Q : Prime Y, g.f Q.val ⤳ x → H Q = D Q + (ord Q v : ℝ))
    {F : Divisor N.T} (hr : ProperRestriction N.ν H F) :
    ∃ (m : ℕ) (f : N.T.F), 0 < m ∧ f ≠ 0 ∧ ∀ Q : Prime N.T, (N.ν ≫ g.f) Q.val = x →
      (m • F) Q = (ord Q f : ℝ) := by
  obtain ⟨m,hm,hA⟩ := hq
  obtain ⟨U,t,hxU,ht,hU⟩ := hA x
  let u := g.pull t * v ^ m
  have hu : u ≠ 0 := mul_ne_zero ((map_ne_zero g.pull).mpr ht) (pow_ne_zero _ hv)
  have hu' (Q : Prime Y) (hQ : g.f Q.val ⤳ x) : (m • H) Q = (ord Q u : ℝ) := by
    have h0 : PullbackCoeff g 0 Q 0 :=
      ⟨⊤,0,Fin.elim0,Fin.elim0,trivial,fun i => Fin.elim0 i,by simp,by simp⟩
    have hp : PullbackCoeff g (m • A) Q ((m:ℝ)*D Q) := by
      simpa [Nat.cast_smul_eq_nsmul] using h0.add_smul (hD Q) (m:ℝ)
    have h' := hp.unique ((show EquationOn (m • A) U t from ⟨ht,hU⟩).pullCoeff g Q
      (hQ.mem_open U.isOpen hxU)) hx
    rw [Finsupp.smul_apply,nsmul_eq_mul,he Q hQ,mul_add,h']
    simp only [u,ord,Scheme.ord_mul ((map_ne_zero g.pull).mpr ht) (pow_ne_zero _ hv),
      Scheme.ord_pow,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  have hu0 : ord P u = 0 := by
    have h := hu' P (by rw [hP])
    rw [Finsupp.smul_apply,hz,smul_zero] at h
    exact_mod_cast h.symm
  obtain ⟨w,hw,hw'⟩ := Adjunction.restrictionOfOrder hy (generic_prime N).1 hu hu0
  refine ⟨m,w,hm,hw',fun Q hQ => restrict_order hy hr m Q ?_ hw hw'⟩
  apply equation_of_generization _ _ hu
  intro R hR
  apply hu'
  rw [← hQ,Scheme.Hom.comp_apply]
  exact hR.map g.f.continuous

end BCHM.Graphs.Index
end
