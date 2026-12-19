module

public import BCHM.Session3.GStepsFrame
import BCHM.Session2.Shifts
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! A finite residual system descends to the comparison target by
transporting the entire subspace of leading residues. Every nonzero
member still comes from an order-minimal linear combination. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Inversion Comparison Bounded
variable {k : Type u} [Field k] {X T : Variety k} {Y : Chart T}
    {n p r : ℕ} {A : Setup k n} {U : Target A}
    {C : ChartFrame Y} {V : Target C.setup} {I : Finset T.F}

theorem Related.member {G H : Divisor A.S} {D E : Divisor U.T} {t : ℝ} {s : A.S.F}
    (h : Related U G D t) (h' : Related U H E t) (hp : Principal (G-H) s) :
    Principal (D-E) (U.transport s) := by
  have h0 : Related U (G-H) (D-E) 0 := by
    simpa only [neg_one_smul,neg_one_mul,add_neg_cancel,← sub_eq_add_neg] using h.add_smul h' (-1)
  obtain ⟨F,hF,hF'⟩ := h0
  rw [zero_smul,sub_zero] at hF'
  have he : EquationOn (G-H) ⊤ s := ⟨hp.1,fun Q _ => hp.2 Q⟩
  refine ⟨(map_ne_zero _).mpr hp.1,fun P => ?_⟩
  obtain ⟨Q,hQ,-⟩ := U.π.primeOver U.normal P
  have htr : U.π.pull (U.transport s) = U.r.pull s := U.π.pull.apply_symm_apply _
  rw [← hF'.pushesTo U.normal U.normalV P Q hQ,
    ← U.π.ord_pull U.normal U.normalV Q P hQ,htr]
  exact (hF Q).unique (he.pullCoeff U.r Q trivial) A.ν.normal

def marked (U : Target A) (D : Divisor U.T) : Prop :=
  ∃ J : Shift A, Shifted U J.J J.θ D

theorem shifted_residual_exact (hc : FullComparison p V)
    {f : T.F} {M : Divisor Y.Y} (hM : Residual Y f M) :
    ∃ D : Divisor V.T, 0 ≤ D ∧ marked V D ∧
      Shifted V M (-(ord Y.S (Y.ι f):ℚ)) D := by
  let a := ord Y.S (Y.ι f)
  have hq : QPrincipal (M-((-a:ℚ):ℝ) • C.P) := by
    refine ⟨1,Y.ι f*C.t^(-a),one_pos,?_⟩
    have h := principalMul hM.2 (principalZPow C.equation (-a))
    rw [one_smul,Rat.cast_neg,Rat.cast_intCast]
    have e : M - (-(a:ℝ)) • C.P = (M+Y.v f • Y.S.divisor)+(-a) • (Y.S.divisor-C.P) := by
      change M - (-(a:ℝ)) • C.P = (M+(a:ℝ) • Y.S.divisor)+(-a) • (Y.S.divisor-C.P)
      simp only [neg_smul,← Int.cast_smul_eq_zsmul ℝ,Int.cast_neg]
      module
    rw [e]
    exact h
  let J : Shift C.setup :=
    ⟨M,-(a:ℚ),(residual_integral hM).2,(residual_integral hM).1,hq⟩
  obtain ⟨D,hD,he,_⟩ := hc.2.1 J
  exact ⟨D,he hM.1,⟨J,hD⟩,hD⟩

theorem shifted_residual (hc : FullComparison p V)
    {f : T.F} {M : Divisor Y.Y} {H : Divisor C.N.T}
    (hM : Residual Y f M) (hH : ProperRestriction C.N.ν M H) :
    ∃ D : Divisor V.T, 0 ≤ D ∧ QCartier D ∧ marked V D ∧ Related V H D (-Y.v f) := by
  obtain ⟨D,he,hm,hD⟩ := shifted_residual_exact hc hM
  refine ⟨D,he,hD.1,hm,?_⟩
  have hr := Related.shift hD hH
  rw [Rat.cast_neg,Rat.cast_intCast] at hr
  exact hr

attribute [local instance] Variety.scalars

theorem transport_linear (U : Target A) :
    ∃ e : A.S.F →ₗ[k] U.T.F, ∀ s, e s = U.transport s := by
  let r := AlgEquiv.ofCommutes U.r.pull U.r.pull_constants
  let π := AlgEquiv.ofCommutes U.π.pull U.π.pull_constants
  exact ⟨(r.trans π.symm).toLinearMap,fun _ => rfl⟩

theorem comparison_mark (hc : FullComparison p V)
    {g : Fin r → T.F} {G : Fin r → Divisor Y.Y} (hr : 0 < r)
    (hg : ∀ i, g i ∈ spanOf T I ∧ Y.v (g i) = idealOrder I Y.v ∧ Residual Y (g i) (G i)) :
    ∃ (M : Mark V.T) (F : Fin r → Divisor C.N.T) (D : Fin r → Divisor V.T),
      marked V M.G ∧
      (∀ i, ProperRestriction C.N.ν (G i) (F i) ∧
        Related V (F i) (D i) (-idealOrder I Y.v) ∧ 0 ≤ D i ∧ QCartier (D i) ∧
        ∃ s ∈ M.V, Principal (D i - M.G) s) ∧
      ∀ D : Divisor V.T, (∃ s ∈ M.V, Principal (D-M.G) s) →
        ∃ (f : T.F) (H : Divisor Y.Y) (F : Divisor C.N.T),
          f ∈ spanOf T I ∧ Y.v f = idealOrder I Y.v ∧ Residual Y f H ∧
          ProperRestriction C.N.ν H F ∧ Related V F D (-idealOrder I Y.v) := by
  obtain ⟨R,F,hF,hR,lift'⟩ := residual_mark C.N hr hg
  let o : Fin r := ⟨0,hr⟩
  choose D he hq hm hrel using fun i => shifted_residual hc (hg i).2.2 (hF i).1
  have hrel' (i) : Related V (F i) (D i) (-idealOrder I Y.v) := by
    rw [← (hg i).2.1]; exact hrel i
  have hbase : Related V R.G (D o) (-idealOrder I Y.v) := by rw [hR]; exact hrel' o
  obtain ⟨e,heq⟩ := transport_linear V
  have hm' (s : C.N.T.F) (hs : s ∈ R.V) (hs' : s ≠ 0) :
      ∃ (f : T.F) (H : Divisor Y.Y) (E : Divisor C.N.T) (J : Divisor V.T),
        f ∈ spanOf T I ∧ Y.v f = idealOrder I Y.v ∧ Residual Y f H ∧
        ProperRestriction C.N.ν H E ∧ Related V E J (-idealOrder I Y.v) ∧
        0 ≤ J ∧ Principal (J-D o) (e s) := by
    obtain ⟨P,hP,_⟩ := principalExists s hs'
    have hP' : Principal ((P+R.G)-R.G) s := by rwa [add_sub_cancel_right]
    obtain ⟨f,H,hf,hv,hH,hpr⟩ := lift' _ ⟨s,hs,hP'⟩
    obtain ⟨J,hJ,_,_,hJ'⟩ := shifted_residual hc hH hpr
    rw [hv] at hJ'
    exact ⟨f,H,_,J,hf,hv,hH,hpr,hJ',hJ,by rw [heq]; exact hJ'.member hbase hP'⟩
  have hne : R.V.map e ≠ ⊥ := by
    intro hz
    apply R.ne
    refine bot_unique fun s hs => ?_
    have hmem : e s ∈ R.V.map e := ⟨_,hs,rfl⟩
    rw [hz,Submodule.mem_bot,heq] at hmem
    rw [Submodule.mem_bot]
    exact (map_eq_zero_iff _ V.transport.injective).mp hmem
  have heff : ∀ s ∈ R.V.map e, s ≠ 0 → ∀ Q : Prime V.T, 0 ≤ D o Q + (ord Q s:ℝ) := by
    rintro _ ⟨s,hs,rfl⟩ hs0 Q
    obtain ⟨_,_,_,J,_,_,_,_,_,hJ,hJ'⟩ := hm' s hs (fun hz => hs0 (hz ▸ map_zero e))
    rw [← hJ'.2,Finsupp.sub_apply,add_sub_cancel]
    exact hJ Q
  have := R.finite
  let M : Mark V.T := ⟨D o,R.V.map e,Module.Finite.map _ _,hne,hq o,heff⟩
  refine ⟨M,F,D,hm o,fun i => ⟨(hF i).1,hrel' i,he i,hq i,?_⟩,?_⟩
  · obtain ⟨s,hs,hp⟩ := (hF i).2
    exact ⟨e s,⟨s,hs,rfl⟩,by rw [heq]; exact (hrel' i).member hbase hp⟩
  · rintro D' ⟨_,⟨s,hs,rfl⟩,hp⟩
    obtain ⟨f,H,E,J,hf,hv,hH,hpr,hJ,_,hJ'⟩ :=
      hm' s hs (fun hz => hp.1 (hz ▸ map_zero e))
    have heq : D'-D o = J-D o := Finsupp.ext fun Q => (hp.2 Q).trans (hJ'.2 Q).symm
    exact ⟨f,H,E,hf,hv,hH,hpr,(sub_left_inj.mp heq).symm ▸ hJ⟩

end BCHM.Graphs.SystemGap
end
