module
public import BCHM.Session2.Retained
import BCHM.Session2.ChartOpen
import BCHM.Session2.Shifts
import BCHM.Session2.Sections
import BCHM.Session3.GraphPerturbation
import BCHM.Session5.Vertices
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Preparing the two applications of the one-prime comparison.
The polarizing class is P for both primes. Only the coefficient of
the adjoint relation changes when the other floor is lowered. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FloorInput
open Session5 Graphs
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {L : Prime X} {C : Crossing D}

theorem integral {P : Divisor X} {f : X.F} (h : Principal (L.divisor-P) f) :
    IntegralDiv P := by
  intro Q
  obtain ⟨n,hn⟩ := primeIntegral L Q
  have hq := h.2 Q
  rw [Finsupp.sub_apply,hn] at hq
  exact ⟨n-ord Q f,by push_cast; linarith⟩

theorem avoids (C : Crossing D) (hl : L = D.S ∨ L = D.A) :
    C.P L = 0 ∧ C.Q L = 0 := by
  have h : C.x ∈ D.S.locus ∩ D.A.locus := C.cut.symm ▸ subset_closure (Set.mem_singleton _)
  have hx : C.x ∈ L.locus := hl.elim (fun e => e.symm ▸ h.1) (fun e => e.symm ▸ h.2)
  exact ⟨Classical.byContradiction fun he => C.avoids.1 (Set.mem_iUnion₂.mpr
    ⟨_,Finsupp.mem_support_iff.mpr he,hx⟩),
    Classical.byContradiction fun he => C.avoids.2 (Set.mem_iUnion₂.mpr ⟨_,Finsupp.mem_support_iff.mpr he,hx⟩)⟩

theorem pole {M : Divisor X} {t : X.F} (h : Principal M t) : QPrincipal M :=
  ⟨1,t,one_pos,by rwa [one_smul]⟩

theorem crepant (C : Crossing D) :
    QPrincipal (D.K+D.S.divisor+D.A.divisor+D.B-(D.κ:ℝ) • C.P) := by
  convert qprincipal_sum D.adjoint (qprincipal_scale (pole C.divt) D.κ) using 1
  module

theorem first (C : Crossing D) (δ : ℚ) :
    QPrincipal (D.K+D.S.divisor+((1-(δ:ℝ)) • D.A.divisor+D.B)-
      ((D.κ+δ*D.ρ:ℚ):ℝ) • C.P) := by
  have h := qprincipal_sum D.adjoint (qprincipal_scale D.relation (-δ))
  convert qprincipal_sum h (qprincipal_scale (pole C.divt) (D.κ+δ*D.ρ)) using 1
  push_cast
  module

theorem second (C : Crossing D) (δ : ℚ) :
    QPrincipal (D.K+D.A.divisor+((1-(δ:ℝ)) • D.S.divisor+D.B)-
      ((D.κ-δ:ℚ):ℝ) • C.P) := by
  convert qprincipal_sum D.adjoint (qprincipal_scale (pole C.divt) (D.κ-δ)) using 1
  push_cast
  module

theorem dlt [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {K B : Divisor X} (h : Plt K B) : Dlt K B := by
  choose V hV hsnc using fun Q => Refinement.snc_at_prime hp h.1.2.1.1 Q B
  refine ⟨h.1,⨆ Q, V Q,fun x hx => ?_,fun Y hy a E he => ?_⟩
  · obtain ⟨Q,hQ⟩ := Opens.mem_iSup.mp hx
    exact hsnc Q x hQ
  by_cases hc : Order.coheight (a.f E.val) = 1
  · exact Opens.mem_iSup.mpr ⟨⟨_,hc⟩,hV _⟩
  exact (lt_irrefl _ (h.2 Y hy a E hc 0 he)).elim

structure Data (C : Crossing D) (L : Prime X) where
  floor : L = D.S ∨ L = D.A
  B : Divisor X
  nonneg : D.B ≤ B
  zero : B L = 0
  small : ∀ P, B P < 1
  rational : RationalDiv B
  plt : Plt D.K (L.divisor+B)
  c : ℚ
  pos : 0 < c
  rel : QPrincipal (D.K+L.divisor+B-(c:ℝ) • C.P)
  a : ℚ
  test : QPrincipal (D.K+L.divisor+D.B-(a:ℝ) • C.P)

theorem lower (D : TwoFloors X W) (M : Prime X) (hm : D.B M = 0) (δ : ℚ)
    (hd : 0 < δ) (hd' : δ < 1) :
    D.B ≤ (1-(δ:ℝ)) • M.divisor+D.B ∧ (∀ P, ((1-(δ:ℝ)) • M.divisor+D.B) P < 1) ∧
    RationalDiv ((1-(δ:ℝ)) • M.divisor+D.B) := by
  refine ⟨le_add_of_nonneg_left (smul_nonneg (sub_nonneg.mpr (show (δ:ℝ) ≤ 1 by exact_mod_cast hd'.le))
    (primeEffective M)),?_,ratAdd ?_ D.rational⟩
  · intro P
    by_cases h : M = P
    · subst P
      have hδ : (0:ℝ) < δ := Rat.cast_pos.mpr hd
      simp [Prime.divisor,hm,hδ]
    simpa [Prime.divisor,h] using D.floor.2.2.2 P
  intro P
  obtain ⟨n,hn⟩ := primeIntegral M P
  exact ⟨(1-δ)*n,by simp [hn]⟩

theorem inputs (C : Crossing D) (δ : ℚ) (hd : 0 < δ) (hd' : δ < 1)
    (hS : 0 < D.κ + δ*D.ρ) (hA : 0 < D.κ-δ)
    (hs : Plt D.K (D.S.divisor+(1-(δ:ℝ)) • D.A.divisor+D.B))
    (ha : Plt D.K (D.A.divisor+(1-(δ:ℝ)) • D.S.divisor+D.B)) :
    (∃ I : Data C D.S, I.a = D.κ+D.ρ) ∧ (∃ I : Data C D.A, I.a = D.κ-1) := by
  obtain ⟨h₁,h₂,h₃⟩ := lower D D.A D.floor.2.2.1 δ hd hd'
  obtain ⟨h₄,h₅,h₆⟩ := lower D D.S D.floor.2.1 δ hd hd'
  rw [add_assoc] at hs ha
  refine ⟨⟨⟨.inl rfl,_,h₁,by simp [Prime.divisor,D.distinct.symm,D.floor.2.1],
    h₂,h₃,hs,_,hS,first C δ,D.κ+D.ρ,?_⟩,rfl⟩,
    ⟨⟨.inr rfl,_,h₄,by simp [Prime.divisor,D.distinct,D.floor.2.2.1],
      h₅,h₆,ha,_,hA,second C δ,D.κ-1,?_⟩,rfl⟩⟩
  · simpa using first C 1
  · simpa using second C 1

structure Frames (I : Data C L) (N : PrimeNormalization L) (n : ℕ) where
  K : Frame X (n+1)
  R : Frame N.T n
  lin : LinEq K.K D.K
  pair : ResiduePair N K.K R.K
  Δ : Divisor N.T
  adj : Adjoins N.comparison K R I.B Δ
  klt : KltPair R.K Δ

theorem frames [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : InRange p X) (I : Data C L) (N : PrimeNormalization L) :
    ∃ n, Nonempty (Frames I N n) := by
  have hx := D.dlt.1.2.1.1
  obtain ⟨K,R,hl,hr,hR⟩ := chooseResidueFrame hp hd D.K hx D.dlt.1.2.1.2.1 N
  obtain ⟨Δ,hΔ⟩ := restrictAdjoint hp hd D.K I.B I.plt.1 I.zero N K R hl hr
  have hdiff : IsDifferent N D.K I.B R Δ := ⟨I.zero,K,hl,hr,hΔ⟩
  have hk := (dltAdjunction hp hd D.K I.B (dlt hp I.plt) I.zero D.factorial N R Δ hdiff).2.1 I.plt
  have hz := adjointOrder hx I.B I.zero N K R hr
  have hrat : RationalDiv K := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,_,h⟩,_⟩ := hr
    intro P
    obtain ⟨x,hx,_⟩ := h P
    exact ⟨x,by simpa using hx⟩
  obtain ⟨G,hG,_⟩ := restrictionExists hx N.comparison
    (qcOfRat D.factorial (ratAdd (ratAdd hrat (ratOfQC (D.factorial _ (primeIntegral L)))) I.rational)) hz
  have he := Adjunction.properUnique hx (rationalProper hG) hΔ
  rw [he] at hG
  obtain ⟨n,e,u,v,t,s,he',hu,hv,ht,⟨hX,hw,hK⟩,⟨hY,hs,hL⟩⟩ := hr
  let F : Frame X (n+1) := ⟨hX,(u/e) • wedge X (Fin.cons e t),hw,K,hK⟩
  let G : Frame N.T n := ⟨hY,v • wedge N.T s,hs,R,hL⟩
  have hK' : K L = -1 := by
    simp [Prime.divisor,I.zero] at hz
    linarith
  refine ⟨n,⟨⟨F,G,hl,?_,Δ,
    ⟨⟨hK',e,u,t,v,s,?_,he',hu,ht,rfl,rfl⟩,I.zero,D.floor.1.trans I.nonneg,hG⟩,hk⟩⟩⟩
  · exact ⟨n,e,u,v,t,s,he',hu,hv,ht,⟨hX,hw,hK⟩,⟨hY,hs,hL⟩⟩
  · intro he
    simp [he,ord] at he'

end BCHM.Comparison.FloorInput
end
