module
public import BCHM.Session3.GraphRay
public import BCHM.Types.Comparison
import BCHM.Session4.ExPullback
import BCHM.Session4.StageRestrict
import BCHM.Session4.DirSupport
import Mathlib.Tactic.Linarith

/-! A single rational principal correction controls all the graph models.
The positive part of the corrected adjoint consists of exactly the primes
exceptional over the original affine base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison
variable {k : Type u} [Field k] {X W V : Variety k}
  {K B P : Divisor X} {L Θ : Divisor W}

theorem qprincipal_pull (a : Modification X W) (hw : IsNormal W.S)
    (h : QPrincipal L) (hp : PullsTo a L P) : QPrincipal P := by
  obtain ⟨m,t,hm,ht⟩ := h
  obtain ⟨G,hG,_⟩ := principalExists (a.pull t) ((map_ne_zero _).mpr ht.1)
  have hG' := Directed.principal_pull a ht hG
  have hp' : PullsTo a (m • L) (m • P) := by
    simpa only [Nat.cast_smul_eq_nsmul] using Session4.pullsSmul a hp m
  have he : m • P = G := by
    ext Q
    exact (hp' Q).unique (hG' Q) hw
  exact ⟨m,a.pull t,hm,he.symm ▸ hG⟩

theorem num_of_qprincipal [IsAlgClosed k] (hx : IsNormal X.S) (hf : QFactorial X)
    (π : X.S ⟶ V.S) (D H : Divisor X) (hp : QPrincipal (D-H)) : NumEq π D H := by
  obtain ⟨m,z,hm,hz⟩ := hp
  have rc := realCartierOfFactorial hf (D-H)
  refine ⟨rc,fun C _ => ?_⟩
  have h := BPF.degreePrincipal hx C hz
  rw [← Nat.cast_smul_eq_nsmul ℝ,Session1.degree_smul hx C rc] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hm.ne')

structure GraphAdjoint (a : Modification X W) (K B E : Divisor X) : Prop where
  principal : QPrincipal (K+B-E)
  effective : 0 ≤ E
  positive : ∀ P : Prime X, 0 < E P ↔ Exceptional a P
  reduced : ∀ P : Prime X, Exceptional a P → B P = 1

theorem graph_adjoint (a : Modification X W) (hx : IsNormal X.S)
    (h : Plt L Θ) (hL : QPrincipal (L+Θ)) (hk : IsCanonical K)
    (hK : PushesTo a K L) (hB : PushesTo a B Θ)
    (hfloor : ∀ Q, Exceptional a Q → B Q = 1) : ∃ E, GraphAdjoint a K B E := by
  have hw := h.1.2.1.1
  obtain ⟨A,hA,_,hA'⟩ := pullbackExists hw hx a (L+Θ) h.1.2.1.2.2
  let E := K+B-A
  have zero (Q : Prime X) (hq : ¬Exceptional a Q) : E Q = 0 := by
    have hc : Order.coheight (a.f Q.val) = 1 := by simpa [Exceptional] using hq
    let T : Prime W := ⟨_,hc⟩
    simp only [E,Finsupp.sub_apply,Finsupp.add_apply,hK T Q rfl,hB T Q rfl,
      hA' T Q rfl,sub_self]
  have pos (Q : Prime X) (hq : Exceptional a Q) : 0 < E Q := by
    refine h.2 X hx a Q hq _ ⟨K,hk,hK,?_⟩
    rw [show 1 + K Q - E Q = A Q by
      simp only [E,Finsupp.sub_apply,Finsupp.add_apply,hfloor Q hq]; ring]
    exact hA Q
  refine ⟨E,?_,fun Q => ?_,fun Q => ⟨fun hpos => ?_,pos Q⟩,hfloor⟩
  · simpa only [E,sub_sub_cancel] using qprincipal_pull a hw hL hA
  · by_cases hq : Exceptional a Q
    · exact (pos Q hq).le
    · exact (zero Q hq).symm.le
  · exact by_contra fun hq => hpos.ne' (zero Q hq)

theorem GraphAdjoint.form [IsAlgClosed k] {a : Modification X W} {E : Divisor X}
    (h : GraphAdjoint a K B E) (hx : IsNormal X.S) (hf : QFactorial X) (π : X.S ⟶ V.S) :
    FloorForm π B (K+B) E := by
  exact ⟨h.effective,fun Q hQ => h.reduced Q ((h.positive Q).mp
    (lt_of_le_of_ne (h.effective Q) hQ.symm)),num_of_qprincipal hx hf π _ _ h.principal⟩

/-- A principal correction on a common model continues to be principal
on a target which extracts no divisor. -/
theorem qprincipal_transform {π : X.S ⟶ V.S} (φ : BirationalContraction π)
    (hx : IsNormal X.S) {A : Divisor X} {C : Divisor φ.Y} (hA : QPrincipal A)
    (hC : TransformsTo φ A C) : QPrincipal C := by
  obtain ⟨m,t,hm,ht⟩ := hA
  let f := φ.b.pull.symm (φ.a.pull t)
  refine ⟨m,f,hm,(map_ne_zero _).mpr ((map_ne_zero _).mpr ht.1),fun Q => ?_⟩
  obtain ⟨J,hJ⟩ := (φ.b.primeOver φ.normal Q).exists
  let R : Prime X := ⟨φ.a.f J.val,φ.noExtraction J (by rw [hJ]; exact Q.property)⟩
  rw [Finsupp.smul_apply,hC J R Q rfl hJ,← Finsupp.smul_apply,ht.2,
    ← φ.b.ord_pull φ.normal φ.normalW J Q hJ f,
    show φ.b.pull f = φ.a.pull t from φ.b.pull.apply_symm_apply _,
    φ.a.ord_pull hx φ.normalW J R rfl]

theorem GraphAdjoint.transform {π : X.S ⟶ V.S} (φ : BirationalContraction π)
    {a : Modification X W} {E : Divisor X} (h : GraphAdjoint a K B E)
    (hx : IsNormal X.S) (b : Modification φ.Y W) (he : φ.a.f ≫ a.f = φ.b.f ≫ b.f)
    {K' B' E' : Divisor φ.Y} (hk : TransformsTo φ K K')
    (hb : TransformsTo φ B B') (he' : TransformsTo φ E E') : GraphAdjoint b K' B' E' := by
  have lift (Q : Prime φ.Y) : ∃ P : Prime X, a.f P.val = b.f Q.val ∧
      B' Q = B P ∧ E' Q = E P := by
    obtain ⟨J,hJ⟩ := (φ.b.primeOver φ.normal Q).exists
    let P : Prime X := ⟨φ.a.f J.val,φ.noExtraction J (by rw [hJ]; exact Q.property)⟩
    refine ⟨P,?_,hb J P Q rfl hJ,he' J P Q rfl hJ⟩
    change (φ.a.f ≫ a.f) J.val = _
    rw [he,Scheme.Hom.comp_apply,hJ]
  constructor
  · refine qprincipal_transform φ hx h.principal fun J P Q hj hq => ?_
    simp only [Finsupp.sub_apply,Finsupp.add_apply,hk J P Q hj hq,hb J P Q hj hq,he' J P Q hj hq]
  · intro Q
    obtain ⟨P,_,_,hp⟩ := lift Q
    exact (h.effective P).trans_eq hp.symm
  · intro Q
    obtain ⟨P,heq,_,hp⟩ := lift Q
    rw [hp,h.positive P,Exceptional,Exceptional,heq]
  · intro Q hQ
    obtain ⟨P,heq,hp,_⟩ := lift Q
    exact hp.trans (h.reduced P (by rwa [Exceptional,heq]))

end BCHM.Graphs
end
