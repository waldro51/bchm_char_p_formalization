module

public import BCHM.Session4.StageFirstEffective
import BCHM.Session3.FlipOpen
import BCHM.Session5.MovContractions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1
variable {k : Type u} [Field k] {X Y U : Variety k} {π : X.S ⟶ U.S}
    {L : Divisor X} {R : Quotient π L}

theorem LocalStart.closed (A : LocalStart R) : IsClosed ({A.z} : Set A.U.S) := by
  have := A.openBase.1
  have he : A.j ⁻¹' {R.z} = ({A.z} : Set A.U.S) := by
    ext x
    exact A.centre ▸ (show A.j x = A.j A.z ↔ x = A.z from A.j.isOpenEmbedding.injective.eq_iff)
  rw [← he]
  exact R.closed.preimage A.j.continuous

theorem LocalStart.notGeneric (A : LocalStart R) (hd : 0 < topologicalKrullDim R.Y.S) :
    genericPoint A.U.S ≠ A.z := by
  have := A.openBase.1
  intro h
  have he : genericPoint R.Y.S = R.z := by
    rw [← genericPoint_eq_of_isOpenImmersion A.j, h, A.centre]
  have one (y : R.Y.S) : y = R.z :=
    (genericPoint_specializes y).mem_closed R.closed (Set.mem_singleton_iff.mpr he)
  have : Subsingleton R.Y.S := ⟨fun y t => (one y).trans (one t).symm⟩
  exact hd.not_ge (topologicalKrullDim_zero_of_discreteTopology _)

-- @supports bpf:replace
-- @proof bpf:effectiveFirst | 10096 | hard
/-- In positive base dimension the chosen closed point is not generic.
A hypersurface through it gives an effective representative of the
lowered adjoint over the base. -/
theorem firstEffective (A : LocalStart R) (hd : 0 < topologicalKrullDim R.Y.S) :
    ∃ D : Divisor A.X₁, 0 ≤ D ∧ QRel (A.extract.f ≫ A.f) A.adjoint D :=
  firstEffectiveOfNonGeneric A (A.notGeneric hd)

namespace First
variable {φ : BirationalContraction π} {D : Divisor X} {G : Divisor φ.Y}

private theorem frame (hx : IsNormal X.S) {m : ℕ} {t : X.F}
    (ht : Principal (m • D) t) (h : TransformsTo φ D G) :
    Principal (m • G) (φ.b.pull.symm (φ.a.pull t)) := by
  let f := φ.b.pull.symm (φ.a.pull t)
  refine ⟨(map_ne_zero _).mpr ((map_ne_zero _).mpr ht.1),fun Q => ?_⟩
  obtain ⟨J,hJ⟩ := (φ.b.primeOver φ.normal Q).exists
  let P : Prime X := ⟨_,φ.noExtraction J (by rw [hJ]; exact Q.property)⟩
  rw [Finsupp.smul_apply,h J P Q rfl hJ,← Finsupp.smul_apply,ht.2,
    ← φ.b.ord_pull φ.normal φ.normalW J Q hJ f,
    show φ.b.pull f = φ.a.pull t from φ.b.pull.apply_symm_apply _,
    φ.a.ord_pull hx φ.normalW J P rfl]

/-- The common principal frame rules out the loss of a source prime
with negative coefficient in that frame. -/
theorem retained (hx : IsNormal X.S) (S : Prime X)
    (ht : TransformsTo φ D G) (hn : Negative φ D G)
    (hl : QLin D (-(1/2 : ℝ) • S.divisor)) :
    ∃ (E : Prime φ.W) (T : Prime φ.Y), φ.a.f E.val = S.val ∧ φ.b.f E.val = T.val ∧
      TransformsTo φ S.divisor T.divisor ∧ QLin G (-(1/2 : ℝ) • T.divisor) := by
  obtain ⟨E,hE⟩ := (φ.a.primeOver hx S).exists
  obtain ⟨m,hm,t,htm⟩ := hl
  rw [← smul_sub] at htm
  have hsurv : Order.coheight (φ.b.f E.val) = 1 := by
    by_contra hlost
    obtain ⟨d,e,hd,he,hlt⟩ := hn.2 E (by rw [hE,S.property]) hlost
    have hD : d = D S := by
      obtain ⟨V,r,c,f,hv,_,hD,hd⟩ := hd
      rw [hE] at hv
      rw [hd,hD S hv]
      exact Finset.sum_congr rfl fun i _ => by rw [φ.a.ord_pull hx φ.normalW E S hE]
    have hG : TransformsTo φ (D - -(1/2 : ℝ) • S.divisor) G := by
      intro J P Q hp hq
      have hps : S ≠ P := by
        intro heq
        subst P
        have hje : J = E := (φ.a.primeOver hx S).unique hp hE
        exact hlost (by rw [← hje,hq,Q.property])
      rw [ht J P Q hp hq]
      simp [Prime.divisor,hps]
    have hpr := frame hx htm hG
    have heq : EquationOn (m • G) ⊤ (φ.b.pull.symm (φ.a.pull t)) :=
      ⟨hpr.1,fun Q _ => hpr.2 Q⟩
    have hmult : PullbackCoeff φ.b (m • G) E ((m:ℝ) * e) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      rw [show (m:ℝ) • G = G + ((m:ℝ)-1) • G by module,
        show (m:ℝ) * e = e + ((m:ℝ)-1) * e by ring]
      exact
        he.add_smul he ((m:ℝ)-1)
    have hmE := hmult.unique (heq.pullCoeff φ.b E (show φ.b.f E.val ∈ (⊤ : φ.Y.S.Opens) from trivial)) φ.normal
    rw [φ.b.pull.apply_symm_apply,φ.a.ord_pull hx φ.normalW E S hE,← htm.2 S] at hmE
    rw [Finsupp.smul_apply,nsmul_eq_mul,Finsupp.sub_apply,Finsupp.smul_apply,
      smul_eq_mul,show S.divisor S = 1 by simp [Prime.divisor]] at hmE
    have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
    linarith only [hmE,hp,mul_lt_mul_of_pos_left (hlt.trans_eq hD) hp]
  let T : Prime φ.Y := ⟨_,hsurv⟩
  have hS : TransformsTo φ S.divisor T.divisor := by
    intro J P Q hp hq
    have heq : T = Q ↔ S = P := by
      constructor
      · intro heq
        subst Q
        have hje : J = E := (φ.b.primeOver φ.normal T).unique hq rfl
        exact Subtype.ext (hE.symm.trans (hje ▸ hp : φ.a.f E.val = P.val))
      · intro heq
        subst P
        have hje : J = E := (φ.a.primeOver hx S).unique hp hE
        exact Subtype.ext (hje ▸ hq : φ.b.f E.val = Q.val)
    simp [Prime.divisor,Finsupp.single_apply,heq]
  refine ⟨E,T,hE,rfl,hS,m,hm,φ.b.pull.symm (φ.a.pull t),?_⟩
  rw [← smul_sub]
  apply frame hx htm
  intro J P Q hp hq
  rw [Finsupp.sub_apply,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,
    ht J P Q hp hq,hS J P Q hp hq]

end First
end BCHM.BPF
end
