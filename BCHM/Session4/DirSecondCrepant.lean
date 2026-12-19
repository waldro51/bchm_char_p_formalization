module

public import BCHM.Session4.DirSecondModel
public import BCHM.Session4.ExKltComparison
import BCHM.Session4.ExStepGeometry
import BCHM.Session4.StageRestrict
import BCHM.Session5.MovBases
import BCHM.Session4.DirSupport
public import BCHM.Session4.StageVerticalStein
import BCHM.Session1.SystemsTwists
import Mathlib.Tactic.Module

/-! Preserve the unperturbed adjoint through the second effective program.
The two Stein maps use the same local equations for the vertical
divisor. Transport the rational function in the principal relation
through the common graph, keeping that vertical divisor marked. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Second
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}
    {D F S K B : Divisor X} {P : Divisor U}

theorem restrictionDegree (hx : IsNormal X.S) (hc : Contraction π)
    (hp : RCartier P) (hr : Restricts π P S)
    (C : Curve X) (hv : C.Vertical π) : degree C S = 0 := by
  have he := NV.mapDegRestriction hx hx hc.2.1 C C.overK hc.1.2 hr
  exact he.trans (NV.mapDegVertical hx C (f := C.f ≫ π) hv hp)

theorem verticalNumerical (hx : IsNormal X.S) (hc : Contraction π)
    (hp : RCartier P) (hr : Restricts π P S)
    (hs : RCartier S) (hd : RCartier D) (hl : QLin D (-(1/2 : ℝ) • S)) :
    NumEq π D 0 := by
  obtain ⟨m,hm,t,ht⟩ := hl
  have hq : QRel π D (-(1/2 : ℝ) • S) :=
    ⟨m,0,hm,Bounded.twistZero π,t,by simpa using ht⟩
  rw [NumEq,sub_zero]
  refine ⟨hd,fun C hv => ?_⟩
  rw [degreeEqQRel hx C hd (realSmul hs _) hq hv,degree_smul hx C hs,
    restrictionDegree hx hc hp hr C hv,mul_zero]

theorem verticalPull (hx : IsNormal X.S) (hc : Contraction π)
    (hq : QCartier P) (he : 0 ≤ P) :
    ∃ S, QCartier S ∧ 0 ≤ S ∧ support S = π ⁻¹' support P ∧ Restricts π P S ∧ ProperRestriction π P S := by
  obtain ⟨m,hm,hP⟩ := hq
  have hη : π (genericPoint X.S) ∉ support (m • P) := by
    obtain ⟨x,hx'⟩ := hc.2.2.1 (genericPoint U.S)
    have hη := (genericPoint_specializes x).map π.continuous
    rw [hx'] at hη
    rw [(hη.antisymm (genericPoint_specializes _)).eq]
    exact Session3.genericOutside _
  obtain ⟨G,hG,hact,hg,hs⟩ := properEffectiveCartier hx hc.2.1 hP (nsmul_nonneg he m) hη
  let S := (m : ℝ)⁻¹ • G
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have heq : m • S = G := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; exact smul_inv_smul₀ hm'.ne' _
  refine ⟨S,⟨m,hm,heq.symm ▸ hG.2.1⟩,smul_nonneg (inv_nonneg.mpr hm'.le) hg,?_,
    ⟨1,fun _ => (m : ℝ)⁻¹,fun _ => m • P,fun _ => G,fun _ => hG,?_,by simp [S]⟩,?_⟩
  · have hS : S.support = G.support := by ext E; simp [S,hm'.ne']
    have hP' : (m • P).support = P.support := by
      ext E
      simp [← Nat.cast_smul_eq_nsmul ℝ,hm'.ne']
    simp only [support,hS,hP'] at hs ⊢
    exact hs
  · rw [Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hm'.ne']
  · simpa only [S,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hm'.ne'] using
      properRestrictionScale hact (m : ℝ)⁻¹

theorem sameVertical (hx : IsNormal X.S) (hc : Contraction π)
    (hs : ProperRestriction π P S) (hsr : RCartier S)
    (φ : BirationalContraction π) (ht : Contraction φ.ρ) {T : Divisor φ.Y}
    (hu : ProperRestriction φ.ρ P T) (hT : RCartier T) :
    TransformsTo φ S T ∧ ∃ N : Divisor φ.W, PullsTo φ.a S N ∧ PullsTo φ.b T N := by
  obtain ⟨A,hA,_,hAp⟩ := pullbackExists hx φ.normalW φ.a S hsr
  obtain ⟨B,hB,_,hBp⟩ := pullbackExists φ.normal φ.normalW φ.b T hT
  have ha := NV.properComposition hc.2.2.1 (Resolution.surjective φ.a) hc.2.1 hx hs
    (NV.pullProper φ.a hx φ.normalW hsr hA)
  have hb := NV.properComposition ht.2.2.1 (Resolution.surjective φ.b) ht.2.1 φ.normal hu
    (NV.pullProper φ.b φ.normal φ.normalW hT hB)
  rw [φ.overBase] at ha
  obtain rfl := NV.properUnique (ht.2.2.1.comp (Resolution.surjective φ.b) :
    Function.Surjective (φ.b.f ≫ φ.ρ)) ht.2.1 ha hb
  exact ⟨fun E Q R hQ hR => (hBp R E hR).symm.trans (hAp Q E hQ),_,hA,hB⟩

theorem principalComparison (φ : BirationalContraction π)
    (hl : QLin D (-(1/2 : ℝ) • S)) {T : Divisor φ.Y} (hT : RCartier T)
    {N : Divisor φ.W} (hN : PullsTo φ.a S N) (hN' : PullsTo φ.b T N) :
    ∃ J : Divisor φ.Y, RCartier J ∧ QLin J (-(1/2 : ℝ) • T) ∧
      ∃ M : Divisor φ.W, PullsTo φ.a D M ∧ PullsTo φ.b J M := by
  obtain ⟨m,hm,s,hs⟩ := hl
  obtain ⟨t,he⟩ := φ.b.pull.surjective (φ.a.pull s)
  have ht : t ≠ 0 := (map_ne_zero_iff _ φ.b.pull.injective).mp
    (he.symm ▸ (map_ne_zero φ.a.pull).mpr hs.1)
  obtain ⟨F,hF,_⟩ := principalExists t ht
  obtain ⟨G,hG,_⟩ := principalExists (φ.a.pull s) ((map_ne_zero _).mpr hs.1)
  have hFG := Directed.principal_pull φ.a hs hG
  have hFG' := Directed.principal_pull φ.b hF (show Principal G (φ.b.pull t) by rwa [he])
  let J := (m : ℝ)⁻¹ • F + (-(1/2 : ℝ)) • T
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine ⟨J,realAdd (realSmul (realCartier (NV.principalCartier hF)) _) (realSmul hT _),
    ⟨m,hm,t,?_⟩,(m : ℝ)⁻¹ • G + (-(1/2 : ℝ)) • N,?_,?_⟩
  · rw [← smul_sub,show J - (-(1/2 : ℝ)) • T = (m : ℝ)⁻¹ • F by unfold J; abel,
      ← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ hm']
    exact hF
  · rw [← smul_sub,← Nat.cast_smul_eq_nsmul ℝ] at hFG
    have h := pullsSmul φ.a hFG (m : ℝ)⁻¹
    rw [inv_smul_smul₀ hm'] at h
    simpa only [sub_add_cancel] using pullbackLinear φ.a _ _ _ _ h hN (-(1/2 : ℝ))
  · exact pullbackLinear φ.b _ _ _ _ (pullsSmul φ.b hFG' _) hN' _

set_option maxHeartbeats 1000000 in
theorem crepant (hc : Contraction π)
    (hr : ProperRestriction π P S) (hs : RCartier S) (hk : KltPair K B)
    (hl : QLin (K+B) (-(1/2 : ℝ) • S))
    (φ : BirationalContraction π) (ht : Contraction φ.ρ) {T : Divisor φ.Y}
    (hu : ProperRestriction φ.ρ P T) (hT : QCartier T) :
    TransformsTo φ S T ∧ ∃ L G : Divisor φ.Y,
      TransformsTo φ K L ∧ TransformsTo φ B G ∧ KltPair L G ∧
      QLin (L+G) (-(1/2 : ℝ) • T) ∧
      ∃ M : Divisor φ.W, PullsTo φ.a (K+B) M ∧ PullsTo φ.b (L+G) M := by
  have hx := hk.1.1
  obtain ⟨hSt,N,hN,hN'⟩ := sameVertical hx hc hr hs φ ht hu (realOfQ hT)
  obtain ⟨J,hJr,hlin,M,hM,hJ⟩ := principalComparison φ hl (realOfQ hT) hN hN'
  have hMa := hM.pushesTo hx φ.normalW
  obtain ⟨Z,⟨hZ,hZa⟩,_⟩ := canonicalLift φ.a hx φ.normalW K hk.1.2.1
  obtain ⟨L,hL,hZb⟩ := Scaling.canonical_down φ.b φ.normalW φ.normal hZ
  have htL : TransformsTo φ K L := fun E Q R hQ hR =>
    (hZb R E hR).symm.trans (hZa Q E hQ)
  have htJ : TransformsTo φ (K+B) J := fun E Q R hQ hR =>
    (hJ.pushesTo φ.normal φ.normalW R E hR).symm.trans (hMa Q E hQ)
  let G := J-L
  have hsum : L+G = J := by unfold G; abel
  have htG : TransformsTo φ B G := by
    intro E Q R hQ hR
    simp [G,htJ E Q R hQ hR,htL E Q R hQ hR]
  have hG : 0 ≤ G := by
    intro Q
    obtain ⟨E,hE⟩ := (φ.b.primeOver φ.normal Q).exists
    let P' : Prime X := ⟨_,φ.noExtraction E (by rw [hE]; exact Q.property)⟩
    rw [htG E P' Q rfl hE]
    exact hk.2.1 P'
  have hLG : RCartier (L+G) := hsum.symm ▸ hJr
  have hK := kltFromComparison φ K B hk L G hL htL hLG M M hM (hsum.symm ▸ hJ) le_rfl
  exact ⟨hSt,L,G,htL,htG,⟨⟨φ.normal,hL,hLG⟩,hG,hK⟩,hsum.symm ▸ hlin,M,hM,hsum.symm ▸ hJ⟩

end BCHM.BPF.Second
end
