module

public import BCHM.Session4.ExPullback
public import BCHM.Session4.ExDimension
public import BCHM.Session4.StageRestrict
public import BCHM.Session3.FlipOpen
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Patch
open Session1 Session3.Open Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z W U : Variety k}
    {K Θ L : Divisor X} {S D K' E : Divisor Y}

theorem onOld (r : Modification Z X) (b : Modification Z Y)
    (i : W.S ⟶ X.S) (j : W.S ⟶ Y.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (hx : IsNormal X.S) (he : ∀ z x, r.f z = i x → b.f z = j x)
    {N : Divisor Z} (hk : PushesTo r N K) (hk' : PushesTo b N K') :
    divisor j K' = divisor i K := by
  ext P
  obtain ⟨Q,hQ⟩ := (r.primeOver hx (prime i P)).exists
  exact (hk' (prime j P) Q (he _ _ hQ)).symm.trans (hk _ _ hQ)

theorem zeroOff (j : W.S ⟶ Y.S) [IsOpenImmersion j] (hs : Set.range j = (support S)ᶜ) :
    divisor j S = 0 := by
  ext P
  rw [coeff,Finsupp.zero_apply]
  apply Finsupp.notMem_support_iff.mp
  intro hp
  have hm := hs.subset (show j P.val ∈ Set.range j from ⟨_,rfl⟩)
  exact hm (Set.mem_iUnion₂.mpr ⟨prime j P,hp,subset_closure (Set.mem_singleton _)⟩)

theorem samePrincipal (r : Modification Z X) (b : Modification Z Y)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hz : IsNormal Z.S) {m : ℕ}
    {H F : Divisor Z} (hH : PullsTo r L H) (hb : PullsTo b D H)
    (hF : PullsTo r (K+Θ) F) (hE : PushesTo b F E)
    (h : QLin (K+Θ) (m • L)) :
    QLin (E-(1/2 : ℝ) • S) (m • D - (1/2 : ℝ) • S) := by
  obtain ⟨n,hn,u,hu,he⟩ := h
  have hv : r.pull u ≠ 0 := (map_ne_zero _).mpr hu
  have h₁ : PullsTo r (m • L) (m • H) := by
    simpa only [Nat.cast_smul_eq_nsmul ℝ] using pullsSmul r hH (m : ℝ)
  have h₂ : PullsTo r (n • (K+Θ) - n • (m • L)) (n • F - n • (m • H)) := by
    simpa only [Nat.cast_smul_eq_nsmul ℝ,smul_sub] using
      pullsSmul r (pullsSub r hF h₁) (n : ℝ)
  have hv' : EquationOn (n • (K+Θ) - n • (m • L)) ⊤ u := ⟨hu,fun P _ => he P⟩
  refine ⟨n,hn,b.pull.symm (r.pull u),(map_ne_zero _).mpr hv,fun P => ?_⟩
  obtain ⟨Q,hQ⟩ := (b.primeOver hy P).exists
  have eq := (h₂ Q).unique (hv'.pullCoeff r Q trivial) hx
  simp only [Finsupp.sub_apply,Finsupp.smul_apply,hE P Q hQ,hb.pushesTo hy hz P Q hQ] at eq
  rw [← b.ord_pull hy hz Q P hQ,b.pull.apply_symm_apply]
  simp only [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,smul_eq_mul] at eq ⊢
  linarith

theorem realFromEquivalence {D E : Divisor Y} (he : RCartier E) (h : QLin D E) :
    RCartier D := by
  obtain ⟨m,hm,t,ht⟩ := h
  have hr := realCartier (cartierPrincipal ht)
  have hd := realAdd hr (realSmul he (m : ℝ))
  rw [Nat.cast_smul_eq_nsmul ℝ,sub_add_cancel] at hd
  have hg := realSmul hd (m : ℝ)⁻¹
  rwa [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')] at hg

theorem degreeAdjoint (hy : IsNormal Y.S) (hd : RCartier D) (hs : RCartier S)
    {m : ℕ} (h : QLin E (m • D - (1/2 : ℝ) • S))
    (C : Curve Y) (hc : degree C D = 0) (hle : degree C S ≤ 0) : 0 ≤ degree C E := by
  have hm : RCartier (m • D) := by
    simpa only [Nat.cast_smul_eq_nsmul ℝ] using realSmul hd (m : ℝ)
  have ht := realSub hm (realSmul hs (1/2))
  have he := realFromEquivalence ht h
  obtain ⟨n,hn,t,hp⟩ := h
  have eq := degreePrincipal hy C hp
  rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ n,
    degreeSub hy C (realSmul he _) (realSmul ht _),degree_smul hy C he,degree_smul hy C ht,
    degreeSub hy C hm (realSmul hs _),degree_smul hy C hs,← Nat.cast_smul_eq_nsmul ℝ,
    degree_smul hy C hd,hc,mul_zero] at eq
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  apply nonneg_of_mul_nonneg_right _ hn'
  nlinarith

end BCHM.BPF.Patch
end
