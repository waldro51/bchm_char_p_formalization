module
public import BCHM.Session5.Twists
public import BCHM.Session5.Box
public import BCHM.Session5.Relative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scaling a model inequality by a positive constant and translating
by the same system of base twists on both models preserve its signs. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session5
variable {k : Type u} [Field k] {X Y U : Variety k} {π : X.S ⟶ U.S}
variable {D H : Divisor X} {c : ℝ}

theorem scaledNegative (hx : IsNormal X.S) (φ : BirationalContraction π)
    {D' H' : Divisor φ.Y} (hc : 0 < c)
    (h : Negative φ D D') (hr : RCartier H) (hr' : RCartier H')
    {L : Divisor φ.W} (ha : PullsTo φ.a (D - c • H) L)
    (hb : PullsTo φ.b (D' - c • H') L) : Negative φ H H' := by
  obtain ⟨A,hA,_⟩ := pullbackExists hx φ.normalW φ.a H hr
  obtain ⟨B,hB,_⟩ := pullbackExists φ.normal φ.normalW φ.b H' hr'
  have eq (E : Prime φ.W) {d e : ℝ}
      (hd : PullbackCoeff φ.a D E d) (he : PullbackCoeff φ.b D' E e) :
      d - c * A E = e - c * B E := by
    have hd' := hd.add_smul (hA E) (-c)
    have he' := he.add_smul (hB E) (-c)
    rw [neg_smul, ← sub_eq_add_neg, neg_mul, ← sub_eq_add_neg] at hd' he'
    exact (hd'.unique (ha E) hx).trans (he'.unique (hb E) φ.normal).symm
  refine ⟨⟨hr',fun E => ?_⟩, fun E hE hQ => ?_⟩
  · obtain ⟨d,e,hd,he,hle,heq⟩ := h.1.2 E
    have hh := eq E hd he
    refine ⟨A E,B E,hA E,hB E,(mul_le_mul_iff_right₀ hc).mp ?_,fun hE => ?_⟩
    · linarith
    · exact mul_left_cancel₀ hc.ne' (by linarith [heq hE])
  · obtain ⟨d,e,hd,he,hlt⟩ := h.2 E hE hQ
    have hh := eq E hd he
    exact ⟨A E,B E,hA E,hB E,(mul_lt_mul_iff_right₀ hc).mp (by linarith)⟩

theorem scaledNef [IsAlgClosed k] (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (hc : 0 < c) (h : Nef π D) (hh : RCartier H) (he : RelLinEq π D (c • H)) :
    Nef π H := by
  have hnum := numericalOfLinear π hπ hx _ _ he
  apply (nefCurveCriterion π hπ hx H hh).mpr
  intro C hC
  have hn := (nefCurveCriterion π hπ hx D h.1).mp h C hC
  rw [Session1.degree_eq hx h.1 (Session1.realSmul hh c) hnum hC,
    Session1.degree_smul hx C hh] at hn
  exact nonneg_of_mul_nonneg_right hn hc

theorem scaledSemiample (hc : 0 < c) (h : Semiample π D) (he : RelLinEq π D (c • H)) :
    Semiample π H := by
  obtain ⟨n,t,A,ha,hA⟩ := h
  refine ⟨n, fun i => c⁻¹ * t i, A,
    fun i => ⟨mul_pos (inv_pos.mpr hc) (ha i).1, (ha i).2⟩, ?_⟩
  have h' := (he.symm.trans hA).smul c⁻¹
  simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, Finset.smul_sum] using h'

variable {K B G : Divisor X}

theorem cancelModel [IsAlgClosed k] (hb : KltPair K B) (hle : B ≤ G) (hc : 0 < c)
    (he : RelLinEq π (K+G) (c • (K+B))) (φ : BirationalContraction π)
    (hm : LogTerminalModel φ K G) :
    LogTerminalModel φ K B ∧
      ∀ D, TransformsTo φ (K+G) D → Semiample φ.ρ D →
        ∃ H, TransformsTo φ (K+B) H ∧ Semiample φ.ρ H := by
  obtain ⟨hf,L,Q,hL,hk,hg,hn,hklt,hneg,hnef⟩ := hm
  obtain ⟨P,hp,_⟩ := transformUnique hb.1.1 φ B
  have ht : 0 ≤ P ∧ P ≤ Q := by
    suffices h : ∀ R, 0 ≤ P R ∧ P R ≤ Q R from ⟨fun R => (h R).1,fun R => (h R).2⟩
    intro R
    obtain ⟨E,hE,_⟩ := φ.b.primeOver φ.normal R
    let S : Prime X := ⟨_,φ.noExtraction E (by rw [hE]; exact R.property)⟩
    rw [hp E S R rfl hE,hg E S R rfl hE]
    exact ⟨hb.2.1 S,hle S⟩
  have hk' := kltDown hf (show KltPair L Q from
    ⟨⟨φ.normal,hL,hneg.1.1⟩,hn,hklt⟩) ht.1 ht.2
  have h₁ : TransformsTo φ (K+G) (L+Q) := by
    intro E S R hS hR
    rw [Finsupp.add_apply, Finsupp.add_apply, hk E S R hS hR, hg E S R hS hR]
  have h₂ : TransformsTo φ (K+B) (L+P) := by
    intro E S R hS hR
    rw [Finsupp.add_apply, Finsupp.add_apply, hk E S R hS hR, hp E S R hS hR]
  have h₃ : TransformsTo φ (c • (K+B)) (c • (L+P)) := by
    intro E S R hS hR
    rw [Finsupp.smul_apply, Finsupp.smul_apply, h₂ E S R hS hR]
  obtain ⟨he',A,ha,hb'⟩ := transportRelation hb.1.1 φ he h₁ h₃
  refine ⟨⟨hf,L,P,hL,hk,hp,ht.1,hk'.2.2,
    scaledNegative hb.1.1 φ hc hneg hb.1.2.2 hk'.1.2.2 ha hb',
    scaledNef φ.projective φ.normal hc hnef hk'.1.2.2 he'⟩, ?_⟩
  intro D hd hs
  have heq : D = L+Q := (transformUnique hb.1.1 φ (K+G)).unique hd h₁
  subst D
  exact ⟨_, h₂, scaledSemiample hc hs he'⟩

end BCHM.Session5
end
end
