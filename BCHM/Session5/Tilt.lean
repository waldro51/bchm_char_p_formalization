module
public import BCHM.Types.Quotient
public import BCHM.Session5.BigEffective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.IntegralSchemes

/-! A plt pair may have several disjoint coefficient-one components.
For the single-place tilt the other coefficients must drop below one. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Z : Variety k}

theorem kltUnderPlt [IsAlgClosed k] {K A B : Divisor X} (hp : Plt K A)
    (hq : QFactorial X) (hb : 0 ≤ B) (hle : B ≤ A) (hlt : ∀ P, B P < 1) :
    KltPair K B := by
  obtain ⟨hx,hk,hr⟩ := hp.1.2.1
  have hc := realCartierOfFactorial hq (K+B)
  refine ⟨⟨hx,hk,hc⟩,hb,fun T ht a => ?_⟩
  obtain ⟨L,⟨hL,hl⟩,_⟩ := canonicalLift a hx ht K hk
  obtain ⟨D,hd,_,hd'⟩ := pullbackExists hx ht a (K+B) hc
  refine ⟨L,hL,hl,fun E => ⟨D E,hd E,?_⟩⟩
  by_cases he : Order.coheight (a.f E.val) = 1
  · let P : Prime X := ⟨_,he⟩
    rw [hd' P E rfl,hl P E rfl,Finsupp.add_apply,add_comm (K P)]
    exact add_lt_add_left (hlt P) _
  obtain ⟨M,hm,_⟩ := pullbackExists hx ht a (K+A) hr
  have hpos := hp.2 T ht a E he (1 + L E - M E)
    ⟨L,hL,hl,by rw [sub_sub_cancel]; exact hm E⟩
  have hnon := ((hm E).add_smul (hd E) (-1)).nonneg hx
    (by rw [neg_one_smul,← sub_eq_add_neg,sub_nonneg]; exact add_le_add le_rfl hle)
  linarith

-- @proof nv:eq:tilt | 10968 | hard
/-- Subtracting half the marked prime and a vertical divisor gives a
klt pair with relatively effective adjoint if all coefficients of
`B - η • H` away from that prime are strictly below one. -/
theorem tiltAtPlace [IsAlgClosed k] (f : X.S ⟶ Z.S) (hf : Contraction f)
    (K B H P : Divisor X) (S : Prime X) (hp : Plt K (S.divisor + B))
    (hb : B S = 0) (hq : QFactorial X) (m η s : ℝ)
    (hη : 0 < η) (hh : 0 ≤ H ∧ η • H ≤ B)
    (hstrict : ∀ R, R ≠ S → (B - η • H) R < 1)
    (hv : ∀ E ∈ (H + S.divisor).support, f E.val ≠ genericPoint Z.S)
    (he : RelLinEq f (K + (S.divisor+B)) (m • (P - s • H))) (hl : RelLinEq f P 0) :
    let B' := S.divisor + B - η • H - (1/2 : ℝ) • S.divisor
    KltPair K B' ∧ RelLinEq f (K+B')
      (m • P - (η+m*s) • H - (1/2 : ℝ) • S.divisor) ∧ EffectiveOver f (K+B') := by
  let A := S.divisor + B
  let B' := A - η • H - (1/2 : ℝ) • S.divisor
  have hs (R : Prime X) : 0 ≤ S.divisor R := by
    simp only [Prime.divisor,Finsupp.single_apply]
    split <;> simp
  have ht (R : Prime X) : 0 ≤ (η • H) R :=
    (smul_nonneg hη.le hh.1) R
  have hnon : 0 ≤ B' := by
    intro R
    simp only [B',A,Finsupp.zero_apply,Finsupp.sub_apply,Finsupp.add_apply,
      Finsupp.smul_apply,smul_eq_mul]
    have h := hh.2 R
    rw [Finsupp.smul_apply,smul_eq_mul] at h
    linarith [hs R]
  have hle : B' ≤ A := by
    intro R
    simp only [B',Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul]
    have h := ht R
    rw [Finsupp.smul_apply,smul_eq_mul] at h
    linarith [hs R]
  have hlt (R : Prime X) : B' R < 1 := by
    by_cases hR : R = S
    · subst R
      have h := ht S
      rw [Finsupp.smul_apply,smul_eq_mul] at h
      simp only [B',A,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
        Prime.divisor,Finsupp.single_eq_same,hb]
      linarith
    · simpa [B',A,Prime.divisor,Finsupp.single_apply,hR,Ne.symm hR] using hstrict R hR
  have he' : RelLinEq f (K+B') (m • P - (η+m*s) • H - (1/2 : ℝ) • S.divisor) := by
    apply he.congrDiff
    unfold B' A
    rw [smul_sub,smul_smul,add_smul]
    abel
  refine ⟨kltUnderPlt hp hq hnon hle hlt,he',?_⟩
  let I := (H + S.divisor).support
  let V : Z.S.Opens := ⟨⋂ E ∈ I, (closure {f E.val})ᶜ,
    I.finite_toSet.isOpen_biInter (fun _ _ => isClosed_closure.isOpen_compl)⟩
  have hgen : genericPoint Z.S ∈ V := by
    refine Set.mem_iInter₂.mpr fun E hE hcl => ?_
    exact hv E hE ((specializes_iff_mem_closure.mpr hcl).antisymm
      (genericPoint_specializes _)).eq
  have : Surjective f := ⟨hf.2.2.1⟩
  have hη' : f (genericPoint X.S) ∈ V := by
    have hη : f (genericPoint X.S) = genericPoint Z.S :=
      ((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant f)
    rw [hη]
    exact hgen
  let D := m • (0 : Divisor X) - (η+m*s) • H - (1/2 : ℝ) • S.divisor
  have hD (E : Prime X) (hE : f E.val ∈ V) : 0 ≤ D E := by
    have hn : E ∉ I := fun h =>
      Set.mem_iInter₂.mp hE E h (subset_closure (Set.mem_singleton _))
    have h := Finsupp.notMem_support_iff.mp hn
    rw [Finsupp.add_apply] at h
    have hh' : (0 : ℝ) ≤ H E := hh.1 E
    have h1 : H E = 0 := by linarith [hs E]
    have h2 : S.divisor E = 0 := by linarith
    simp [D,h1,h2]
  obtain ⟨F,hF,hrel⟩ := Session5.clearVertical hp.1.2.1.1 V hη' hD
  exact ⟨F,hF,he'.trans ((((hl.smul m).sub (RelLinEq.refl f _)).sub
    (RelLinEq.refl f _)).trans hrel)⟩

alias tiltAtUniquePlace := tiltAtPlace

/-- Tilting only the marked component leaves the other coefficients
unchanged apart from the subtraction of `η • H`. -/
theorem tiltAtPlaceCriterion [IsAlgClosed k] (f : X.S ⟶ Z.S) (hf : Contraction f)
    (K B H P : Divisor X) (S : Prime X) (hp : Plt K (S.divisor + B))
    (hb : B S = 0) (hq : QFactorial X) (m η s : ℝ)
    (_hs : 0 < s) (_hm : 0 < m) (hη : 0 < η)
    (hh : 0 ≤ H ∧ η • H ≤ B) (hv : ∀ E ∈ (H + S.divisor).support,
      f E.val ≠ genericPoint Z.S)
    (he : RelLinEq f (K + (S.divisor+B)) (m • (P - s • H))) (hl : RelLinEq f P 0) :
    (let B' := S.divisor + B - η • H - (1/2 : ℝ) • S.divisor
     KltPair K B' ∧ RelLinEq f (K+B')
       (m • P - (η+m*s) • H - (1/2 : ℝ) • S.divisor) ∧ EffectiveOver f (K+B')) ↔
      ∀ R, R ≠ S → (B - η • H) R < 1 := by
  constructor
  · intro h R hR
    simpa [Prime.divisor,Finsupp.single_apply,hR,Ne.symm hR] using kltBelowOne K _ h.1 R
  · intro hstrict
    exact tiltAtPlace f hf K B H P S hp hb hq m η s hη hh hstrict hv he hl

end BCHM.NV
end
