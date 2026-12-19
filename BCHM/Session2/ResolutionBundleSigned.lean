module

public import BCHM.Session2.ResolutionBundleCentre
import BCHM.Session2.BundleIntegral
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The signed charts. On a trivializing affine open, integrality of
the rescaled polynomial is exactly the section inequality on each
coefficient. Uniqueness of coefficients glues this test on arbitrary
affine opens, with no separability condition on the Cartier index. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.BundleModel

variable {k : Type u} [Field k] {S X T : Variety k} {N : Divisor S} {d : ℕ}

open Polynomial

private theorem mem_iff_ord (hn : IsNormal S.S) (V : S.S.affineOpens) [Nonempty V.val]
    (x : S.F) (hx : x ≠ 0) : x ∈ ring (S := S) V ↔
    ∀ P : Prime S, P.val ∈ V.val → 0 ≤ (ord P x : ℝ) := by
  constructor
  · rintro ⟨g,hg⟩ P hP
    have e := (S.S.algebraMap_germ_eq_germToFunctionField hP g).trans hg
    have h0 : S.S.presheaf.germ V.val P.val hP g ≠ 0 := by
      intro he
      rw [he,map_zero] at e
      exact hx e.symm
    rw [← e]
    exact_mod_cast Scheme.ord_algebraMap_nonneg h0
  intro h
  obtain ⟨g,hg⟩ := exists_regular_section hn V.val x (fun P hP => by exact_mod_cast h P hP)
  exact ⟨g,hg⟩

namespace Frame
variable {F : Frame N d}

theorem coeff (hn : IsNormal S.S) (σ : Bool) (i : F.I)
    (V : S.S.affineOpens) [Nonempty V.val] (hV : V.val ≤ F.U i) (j : ℕ) (c : S.F) :
    c ^ d * (F.w σ i ^ j)⁻¹ ∈ ring (S := S) V ↔
      ∀ x ∈ V.val, Local ((sign σ * (j : ℤ)) • N) x c := by
  have hd := F.pos
  by_cases hc : c = 0
  · simp [hc,zero_pow hd.ne',Local]
  have h0 := mul_ne_zero (pow_ne_zero d hc) (inv_ne_zero (pow_ne_zero j (F.w_ne σ i)))
  rw [mem_iff_ord hn V _ h0]
  have hpos : 0 < (d : ℝ) := by exact_mod_cast hd
  have he (P : Prime S) (hP : P.val ∈ V.val) :
      (ord P (c ^ d * (F.w σ i ^ j)⁻¹) : ℝ) =
        d * ((ord P c : ℝ) + ((sign σ * (j : ℤ)) • N) P) := by
    have hw := F.w_order σ i P (hV hP)
    unfold ord at hw ⊢
    rw [Scheme.ord_mul (pow_ne_zero d hc) (inv_ne_zero (pow_ne_zero j (F.w_ne σ i))),
      Scheme.ord_inv,Scheme.ord_pow,Scheme.ord_pow,Finsupp.smul_apply,zsmul_eq_mul]
    push_cast
    rw [hw]
    ring
  refine ⟨fun h x hx => .inr (fun P hp => ?_),fun h P hP => ?_⟩
  · have hP := hp.mem_open V.val.isOpen hx
    exact nonneg_of_mul_nonneg_right ((he P hP) ▸ h P hP) hpos
  rw [he P hP]
  exact mul_nonneg hpos.le ((h _ hP).resolve_left hc P (specializes_refl _))

namespace Model
variable (M : F.Model)

theorem z_parameter (σ : Bool) : Parameter M.ι (M.z σ) := by
  cases σ
  · simpa [z,sign] using M.param.inv
  simpa [z,sign] using M.param

private def expansion (σ : Bool) (V : S.S.Opens) (f : M.T.F) : Prop :=
  ∃ (m : ℕ) (c : Fin m → S.F),
    (∀ j x, x ∈ V → Local ((sign σ * (j.val : ℤ)) • N) x (c j)) ∧
    f = ∑ j, M.ι (c j) * M.z σ ^ j.val

private theorem expansion_local (hn : IsNormal S.S) (σ : Bool) (i : F.I)
    (V : S.S.affineOpens) [Nonempty V.val] (hV : V.val ≤ F.U i) (f : M.T.F) :
    (∀ x ∈ M.U σ, M.π x ∈ V.val → Reg x f) ↔ M.expansion σ V.val f := by
  obtain ⟨ha,hb⟩ := ring_normal hn V
  rw [M.regular_iff_integral hn σ i V hV f,r,BundleIntegral.criterion
    (ring V) M.ι _ (M.z_parameter σ).trans (M.z_parameter σ).rational _ (F.w_ne σ i) d F.pos f]
  simp only [expansion,coeff hn σ i V hV]

private theorem expansion_unique (σ : Bool) (V : S.S.Opens) (f : M.T.F)
    (h : M.expansion σ V f) :
    ∃ p : Polynomial S.F, p.eval₂ M.ι (M.z σ) = f ∧
      ∀ (j : ℕ) x, x ∈ V → Local ((sign σ * (j : ℤ)) • N) x (p.coeff j) := by
  obtain ⟨m,c,hc,he⟩ := h
  let v := eval₂RingHom M.ι (M.z σ)
  refine ⟨∑ j, C (c j) * Polynomial.X ^ j.val,?_,fun j => ?_⟩
  · change v _ = f
    rw [map_sum]
    simpa only [map_mul,map_pow,v,coe_eval₂RingHom,eval₂_C,eval₂_X] using he.symm
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hj : j < m
  · rw [Finset.sum_eq_single (⟨j,hj⟩ : Fin m)]
    · simpa using hc ⟨j,hj⟩
    · intro l _ hl
      exact if_neg (fun e => hl (Fin.ext e.symm))
    · simp
  rw [Finset.sum_eq_zero (fun l _ => if_neg (show j ≠ l.val from
    fun h => hj (h.symm ▸ l.isLt)))]
  exact fun _ _ => .inl rfl

private theorem expansion_on (hn : IsNormal S.S) (σ : Bool)
    (V : S.S.affineOpens) (hV : Nonempty V.val) (f : M.T.F) :
    (∀ x ∈ M.U σ, M.π x ∈ V.val → Reg x f) ↔ M.expansion σ V.val f := by
  constructor
  · intro h
    have hp (x : S.S) (hx : x ∈ V.val) :
        ∃ p : Polynomial S.F, p.eval₂ M.ι (M.z σ) = f ∧
          ∀ j : ℕ, Local ((sign σ * (j : ℤ)) • N) x (p.coeff j) := by
      obtain ⟨i,hi⟩ := F.cover x
      obtain ⟨W,hW,hw,le⟩ := exists_isAffineOpen_mem_and_subset
        (show x ∈ F.U i ⊓ V.val from ⟨hi,hx⟩)
      have : Nonempty W := ⟨⟨x,hw⟩⟩
      obtain ⟨p,he,hp⟩ := M.expansion_unique σ W f
        ((M.expansion_local hn σ i ⟨W,hW⟩ (le.trans inf_le_left) f).mp
          (fun y hy hv => h y hy (le hv).2))
      exact ⟨_,he,fun j => hp j x hw⟩
    obtain ⟨x,hx⟩ := Classical.arbitrary V.val
    obtain ⟨p,he,_⟩ := hp x hx
    refine ⟨p.natDegree+1,fun j => p.coeff j.val,fun j y hy => ?_,?_⟩
    · obtain ⟨q,hq,hq'⟩ := hp y hy
      have h : p = q := by
        apply sub_eq_zero.mp
        apply (M.z_parameter σ).trans
        rw [eval₂_sub,he,hq,sub_self]
      exact (congrArg (fun t : Polynomial S.F =>
        Local ((sign σ * (j.val : ℤ)) • N) y (t.coeff j.val)) h).mpr (hq' j.val)
    rw [← he,eval₂_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  rintro ⟨m,c,hc,he⟩ x hx hxV
  obtain ⟨i,hi⟩ := F.cover (M.π x)
  obtain ⟨W,hW,hw,le⟩ := exists_isAffineOpen_mem_and_subset
    (show M.π x ∈ F.U i ⊓ V.val from ⟨hi,hxV⟩)
  have : Nonempty W := ⟨⟨_,hw⟩⟩
  exact (M.expansion_local hn σ i ⟨W,hW⟩ (le.trans inf_le_left) f).mpr
    ⟨m,c,fun j y hy => hc j y (le hy).2,he⟩ x hx hw

theorem signed (hn : IsNormal S.S) (σ : Bool) :
    SignedChart N M.π M.ι M.ζ (M.U σ) (sign σ) := by
  intro V hV
  refine ⟨M.affine_chart hn σ V,fun f => ?_⟩
  simpa only [expansion,z,zpow_mul,zpow_natCast] using M.expansion_on hn σ V hV f

end Model
end Frame

theorem prebundle (hn : IsNormal S.S) (hc : QCartier N) : Nonempty (Prebundle N) := by
  obtain ⟨d,hd,hc⟩ := hc
  obtain ⟨F⟩ := frame hn hd hc
  obtain ⟨M⟩ := F.model
  refine ⟨⟨M.T,M.normal,M.π,M.projective,M.dominant,M.ι,M.pull,M.ζ,
    M.param.trans,M.param.rational,M.U true,M.U false,?_,M.signed hn true,M.signed hn false,
    fun σ x => ?_⟩⟩
  · exact top_unique fun y _ => M.covered hn y true
  obtain ⟨i,hi⟩ := F.cover x
  refine ⟨d,F.w σ i,F.U i,hd,F.w_ne σ i,hi,F.w_order σ i,fun y hy => ?_⟩
  have hp := M.locus hn hy σ
  have hm := M.locus hn hy (!σ)
  rw [M.r_inv] at hm
  cases σ <;> exact ⟨hp,hm⟩

end BCHM.Comparison.BundleModel
end
