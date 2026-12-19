module

import BCHM.Session1.SystemsTwists
public import BCHM.Session2.ResolutionPencilBase
import BCHM.Session2.ResolutionPencilField
import BCHM.Session2.ResolutionComposite
import Mathlib.Tactic.Positivity
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.Sections
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import BCHM.Session3.AmpleModels
import BCHM.Session3.GStepsSupport
import BCHM.Session4.DirRepresentative
import BCHM.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! On the ample model, the order infimum at any prime on any
modification is a minimum. Choose a section generating at the centre
and use the nonzero restriction of its reciprocal local frame. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.PencilGraph
open Session3
variable {k : Type u} [Field k] {Y Z U F : Variety k} {L : Prime Y}
  {D : Divisor Y} {H : Divisor U} {ν : Normalization L U}

theorem ample (hy : IsNormal Y.S) (π : Y.S ⟶ Z.S) [IsSeparated π] (hq : QCartier D) (hd : Ample π D)
    (h0 : D L = 0) (hr : Restriction ν.ι D H) : Ample (ν.ι ≫ π) H := by
  obtain ⟨m,hm,hA⟩ := Models.ampleMultiple (Bounded.rationalOfQCartier hq) hd
  obtain ⟨n,hn,hc,hc',he⟩ := restrictionNat hr m
  have := ν.finite
  let V : Y.S.Opens := ⟨(support D)ᶜ,(Graphs.support_closed _).isOpen_compl⟩
  have hv : LocalEquation (n • m • D) (ν.ι (genericPoint U.S)) 1 := by
    rw [ν.generic]
    have hl : L.val ∈ V := by
      rintro hx
      obtain ⟨P,hp,he⟩ := Set.mem_iUnion₂.mp hx
      have hs : P.val ⤳ L.val := specializes_iff_mem_closure.mpr he
      have heq : P = L := by
        apply Subtype.ext
        by_contra h
        have hl : L.val < P.val := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hs)
          (fun he => h (hs.antisymm (Scheme.le_iff_specializes.mp he)).eq)
        have hc := Order.coheight_add_one_le hl
        rw [P.property,L.property] at hc
        exact (by decide : ¬ (1:ℕ∞)+1 ≤ 1) hc
      exact Finsupp.mem_support_iff.mp hp (heq.symm ▸ h0)
    refine ⟨V,hl,one_ne_zero,fun Q hQ => ?_⟩
    have hh : D Q = 0 := by_contra fun h => hQ (Graphs.support_of_coeff h)
    simp [ord,hh]
  have ha : AmpleCartier π (n • m • D) := Resolution.ample_nat hA hn
  have ht : RestrictsCartier ν.ι (n • m • D) (n • m • H) := by
    refine ⟨hc,hc',1,1,hv,one_ne_zero,fun Q => ?_⟩
    obtain ⟨f,g,hf,hg,hg0,hq⟩ := he Q
    exact ⟨f,g,hf,by simpa using hg,hg0,by simpa [Finsupp.nsmul_apply,nsmul_eq_mul] using hq⟩
  have ham := Directed.ample_finite_cartier hy ν.normal ha ht
  refine ⟨0,fun _ => ((n:ℝ)*m)⁻¹,fun _ => n • m • H,fun _ => ⟨by positivity,ham⟩,?_⟩
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,inv_mul_cancel₀ (by positivity : (n:ℝ)*m ≠ 0),one_smul]

theorem lower (hy : IsNormal Y.S) (hr : Restriction ν.ι D H)
    (d : Modification F U) (hf : IsNormal F.S) (P : Prime F) {x : ℝ}
    (hp : PullbackCoeff d H P x) {m : ℕ} (hm : 0 < m) {s : Y.F} {t : U.F}
    (hs : IsSection D ⊤ m s) (ht : RestrictsFunction ν.ι s t) (ht0 : t ≠ 0) :
    -x ≤ (ord P (d.pull t) : ℝ) / m := by
  have hg := (PencilReturn.transferSections hy hr ht0 ht hs).1
  have hq : QCartier H := by obtain ⟨n,hn,_,hc,_⟩ := hr;exact ⟨n,hn,hc⟩
  have h := pulledSectionOrder ν.normal hf d P x hq hp m (sectionOn.mp hg _ trivial) ht0
  rw [le_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)]
  linarith

theorem achieved (hy : IsNormal Y.S) (π : Y.S ⟶ Z.S) (hz : IsAffine Z.S)
    (hq : QCartier D) (hd : Ample π D) (h0 : D L = 0)
    (hr : Restriction ν.ι D H) (d : Modification F U) (_hf : IsNormal F.S) (P : Prime F)
    {x : ℝ} (hp : PullbackCoeff d H P x) :
    ∃ (m : ℕ) (s : Y.F) (t : U.F), 0 < m ∧ IsSection D ⊤ m s ∧
      RestrictsFunction ν.ι s t ∧ t ≠ 0 ∧ (ord P (d.pull t) : ℝ) / m = -x := by
  obtain ⟨r,hr',ha⟩ := Models.ampleMultiple (Bounded.rationalOfQCartier hq) hd
  obtain ⟨n,s,V,hn,hs,hv,_,h⟩ := ha.2 ⟨⊤,isAffineOpen_top _⟩ (ν.ι (d.f P.val)) trivial
  obtain ⟨hs0,W,hw,he⟩ := ((h _).mp hv).2
  let m := n*r
  have hm := Nat.mul_pos hn hr'
  have hv' : L.val ∈ W := by
    rw [← ν.generic]
    exact ((genericPoint_specializes _).map ν.ι.continuous).mem_open W.isOpen hw
  have ho : ord L s = 0 := by simpa [h0] using he L hv'
  have := primeDVR hy L
  obtain ⟨t,ht⟩ := restrictOfReg ν (show Reg L.val s from
    (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr ho.ge)
  have ht0 := (restrictInvOfOrdZero hy hs0 ho ht).1
  have hsec : IsSection D ⊤ m s := by
    apply (unroundedSectionTest _ _ _ _ hs0).mpr
    intro Q _
    simpa only [m,Nat.cast_mul,Finsupp.nsmul_apply,nsmul_eq_mul,mul_assoc] using
      (unroundedSectionTest _ _ _ _ hs0).mp hs Q trivial
  refine ⟨m,s,t,hm,hsec,ht,ht0,?_⟩
  have hgen : GeneratesAt D m s (ν.ι (d.f P.val)) :=
    ⟨hs0,W,hw,fun Q hQ => by
      simpa only [m,Nat.cast_mul,Finsupp.nsmul_apply,nsmul_eq_mul,mul_assoc] using he Q hQ⟩
  obtain ⟨_,A,hA,hg⟩ := (PencilReturn.transferSections hy hr ht0 ht hsec).2 _ hgen
  have ho' : PullbackCoeff d (m • H) P (-(ord P (d.pull t) : ℝ)) := by
    refine ⟨A,1,fun _ => -1,fun _ => t,hA,fun _ => ht0,fun Q hQ => ?_,by simp⟩
    simp only [Finset.univ_unique,Finset.sum_singleton,Finsupp.nsmul_apply,nsmul_eq_mul]
    linarith only [hg Q hQ]
  have hd' := coeffSmul hp (m : ℝ)
  rw [Nat.cast_smul_eq_nsmul] at hd'
  have h' := ho'.unique hd' ν.normal
  rw [div_eq_iff (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0)]
  linarith

end BCHM.Comparison.PencilGraph
end
end
