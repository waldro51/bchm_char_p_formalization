module

public import BCHM.Session4.PointFrame
public import BCHM.Session4.PointBlowup
public import BCHM.Session5.MovPolar
public import BCHM.Session5.MovLifts
import BCHM.Session4.Rational
import BCHM.Session5.Box
import BCHM.Session5.MovCovers
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4
variable {k : Type u} [Field k] {X U : Variety k}
variable {π : X.S ⟶ U.S} {L : Divisor X}

section
variable [IsAlgClosed k]

private theorem orderUnique {Y : Variety k} {C : Curve Y} {z : Y.S} {m n : ℕ}
    (hm : NV.pointOrder C z m) (hn : NV.pointOrder C z n) : m = n := by
  obtain ⟨s,rfl,hs⟩ := hm
  obtain ⟨t,rfl,ht⟩ := hn
  have he : s = t := by
    ext P
    by_cases h : C.f P.val = z
    · exact ((hs P).2 h).unique ((ht P).2 h)
    · rw [(hs P).1 h,(ht P).1 h]
  rw [he]

private theorem pointOrderBound (R : Quotient π L)
    (Z : Variety k) (g : Modification Z R.Y)
    (hg : BlowupOf (PointIdeal R) g.f) (E P : Divisor Z)
    (he : IdealDivisor ((PointIdeal R).comap g.f) E)
    (hr : PullsTo g R.P P) (ε : ℚ) (hn : Nef (g.f ≫ R.v) (P-(ε:ℝ) • E)) :
    ∀ C : Curve R.Y, NV.Meets C R.z → ∀ m, NV.pointOrder C R.z m →
      (ε:ℝ)*m ≤ degree C R.P := by
  intro C _ m hm
  have hY := R.contraction.2.1
  have hZ := normalPointBlowup R g hg
  let : IsProper g.f := isProper_of_isProjectiveMorphism _ g.projective.1
  let O : R.Y.S.Opens := ⟨({R.z} : Set R.Y.S)ᶜ,R.closed.isOpen_compl⟩
  have : IsIso (g.f ∣_ O) := isoPointBlowupAway R g hg
  have hη : C.f (genericPoint C.T.S) ∈ O := by
    intro h
    obtain ⟨u,v,huv⟩ := C.nonconstant
    have hu := ((genericPoint_specializes u).map C.f.continuous).mem_closed R.closed h
    have hv := ((genericPoint_specializes v).map C.f.continuous).mem_closed R.closed h
    exact huv ((Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm)
  obtain ⟨r,heq⟩ := NV.liftCurveOverOpen C g.f O hη
  have hnon : ∃ u v, r u ≠ r v := by
    obtain ⟨u,v,huv⟩ := C.nonconstant
    refine ⟨u,v,fun e => huv ?_⟩
    rw [← heq,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,e]
  let A : Curve Z := ⟨C.T,C.normal,C.dim,C.proper,r,
    by rw [← g.projective.2,← Category.assoc,heq,C.overK],hnon⟩
  have hav : ¬ A.Vertical g.f := by
    intro h
    obtain ⟨u,v,huv⟩ := C.nonconstant
    apply huv
    rw [← heq,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply]
    exact h u v
  have hc : BB.pushCurve g A hav = C := by
    have pushEq (D : Curve R.Y) (s : D.T.S ⟶ R.Y.S)
        (h : s = D.f) (hk : s ≫ R.Y.toSpec = D.T.toSpec) (hn : ∃ u v, s u ≠ s v) :
        (⟨D.T,D.normal,D.dim,D.proper,s,hk,hn⟩ : Curve R.Y) = D := by
      subst s
      rfl
    exact pushEq C _ heq (BB.pushCurve g A hav).overK (BB.pushCurve g A hav).nonconstant
  have hEc : Cartier E := fun x => by
    obtain ⟨V,hV,t,_,hEq⟩ := he x
    exact ⟨V.1,_,hV,hEq⟩
  obtain ⟨d,hd,hd',_⟩ := NV.MovingJet.exceptionalOrder g hZ R.closed hEc
    (pointFramesOfIdealDivisor R g E he) A hav
  rw [hc] at hd
  have hdE : degree A E = m := by rw [hd',orderUnique hd hm]
  have hdP : degree A P = degree C R.P := by
    have h := NV.mapDegPull hZ hZ hY A (g := A.f) A.overK R.nef.1 hr
    change degree A P = degree (BB.pushCurve g A hav) R.P at h
    rwa [hc] at h
  have hP := pullRCartier g hY hZ R.nef.1 hr
  have hE := realCartier hEc
  have hproj : ProjectiveOver (g.f ≫ R.v) := ⟨IsProjectiveMorphism.comp g.projective.1
    R.projective.1,by rw [Category.assoc,R.projective.2,g.projective.2]⟩
  have : Subsingleton U.S := pointSubsingleton R.point
  have hdeg := (nefCurveCriterion _ hproj hZ _ hn.1).mp hn A (fun _ _ => Subsingleton.elim _ _)
  rwa [Session4.degreeSub hZ A hP (realSmul hE _),degree_smul hZ A hE,hdE,hdP,sub_nonneg] at hdeg

end

-- @supports bpf:bigBase bpf:main
-- @proof bpf:pointMargin | 10299 | hard
/-- A nef class on a smooth projective base with positive nef margin
at a point on the blowup has positive top degree and is big. -/
theorem pointMargin [IsAlgClosed k] (R : Quotient π L) (hd : 2 ≤ topologicalKrullDim R.Y.S)
    (Z : Variety k) (g : Modification Z R.Y) (hg : BlowupOf (PointIdeal R) g.f)
    (E P : Divisor Z) (he : IdealDivisor ((PointIdeal R).comap g.f) E)
    (hr : PullsTo g R.P P) (ε : ℚ) (hε : 0 < ε)
    (hn : Nef (g.f ≫ R.v) (P - (ε : ℝ) • E)) : Big R.v R.P := by
  have hY := R.contraction.2.1
  have : Subsingleton U.S := pointSubsingleton R.point
  have hp := projectiveOfPoint R.projective inferInstance R.point
  obtain ⟨n,hn'⟩ := dimensionNatural R.Y
  have hn₀ : 0 < n := by
    have h' : (2 : ℕ) ≤ n := by rw [hn'] at hd; exact_mod_cast hd
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn₀.ne'
  have hη : genericPoint R.Y.S ≠ R.z := by
    intro e
    have one (x : R.Y.S) : x = R.z :=
      (genericPoint_specializes x).mem_closed R.closed (Set.mem_singleton_iff.mpr e)
    have : Subsingleton R.Y.S := ⟨fun y t => (one y).trans (one t).symm⟩
    exact (not_le_of_gt (show (0 : WithBot ℕ∞) < 2 by norm_num))
      (hd.trans (topologicalKrullDim_zero_of_discreteTopology _))
  obtain ⟨I⟩ := intersectionExists hY hp (d+1) hn'
  have hP : AbsNef R.P := ⟨R.nef.1,fun C => (nefCurveCriterion _ R.projective hY _ R.nef.1).mp
    R.nef C (fun _ _ => Subsingleton.elim _ _)⟩
  have he' : 0 < (ε:ℝ) := by exact_mod_cast hε
  let D := (ε:ℝ)⁻¹ • R.P
  have hD : AbsNef D := ⟨realSmul hP.1 _,fun C => by
    rw [show D = (ε:ℝ)⁻¹ • R.P from rfl,degree_smul hY C hP.1]
    exact mul_nonneg (inv_nonneg.mpr he'.le) (hP.2 C)⟩
  obtain ⟨v,hv,hbound⟩ := NV.MovingJet.seshadriTop hY hp hn' R.z R.closed hη
  have htop := hbound R.Y (Modification.identity R.Y) R.z rfl
    (by change IsIso ((𝟙 R.Y.S : R.Y.S ⟶ R.Y.S).stalkMap R.z); infer_instance)
    (fun _ h => h) hY D I hD (fun C hC m hm => by
      rw [show D = (ε:ℝ)⁻¹ • R.P from rfl,degree_smul hY C hP.1]
      exact (le_inv_mul_iff₀ he').mpr (pointOrderBound R Z g hg E P he hr ε hn C hC m hm))
  obtain ⟨A,⟨T,f,hT,hf,hA⟩,hle⟩ := (nefBigTop hY hp I D hD).mpr (hv.trans_le htop)
  have hle' := smul_le_smul_of_nonneg_left hle he'.le
  rw [show D = (ε:ℝ)⁻¹ • R.P from rfl,smul_smul,mul_inv_cancel₀ he'.ne',one_smul] at hle'
  exact relativeBig hY R.projective
    ⟨(ε:ℝ) • A,⟨T,f,hT,hf,Session5.scaleAmple hA he'⟩,hle'⟩

end BCHM.BPF
end
