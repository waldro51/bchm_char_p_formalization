module

import BCHM.Session3.AmpleModels
public import BCHM.Types.Induction
public import BCHM.Session2.ResolutionPencilWeights
public import BCHM.Comparison
import BCHM.Session2.ResolutionComposite
import BCHM.Session2.Shifts
import BCHM.Session5.Vertices
import BCHM.Session4.ExRationalLC
import BCHM.Session1.Linear
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Reduce return from the pencil to generation on its transformed
floor. Relative ampleness and the graph polarization give the ample
perturbation required for Frobenius extension. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}

private theorem generatedSubset {M : Divisor X} {A B : Set X.S}
    (h : GeneratedOn M A) (he : B ⊆ A) : GeneratedOn M B := by
  obtain ⟨d,I,V,n,f,hd,hM,hcov,hsec,hgen,hcomp⟩ := h
  exact ⟨d,I,V,n,f,hd,hM,fun x hx => hcov _ (he hx),hsec,
    fun i x hx => hgen _ _ (he hx),fun i j l x hx => hcomp _ _ _ _ (he hx)⟩

private theorem perturb (π : Modification X W) (hx : IsNormal X.S)
    {M H : Divisor X} {F : Prime X} {r a n : ℕ} (hr : 0 < r)
    (hf : QCartier F.divisor) (he : LinEq M (H + a • F.divisor))
    (ha : Ample π.f (r • M + n • H)) :
    ∃ E : Divisor X, QCartier E ∧ 0 ≤ E ∧ support E ⊆ F.locus ∧ Ample π.f (M-E) := by
  let t : ℚ := ((n : ℚ) * a) / (r+n : ℚ)
  let E := (t : ℝ) • F.divisor
  have ht : 0 ≤ (t : ℝ) := by unfold t; positivity
  have hE : QCartier E := by
    obtain ⟨m,hm,hc⟩ := hf
    have h' := realSmul (realCartier hc) ((t : ℝ) / m)
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')] at h'
    apply Session4.rationalCartierOfReal h'
    intro P
    obtain ⟨z,hz⟩ := primeIntegral F P
    exact ⟨t * z,by simp [hz]⟩
  refine ⟨E,hE,smul_nonneg ht (primeEffective _),?_,?_⟩
  · intro x hx
    obtain ⟨P,hP,hx'⟩ := Set.mem_iUnion₂.mp hx
    have h : F = P := by
      by_contra h'
      exact Finsupp.mem_support_iff.mp hP (by simp [E,Prime.divisor,h'])
    rwa [h]
  · obtain ⟨f,hf'⟩ := he
    have hp : QPrincipal (n • (M-(H+a • F.divisor))) :=
      ⟨1,f^n,one_pos,by rw [one_smul]; exact principalPow hf' n⟩
    have h := FanDescent.ampleTranslate π hx _ _ ha hp
    have hrn : (0 : ℝ) < r + n := by positivity
    convert Session3.Glue.scale h (inv_pos.mpr hrn) using 1
    ext P
    simp only [E,t,Finsupp.add_apply,Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,
      Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,smul_eq_mul]
    field_simp
    ring

theorem floorCartier {M H : Divisor X} {F : Prime X} {a : ℕ}
    (ha : 0 < a) (hm : RCartier M) (hc : Cartier H)
    (he : LinEq M (H + a • F.divisor)) : QCartier F.divisor := by
  obtain ⟨t,ht⟩ := he
  have hr := realCartier (D := M-(H+a • F.divisor)) (fun _ =>
    ⟨⊤,t,trivial,ht.1,fun P _ => ht.2 P⟩)
  have hreal := realSmul (realSub (realSub hm hr) (realCartier hc)) ((a:ℝ)⁻¹)
  rw [sub_sub_cancel,add_sub_cancel_left,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr ha.ne'),one_smul] at hreal
  apply Session4.rationalCartierOfReal hreal
  intro P
  obtain ⟨z,hz⟩ := primeIntegral F P
  exact ⟨z,by simp [hz]⟩

namespace Data
variable {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C} {B : Pencil J}
variable (R : Data B)

/-- The generation assertion is in a fixed frame and in the Cartier
multiple chosen for the pencil. -/
theorem returnOfGenerated {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1)) (range : InRange p X)
    (rank : RankOne D.f.f) (hb : B.Properties)
    (hgenFloor : QCartier R.F.divisor → GeneratedOn (J.m • R.M) R.F.locus) : HasFlip D := by
  let z := D.f.pull.symm J.μ
  have hz : z ≠ 0 := (map_ne_zero_iff _ D.f.pull.symm.injective).mpr
    (div_ne_zero (mul_ne_zero (inv_ne_zero J.rel.1) (pow_ne_zero _ C.divu.1))
      (pow_ne_zero _ C.divt.1))
  have hu := (map_ne_zero_iff _ B.s.pull.injective).mpr hz
  obtain ⟨A,hA⟩ := poleExists hu
  have hAmp := graphAmple B.s hz B.gw hA
  have hc := (hA.generated B.gw.1 hu B.gw.2.1 B.s.f).1
  obtain ⟨H,hH,hEq⟩ := Resolution.pull_cartier R.a B.gw.1 _ hc
  have hpull : PullsTo R.a A H := by
    intro Q
    obtain ⟨V,t,hv,ht,ha,hq⟩ := hEq (R.a.f Q.val)
    rw [hq Q hv]
    exact EquationOn.pullCoeff ⟨ht,ha⟩ R.a Q hv
  have hPole : Pole (R.a.pull (B.s.pull z)) H := by
    intro Q
    let V : Prime B.V := ⟨_,R.small Q⟩
    rw [hpull.pushesTo B.gw.1 R.normal V Q rfl,hA V,R.a.ord_pull B.gw.1 R.normal Q V rfl]
  have hgen : SemiampleQ R.π.f H := by
    refine ⟨1,one_pos,?_⟩
    rw [one_smul]
    apply hPole.generated R.normal ((map_ne_zero _).mpr hu)
    intro x
    rcases B.gw.2.1 (R.a.f x) with ⟨s,hs⟩|⟨s,hs⟩
    · exact Or.inl ⟨R.a.f.stalkMap x s,(R.a.pull_stalk x s).trans (congrArg R.a.pull hs)⟩
    · exact Or.inr ⟨R.a.f.stalkMap x s,by rw [R.a.pull_stalk,hs,map_inv₀]⟩
  have hl := R.weight hb hA hpull
  have hj : 0 < J.g := Nat.gcd_pos_of_pos_left _ J.pos.1
  have ha : 0 < J.a := Nat.div_pos (Nat.le_of_dvd J.pos.2 (Nat.gcd_dvd_right _ _)) hj
  have hpos := Nat.mul_pos J.pos.1 ha
  have hscaled : Ample R.a.f (J.m • R.M) := by
    simpa only [Nat.cast_smul_eq_nsmul] using Session3.Glue.scale R.ample
      (Nat.cast_pos.mpr J.pos.1 : (0 : ℝ) < J.m)
  have hf := floorCartier hpos (ampleReal hscaled) hH hl
  have hg := hgenFloor hf
  have hm : QCartier (J.m • R.M) := by
    obtain ⟨d,hd,hc⟩ := R.qCartier
    exact ⟨d,hd,by rw [smul_comm]; exact cartierNat hc _⟩
  have hn := pencilNef R.normal R.π.f R.π.projective D.affine _ _ R.F hf hm hgen _ hpos hl hg
  obtain ⟨r,hr,hr'⟩ := Session3.Models.ampleMultiple (Session5.ratOfQC hm) hscaled
  have := isProper_of_isProjectiveMorphism B.s.f B.s.projective.1
  obtain ⟨n,hN⟩ := Resolution.ample_composite B.s R.a R.π rfl B.gw.1 R.normal A H _
    (Resolution.ample_cartier A hc hAmp) hH hr' hEq
  obtain ⟨E,hq,he,hs,ha'⟩ := perturb R.π R.normal hr hf hl (ampleOfCartier hN)
  obtain ⟨d,hd,hgen'⟩ := frobeniusExtension hp R.normal R.π.f R.π.projective D.affine
    _ E hm hn hq he ha' (generatedSubset hg hs)
  apply R.returnFG hp dim prior range rank hb
  exact ⟨d*J.m,Nat.mul_pos hd J.pos.1,by rw [mul_smul]; exact hgen'⟩

end Data
end BCHM.Comparison.PencilReturn
end
end
