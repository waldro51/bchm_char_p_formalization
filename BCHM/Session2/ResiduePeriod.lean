module

public import BCHM.Session2.ResidueSmooth
public import BCHM.Session2.ResidueGlue
import BCHM.Session1.Restriction
import BCHM.Session1.FrameRelations
import BCHM.Session1.BBRegularFrame
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Periodic reduction of the rounded residue problem. A local equation
of the Cartier period restricts to one in the prescribed rational frame. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.ResidueGlue
open Lattice
variable {k : Type u} [Field k] {X Y : Variety k} {L : Prime X}
    {ν : Normalization L Y} {F : Divisor X} {G : Divisor Y} {n : ℕ}

theorem period (hx : IsNormal X.S) (hf : F L = 0) (hg : Restriction ν.ι F G) :
    ∃ d : ℕ, 0 < d ∧ Cartier (d • F) ∧ Cartier (d • G) ∧
      ∀ y : Y.S, ∃ (t : X.F) (s : Y.F), LocalEquation (d • F) (ν.ι y) t ∧
        LocalEquation (d • G) y s ∧ RestrictsFunction ν.ι t s := by
  obtain ⟨d,hd,hc,hc',h⟩ := hg
  refine ⟨d,hd,hc,hc',fun y => ?_⟩
  obtain ⟨t,ht⟩ := eqnAt hc (ν.ι y)
  obtain ⟨s,hs,hs0,_⟩ := ResiduePower.equationRestriction hx (by simp [hf]) ht
  refine ⟨t,s,ht,BB.equationOfOrder _ _ _ hs0 (fun P hp => ?_),hs⟩
  obtain ⟨a,b,ha,hb,hb0,he⟩ := h P
  have ht' : LocalEquation (d • F) (ν.ι P.val) t := by
    obtain ⟨U,hu,ht⟩ := ht
    exact ⟨U,(ν.ι.base.hom.map_specializes hp).mem_open U.isOpen hu,ht⟩
  have ho := Session1.order_agreement (f := ν.ι) (t := 1) hx P ht' ha (eqn_ne ha)
    (s := s) (r := b) (by simpa using hs) (by simpa using hb) hb0
  rw [Finsupp.smul_apply,nsmul_eq_mul,he,ho]

theorem round_add {D : Divisor X} (F : Divisor X) (hd : Cartier D) :
    RoundUp (F+D) = RoundUp F + D := by
  ext P
  obtain ⟨a,ha⟩ := integralOfCartier hd P
  simp [RoundUp,ha,Int.ceil_add_intCast]

theorem rounded {d : ℕ} (hd : Cartier (d • F)) (j m : ℕ) :
    RoundUp ((j+m*d) • F) = RoundUp (j • F) + m • (d • F) := by
  rw [add_smul,mul_smul,round_add _ (cartierNat hd _)]

theorem liftPeriod (hx : IsNormal X.S) (K : Frame X (n+1)) (R : Frame Y n)
    (hr : Residue ν K R) (hf : F L = 0)
    (d : ℕ) (hd : Cartier (d • F)) (hg : Cartier (d • G))
    (ht : ∀ y : Y.S, ∃ (t : X.F) (s : Y.F), LocalEquation (d • F) (ν.ι y) t ∧
        LocalEquation (d • G) y s ∧ RestrictsFunction ν.ι t s)
    (B : Divisor Y) (j m : ℕ)
    (hc : ∀ y f, Local (R.K + RoundUp (j • G) - B) y f →
      f ∈ LocalImage ν (K.K+L.divisor+RoundUp (j • F)) (ν.ι y))
    (hz : H1Zero (divisorial hx (K.K+L.divisor+RoundUp (j • F)-L.divisor)) (m • (d • F)))
    (b : Y.F) (hb : b ∈ Sections (R.K + RoundUp ((j+m*d) • G) - B)) :
    b ∈ Image ν (K.K+L.divisor+RoundUp ((j+m*d) • F)) := by
  rw [rounded hd,← add_assoc]
  rw [rounded hg,← add_assoc,add_sub_right_comm] at hb
  apply glue hx ν _ (cartierNat hd m) hz
  · intro y
    obtain ⟨t,s,ht',hs,hr'⟩ := ht y
    have he : LocalEquation (m • (d • G)) y (s^m) := eqnPow hs _
    obtain ⟨a,ha,hu⟩ := hc y _ ((localShift he).mp (hb y))
    have ht0 := pow_ne_zero m (eqn_ne ht')
    have hs0 := pow_ne_zero m (eqn_ne hs)
    have h := restrictMul (Session1.restrict_inv (restrictPow hr' m) hs0) hu
    rw [inv_mul_cancel_left₀ hs0] at h
    refine ⟨_,(localShift (eqnPow ht' m)).mpr ?_,h⟩
    rwa [mul_inv_cancel_left₀ ht0]
  · simp [hr.1,Prime.divisor,hf,RoundUp]

end BCHM.Comparison.ResidueGlue
end
