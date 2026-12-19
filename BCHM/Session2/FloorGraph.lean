module
public import BCHM.Session2.FloorSetup
import BCHM.Session2.DilutionDescent
import BCHM.Session2.Coefficients
import BCHM.Session2.Uniform
import BCHM.Session4.ExPullback
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! The comparison with the full boundary. On the common graph
the pullback from the new target is the pullback of the normalized
adjoint minus the positive adjoint multiplier times the fixed part. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FloorInput
open Session1 Session4
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {L : Prime X} {C : Crossing D} {p : ℕ}

theorem decrease {K A B : Divisor X} (h : SubLC K A)
    (hc : RCartier (K+B)) (he : B ≤ A) : SubLC K B := by
  refine ⟨⟨h.1.1,h.1.2.1,hc⟩,fun Y hy a E => ?_⟩
  obtain ⟨d,⟨M,hm,ha,hd⟩,hd'⟩ := h.2 Y hy a E
  obtain ⟨b,hb⟩ := coeffExists a E hc
  have hle := (coeffSub hd hb).nonneg h.1.1 (by rw [add_sub_add_left_eq_sub];exact sub_nonneg.mpr he)
  exact ⟨1+M E-b,⟨M,hm,ha,by rw [sub_sub_cancel];exact hb⟩,by linarith⟩

variable [IsAlgClosed k]

theorem compareGraph {Y Z : Variety k} (r : Modification Z X) (s : Modification Z Y)
    (hz : IsNormal Z.S) (K Δ : Divisor X) (J Γ : Divisor Y) (H R S : Divisor Z)
    (hh : IsCanonical H) (hr : PushesTo r H K) (hs : PushesTo s H J)
    (hx : SubLC K Δ) (hy : SubPair J Γ)
    (hp : PullsTo r (K+Δ) R) (hq : PullsTo s (J+Γ) S)
    (hle : S ≤ R) : SubLC J Γ := by
  have hR := pullRCartier r hx.1.1 hz hx.1.2.2 hp
  have hS := pullRCartier s hy.1 hz hy.2.2 hq
  have ha : SubPair H (R-H) := ⟨hz,hh,by rwa [add_sub_cancel]⟩
  have hb : SubPair H (S-H) := ⟨hz,hh,by rwa [add_sub_cancel]⟩
  have hlc := (Dilution.subLcCrepant r hx.1 ha hr (by rwa [add_sub_cancel])).mp hx
  exact (Dilution.subLcCrepant s hy hb hs (by rwa [add_sub_cancel])).mpr
    (decrease hlc hb.2.2 (by rw [sub_le_sub_iff_right]; exact hle))

namespace Base
variable (B : Base C L) (T : Target B.setup) {M : Prime X}

include B in
theorem zeroFloor : D.B L = 0 := by
  rcases B.floor with h|h
  · rw [h]; exact D.floor.2.1
  · rw [h]; exact D.floor.2.2.1

theorem fullShift {Λ G : Divisor T.T} (hb : ComparedBoundary T D.B B.a Λ)
    (hm : M ≠ L) (hg : Shifted T M.divisor (D.κ-B.a) G) :
    Shifted T (B.R.K.K+L.divisor+(M.divisor+D.B)) D.κ (T.K.K+(Λ+G)) := by
  have h := (corresponding hb.2).add (corresponding hg)
  refine Corresponds.shift ?_ ?_
  · change Corresponds T (B.R.K.K+L.divisor+(M.divisor+D.B)-(D.κ:ℝ) • C.P)
      (T.K.K+(Λ+G)-(D.κ:ℝ) • T.H)
    change Corresponds T ((B.R.K.K+L.divisor+D.B-(B.a:ℝ) • C.P)+
      (M.divisor-((D.κ-B.a:ℚ):ℝ) • C.P)) _ at h
    apply h.rewrite <;> rw [Rat.cast_sub] <;> module
  · change (B.R.K.K+L.divisor+(M.divisor+D.B)) L = 0
    simp [Prime.divisor,B.R.adj.1.1,B.zeroFloor,hm]

structure Graph (M : Prime X) (Λ G : Divisor T.T) where
  Δ : Divisor B.N.T
  diff : IsDifferent B.N D.K (M.divisor+D.B) B.R.R.K Δ
  dlt : Dlt B.R.R.K Δ
  R : Divisor T.V
  source : PullsTo T.r (B.R.R.K+Δ) R
  target : PullsTo T.π (T.K.K+(Λ+G)) (R-(D.κ:ℝ) • T.F)
  lc : LC T.K.K (Λ+G)

theorem graph [CharP k p] (hp : p.Prime) (hd : InRange p X)
    (horig : Dlt D.K (L.divisor+(M.divisor+D.B))) (hm : M ≠ L)
    {Λ G : Divisor T.T} (hb : ComparedBoundary T D.B B.a Λ)
    (hk : KltPair T.K.K Λ) (hg : Shifted T M.divisor (D.κ-B.a) G) (he : 0 ≤ G) :
    Nonempty (B.Graph T M Λ G) := by
  obtain ⟨⟨d,hd',hd''⟩,Z,R,S,hr,hR,hS,hs,_⟩ := B.fullShift T hb hm hg
  change Divisor B.N.T at Z
  let Δ : Divisor B.N.T := Z-B.R.R.K
  have hΔ : B.R.R.K+Δ = Z := add_sub_cancel _ _
  have hz : (M.divisor+D.B) L = 0 := by simp [Prime.divisor,hm,B.zeroFloor]
  have he' : IsDifferent B.N D.K (M.divisor+D.B) B.R.R.K Δ :=
    ⟨hz,_,B.R.lin,B.R.pair,by rw [hΔ]; exact rationalProper hr⟩
  have hlt := (dltAdjunction hp hd _ _ horig hz D.factorial B.N _ _ he').1
  subst S
  have hR' : PullsTo T.r (B.R.R.K+Δ) R := by rwa [hΔ]
  refine ⟨⟨Δ,he',hlt,R,hR',hS,add_nonneg hk.2.1 he,?_⟩⟩
  obtain ⟨H,hH,h₁,h₂⟩ := T.sameFrame
  exact compareGraph T.r T.π T.normalV _ _ _ _ H _ _ hH h₁ h₂ hlt.1.2
    ⟨T.normal,hk.1.2.1,realOfIndex _ d hd' hd''⟩ hR' hS
    (sub_le_self _ (smul_nonneg (Rat.cast_nonneg.mpr D.pos.le) T.effective))

end Base
end BCHM.Comparison.FloorInput
end
