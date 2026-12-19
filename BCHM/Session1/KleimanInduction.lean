module

public import BCHM.Session1.KleimanComponents
public import BCHM.Session1.KleimanCurve
public import BCHM.Session1.KleimanFromSmaller

/-! The dimension induction only invokes the criterion on normalized
components of closed subschemes with proper image. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open Stacks.Ample
open scoped Classical
universe u
set_option maxHeartbeats 1000000
namespace BCHM.Session1.Kleiman
open Foundations.Rational
variable {k : Type u} [Field k]

theorem smaller {X : Variety k} (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (ih : ∀ V : Variety k, IsNormal V.S → IsHProjective V.toSpec →
      topologicalKrullDim V.S < topologicalKrullDim X.S →
      ∀ F : Divisor V, Cartier F → Uniform F → AmpleCartier (toBase V) F)
    (D : Divisor X) (hd : Cartier D) (h : Uniform D) :
    @OnSmaller X.S (sheaf hx D) (invertible hx D hd) := by
  intro Z i hi he
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  have hdim := dim_drop i he
  obtain ⟨H,d,hh,hp',h⟩ := h
  have : IsInvertibleModule X.S (sheaf hx D) := invertible hx D hd
  have : IsInvertibleModule X.S (sheaf hx H) := invertible hx H hh.1
  have hH := Stacks.AmpleQuasiAffinePullback.isAmple_modulePullback_of_isAffineHom i
    (sheaf hx H) ((absolute_ample hx hp hh.1).mpr hh)
  exact on_projective hx (i ≫ X.toSpec) (IsHProjective.comp_isClosedImmersion i hp)
    i rfl ⟨D,hd⟩ ⟨H,hh.1⟩ hH hp' (fun C hf _ => h C hf)
    (fun V hn hv hdim' => ih V hn hv (hdim'.trans_lt hdim))

theorem absolute [Infinite k] (X : Variety k) (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (D : Divisor X) (hd : Cartier D) (h : Uniform D) : AmpleCartier (toBase X) D := by
  suffices ∀ n : ℕ, ∀ V : Variety k, IsNormal V.S → IsHProjective V.toSpec →
      topologicalKrullDim V.S = n →
      ∀ F : Divisor V, Cartier F → Uniform F → AmpleCartier (toBase V) F from
    this _ X hx hp (dimension_nat X) D hd h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V hn hv hdim F hf hu
    rcases n with _|(_|n)
    · rw [Nat.cast_zero] at hdim
      exact point_ample hdim hf
    · rw [Nat.cast_one] at hdim
      exact curve_ample hn hv hdim hf hu
    refine from_smaller hn hv (by omega) hdim (smaller hn hv ?_) hf hu
    intro W hw hw' hdim'
    let m := ((topologicalKrullDim W.S).unbotD 0).toNat
    have hm : topologicalKrullDim W.S = m := dimension_nat W
    rw [hm,hdim] at hdim'
    exact ih m (by exact_mod_cast hdim') W hw hw' hm

/-- A numerically trivial line bundle preserves ampleness over an
infinite field. For this statement we only test finite maps from
normal projective curves. -/
theorem ample_add_of_zero [Infinite k] {X : Variety k} (hx : IsNormal X.S)
    (hp : IsHProjective X.toSpec) {J D : Divisor X}
    (hj : AmpleCartier (toBase X) J) (hd : Cartier D)
    (hz : ∀ C : Curve X, AlgebraicGeometry.IsFinite C.f →
      deg C (Stacks.Picard.schemePullbackClass C.f (pic hx ⟨D,hd⟩)) = 0) :
    AmpleCartier (toBase X) (J + D) := by
  refine absolute X hx hp _ (cartier_add hj.1 hd) ⟨J,1,hj,one_pos,fun C hf => ?_⟩
  have he : weight C D = 0 := by
    rw [weight_eq hx C hd]
    exact (congrArg (fun n : ℤ => (n : ℝ)) (hz C hf)).trans Int.cast_zero
  rw [weight_sum hx C hj.1 hd,he,add_zero,Nat.cast_one,one_mul]

end BCHM.Session1.Kleiman
end
