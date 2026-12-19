module
public import BCHM.Session3.GraphRelations
public import BCHM.Session3.GraphSmall
import BCHM.Session4.ExRationalLC
import BCHM.Session5.Twists
import BCHM.Session5.Ample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Rational factoriality of the descended small model. The transformed
floor is already rational Cartier. The complementary class descends
from the original contraction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Y : Variety k}
  {K B : Divisor X} {S : Prime X}

set_option maxHeartbeats 600000 in
theorem factorial_of_polarization (a : Modification X W) (h : NegativeFloor a K S B)
    (hd : ∀ P, QCartier P → NumEq a.f P 0 → Descends a.f P)
    (b : Modification Y W) (hy : IsNormal Y.S) (hs : Small b)
    {H : Divisor Y} (hh : Cartier H) {r : ℝ} (hr : 0 < r)
    {D : Divisor W} (hp : PushesTo a (r • S.divisor) D) (hp' : PushesTo b H D) :
    QFactorial Y := by
  have hw := h.2.2.2.2.2.2.1.2.1
  have hx := h.2.1.1.2.1.1
  intro L hl
  choose u hu using fun P => (a.primeOver hw P).exists
  choose v hv using fun P => (b.primeOver hw P).exists
  have hi : Function.Injective u := fun P Q e => Subtype.ext
    ((hu P).symm.trans ((congrArg (fun T : Prime X => a.f T.val) e).trans (hu Q)))
  have hj : Function.Injective v := fun P Q e => Subtype.ext
    ((hv P).symm.trans ((congrArg (fun T : Prime Y => b.f T.val) e).trans (hv Q)))
  let F := (L.comapDomain v hj.injOn).mapDomain u
  have hf (P : Prime W) : F (u P) = L (v P) := by
    unfold F
    rw [Finsupp.mapDomain_apply_of_injective hi]
    rfl
  have hfr : RationalDiv F := by
    intro P
    let Q : Prime W := ⟨_,h.2.2.2.2.2.1 P⟩
    obtain ⟨z,hz⟩ := hl (v Q)
    have he : u Q = P := (a.primeOver hw Q).unique (hu Q) rfl
    exact ⟨z,by rw [← he,hf,hz,Rat.cast_intCast]⟩
  obtain ⟨q,m,hm,hm'⟩ := relation_mod_floor h hd hfr
  have hb : BaseTwist (a.f ≫ 𝟙 W.S) (m • (F - (q:ℝ) • S.divisor)) := by simpa using hm'
  obtain ⟨G,hG,hg⟩ := downTwist a hw hx hb
  obtain ⟨U,hu',hc⟩ := hG.1.pull hw b
  have heq : L = (m:ℝ)⁻¹ • U + ((q:ℝ)/r) • H := by
    ext P
    let Q : Prime W := ⟨_,hs P⟩
    have e : v Q = P := (b.primeOver hw Q).unique (hv Q) rfl
    have eq := (hg.pushesTo hw hx) Q (u Q) (hu Q)
    rw [Finsupp.nsmul_apply,nsmul_eq_mul,Finsupp.sub_apply,hf,e,Finsupp.smul_apply,
      smul_eq_mul] at eq
    rw [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,
      (hu'.pushesTo hw hy) Q P rfl,← eq,hp' Q P rfl,← hp Q (u Q) (hu Q),
      Finsupp.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne'),
      ← mul_assoc ((q:ℝ)/r),div_mul_cancel₀ _ hr.ne',sub_add_cancel]
  refine rationalCartierOfReal (heq.symm ▸
    realAdd (realSmul (realCartier hc) _) (realSmul (realCartier hh) _)) ?_
  intro P
  obtain ⟨z,hz⟩ := hl P
  exact ⟨z,by rw [hz,Rat.cast_intCast]⟩

end BCHM.Graphs
end
