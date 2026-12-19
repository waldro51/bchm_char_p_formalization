module

public import BCHM.Session1.SystemsIndexDominates
public import BCHM.Session1.SystemsIndexFixed
import BCHM.Session1.SystemsIndexProjection
import BCHM.Session1.SystemsIndexVolume
import BCHM.Session1.SystemsOrders
import BCHM.Divisors
import BCHM.Intersection
import Mathlib.Tactic.Positivity
/-! Turning a bounded model into a bound for the primitive Weil degree. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Index
open Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X Z : Variety k} {π : X.S ⟶ Z.S}
    {n C p : ℕ} [CharP k p] {K : Divisor X} {α ε v V : ℝ}

set_option maxHeartbeats 1400000 in
theorem Model.numerical (hp : p.Prime)
    (hz : IsIso Z.toSpec) (hπ : ProjectiveOver π) (hq : QFactorial X)
    (hF : Fano K (n+2) ε) (hε : 0 < ε)
    (hv : Volume (-K) (n+2) v) (hv' : v ≤ V) (hV : 0 ≤ V)
    (R : Model K C) :
    Nonempty (NumericalData K n (costBound n C ((C:ℝ)^(n+2)*V) ε)) := by
  obtain ⟨hx,hX,hd,hk,hK,ha,hbare⟩ := hF
  obtain ⟨T,a,b,J,P,ht,hJ,hc,hm,hP,hle⟩ := R.graph hp hx hq hk hz hπ
  have hT : IsHProjective T.toSpec := by
    rw [← a.projective.2]
    exact IsProjectiveMorphism.comp a.projective.1 hX
  have hW := R.projective
  have hw := R.regular
  have hdW : topologicalKrullDim R.W.S = ↑(n+2:ℕ) := by
    rw [R.W.genericDimension.2,← R.e.trdeg_eq,← X.genericDimension.2,hd]
  let e : X.F ≃ₐ[k] T.F := AlgEquiv.ofCommutes a.pull a.pull_constants
  have hdT : topologicalKrullDim T.S = ↑(n+2:ℕ) := by
    rw [T.genericDimension.2,← e.trdeg_eq,← X.genericDimension.2,hd]
  obtain ⟨I⟩ := intersectionExists hw.normal hW _ hdW
  obtain ⟨L⟩ := intersectionExists ht.normal hT _ hdT
  obtain ⟨A⟩ := intersectionExists hx hX _ hd
  have hlin : LinEq (R.r • (-K)) (R.r • (-K)) :=
    ⟨1,one_ne_zero,fun _ => by simp [ord]⟩
  have hn := ample_nef hx ha
  have hn' := pull_nef hx ht.normal hz π (ample_nef hx (ample_multiple ha R.positive)) hP
  refine build_numerical_data hp hx ht hw hW hT I L R.degree.1 (embedding_top hw.normal I hW R.degree)
    hJ hc hK hm hn hε hbare R.positive R.bounded hlin hP hle hn' ?_
  rw [top_pull hx hX ht.normal hT A L (qCartierReal hm) hP,
    volume_equiv hx A ha hv R.positive hlin hm]
  exact (mul_le_mul_of_nonneg_left hv' (by positivity)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr R.bounded) _) hV)
end BCHM.Bounded.Index
end
