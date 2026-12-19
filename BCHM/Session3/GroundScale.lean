module
public import BCHM.Session3.GroundBoundary
public import BCHM.Session3.GroundDescent
public import BCHM.Session3.GroundEndpoint
public import BCHM.Session3.RankReach
import BCHM.Session5.FieldGeometry
import BCHM.Session5.FieldLift
import BCHM.Session4.ExDimension
import BCHM.Session3.GraphScaling
import Mathlib.Tactic.Linarith

/-! Extend the already resolved diagram, its log smooth pair, and its
polarization. A third extension of the singular source is not needed
to carry out either program. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session3.Ground
open Session4.Ground NV.ScalarExtension Comparison Graphs Session1 Session4
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [IsAlgClosed Ω]
  {p : ℕ} [CharP Ω p] {X W Z : Variety k}

set_option maxHeartbeats 1300000 in
theorem scale_extended (hp : p.Prime) (wall : GraphWallInput Ω p (topologicalKrullDim W.S))
    (flips : PrimeFlips Ω p (topologicalKrullDim W.S)) (C : Change W (extend Ω W)) (hc : C.f = proj Ω W)
    (hw : IsAffine W.S) (hd : InRange p X)
    (a : Modification X W) (d : Modification X Z) (e : Modification Z W)
    (he : d.f ≫ e.f = a.f) (hz : IsNormal Z.S)
    {M G E H A : Divisor X} {D : Divisor Z} {L : Divisor W}
    (h : Dlt M G) (hr : RationalDiv G) (hs : ∀ x, SNCAt G x)
    (ha : GraphAdjoint a M G E) (ham : AmpleCartier a.f A)
    (hexc : ∀ P, A P ≠ 0 → Exceptional a P)
    (hD : AmpleCartier e.f D) (hH : Cartier H) (hh : PullsTo d D H)
    (hn : 0 ≤ H) (hf : ∀ P, H P ≠ 0 → G P = 1)
    (hpush : PushesTo a H L) (hspan : Polarized a L) :
    ∃ (Y : Variety Ω) (b : Modification Y (extend Ω W)) (J : Divisor Y),
      IsNormal Y.S ∧ Small b ∧ PushesTo b J (C.pull L) ∧ Ample b.f J := by
  have : IsAffineHom C.f := MorphismProperty.of_isPullback C.square.flip inferInstance
  have hw' := isAffine_of_isAffineHom C.f
  obtain ⟨R,hR⟩ := extension Ω h.1.2.1.1
  obtain ⟨V,hV⟩ := extension Ω hz
  have := R.surj
  have := R.flat
  obtain ⟨d',sd⟩ := extend_modification V hV R hR d
  obtain ⟨e',se⟩ := extend_modification C hc V hV e
  let a' := Resolution.compose e' d'
  have sq : IsPullback R.f a'.f a.f C.f := by
    rw [← he]
    exact sd.paste_vert se
  have hspan' : Polarized a' (C.pull L) := Polarized.extend R C a a' sq.w hspan
  obtain ⟨hq,hpair⟩ := smooth_dlt R h hs
  have hE' := adjoint R C a a' sq ha
  have hA' := ample_cartier R C a a' sq ham
  have hD' := ample_cartier V C e e' se hD
  have hH' := Session4.Ground.pullback V R d d' sd.w (realCartier hD.1) hh
  have hdim : InRange p (extend Ω X) := ⟨hd.1,R.dimension.trans_lt hd.2⟩
  obtain ⟨n,hdn,_⟩ := hpair.1.2.1.2.1
  let v := 2*(n:ℝ)+1
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨g⟩ := graph_start hp a' hw' hq hpair (rational R hr) hE' (R.pull A) hA'
    (exceptional R C a a' sq hexc) (cartier (R.frames _) hH)
    (graph_free d' e' hw' R.normal V.normal hD' hH') v hv.le
  have tr : GraphTrace a' (R.pull M) g.G g.C (R.pull H) (C.pull L) :=
    ⟨⟨g.E,g.adjoint⟩,push C R a a' sq.w hpush,g.scaling,R.divisors.nonneg hn,
      fun Q hQ => (g.floors Q).mpr (floor R hf Q hQ),g.rat,g.rc⟩
  have hext : GraphWallInput Ω p (topologicalKrullDim (extend Ω W).S) ∧
      PrimeFlips Ω p (topologicalKrullDim (extend Ω W).S) := by
    rw [C.dimension]
    exact ⟨wall,flips⟩
  obtain ⟨Y,b,J,hy,hY,hb,hj,hnef⟩ := ground_program hp hext.1 C.normal hext.2 hdim a'
    hq d' e' rfl V.normal hD' hH' hv n hdn (by unfold v;linarith) g tr
  exact ⟨Y,b,J,hy,hb,hj,Polarized.small a' C.normal R.normal hq hspan' b hy hY hb hj hnef⟩

end BCHM.Session3.Ground
end
