module

public import BCHM.Session1.SystemsIncidenceStrict
import BCHM.Session1.SystemsResolution
import BCHM.Session1.SystemsMeeting
import BCHM.Session4.FibreDimensions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
/-! A simultaneous affine-line incidence comparison over every lc
pair. The boundary is pulled back as a Weil divisor, and agrees with
the specified proper restriction whenever the original boundary is
real Cartier. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Incidence
open Session1
variable {k : Type u} [Field k] {p n l N : ℕ} {X Y : Variety k}
    {K B : Divisor X} {M : Fin n → Mark X}


variable [IsAlgClosed k]
set_option maxHeartbeats 2200000 in
theorem affineReplacement [CharP k p] (hp : p.Prime) (hchar : l < p)
    (hn : l*(l+1)*(2*l+1) < N) (hd : topologicalKrullDim X.S + 1 ≤ l)
    (h : LC K B) (hb : RationalDiv B) (hq : QCartier (K+B))
    (hf : Fractions B (K+B) (fun i => (M i).G)) :
    ∃ D : Fin n → Divisor (line X),
      LC (pullLinear K) (pullLinear B) ∧ RationalDiv (pullLinear B) ∧
      QCartier (pullLinear K+pullLinear B) ∧
      (RCartier B → ProperRestriction (proj X) B (pullLinear B)) ∧
      (∀ i, 0 ≤ D i ∧ QCartier (D i)) ∧
      Fractions (pullLinear B) (pullLinear K+pullLinear B) D ∧
      ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 2*(l : ℝ)+1) →
        (TestSystems K B M w false ↔ LC (pullLinear K)
          (pullLinear B+∑ i, (w i/N) • D i)) ∧
        (TestSystems K B M w true ↔ KltPair (pullLinear K)
          (pullLinear B+∑ i, (w i/N) • D i)) := by
  have hx := h.2.1.1
  obtain ⟨d,hd'⟩ := Session4.dimensionNatural X
  have hl : d+1 ≤ l := by rw [hd'] at hd;exact_mod_cast hd
  have hpos : 0 < l := by omega
  obtain ⟨R⟩ := resolveSubpairSystems hp h.2.1 M
  obtain ⟨T,hT,hbound⟩ := R.reducedSubpair h.2.1
  have hy := R.base.1
  have hreg : Graphs.Regular R.Y := fun y => (hT.2 y).1
  have := lineNormal hx
  have := lineNormal hy
  have hr' := reduced_proj hy R.smooth hT
  obtain ⟨b,hb'⟩ := lineModification R.a
  obtain ⟨D,A,hA,hlin,hD,hpull⟩ := makeColumns (N := N) hp hx hreg
    ((Meeting.modificationDim R.a).trans hd') hl hchar hb' hT.2 R.rep
  have hc := canonical_proj hx h.2.1.2.1
  have hJ := canonical_proj hy R.base.2.1
  have hpush := pushes_proj hy hb' R.pushes
  have hcrep := pulls_proj hx hy hb' R.crepant
  rw [map_add,map_add] at hcrep
  have hq' := qCartier_proj hx hq
  rw [map_add] at hq'
  have hle : pullLinear R.G ≤ pullLinear T := by
    have htest : TestSystems K B M 0 false := (criterion h R 0 false).mpr fun P => by
      simpa using crepant_le h hy R.base.2.1 R.pushes R.crepant P
    simpa using le_proj (hbound _ htest)
  have hlc : LC (pullLinear K) (pullLinear B) := by
    have hb' := GoodList.subLC hA hp hpos hn (lineRegular R.smooth) hJ hr' hle
      (fun _ => 0) (fun _ => ⟨le_rfl,by positivity⟩)
    have hb'' : SubLC (pullLinear R.L) (pullLinear R.G) := by simp at hb'; exact hb'
    exact ⟨by simpa only [map_zero] using le_proj h.1,
      descend b ⟨inferInstance,hc,qCartierReal hq'⟩ hb'' hpush hcrep⟩
  exact ⟨D,hlc,rational_proj hb,hq',proper_pull hx,hD,
    fractional_pull h.2.1.2.1 hc hf hlin,
    equivalence h R hp hpos hn b hT hbound hlc hJ hpush hcrep hD hA hpull⟩
end BCHM.Bounded.Incidence
end
