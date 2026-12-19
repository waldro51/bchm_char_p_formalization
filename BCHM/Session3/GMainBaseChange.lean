module
public import BCHM.Session3.GStepsModification

public import BCHM.Session3.GMainExit
import BCHM.Session3.GMainHistory
import BCHM.Session3.LocalFlips
import BCHM.Session3.ZeroNeighbourhood
import BCHM.Session3.FlipPositivity
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session4.ExDimension
import BCHM.Session2.ResolutionProduct
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! Restricting a completed marked program to a given neighbourhood of
the point preserves nefness and the two comparisons needed to restart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs
open Session3 Session3.Glue Session1 Session4
variable {k : Type u} [Field k] {U V W X Y T : Variety k}

def openField (u : V.S ⟶ W.S) [IsOpenImmersion u] : W.F ≃+* V.F :=
  letI := Open.dominant u
  RingEquiv.ofBijective _ (Open.open_bijective u)

theorem MarkOrders.restrict {Z : Chart T} {M : Marks Z} {I : Finset T.F}
    {n : ℕ} {g : Fin n → T.F} {t : ℚ} {e : T.F ≃+* X.F} {B : Divisor X}
    (h : MarkOrders M I t g e B) (i : Y.S ⟶ X.S) [IsOpenImmersion i] :
    MarkOrders M I t g (e.trans (openField i)) (Open.divisor i B) := by
  have := Open.dominant i
  exact h.transfer fun Q => ⟨Open.prime i Q,rfl,
    fun f => ord_dominantFunctionFieldMap_of_isOpenImmersion i (e f) Q.val⟩

theorem MarkOrders.restrict_over {Z : Chart T} {M : Marks Z} {I : Finset T.F}
    {n : ℕ} {g : Fin n → T.F} {t : ℚ} {e : T.F ≃+* W.F} {B : Divisor X}
    {a : Modification X W} (h : MarkOrders M I t g (e.trans a.pull) B)
    (b : Modification Y V) (i : Y.S ⟶ X.S) (j : V.S ⟶ W.S)
    [IsOpenImmersion i] [IsOpenImmersion j] (he : i ≫ a.f = b.f ≫ j) :
    MarkOrders M I t g ((e.trans (openField j)).trans b.pull) (Open.divisor i B) := by
  have := Open.dominant i
  have := Open.dominant j
  have he' : (e.trans (openField j)).trans b.pull = (e.trans a.pull).trans (openField i) := by
    ext f
    exact Open.pull_square b a j i he (e f)
  rw [he']
  exact h.restrict i

variable [IsAlgClosed k]

theorem Shrink.nef {S T : Spread W} (h : Shrink (S := S) S.stage T)
    (hn : Nef S.stage.π S.stage.D) : Nef T.stage.π T.stage.D := by
  obtain ⟨u,i,hu,he,hi,hπ,_,hk,hb,_⟩ := h
  have hd : T.stage.D = Open.divisor i S.stage.D := by
    ext P
    simp only [Stage.D,Finsupp.add_apply,Open.coeff,
      ((Open.proper i).mp hk).2,((Open.proper i).mp hb).2]
  rw [hd]
  exact Discard.nef_open S.stage.pair.1.2.1.1 T.stage.pair.1.2.1.1 S.stage.proj T.stage.proj
    T.stage.fac i (Shrink.overK he hπ) u hπ hn

namespace Discard
variable {p n : ℕ} {z : W.S} {s : Stage U} {e : Modification U W}

theorem History.refine_base (A : History e.f z p n s) (hn : Nef A.T.stage.π A.T.stage.D)
    (j : V.S ⟶ W.S) [IsOpenImmersion j] (hj : j ≫ W.toSpec = V.toSpec)
    (hu : IsNormal U.S) (hz : z ∈ Set.range j)
    (hr : e.f ⁻¹' Set.range j ⊆ Set.range A.j) :
    ∃ (B : History e.f z p n s) (b : Modification B.B V),
      Nef B.T.stage.π B.T.stage.D ∧ B.j ≫ e.f = b.f ≫ j ∧
      Set.range B.j = e.f ⁻¹' Set.range j := by
  obtain ⟨B,hB,_,hm⟩ := A.restrict j.opensRange hz (Resolution.surjective e z)
  have hr' : Set.range B.j = e.f ⁻¹' Set.range j :=
    hm.trans (Set.inter_eq_self_of_subset_right hr)
  have := B.openImage
  obtain ⟨b,hb⟩ := open_modification e hu B.j B.overK j hj hr'
  exact ⟨B,b,hB.1.nef hn,hb,hr'⟩

theorem History.start_open (A : History e.f z p n s)
    (d : Modification s.X U) (h : d.f = s.π) :
    ∃ (i : A.start.X.S ⟶ s.X.S) (_ : IsOpenImmersion i),
      i ≫ s.X.toSpec = A.start.X.toSpec ∧ i ≫ d.f = A.b.f ≫ A.j ∧
      Set.range i = d.f ⁻¹' Set.range A.j ∧
      A.start.K = Open.divisor i s.K ∧ A.start.B = Open.divisor i s.B := by
  obtain ⟨u,i,hu,he,hi,hπ,hr,hk,hb,_⟩ := A.restricts
  have hi' := Shrink.overK he hπ
  change u ≫ 𝟙 U.S = A.j at he
  rw [Category.comp_id] at he
  refine ⟨i,hi,hi',?_,?_,?_,?_⟩
  · rw [h,A.base_map,← he];exact hπ
  · rw [h,← he];exact hr
  · ext P;exact ((Open.proper i).mp hk).2 P
  · ext P;exact ((Open.proper i).mp hb).2 P

end Discard
end BCHM.Graphs
end
