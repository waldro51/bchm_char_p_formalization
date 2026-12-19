module
public import BCHM.Session3.GenericObstruction
public import BCHM.Session3.GenericEndpoint
import BCHM.Session3.GMainJoin
import BCHM.Session3.GMainBaseChange
import BCHM.Session3.GMainExit
import BCHM.Session2.ResolutionProduct
import BCHM.Session4.DirReplaced

/-! Comparison after a sequence of scaling steps and restrictions
around the marked prime. The original base is unchanged. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.Generic.MarkedOpen
open Session3 Session4 Discard
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X W V T U : Variety k}
    {a : Modification X W} {z : W.S} {K B C E L H : Divisor X} {v : ℝ}
    {Z : Chart T} {M : Marks Z} {I : Finset T.F}
    {m : ℕ} {f : Fin m → T.F} {t : ℚ}
    {p n : ℕ} [CharP k p] {F : Finset Z.Y.F}
    {G : CoordinateGraph Z.a Z.D F} {j : W.S ⟶ G.Z.S}
    {Ω : Type u} [Field Ω] {χ : T.F → Ω}

variable {s : Stage W}

set_option maxHeartbeats 2400000 in
theorem along (D : MarkedOpen Z G χ) [IsOpenImmersion j]
    (hj : j ≫ G.Z.toSpec = W.toSpec) (hz : j z = D.z)
    (a : Modification s.X W) (ha : a.f = s.π)
    {E L : Divisor s.X} (ht : PointTrace a z s.K s.B s.C E L)
    (ho : G.OldFloor j a s.B) (hs : FloorSpan a s.B)
    (hm : MarkOrders M I t f ((G.fieldMap.trans (openField j)).trans a.pull) s.B)
    (A : History (𝟙 W.S) z p n s) :
    ∃ (b : Modification A.T.stage.X A.B) (w : A.B.S) (E' L' : Divisor A.T.stage.X),
      b.f = A.T.stage.π ∧ A.j w = z ∧
      PointTrace b w A.T.stage.K A.T.stage.B A.T.stage.C E' L' ∧
      G.OldFloor (A.j ≫ j) b A.T.stage.B ∧ FloorSpan b A.T.stage.B ∧
      (letI := A.openImage
       MarkOrders M I t f ((G.fieldMap.trans (openField (A.j ≫ j))).trans b.pull) A.T.stage.B) := by
  have := A.openImage
  obtain ⟨w,hw⟩ := A.keeps (show z ∈ (𝟙 W.S) ⁻¹' {z} from rfl)
  obtain ⟨u,i,hu,heu,hi,hπ,_,hk,hb,hc⟩ := A.restricts
  have hik := Shrink.overK heu hπ
  change u ≫ 𝟙 W.S = A.j at heu
  rw [Category.comp_id] at heu
  have he : i ≫ a.f = A.b.f ≫ A.j := by
    rw [ha,A.base_map]
    exact hπ.trans (congrArg (A.start.π ≫ ·) heu)
  have hK : A.start.K = Open.divisor i s.K := by ext P; exact ((Open.proper i).mp hk).2 P
  have hB : A.start.B = Open.divisor i s.B := by ext P; exact ((Open.proper i).mp hb).2 P
  have hC : A.start.C = Open.divisor i s.C := by ext P; exact ((Open.proper i).mp hc).2 P
  have ht' : PointTrace A.b w A.start.K A.start.B A.start.C
      (Open.divisor i E) (Open.divisor i L) := by
    rw [hK,hB,hC]
    exact ht.restrict A.b i A.j he hw
  have ho' : G.OldFloor (A.j ≫ j) A.b A.start.B := by rw [hB];exact ho.restrict A.b i A.j he
  have hx := A.start.pair.1.2.1.1
  have hs' : FloorSpan A.b A.start.B := by
    rw [hB]
    exact hs.restrict A.b i A.j hik he s.pair.1.2.1.1 hx A.start.fac
  have hm' : MarkOrders M I t f
      ((G.fieldMap.trans (openField (A.j ≫ j))).trans A.b.pull) A.start.B := by
    rw [hB,openField_comp]
    exact hm.restrict_over A.b i A.j he
  obtain ⟨b,he'⟩ := A.T.modification A.b A.base_map
  have hπ' : A.T.φ.a.f ≫ A.b.f = A.T.φ.b.f ≫ b.f := by
    rw [A.base_map,he']; exact A.T.φ.overBase
  obtain ⟨E',heE,_⟩ := transformUnique hx A.T.φ (Open.divisor i E)
  obtain ⟨L',heL,_⟩ := transformUnique hx A.T.φ (Open.divisor i L)
  exact ⟨b,w,E',L',he',hw,ht'.transform A.T.φ hx b hπ' A.T.canonical A.T.boundary
    A.T.scaling heE heL,ho'.transform A.T.φ b hπ' A.T.boundary,
    hs'.transform A.T.φ hx b hπ' A.T.fac A.T.boundary,
    hm'.overBase A.T.φ hx b hπ' A.T.boundary⟩

end BCHM.Graphs.Generic.MarkedOpen
end
