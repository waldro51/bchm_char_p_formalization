module

public import BCHM.Session3.GStepsNoExtraction
public import BCHM.Session3.OpenDiscrepancy
import BCHM.Session4.NonLocus
public import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! Discrepancy comparison on the outgoing cuts of a shrinking program.
The order of a prime disappearing in the next open still occurs on this
cut, so it is included in the coefficient argument. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session3
variable {k : Type u} [Field k] {X Y Z : Pair k}

structure Smaller (X Y : Pair k) where
  j : Y.X.S ⟶ X.X.S
  isOpen : IsOpenImmersion j
  overK : j ≫ X.X.toSpec = Y.X.toSpec
  canonical : Y.K = @Open.divisor _ _ _ _ j isOpen X.K
  boundary : Y.B = @Open.divisor _ _ _ _ j isOpen X.B

attribute [local instance] Smaller.isOpen

def Smaller.mark (h : Smaller X Y) : X.X.F ≃+* Y.X.F := by
  have := Open.dominant h.j
  exact RingEquiv.ofBijective _ (Open.open_bijective h.j)

variable [IsAlgClosed k]

theorem Smaller.before (h : Smaller X Y) {d : ℝ} {v : Y.X.F → ℤ} (hv : Y.Seen v d) :
    X.Seen (v ∘ h.mark) d := by
  obtain ⟨w,rfl,hd⟩ := hv
  obtain ⟨T,b,i,ht,hi,he⟩ := Open.extend h.j h.overK w.a w.normal
  obtain ⟨L,hL,hb,hc⟩ := X.pair.2.2 T ht b
  obtain ⟨a,ha,_⟩ := hc (Open.prime i w.E)
  let e := 1+L (Open.prime i w.E) - a
  have he' : LogDiscrepancy b X.K X.B (Open.prime i w.E) e :=
    ⟨L,hL,hb,by unfold e; rwa [sub_sub_cancel]⟩
  have hc := Open.discrepancy w.a b h.j i h.overK he he'
  rw [← h.canonical,← h.boundary] at hc
  have heq := Session4.discrepancyUnique Y.pair.1 w.normal hc hd
  refine ⟨⟨T,ht,b,Open.prime i w.E⟩,?_,heq ▸ he'⟩
  funext z
  have := Open.dominant h.j
  have := Open.dominant i
  change Scheme.ord (b.pull z) (i w.E.val) =
    Scheme.ord (w.a.pull (dominantFunctionFieldMap h.j z)) w.E.val
  rw [Open.pull_square w.a b h.j i he,ord_dominantFunctionFieldMap_of_isOpenImmersion]

def Smaller.rise (h : Smaller X Y) (g : Diagram Y Z) : Rise X Z where
  mark := h.mark.trans g.mark
  raises := g.raises
  appears Q hQ := by
    obtain ⟨d,hd,hd'⟩ := g.appears Q hQ
    exact ⟨d,hd,h.before hd'⟩
  before hv := by
    obtain ⟨d,hd,hd'⟩ := g.before hv
    exact ⟨d,hd,h.before hd'⟩

theorem eventually_equal_open {p : ℕ} [CharP k p] (hp : p.Prime)
    (A B : ℕ → Pair k) (g : ∀ i, Diagram (A i) (B i))
    (j : ∀ i, Smaller (B i) (A (i+1)))
    (wf : {b | ∃ i, ∃ Q : Prime (B i).X, (B i).B Q = b}.IsWF) :
    ∀ᶠ i in atTop, ∀ E : Prime (g i).W, Order.coheight ((g i).b.f E.val) = 1 →
      (g i).N E = (g i).M E := by
  obtain ⟨m,h⟩ := eventually_atTop.mp
    (eventually_no_rise B (fun i => (j i).rise (g (i+1))) hp wf)
  refine eventually_atTop.mpr ⟨m+1,fun i hi => ?_⟩
  cases i with
  | zero => omega
  | succ i =>
    intro E hE
    by_contra he
    exact h i (by omega) ⟨_,hE⟩ ⟨E,lt_of_le_of_ne ((g (i+1)).le E) he,rfl⟩

end BCHM.Graphs.Cuts
end
