module

public import BCHM.Session3.GStepsFixedSpread
import BCHM.Session4.ExDimension

/-!
# Stabilization on all horizontal strata

Select a recurrent coefficient-one prime through the moving horizontal
points. The single-prime replacement preserves those changes, their
scaling parameters, and the surrounding open immersions. Its normalized
cut has a klt different. All factorializations and marked-model
finiteness inputs therefore concern genuinely smaller dimensions.

There is no need to assume prior avoidance of smaller strata once one
uses this replacement.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session3 Session4 SmallModels Inversion Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]
    {U W : Variety k} {f : W.S ⟶ U.S} {D : OpenSteps f} {z y : U.S}
    {P : ∀ i, Prime (D.S i).stage.X} {B : ∀ i, OpenReplacement (D.S i).stage (P i)}
    {u : ∀ i, OpenSteps.SingleStep (z := y) D P i (B i) (B (i+1))}
    {X : ∀ i, Model (B i)} {t : ℝ}

theorem horizontal_lift (h : D.PrimeTrack y P) (i : ℕ)
    (Z : Model (B i)) (F : Z.Lifted) :
    ∃ x, (F.model.π ≫ (D.S i).j ≫ f) x = y := by
  obtain ⟨a,hy⟩ := Resolution.surjective F.m (genericPoint Z.N.T.S)
  refine ⟨a,?_⟩
  change D.projection i (Z.N.ν (F.m.f a)) = _
  rw [hy,(generic_prime Z.N).1]
  exact h.projects i

theorem limit_on_lift (hp : p.Prime) (hd : InRange p (D.S 0).stage.X) (i : ℕ)
    (Z : Model (B i)) (F : Z.Lifted) (H : Reserve (D.S i).stage (P i) t) :
    ∃ L G, KltPair L G ∧ Big F.model.π G ∧
      NumEq F.model.π (L+G) (F.model.D+t • F.model.C) := by
  have hd' : InRange p (D.S i).stage.X := ⟨hd.1,(D.dimension_le i).trans_lt hd.2⟩
  have hπ : ProjectiveOver (Z.N.ν ≫ (D.S i).stage.π ≫ 𝟙 _) := by
    rw [Category.comp_id]
    exact Z.projective
  have h := H.on_cut hp hd' Z.X (𝟙 _) hπ
  rw [Category.comp_id] at h
  obtain ⟨K,G,hk,hb,he⟩ := h
  exact F.representative hk hb he

theorem nef_on_lift (i : ℕ) (Z : Model (B i)) (F : Z.Lifted) :
    Nef F.model.π (F.model.D + D.r i • F.model.C) := by
  have hπ : ProjectiveOver (Z.N.ν ≫ (D.S i).stage.π ≫ 𝟙 _) := by
    rw [Category.comp_id]
    exact Z.projective
  have h := Z.X.nef (𝟙 _) hπ (D.w i).nef
  rw [Category.comp_id] at h
  exact F.nef h

theorem stops_on_prime (hp : p.Prime) (hd : InRange p (D.S 0).stage.X)
    (dim : topologicalKrullDim (D.S 0).stage.X.S = n)
    (small : ∀ d < n, SmallFactorializations k d)
    (cover : ∀ V : Variety k, CoverBelow V n)
    (ho : D.Retains z) (hy : y ⤳ z) (h : D.PrimeTrack y P)
    (ht : Tendsto D.r atTop (𝓝 t))
    (res : ∀ i, Nonempty (Reserve (D.S i).stage (P i) t))
    (w : ∀ i, Passage (B := B) (u i) (X i) (X (i+1))) :
    ∀ᶠ i in atTop, ¬D.changeAt z P i := by
  obtain ⟨S,T,hq⟩ := factorialized_cuts w small dim
  let q := fun i => Classical.choice (hq i)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (eventual_active w z hp hd S T q)
  let G : Sequence f := {
    z := z
    B := fun i => (D.S (m+i)).B
    j := fun i => (D.S (m+i)).j
    op := fun i => (D.S (m+i)).openImage
    overK := fun i => (D.S (m+i)).overK
    opens := fun i => ho (m+i)
    S := fun i => (S (m+i)).model
    T := fun i => (T (m+i)).model
    point := fun i => by
      obtain ⟨x,hx⟩ := horizontal_lift (B := B) h (m+i) (X _) (S _)
      exact ⟨x,hx.symm ▸ hy⟩
    u := fun i => (u (m+i)).u
    base := fun i => (u (m+i)).base
    isOpen := fun i => (u (m+i)).baseOpen
    part := fun i => q (m+i)
    changes := fun i => D.changeAt z P (m+i)
    step := fun i => Classical.choice (hm (m+i) (Nat.le_add_right _ _)) }
  have hd' : topologicalKrullDim (G.S 0).X.S < n := by
    change topologicalKrullDim (S m).Y.S < n
    rw [dimensionOfModification (S m).m]
    exact (X m).dim ((D.dimension_le m).trans_eq dim)
  obtain ⟨H⟩ := res m
  obtain ⟨L,A,hl,ha,he⟩ := limit_on_lift (B := B) hp hd m (X m) (S m) H
  have shift : Tendsto (fun i : ℕ => m+i) atTop atTop := by
    simpa only [Nat.add_comm _ m] using tendsto_add_atTop_nat m
  have hstop : ∀ᶠ i in atTop, ¬ D.changeAt z P (m+i) :=
    G.stops hp cover hd' L A hl ha (fun i => D.r (m+i)) (ht.comp shift) he
      (fun i => nef_on_lift (B := B) (m+i) (X _) (S _))
  obtain ⟨j,hj⟩ := eventually_atTop.mp hstop
  refine eventually_atTop.mpr ⟨m+j,fun i hi => ?_⟩
  simpa only [Nat.add_sub_of_le (show m ≤ i by omega)] using hj (i-m) (by omega)

end BCHM.Graphs.Cuts

namespace BCHM.Graphs.OpenSteps
open Cuts
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {U W : Variety k} {f : W.S ⟶ U.S}

theorem stratum_of_lower (D : OpenSteps f) (hp : p.Prime)
    (hd : InRange p (D.S 0).stage.X) (n : ℕ)
    (dim : topologicalKrullDim (D.S 0).stage.X.S = n)
    (small : ∀ d < n, SmallFactorializations k d)
    (cover : ∀ V : Variety k, CoverBelow V n)
    (t : ℝ) (hc : D.controlled t) (s : ℕ) :
    ∀ᶠ i in atTop, ¬D.touches i s := by
  by_contra hn
  have ht : ∃ᶠ i in atTop, D.touches i s :=
    (not_eventually.mp hn).mono fun _ h => not_not.mp h
  obtain ⟨P,h,hchanges⟩ := D.horizontal_track hp hd ht
  obtain ⟨B,_,_,hs⟩ := h.replace hp hc.ample
  let u := fun i => Classical.choice (hs i)
  obtain ⟨X,w⟩ := path_exists B u hp hd h (hc.zero (h.unit 0))
  have hstop := stops_on_prime (u := u) (X := X) hp hd dim small cover
    D.retains_generic (specializes_refl _) h hc.2.2.1 (hc.reserve hp h)
    (fun i => Classical.choice (w i))
  obtain ⟨i,hi,hni⟩ := (hchanges.and_eventually hstop).exists
  exact hni hi

end BCHM.Graphs.OpenSteps
end
