module

public import BCHM.Session3.GStepsOpenLift
public import BCHM.Session3.GStepsOpenRank
import BCHM.Session4.ExDimension

/-! # Eventual smallness on the lifted horizontal cuts

Numerical rank is nonincreasing both across the wall and under the
following restriction. At a wall with unchanged rank no horizontal
or vertical divisor is lost before the restriction. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session3 Session4 Directed SmallModels
variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]
    {U W V : Variety k} {f : W.S ⟶ U.S}

structure Active (f : W.S ⟶ U.S) (z : U.S) (S T : CutModel W) (change : Prop) where
  l : Link S T
  improves : ∃ M N, PullsTo l.a S.D M ∧ PullsTo l.b T.D N ∧ N ≤ M ∧
    (change → ∃ E : Prime l.W, N E < M E ∧ f (S.π (l.a.f E.val)) ⤳ z)

theorem open_links {z : U.S} (B : ℕ → Variety k) (g : ∀ i, (B i).S ⟶ U.S)
    (S T : ∀ i, CutModel (B i)) (u : ∀ i, (B (i+1)).S ⟶ (B i).S)
    (h : ∀ i, Portion (T i) (S (i+1)) (u i))
    (changes : ℕ → Prop)
    (step : ∀ᶠ i in atTop, Nonempty (Forward (S i) (T i) (changes i)
      (fun x => g i x ⤳ z))) :
    ∀ᶠ i in atTop, Nonempty (Active (g i) z (S i) (T i) (changes i)) := by
  let c (i) := (numericalLattice (S i).π (S i).proj (S i).normal).some
  let d (i) := (numericalLattice (T i).π (T i).proj (T i).normal).some
  apply eventual_small (fun i => (c i).rank)
  filter_upwards [step] with i hi
  obtain ⟨F⟩ := hi
  obtain ⟨h₁,h₂⟩ := rank (S i).normal (S i).fac F.mark (T i).fac (c i) (d i)
  have := (h i).op
  have h₃ := (rank_open (T i).normal (S (i+1)).normal (T i).fac (h i).i
    (h i).overK _ (h i).square (d i) (c (i+1))).1
  refine ⟨h₃.trans h₁,fun he => ?_⟩
  have hs := h₂ (le_antisymm h₁ (he.symm.trans_le h₃))
  exact ⟨⟨F.step hs,F.comp⟩⟩

variable {D : OpenSteps f} {R : ∀ i, Prime (D.S i).stage.X} {z : U.S}
    {B : ∀ i, OpenReplacement (D.S i).stage (R i)}
    {u : ∀ i, OpenSteps.SingleStep (z := z) D R i (B i) (B (i+1))}
    {X : ∀ i, Model (B i)}
    (w : ∀ i, Passage (B := B) (u i) (X i) (X (i+1)))

theorem factorialized_cuts (small : ∀ d < n, SmallFactorializations k d)
    (dim : topologicalKrullDim (D.S 0).stage.X.S = n) :
    ∃ (S : ∀ i, (X i).Lifted) (T : ∀ i, (w i).Y.Lifted),
      ∀ i, Nonempty (Portion (T i).model (S (i+1)).model (u i).u) := by
  have ht (i) : topologicalKrullDim (D.R i).X.S ≤ n :=
    ((dimensionOfModification (D.w i).g).trans
      (dimensionOfModification (D.w i).f).symm).trans_le ((D.dimension_le i).trans_eq dim)
  let T (i) := ((w i).Y.lift small (ht i)).some
  choose S hS using fun i => (w i).smaller.lift (u i).u (u i).square' (u i).image (T i)
  let S' : ∀ i, (X i).Lifted := fun i => Nat.casesOn (motive := fun j => (X j).Lifted)
    i ((X 0).lift small dim.le).some S
  exact ⟨S',T,hS⟩

theorem eventual_active (y : U.S) (hp : p.Prime) (hd : InRange p (D.S 0).stage.X)
    (S : ∀ i, (X i).Lifted) (T : ∀ i, (w i).Y.Lifted)
    (h : ∀ i, Portion (T i).model (S (i+1)).model (u i).u) :
    ∀ᶠ i in atTop, Nonempty (Active ((D.S i).j ≫ f) y (S i).model (T i).model
      (D.changeAt y R i)) := by
  apply open_links (fun i => (D.S i).B) (fun i => (D.S i).j ≫ f) (fun i => (S i).model)
    (fun i => (T i).model) (fun i => (u i).u) h
  filter_upwards [no_rise_on_opens B u X w hp hd] with i hi
  obtain ⟨hr,ht,hs⟩ := (w i).wall.transform (D.pos i) hi
  apply forward_at (w i).wall.g (S i) (T i) (w i).wall.over hr ht hs
    (X i).X.cartier (w i).Y.X.cartier
  rintro ⟨x,hx,hhor,hn⟩
  obtain ⟨E,hE,he⟩ := (w i).wall.strict x hx hn
  refine ⟨E,hE,?_⟩
  have h' := he.map ((D.S i).j ≫ f).continuous
  rw [show ((D.S i).j ≫ f) ((D.S i).stage.π x) = y from hhor] at h'
  exact h'

end BCHM.Graphs.Cuts
end
