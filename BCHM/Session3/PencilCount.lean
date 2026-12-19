module
public import BCHM.Session3.PencilDlt
import Mathlib.Data.Finset.Card

/-! The new exceptional prime replaces two old axes. All other surviving
floor components map injectively to old components distinct from the axes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Reduction
open Session3 Comparison
variable {k : Type u} [Field k] {X W Y : Variety k}
  {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C} {g : Pencil J}
  {p : ℕ} {B : Divisor X}

def floors (B : Divisor X) : Finset (Prime X) := B.support.filter (fun P => B P = 1)

@[simp] theorem mem_floors (P : Prime X) : P ∈ floors B ↔ B P = 1 := by
  rw [floors,Finset.mem_filter,Finsupp.mem_support_iff]
  exact ⟨And.right,fun h => ⟨h.trans_ne one_ne_zero,h⟩⟩

theorem open_count (i : Y.S ⟶ X.S) [IsOpenImmersion i] (B : Divisor X) :
    (floors (Open.divisor i B)).card ≤ (floors B).card :=
  Finset.card_le_card_of_injOn (Open.prime i)
    (fun P h => (mem_floors _).mpr ((mem_floors (B := Open.divisor i B) P).mp h)) (Open.prime i).injective.injOn

variable [IsAlgClosed k]

theorem Full.decreases (H : Full g B) (h : Prepared p D B) (hg : g.Properties)
    (V : Window g.f H.K H.G) (ht : Set.range V.j ⊆ g.torus) :
    (floors (Open.divisor V.i H.G)).card < (floors B).card := by
  apply lt_of_le_of_lt _ (Finset.card_erase_lt_of_mem ((mem_floors _).mpr h.two))
  let A := floors (Open.divisor V.i H.G)
  let T := (floors B).erase D.A
  have pick (i : {P // P ∈ A}) :
      ∃ Q ∈ T, (Q = D.S ∧ Open.prime V.i i.val = g.E) ∨
        (Q ≠ D.S ∧ g.r.f (V.i i.val.val) = Q.val) := by
    let P := Open.prime V.i i.val
    by_cases he : P = g.E
    · exact ⟨D.S,Finset.mem_erase.mpr ⟨D.distinct,(mem_floors _).mpr h.one⟩,.inl ⟨rfl,he⟩⟩
    have hp : H.G P = 1 := (mem_floors i.val).mp i.property
    have hm : g.f.f P.val ∈ g.torus :=
      ht (show V.i i.val.val ∈ g.f.f ⁻¹' Set.range V.j by rw [← V.image];exact Set.mem_range_self _)
    obtain ⟨hs,ha⟩ := no_axes hg P hm
    obtain ⟨Q,hQ,hb⟩ := H.strict P he
    exact ⟨Q,Finset.mem_erase.mpr ⟨fun e => ha (hQ.trans (congrArg Subtype.val e)),
      (mem_floors _).mpr (hb.symm.trans hp)⟩,
      .inr ⟨fun e => hs (hQ.trans (congrArg Subtype.val e)),hQ⟩⟩
  choose f hf he using pick
  let φ : A → T := fun i => ⟨f i,hf i⟩
  apply Finset.card_le_card_of_injective (f := φ)
  intro i j hij
  have eq : f i = f j := congrArg Subtype.val hij
  have hi := he i
  rw [eq] at hi
  apply Subtype.ext
  apply (Open.prime V.i).injective
  rcases hi with ⟨h₁,hi⟩ | ⟨h₁,hi⟩ <;> rcases he j with ⟨h₂,hj⟩ | ⟨h₂,hj⟩
  · exact hi.trans hj.symm
  · exact (h₂ h₁).elim
  · exact (h₁ h₂).elim
  · exact (g.r.primeOver D.dlt.1.2.1.1 (f j)).unique hi hj

end BCHM.Graphs.Reduction
end
