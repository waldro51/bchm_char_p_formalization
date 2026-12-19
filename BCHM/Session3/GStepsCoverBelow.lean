module

public import BCHM.Session3.GStepsFiniteMarkings
public import BCHM.Types.Induction
import BCHM.Session3.GStepsLocalCentre
import BCHM.Session4.FibreDimensions

/-!
# Small geography on a normalized cut

The polytope induction of small geography requires a good model only
in the dimension of the cut. Use the lower-dimensional program at
the movable centre of the polytope, including after a change of base.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]
    {W : Variety k}

theorem cover_of_range (hp : p.Prime)
    (ih : Through.{u} p (n-1)) : CoverBelow W n := by
  intro Y hy π hπ hf K P hP
  obtain ⟨d,hdim⟩ := Session4.dimensionNatural Y
  have hd' : d < n := by rw [hdim] at hy;exact_mod_cast hy
  have prog := ih k d (by omega)
  suffices ∀ m : ℕ, ∀ (T V : Variety k) (f : T.S ⟶ V.S), ProjectiveOver f → QFactorial T →
      topologicalKrullDim T.S = d → ∀ L (Q : Finset (Divisor T)), LocalGeo.rank Q = m →
      (∀ G ∈ convexHull ℝ (Q : Set (Divisor T)), KltPair L G ∧ Big f G) →
      LocalGeo.Covered f L (convexHull ℝ (Q : Set (Divisor T))) from
    this _ Y W π hπ hf hdim K P rfl hP
  intro m
  induction m using Nat.strong_induction_on with
  | ind m induct =>
    intro T V f hproj hfac ht L Q hm hQ
    by_cases he : (convexHull ℝ (Q : Set (Divisor T))).Nonempty
    · obtain ⟨B,hB⟩ := he
      apply LocalGeo.finiteCover hproj (hQ _ hB).1.1.1 hfac L Q
      intro D hD hmD
      obtain ⟨hk,hbig⟩ := hQ _ hD
      have hpseudo := LocalGeo.movable_pseudo hproj hk.1.1 hfac hmD
      have hg := (prog.models f hproj ht L D hk (.inl ⟨hbig,hpseudo⟩)).1
      have hlen (m : ℕ) (he : topologicalKrullDim T.S = m) : LengthIn k m := by
        obtain rfl : m = d := by exact_mod_cast he.symm.trans ht
        exact prog.length
      refine LocalGeo.nearCentreOfGoodModel hp hlen hproj hfac L D Q hQ hD hmD ?_ hg
      intro T' V' f' hf' hfac' heq L' Q' hlt hQ'
      exact induct _ (hlt.trans_eq hm) T' V' f' hf' hfac' (heq.trans ht) L' Q' rfl hQ'
    · exact ⟨∅,by simp,fun D hd => (he ⟨D,hd⟩).elim⟩

end BCHM.Graphs.Cuts
end
