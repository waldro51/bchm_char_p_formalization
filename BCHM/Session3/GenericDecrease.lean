module
public import BCHM.Session3.GenericTorus
public import BCHM.Session3.GenericInitial
import BCHM.Session3.PencilCount
import BCHM.Session3.PencilDlt
import BCHM.Session3.ZeroCase

/-! Reduce a failure over the generic point to a bare prime.
Both the target and its point may change, but each iteration
strictly reduces the number of components of the floor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Reduction
open Session3 Session3.Zero Comparison
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U Y T : Variety k}
  {p : ℕ} {a : Modification X W} {D : Prime W} {F : Finset X.F}
  {R : CoordinateGraph a D F} {E : SlopeEquations a D F}
  {b : Modification Y T} {K B : Divisor Y} {r : W.S ⟶ U.S}

theorem decrease_over (input : Input k p (topologicalKrullDim W.S)) {L : TwoFloors Y T}
    (h : Prepared p L B) (C : Crossing L) (Z : OverGenericPoint R E r L.f L.K B) :
    ∃ (M V : Variety k) (f : Modification M V) (A G : Divisor M),
      IsAffine V.S ∧ Nonempty (OverGenericPoint R E r f A G) ∧ Data p f A G ∧
      (∃ Q : Prime M, G Q = 1) ∧ (∀ Q : Prime M, G Q = 1 → Ample f.f (-Q.divisor)) ∧
      (floors G).card < (floors B).card := by
  obtain ⟨A,hv,_⟩ := negative_test L.f L.dlt.1.2.1.1 L.factorial h.data.rank
  have h3 := dim_three L.f L.dlt.1.2.1.1 L.contr.2.1 L.small A hv
  obtain ⟨J⟩ := weights C h.sign
  obtain ⟨g,hg,hfail⟩ := input.pencil Z.patch.dimension h.data.range h3 h.data.rank
    h.sign C h.noFlip J
  obtain ⟨H⟩ := full h g hg
  obtain ⟨V,hV,he⟩ := H.window_over input h hg hfail (Z.patch.r ≫ r) Z.patch.dimension
    Z.x Z.fail Z.horizontal
  obtain ⟨hd,hfloor,hanti⟩ := H.source h hg V hV
    (input.snc g hg (h.one.trans_ne one_ne_zero) (h.two.trans_ne one_ne_zero) H.support)
  obtain ⟨Z',hz⟩ := Z.patch.lift_map g.r g.f g.s.f g.comm g.gx.1 H.G (by
    intro P hp
    obtain ⟨Q,hQ,eq⟩ := H.strict P (fun e => hp (e.symm ▸ H.one))
    exact ⟨Q,fun e => hp (eq.trans e),hQ⟩)
  obtain ⟨Z'',hz'⟩ := Z'.restrict_map V
  refine ⟨V.Y,V.T,V.b,_,_,V.affine,⟨⟨Z'',?_,V.x,?_,V.fails_at hg.1⟩⟩,
    hd,hfloor,hanti,H.decreases h hg V hV⟩
  · rw [hz',hz,Category.assoc,Category.assoc,Z.overK,g.s.projective.2,V.hj]
  · rw [hz',hz]
    exact he

set_option maxHeartbeats 1000000 in
theorem to_bare_over [CharP k p] (hp : p.Prime) (input : Input k p (topologicalKrullDim W.S))
    (n : ℕ) (Z : OverGenericPoint R E r b K B) (ha : IsAffine T.S) (d : Data p b K B)
    (hj : ∃ P : Prime Y, B P = 1) (hn : ∀ P : Prime Y, B P = 1 → Ample b.f (-P.divisor))
    (hsize : (floors B).card ≤ n) : Nonempty (BareOver R E r) := by
  induction n using Nat.strong_induction_on generalizing Y T with
  | ind n ih =>
    obtain ⟨S,hs⟩ := hj
    have hd := input.descend Z.patch.dimension d S hs (hn _ hs)
    by_cases hu : ∀ Q, B Q = 1 → Q = S
    · exact Z.single d ha S hs (hn _ hs) hu hd
    push Not at hu
    obtain ⟨P,hP,hne⟩ := hu
    obtain ⟨V,L,hl,⟨Z₁⟩⟩ := Z.prepare d S P hs hP (Ne.symm hne) hn hd
    obtain ⟨J,D,h',⟨C⟩,⟨Z₂⟩⟩ := hl.cut_over hp Z₁
      (input.descend Z₁.patch.dimension hl.data L.S hl.one L.negative)
    obtain ⟨M,V',f,A,G,ha',⟨Z₃⟩,hd',hfloors,hanti,hlt⟩ := decrease_over input h' C Z₂
    have hlt' := hlt.trans_le ((open_count J.i _).trans ((open_count V.i _).trans hsize))
    exact ih _ hlt' Z₃ ha' hd' hfloors hanti le_rfl

theorem reduce_over [CharP k p] (hp : p.Prime) (input : Input k p (topologicalKrullDim W.S))
    (h : FirstPatch R E r p) : Nonempty (BareOver R E r) := by
  obtain ⟨Y,T,b,K,B,ha,d,⟨Z⟩,hj,hn⟩ := h
  exact to_bare_over hp input _ Z ha d hj hn le_rfl

end BCHM.Graphs.Reduction
end
