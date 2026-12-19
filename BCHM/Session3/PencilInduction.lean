module
import BCHM.Session4.ExDimension
public import BCHM.Session3.PencilPatch
public import BCHM.Session3.PencilCount
public import BCHM.Session3.PencilCut
import BCHM.Session3.CoordinateConstruction
import BCHM.Session3.ZeroCase
import BCHM.Session2.ChartOpen

/-! Repeated pencil reductions on the graph of a finite list. An affine
restriction never increases the floor count. On the torus the count drops,
so the process ends with a single negative prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Reduction
open Session3 Session3.Zero Comparison Session5
variable {k : Type u} [Field k] {X W Y T : Variety k}
    {a : Modification X W} {D : Prime W} {F : Finset X.F}
    {R : CoordinateGraph a D F} {E : SlopeEquations a D F}
    {b : Modification Y T} {K B : Divisor Y} {p : ℕ}

/-- Inputs from rank-one descent, the two-floor comparison, and the
toroidal description of the normalized pencil. -/
structure Input (k : Type u) [Field k] (p : ℕ) (δ : WithBot ℕ∞) : Prop where
  descend : ∀ {Y T : Variety k} {b : Modification Y T} {K B : Divisor Y},
    topologicalKrullDim Y.S = δ → Data p b K B → ∀ S : Prime Y, B S = 1 → Ample b.f (-S.divisor) →
    ∀ A, QCartier A → NumEq b.f A 0 → Descends b.f A
  pencil : ∀ {Y T : Variety k} {D : TwoFloors Y T},
    topologicalKrullDim Y.S = δ → InRange p Y → 3 ≤ topologicalKrullDim Y.S → RankOne D.f.f → D.ρ < 0 →
    ∀ C : Crossing D, ¬HasFlip D → ∀ J : PencilWeights C,
    ∃ g : Pencil J, g.Properties ∧ ¬ LocalFG g.f.f g.P g.torus
  snc : ∀ {Y T : Variety k} {D : TwoFloors Y T} {C : Crossing D}
    {J : PencilWeights C} (g : Pencil J), g.Properties →
    ∀ {B : Divisor Y}, B D.S ≠ 0 → B D.A ≠ 0 → ∀ {G : Divisor g.Y},
    (∀ P, G P ≠ 0 → P = g.E ∨ ∃ Q : Prime Y, B Q ≠ 0 ∧ g.r.f P.val = Q.val) →
    ∀ y : g.Y.S, g.f.f y ∈ g.torus → SNCAt B (g.r.f y) → SNCAt G y

variable [IsAlgClosed k]

/-- A single strict decrease, with the affine restrictions included. -/
theorem decrease (input : Input k p (topologicalKrullDim W.S)) {L : TwoFloors Y T} (h : Prepared p L B)
    (C : Crossing L) (Z : Patch R E L.f B) :
    ∃ (U V : Variety k) (f : Modification U V) (M G : Divisor U),
      Nonempty (Patch R E f G) ∧ Data p f M G ∧ ¬ FlipExists f M G ∧
      (∃ Q : Prime U, G Q = 1) ∧ (∀ Q : Prime U, G Q = 1 → Ample f.f (-Q.divisor)) ∧
      (floors G).card < (floors B).card := by
  obtain ⟨A,hv,_⟩ := negative_test L.f L.dlt.1.2.1.1 L.factorial h.data.rank
  have h3 := dim_three L.f L.dlt.1.2.1.1 L.contr.2.1 L.small A hv
  obtain ⟨J⟩ := weights C h.sign
  obtain ⟨g,hg,hfail⟩ := input.pencil Z.dimension h.data.range h3 h.data.rank h.sign C h.noFlip J
  obtain ⟨H⟩ := full h g hg
  obtain ⟨V,hV⟩ := H.window h hg hfail
  obtain ⟨hd,hfloor,hanti⟩ := H.source h hg V hV
    (input.snc g hg (h.one.trans_ne one_ne_zero) (h.two.trans_ne one_ne_zero) H.support)
  obtain ⟨Z'⟩ := Z.lift g.r g.f g.s.f g.comm g.gx.1 H.G (by
    intro P hp
    obtain ⟨Q,hQ,he⟩ := H.strict P (fun e => hp (e.symm ▸ H.one))
    exact ⟨Q,fun e => hp (he.trans e),hQ⟩)
  exact ⟨V.Y,V.T,V.b,_,_,Z'.restrict V,hd,V.noFlip hg.1,hfloor,hanti,H.decreases h hg V hV⟩

variable [CharP k p]

set_option maxHeartbeats 700000 in
theorem to_single (hp : p.Prime) (input : Input k p (topologicalKrullDim W.S)) (n : ℕ)
    (Z : Patch R E b B) (d : Data p b K B) (hf : ¬FlipExists b K B)
    (hj : ∃ P : Prime Y, B P = 1) (hn : ∀ P : Prime Y, B P = 1 → Ample b.f (-P.divisor))
    (hsize : (floors B).card ≤ n) : Nonempty (SingleFloor R E) := by
  induction n using Nat.strong_induction_on generalizing Y T with
  | ind n ih =>
    obtain ⟨S,hs⟩ := hj
    have hd := input.descend Z.dimension d S hs (hn _ hs)
    by_cases hu : ∀ Q, B Q = 1 → Q = S
    · exact single Z d hf S hs (hn _ hs) hu hd
    push Not at hu
    obtain ⟨P,hP,hne⟩ := hu
    obtain ⟨x,hx,_⟩ := d.closed hf
    obtain ⟨V,_,_,L,hL,_,_,hl⟩ := prepare d S P hs hP (Ne.symm hne) hn hd x hx ⊤ trivial
    obtain ⟨Z'⟩ := Z.restrict V
    have Z₁ : Patch R E L.f (Open.divisor V.i B) := hL.symm ▸ Z'
    obtain ⟨J,D,hD,h',⟨C⟩⟩ := hl.cut hp (input.descend Z₁.dimension hl.data L.S hl.one L.negative)
    obtain ⟨Z''⟩ := Z₁.restrict J
    have Z₂ : Patch R E D.f (Open.divisor J.i (Open.divisor V.i B)) := hD.symm ▸ Z''
    obtain ⟨U,T,f,M,G,⟨Z₃⟩,hd',hf',hfloors,hanti,hlt⟩ := decrease input h' C Z₂
    have hlt' := hlt.trans_le ((open_count J.i _).trans ((open_count V.i _).trans hsize))
    exact ih _ hlt' Z₃ hd' hf' hfloors hanti le_rfl

theorem negative_data (hp : p.Prime) (hd : InRange p Y) {S : Prime Y}
    (h : NegativeFloor b K S B) : Data p b K (S.divisor+B) := by
  obtain ⟨hf,hp',hr,_,_,hs,hc,hR,_,hn⟩ := h
  have hx := hp'.1.2.1.1
  choose U hu hsnc using fun P => Refinement.snc_at_prime hp hx P (S.divisor+B)
  refine ⟨hd,hf,hs,hc,hR,⟨hp'.1,⨆ P,U P,?_,?_⟩,ratAdd (rat_prime S) hr,?_⟩
  · intro x hx
    obtain ⟨P,hP⟩ := Opens.mem_iSup.mp hx
    exact hsnc P x hP
  · intro Z hz g Q hq
    by_cases he : Order.coheight (g.f Q.val) = 1
    · exact Opens.mem_iSup.mpr ⟨⟨_,he⟩,hu _⟩
    exact (lt_irrefl _ (hp'.2 Z hz g Q he 0 hq)).elim
  · rwa [← add_assoc]

theorem transition (hp : p.Prime) (input : Input k p (topologicalKrullDim W.S)) (wall : GraphWallInput k p (topologicalKrullDim W.S))
    (hz : ZeroFloorInput k p (topologicalKrullDim W.S)) (hd : InRange p X) (a : Modification X W)
    (hW : IsAffine W.S) (K B : Divisor X) (S : Prime X)
    (h : NegativeFloor a K S B) (D : Prime W) (hD : a.f S.val = D.val)
    (hf : ¬ FlipExists a K (S.divisor+B)) (F : Finset X.F)
    (hF : (F : Set X.F) ⊆ Complement a D) :
    ∃ Z : Chart X, Z.Failed ∧ (F : Set X.F) ⊆ Z.A ∧
      ∃ s ∈ Complement a D, s ≠ 0 ∧ s ∈ Z.A ∧ s⁻¹ ∈ Z.A ∧
        Z.C = Invert (Complement a D) s := by
  have d := negative_data hp hd h
  have hneg := h.2.2.2.2.2.2.2.2.1
  have desc := input.descend (Session4.dimensionOfModification a) d S (by simp [Prime.divisor,h.2.2.2.1]) hneg
  obtain ⟨G,hG,hc,⟨E⟩⟩ := slope_equations hp hW h hD desc F hF
  obtain ⟨R⟩ := coordinate_graph hW a d.contraction D G hc
  obtain ⟨M⟩ := R.missing hp wall hd hW h hD hf
  obtain ⟨V,hd',⟨Z⟩,hfloors,hn⟩ := initial hp hz M E
  obtain ⟨Y⟩ := to_single hp input _ Z hd' (V.noFlip M.s.fac) hfloors hn le_rfl
  obtain ⟨Q,hQ,hr,ht⟩ := Y.transition hW h hD desc
  exact ⟨Q,hQ,fun _ h => hr (hG h),ht⟩

end BCHM.Graphs.Reduction
end
