module
public import BCHM.Session3.GenericPencil
public import BCHM.Session3.PencilInduction
import BCHM.Session3.GenericRestart
import BCHM.Session3.LocalGeneration
import BCHM.Session3.SpreadGeometry
import BCHM.Session3.ZeroCase
import BCHM.Session2.FiniteCover
import BCHM.GraphsSpread

/-! A pencil over the generic point. If all failures on its torus
were vertical, a single open of the smooth base would remove them.
A new pencil on the restricted axes would then have finite generation
on its entire torus, contradicting the comparison there. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Reduction
open Session3 Session3.Glue Session3.Zero Comparison Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U Y T : Variety k}
  {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C} {G : Pencil J}
  {p : ℕ} {B : Divisor X}

theorem Full.generation_open (H : Full G B) (h : Prepared p D B) (hg : G.Properties)
    (a : Modification Y T) (hy : IsNormal Y.S) (ha : Small a)
    (u : Y.S ⟶ G.Y.S) (v : T.S ⟶ G.V.S) [IsOpenImmersion u] [IsOpenImmersion v]
    (hv : v ≫ G.V.toSpec = T.toSpec) (hc : u ≫ G.f.f = a.f ≫ v)
    (O : Set T.S) (ho : ∀ y ∈ O, ¬FailsAt G.f H.K H.G (v y)) :
    LocalFG a.f (Open.divisor u G.P) O := by
  obtain ⟨q,hq,he⟩ := H.slope
  obtain ⟨m,hm,hM⟩ := qcOfRat hg.1 (ratAdd (ratOfCanonical H.canonical) (H.rational h))
  obtain ⟨A,ha',hA⟩ := Resolution.push_integral G.f G.gw.1 _ hM
  obtain ⟨F,hF,_⟩ := pushforwardUnique G.f G.gw.1 G.gx.1 G.P
  have hint : IntegralDiv (Open.divisor v F) := by
    intro P
    obtain ⟨Q,hQ⟩ := (G.f.primeOver G.gw.1 (Open.prime v P)).exists
    rw [Open.coeff,← hF _ Q hQ]
    exact hg.2.2.2.2.1 Q
  have ht := restrict_qc v (shift_base G.f G.gx.1 G.gw.1 hA hF he)
  have hshift : QCartier (Open.divisor v A - ((m:ℝ)*(q:ℝ)) • Open.divisor v F) := by
    convert ht using 1
    ext
    rfl
  exact local_generation G.f G.gx.1 G.gw.1 H.K H.G hm ha' hA a hy ha v hv hint
    (push_over_open hF a u v hc) (mul_pos (Nat.cast_pos.mpr hm) (Rat.cast_pos.mpr hq))
    hshift O ho

theorem Full.shrink_torus (H : Full G B) (h : Prepared p D B) (hg : G.Properties)
    (hf : ¬ LocalFG G.f.f G.P G.torus) (r : W.S ⟶ U.S)
    (hn : ∀ y ∈ G.torus, FailsAt G.f H.K H.G y → r (G.s.f y) ≠ genericPoint U.S) :
    ∃ O : U.S.Opens, genericPoint U.S ∈ O ∧
      ∀ y ∈ G.torus, r (G.s.f y) ∈ O → ¬FailsAt G.f H.K H.G y := by
  obtain ⟨V,hV⟩ := H.window h hg hf
  let z := G.s.pull (D.f.pull.symm J.μ)
  let L : G.V.S.Opens := ⟨G.torus,(FiniteCover.regOpen z).inter (FiniteCover.regOpen z⁻¹)⟩
  let i : (Open.openPart G.V L ⟨V.j V.x,hV (Set.mem_range_self _)⟩).S ⟶ G.V.S := L.ι
  obtain ⟨O,⟨w,hw⟩,ho⟩ := shrinkOffClosed (i ≫ G.s.f ≫ r)
    (i ⁻¹' {y | FailsAt G.f H.K H.G y})
    ((failureClosed G.f H.K H.G).preimage i.continuous)
    (fun y hy => hn (i y) y.property hy)
  refine ⟨O,(genericPoint_specializes w).mem_open O.isOpen hw,fun y hy hry hfail => ?_⟩
  have hdis := Set.disjoint_left.mp ho
  exact hdis (a := (⟨y,hy⟩ : L)) hfail hry

set_option maxHeartbeats 2000000 in
theorem Full.window_over {δ : WithBot ℕ∞} (input : Input k p δ)
    (H : Full G B) (h : Prepared p D B) (hg : G.Properties)
    (hf : ¬ LocalFG G.f.f G.P G.torus) (r : W.S ⟶ U.S)
    (hd : topologicalKrullDim X.S = δ)
    (x : W.S) (hx : FailsAt D.f D.K B x) (hr : r x = genericPoint U.S) :
    ∃ V : Window G.f H.K H.G, Set.range V.j ⊆ G.torus ∧
      r (G.s.f (V.j V.x)) = genericPoint U.S := by
  by_contra hh
  have hn (y) (hy : y ∈ G.torus) (hfail : FailsAt G.f H.K H.G y) :
      r (G.s.f y) ≠ genericPoint U.S := by
    let z := G.s.pull (D.f.pull.symm J.μ)
    let L : G.V.S.Opens := ⟨G.torus,(FiniteCover.regOpen z).inter (FiniteCover.regOpen z⁻¹)⟩
    obtain ⟨V,hx,hV⟩ := Reduction.window hg.2.2.2.1 y hfail L hy
    exact fun he => hh ⟨V,hV,by rw [hx]; exact he⟩
  obtain ⟨O,hO,hgood⟩ := H.shrink_torus h hg hf r hn
  have ha := h.axes_failure (input.descend hd h.data D.S h.one D.negative) x hx
  obtain ⟨V,_,hV⟩ := Reduction.window D.contr x ha (r ⁻¹ᵁ O) (show r x ∈ O by rwa [hr])
  obtain ⟨L,hL,hρ,hs,ht,_,hb,hmiss,hR,hrange⟩ := h.axes_window V
  have := Open.dominant V.i
  obtain ⟨C',hP,hQ,h₁,h₂⟩ := h.crossing_window C V L hρ hs ht hb
  obtain ⟨J',hμ⟩ := restricted_weights J V L C' hρ hs ht hP hQ h₁ h₂
  obtain ⟨A,hv,_⟩ := negative_test L.f L.dlt.1.2.1.1 L.factorial hR
  have h3 := dim_three L.f L.dlt.1.2.1.1 L.contr.2.1 L.small A hv
  obtain ⟨G',hg',hf'⟩ := input.pencil (V.dim.trans hd) hrange h3 hR
    (by rw [hρ]; exact h.sign) C' hmiss J'
  obtain ⟨u,v,hu,hv,hk,he,hs',hp,ht'⟩ := compare_pencils G G' hμ hP (by rw [hL];exact V.comm)
  apply hf'
  rw [hp]
  apply H.generation_open h hg G'.f G'.gx.1 hg'.2.1 u v hk he
  intro y hy
  apply hgood _ (ht' y hy)
  rw [← Scheme.Hom.comp_apply v G.s.f,hs',Scheme.Hom.comp_apply]
  exact hV (Set.mem_range_self _)

end BCHM.Graphs.Reduction
end
