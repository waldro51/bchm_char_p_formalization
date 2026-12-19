module
public import BCHM.Types.Graphs
import BCHM.Session3.GMainTransforms
public import BCHM.Session3.GMainTermination
import BCHM.Session3.GMainDirection
import BCHM.Session4.ExComposeComparison
import BCHM.Session5.Vertices
import BCHM.Session2.ResolutionProduct
import BCHM.Resolution
import BCHM.Numerical

/-! Finite exceptional scaling on rational boundaries.
Only the individual contraction at a rational threshold is required as input. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Graphs
open Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {p : ℕ} [CharP k p]

/-- The full exceptional marking retained on the current stage. -/
def ExceptionalData (s : Stage W) : Prop :=
  ∃ a : Modification s.X W, a.f = s.π ∧ ∃ (r : ℕ) (E : Fin r → Prime s.X),
    Enumerates a E ∧ Spanning a E ∧ (∀ i, s.B (E i) = 1)

/-- A single choice of a floor-negative wall below the old nef upper
bound, with its comparison and a nef upper bound on the new model. -/
def ExceptionalStep (s : Stage W) (v : ℝ) : Prop :=
  ∃ (u : ℝ) (ψ : BirationalContraction s.π) (L G H : Divisor ψ.Y)
    (hf : QFactorial ψ.Y) (hdlt : Dlt L G),
    0 < u ∧ u ≤ v ∧ TransformsTo ψ s.K L ∧ TransformsTo ψ s.B G ∧
    TransformsTo ψ s.C H ∧ Negative ψ s.D (L+G) ∧ Nef ψ.ρ (L+G+u • H) ∧
    ∃ w : Wall s ⟨ψ.Y,ψ.ρ,ψ.projective,hf,L,G,H,hdlt⟩ u, w.FloorNegative

/-- As for a floor-supported program, keep the whole contraction to
the current stage. No effective representative of the adjoint is needed. -/
structure ExceptionalState (start : Stage W) where
  φ : BirationalContraction start.π
  fac : QFactorial φ.Y
  K : Divisor φ.Y
  B : Divisor φ.Y
  C : Divisor φ.Y
  pair : Dlt K B
  canonical : TransformsTo φ start.K K
  boundary : TransformsTo φ start.B B
  scaling : TransformsTo φ start.C C
  comparison : Negative φ start.D (K+B)
  upper : ℝ
  positive : 0 < upper
  nef : Nef φ.ρ (K+B+upper • C)

abbrev ExceptionalState.stage {start : Stage W} (S : ExceptionalState start) : Stage W :=
  ⟨S.φ.Y,S.φ.ρ,S.φ.projective,S.fac,S.K,S.B,S.C,S.pair⟩

private theorem next_state {start : Stage W} (S : ExceptionalState start)
    (h : ExceptionalStep S.stage S.upper) :
    ∃ T : ExceptionalState start, 0 < T.upper ∧ T.upper ≤ S.upper ∧
      ∃ w : Wall S.stage T.stage T.upper, w.FloorNegative := by
  obtain ⟨u,ψ,L,G,H,hf,hpair,hu,huv,hL,hG,hH,hneg,hn,w,hw⟩ := h
  obtain ⟨R,r,s,hR,hc⟩ := commonModel S.φ.normal S.φ.b ψ.a
  let θ := composedContraction S.φ ψ r s hR hc
  have trans {D : Divisor start.X} {F : Divisor S.φ.Y} {J : Divisor ψ.Y}
      (hD : TransformsTo S.φ D F) (hJ : TransformsTo ψ F J) : TransformsTo θ D J :=
    transformsComposed S.φ ψ r s hR hc hD hJ
  have hD : TransformsTo S.φ start.D S.stage.D := fun E P Q hp hq =>
    congrArg₂ (· + ·) (S.canonical E P Q hp hq) (S.boundary E P Q hp hq)
  have hD' : TransformsTo ψ S.stage.D (L+G) := fun E P Q hp hq =>
    congrArg₂ (· + ·) (hL E P Q hp hq) (hG E P Q hp hq)
  have hθ := negativeComposed S.φ ψ r s hR hc start.pair.1.2.1.1 start.pair.1.2.1.2.2
    hD hD' S.comparison hneg
  let T : ExceptionalState start := ⟨θ,hf,L,G,H,hpair,trans S.canonical hL,
    trans S.boundary hG,trans S.scaling hH,hθ,u,hu,hn⟩
  exact ⟨T,hu,huv,w,hw⟩

/-- Induction shared by the two graph programs. It keeps the map from
the initial model at every step, so that both the principal correction
and a second, independently chosen polarization can be transported. -/
theorem scaled_endpoint (s : Stage W) (v : ℝ) (hv : 0 < v)
    (hu : Nef s.π (s.D+v • s.C))
    (stop : ∀ r : Run W, r.s 0 = s → r.u 0 ≤ v → ¬∀ i, (r.w i).FloorNegative) :
    ∃ S : ExceptionalState s, ¬ ExceptionalStep S.stage S.upper := by
  have hx := s.pair.1.2.1.1
  let id := Modification.identity s.X
  let φ : BirationalContraction s.π :=
    ⟨s.X,hx,s.π,s.proj,s.X,hx,id,id,rfl,fun _ h => h⟩
  have ht (D : Divisor s.X) : TransformsTo φ D D := fun _ _ _ hp hq =>
    congrArg D (Subtype.ext (hq.symm.trans hp))
  have hd := s.pair.1.2.1.2.2
  obtain ⟨A,hA,_,_⟩ := pullbackExists hx hx id s.D hd
  have hn : Negative φ s.D s.D :=
    ⟨⟨hd,fun J => ⟨A J,A J,hA J,hA J,le_rfl,fun _ => rfl⟩⟩,
      fun _ h h' => (h' h).elim⟩
  let initial : ExceptionalState s :=
    ⟨φ,s.fac,s.K,s.B,s.C,s.pair,ht _,ht _,ht _,hn,v,hv,hu⟩
  by_contra! hstep
  choose F hpos hle w hw using fun S => next_state S (hstep S)
  let seq : ℕ → ExceptionalState s := Nat.rec initial (fun _ S => F S)
  let r : Run W :=
    { s := ExceptionalState.stage ∘ seq
      u := fun i => (seq (i+1)).upper
      pos := fun i => hpos (seq i)
      mono := antitone_nat_of_succ_le fun i => hle (seq (i+1))
      w := fun i => w (seq i) }
  exact stop r rfl (hle initial) fun i => hw (seq i)

/-- Any model reached over a birational base remains birational over it. -/
theorem ExceptionalState.modification {s : Stage W} (S : ExceptionalState s)
    (a : Modification s.X W) (he : a.f = s.π) :
    ∃ b : Modification S.φ.Y W, b.f = S.φ.ρ := by
  have := S.φ.b.birational.isDominant
  exact Resolution.modification_of_birational S.φ.ρ S.φ.projective
    (Resolution.birational_of_section S.φ.b.f S.φ.ρ
      (by rw [← S.φ.overBase];exact S.φ.a.birational.comp (he ▸ a.birational)))

private theorem marked_state {s : Stage W} (S : ExceptionalState s) (hd : ExceptionalData s)
    (hb : RationalDiv s.B) (hc : RationalDiv s.C) :
    ExceptionalData S.stage ∧ RationalDiv S.B ∧ RationalDiv S.C := by
  obtain ⟨a,ha,r,E,hE,hspan,hfloor⟩ := hd
  have hx := s.pair.1.2.1.1
  have := S.φ.b.birational.isDominant
  obtain ⟨b,hb'⟩ := Resolution.modification_of_birational S.φ.ρ S.φ.projective
    (Resolution.birational_of_section S.φ.b.f S.φ.ρ
      (by rw [← S.φ.overBase];exact S.φ.a.birational.comp (ha ▸ a.birational)))
  let ψ : BirationalContraction a.f :=
    ⟨S.φ.Y,S.φ.normal,S.φ.ρ,S.φ.projective,S.φ.W,S.φ.normalW,S.φ.a,S.φ.b,
      by rw [ha,S.φ.overBase],S.φ.noExtraction⟩
  have hG : TransformsTo ψ s.B S.B := S.boundary
  have hH : TransformsTo ψ s.C S.C := S.scaling
  exact ⟨⟨b,hb',exceptional_data_transform a hx s.fac ψ S.fac b hb' hG E hE hspan hfloor⟩,
    rational_transform hx ψ hG hb,rational_transform hx ψ hH hc⟩

/-- Repeatedly taking any one floor-negative wall suffices for
a strict nef endpoint. There is no need to continue with an ample upper
bound once the first wall has been crossed. -/
theorem endpoint_of_exceptional_steps (hp : p.Prime)
    (stop : FractionalStop k p (topologicalKrullDim X.S))
    (hd : InRange p X) (a : Modification X W) (hf : QFactorial X) (K B : Divisor X)
    (hb : Dlt K B) (hr : RationalDiv B) {r : ℕ} (E : Fin r → Prime X)
    (hE : Enumerates a E) (he : ∀ i, B (E i) = 1) (hs : Spanning a E)
    (ha : AmpleFraction a.f B)
    (hstep : ∀ s : Stage W, InRange p s.X → ExceptionalData s →
      RationalDiv s.B → RationalDiv s.C → ∀ v : ℝ, 0 < v → Nef s.π (s.D+v • s.C) →
      ¬ Nef s.π s.D → ExceptionalStep s v) :
    ∃ (φ : BirationalContraction a.f) (L G : Divisor φ.Y), QFactorial φ.Y ∧
      TransformsTo φ K L ∧ TransformsTo φ B G ∧ Dlt L G ∧
      Negative φ (K+B) (L+G) ∧ Nef φ.ρ (L+G) := by
  have hx := hb.1.2.1.1
  obtain ⟨C,v,hC,hc,hδ,hv,hupper⟩ :=
    fractional_scaling_start a hx K B hb.1.2.1.2.2 hr ha
  have hc' : RationalDiv C := Session5.ratOfQC ⟨1,one_pos,by simpa using hC.1⟩
  let start : Stage W := ⟨X,a.f,a.projective,hf,K,B,C,hb⟩
  have hstart : ExceptionalData start := ⟨a,rfl,r,E,hE,hs,he⟩
  let id := Modification.identity X
  let φ : BirationalContraction a.f :=
    ⟨X,hx,a.f,a.projective,X,hx,id,id,rfl,fun _ h => h⟩
  have ht (D : Divisor X) : TransformsTo φ D D := fun _ _ _ hp hq =>
    congrArg D (Subtype.ext (hq.symm.trans hp))
  have hD := hb.1.2.1.2.2
  obtain ⟨A,hA,_,_⟩ := pullbackExists hx hx id (K+B) hD
  have hneg : Negative φ (K+B) (K+B) :=
    ⟨⟨hD,fun J => ⟨A J,A J,hA J,hA J,le_rfl,fun _ => rfl⟩⟩,
      fun _ h h' => (h' h).elim⟩
  let initial : ExceptionalState start :=
    ⟨φ,hf,K,B,C,hb,ht _,ht _,ht _,hneg,v,hv,hupper⟩
  by_contra hnone
  apply no_fractional_successors ExceptionalState.stage ExceptionalState.upper
    initial stop hd ⟨hc,hδ⟩ hC ha
  intro S
  have hdim : topologicalKrullDim S.φ.Y.S = topologicalKrullDim X.S :=
    (dimensionOfModification S.φ.b).symm.trans (dimensionOfModification S.φ.a)
  have hd' : InRange p S.stage.X := ⟨hd.1,hdim.trans_lt hd.2⟩
  obtain ⟨hm,hB,hC⟩ := marked_state S hstart hr hc'
  apply next_state S
  apply hstep S.stage hd' hm hB hC S.upper S.positive S.nef
  exact fun hn => hnone ⟨S.φ,S.K,S.B,S.fac,S.canonical,S.boundary,S.pair,S.comparison,hn⟩

end BCHM.Graphs
end
