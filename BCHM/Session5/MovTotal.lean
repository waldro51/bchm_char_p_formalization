module

public import BCHM.Session5.MovConcavity
public import BCHM.Session5.MovJet
import BCHM.Session2.ResolutionLocus

/-! The moving parts on the original variety have decreasing
degrees on each vertical curve through a very general point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV
open Session1 MovingJet
variable {k : Type u} [Field k] {X W U Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}

lemma veryGeneralLift (a : Modification W X) (O : W.S.Opens) (ho : (O : Set W.S).Nonempty) :
    VeryGeneral X fun x => ∀ C : Curve X, Meets C x →
      ∃ (f : C.T.S ⟶ W.S), f ≫ a.f = C.f ∧ f (genericPoint C.T.S) ∈ O := by
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  obtain ⟨B,hB,hi⟩ := Resolution.iso_generic a
  obtain ⟨p,hp⟩ := ho
  obtain ⟨V,hV,hv⟩ := lowerOpen a O ((genericPoint_specializes p).mem_open O.isOpen hp)
  apply VeryGeneral.ofOpenCurve _ (B ⊓ V) ⟨_,hB,hV⟩
  intro C hc
  obtain ⟨f,hf⟩ := liftCurveOverOpen C a.f B hc.1
  exact ⟨f,hf,hv _ (show (f ≫ a.f) _ ∈ V by rw [hf]; exact hc.2)⟩

def liftedCurve {a : Modification W X} {C : Curve X} (f : C.T.S ⟶ W.S)
    (hf : f ≫ a.f = C.f) : Curve W :=
  ⟨C.T,C.normal,C.dim,C.proper,f,by rw [← a.projective.2,← Category.assoc,hf,C.overK],by
    obtain ⟨x,y,h⟩ := C.nonconstant
    rw [← hf] at h
    exact ⟨x,y,fun e => h (congrArg a.f e)⟩⟩

variable [IsAlgClosed k]

lemma evalTotal (S : MovingSequence P) (i : ℕ) (C : Curve X) {d : ℝ}
    (h : GraphDegree (S.total i) C d)
    (g : C.T.S ⟶ (S.T i).φ.W.S) (hg : g ≫ (S.T i).φ.a.f = C.f) :
    mapDeg C (g ≫ (S.T i).φ.b.f) ((S.T i).D + S.t i • (S.T i).H) = d := by
  obtain ⟨f,hf,B,hB,rfl⟩ := h
  have hg' : Lifts (S.total i).toMapGraph C g := ⟨hg,hf.2⟩
  rw [hf.unique hg'] at hB
  have hk : g ≫ (S.T i).φ.W.toSpec = C.T.toSpec := by
    rw [← (S.T i).φ.a.projective.2,← Category.assoc,hg,C.overK]
  have hb : (g ≫ (S.T i).φ.b.f) ≫ (S.T i).φ.Y.toSpec = C.T.toSpec := by
    rw [Category.assoc,(S.T i).φ.b.projective.2,hk]
  rw [mapDegRestriction P.normal (S.T i).φ.normal (S.T i).stein.2.1 C hb
    (S.T i).stein.1.2 (S.T i).pull,Category.assoc]
  exact mapDegEval P.normal (S.T i).stein.2.1 C
    (by rw [Category.assoc,Category.assoc,(S.T i).stein.1.2,(S.T i).φ.b.projective.2,hk]) hB

lemma ComparisonStage.evalTotalDegree (S : MovingSequence P) (i : ℕ)
    (a : Modification W X) (hw : IsNormal W.S) (R : ComparisonStage (S.T i) (S.G i) a)
    {C : Curve X} (f : C.T.S ⟶ W.S) (hf : f ≫ a.f = C.f)
    {d : ℝ} (h : GraphDegree (S.total i) C d) : degree (liftedCurve f hf) R.part = d := by
  have hk : f ≫ W.toSpec = C.T.toSpec := (liftedCurve f hf).overK
  change mapDeg C f (R.D + S.t i • R.H) = _
  rw [mapDegPull P.normal hw (S.T i).φ.normal C hk (S.T i).neg.1.1
    (pullbackLinear R.b _ _ _ _ R.pulls.1 R.pulls.2 _),← R.over.2,← Category.assoc]
  exact evalTotal S i C h _ (by rw [Category.assoc,R.over.1,hf])

lemma totalCompare (S : MovingSequence P) (i j : ℕ) :
    VeryGeneral X fun x => ∀ C : Curve X, Meets C x → C.Vertical π →
      ∀ d e, GraphDegree (S.total i) C d → GraphDegree (S.total j) C e →
        j ≤ i → d ≤ e := by
  obtain ⟨W,a,hw,⟨R⟩,⟨R'⟩,-⟩ := ComparisonStage.triple S i j j
  obtain ⟨O,ho,hO⟩ := ComparisonStage.upperOpen hw R R'
  obtain ⟨B,hb,hB⟩ := ComparisonStage.slopeOpen hw R'
  refine (veryGeneralLift a (O ⊓ B)
    (nonempty_preirreducible_inter O.isOpen B.isOpen ho hb)).imp ?_
  intro x hx C hc hv d e hd he hji
  obtain ⟨f,hf,hg⟩ := hx C hc
  let A := liftedCurve f hf
  have ha : A.Vertical ((a.f ≫ P.f) ≫ ζ) := by
    rw [Category.assoc,P.comp]
    intro u v
    change π ((f ≫ a.f) u) = π ((f ≫ a.f) v)
    rw [hf]
    exact hv u v
  have h := hO A hg.1
  rw [ComparisonStage.evalTotalDegree S i a hw R f hf hd,
    ComparisonStage.evalTotalDegree S j a hw R' f hf he] at h
  exact h.trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (S.decreasing.antitone hji)) (hB A hg.2 ha)))

lemma totalSequence (S : MovingSequence P) :
    VeryGeneral X fun x => ∀ C : Curve X, Meets C x → C.Vertical π →
      ∃ d : ℕ → ℝ, (∀ i, GraphDegree (S.total i) C (d i) ∧ 0 ≤ d i) ∧ Antitone d := by
  have h₁ := VeryGeneral.forallNat _ fun i => veryGeneralDegree P.projective (S.total i)
  have h₂ := VeryGeneral.forallNat _ fun i => VeryGeneral.forallNat _ (totalCompare S i)
  refine (h₁.inter h₂).imp ?_
  rintro x ⟨hx,hx'⟩ C hc hv
  choose d hd using fun i => hx i C hc hv
  exact ⟨d,hd,fun i j h => hx' j i C hc hv _ _ (hd j).1 (hd i).1 h⟩

end BCHM.NV
end
