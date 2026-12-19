module
public import BCHM.Session3.GenericSingle
public import BCHM.Session3.PencilCut
import BCHM.Session3.GStepsLengthBelow
import BCHM.GraphsSteps
import BCHM.Session2.CrossingFrame
import BCHM.Session5.Ample
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Contraction
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! A unique crossing around a failure lying over the generic point.
Saturation is used on the fibre itself, and connectedness holds over
the residue field of the point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Reduction
open Session3 Session3.Glue Session3.Zero Comparison Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U Y T : Variety k} {p : ℕ}
  {a : Modification X W} {D : Prime W} {F : Finset X.F}
  {R : CoordinateGraph a D F} {E : SlopeEquations a D F}
  {c : Modification Y T} {K B : Divisor Y} {g : W.S ⟶ U.S}

theorem Data.fibre_at (d : Data p c K B) (x : T.S) (hx : FailsAt c K B x)
    (S : Prime Y) (hs : Ample c.f (-S.divisor)) : c.f ⁻¹' {x} ⊆ S.locus := by
  have he : support S.divisor = S.locus := by simp [support,Prime.divisor]
  rw [← he]
  apply saturatedSupportAt c d.contraction d.dlt.1.2.1.1 _ (primeEffective S) (nefOfAmple hs) x
  rw [he]
  by_contra hh
  have := isProper_of_isProjectiveMorphism _ c.projective.1
  let V : T.S.Opens := ⟨(c.f '' S.locus)ᶜ,(c.f.isClosedMap _ isClosed_closure).isOpen_compl⟩
  obtain ⟨J,_,hJ⟩ := window d.contraction x hx V hh
  obtain ⟨P,hP⟩ := J.survives d S hs
  have him : c.f (J.i P.val) ∈ Set.range J.j :=
    (show J.i P.val ∈ c.f ⁻¹' Set.range J.j by rw [← J.image]; exact Set.mem_range_self _)
  exact hJ him ⟨J.i P.val,subset_closure (congrArg Subtype.val hP),rfl⟩

theorem OverGenericPoint.prepare (Z : OverGenericPoint R E g c K B)
    (d : Data p c K B) (S P : Prime Y) (hs : B S = 1) (hp : B P = 1) (hne : S ≠ P)
    (hn : ∀ Q : Prime Y, B Q = 1 → Ample c.f (-Q.divisor))
    (hd : ∀ A, QCartier A → NumEq c.f A 0 → Descends c.f A) :
    ∃ (J : Window c K B) (L : TwoFloors J.Y J.T),
      Prepared p L (Open.divisor J.i B) ∧
      Nonempty (OverGenericPoint R E g L.f L.K (Open.divisor J.i B)) := by
  obtain ⟨J,_,hx,L,hf,hk,_,_,hL⟩ := prepare_at d S P hs hp hne hn hd Z.x Z.fail ⊤ trivial
  refine ⟨J,L,hL,?_⟩
  rw [hf,hk]
  exact Z.restrict J d.fac hx

theorem Prepared.cut_at [CharP k p] (hp : p.Prime) {L : TwoFloors Y T}
    (h : Prepared p L B) (x : T.S) (hx : FailsAt L.f L.K B x)
    (hd : ∀ A, QCartier A → NumEq L.f.f A 0 → Descends L.f.f A) :
    ∃ (J : Window L.f L.K B) (M : TwoFloors J.Y J.T),
      Prepared p M (Open.divisor J.i B) ∧ Nonempty (Crossing M) ∧
      M.f = J.b ∧ M.K = Open.divisor J.i L.K ∧ Open.prime J.i M.S = L.S ∧ J.j J.x = x := by
  have hs := h.data.fibre_at x hx L.S L.negative
  have ha := h.data.fibre_at x hx L.A (h.anti _ h.two)
  have := isProper_of_isProjectiveMorphism _ L.f.projective.1
  have hconn := L.f.f.isConnected_preimage_singleton_of_isIso_app L.contr.2.2.2 x
  obtain ⟨N,hN,himage,hdim⟩ := normalizeFloor L.S
  obtain ⟨z,hz⟩ := Resolution.surjective L.f x
  obtain ⟨O,hO,_,y,hy,huy,hm,he⟩ := zeroCut hp h.data.range L N hN himage hdim x ha hconn hs
    ⟨z,ha hz,hz⟩
  obtain ⟨J,hj,hjx,M,hr,hk,hS,hA,hM⟩ := prepare_at h.data L.S L.A h.one h.two L.distinct
    h.anti hd x hx O hO
  have hf : x ∈ Set.range J.j := ⟨J.x,hjx⟩
  have him : y ∈ Set.range J.i := by
    rw [J.image]
    have hmem : L.f.f z ∈ Set.range J.j := by rw [hz]; exact hf
    exact ((he z (hz.symm ▸ hO) ⟨hs hz,ha hz⟩).map L.f.f.continuous).mem_open
      J.j.isOpenEmbedding.isOpen_range hmem
  obtain ⟨v,hv,hcut⟩ := restricted_cut J L.S L.A M.S M.A hS hA y hy him hm (by
    intro w hw
    rw [J.image] at hw
    exact he w (hj hw))
  obtain ⟨C,_⟩ := CrossingFrame.inRange hp hM.data.range M v hv hcut
  exact ⟨J,M,hM,⟨C⟩,hr,hk,hS,hjx⟩

theorem Prepared.cut_over [CharP k p] (hp : p.Prime) {L : TwoFloors Y T}
    (h : Prepared p L B) (Z : OverGenericPoint R E g L.f L.K B)
    (hd : ∀ A, QCartier A → NumEq L.f.f A 0 → Descends L.f.f A) :
    ∃ (J : Window L.f L.K B) (M : TwoFloors J.Y J.T),
      Prepared p M (Open.divisor J.i B) ∧ Nonempty (Crossing M) ∧
      Nonempty (OverGenericPoint R E g M.f M.K (Open.divisor J.i B)) := by
  obtain ⟨J,M,hM,hC,hr,hk,_,hjx⟩ := h.cut_at hp Z.x Z.fail hd
  refine ⟨J,M,hM,hC,?_⟩
  rw [hr,hk]
  exact Z.restrict J h.data.fac hjx

end BCHM.Graphs.Reduction
end
