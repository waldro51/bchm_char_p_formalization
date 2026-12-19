module

public import BCHM.Session3.GStepsStable
public import BCHM.Session3.OpenModel
public import BCHM.Session3.FlipOpen
import BCHM.Session4.OpenMargin
import BCHM.Session4.DirMarked
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-!
# Restriction of a marked nef model on the fixed spread

At two indices use a common base open. Restricting one global small
model realizes its two nef classes on the same marked model over that
open. An ample representative on each of the two local models then
identifies both markings. Consequently a strict change detected over
the generic scheme cannot occur twice with the same global model.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.Chow Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.Graphs.SmallModels
open Session3.Open
variable {k : Type u} [Field k] {X Y W U : Variety k} {π : X.S ⟶ U.S}

theorem cutModification (a : Modification W X) (V : X.S.Opens) (I : W.S.Opens)
    (hV : (V : Set X.S).Nonempty) (hI : (I : Set W.S).Nonempty) (e : I = a.f ⁻¹ᵁ V) :
    ∃ b : Modification (openPart W I hI) (openPart X V hV), b.f ≫ V.ι = I.ι ≫ a.f := by
  subst I
  obtain ⟨b,hb⟩ := openModel a V hV hI
  exact ⟨b,by rw [hb,morphismRestrict_ι]⟩

abbrev cut (π : X.S ⟶ U.S) (V : U.S.Opens)
    (hV : (V : Set U.S).Nonempty) (hX : ((π ⁻¹ᵁ V) : Set X.S).Nonempty) :
    (openPart X _ hX).S ⟶ (openPart U _ hV).S := π ∣_ V

theorem cutProjective (hπ : ProjectiveOver π) (V : U.S.Opens)
    (hV : (V : Set U.S).Nonempty) (hX : ((π ⁻¹ᵁ V) : Set X.S).Nonempty) :
    ProjectiveOver (cut π V hV hX) := by
  refine ⟨?_,?_⟩
  · change IsProjectiveMorphism (π ∣_ V)
    exact IsProjectiveMorphism.of_iso (pullbackRestrictIsoRestrict π V) (Iso.refl _)
      (by simp) (IsProjectiveMorphism.baseChange hπ.1 V.ι)
  · change (π ∣_ V) ≫ V.ι ≫ U.toSpec = (π ⁻¹ᵁ V).ι ≫ X.toSpec
    rw [morphismRestrict_ι_assoc,hπ.2]

theorem cutModel [IsAlgClosed k] (φ : BirationalContraction π) (hφ : SmallFactorial φ)
    (V : U.S.Opens) (hV : (V : Set U.S).Nonempty)
    (hX : ((π ⁻¹ᵁ V) : Set X.S).Nonempty) :
    ∃ χ : BirationalContraction (cut π V hV hX), SmallFactorial χ ∧
      ∀ D, NefOn φ D → NefOn χ (divisor (Y := openPart X _ hX) (π ⁻¹ᵁ V).ι D) := by
  let I := φ.a.f ⁻¹ᵁ π ⁻¹ᵁ V
  have hI : (I : Set φ.W.S).Nonempty := by
    obtain ⟨x,hx⟩ := hX
    obtain ⟨w,rfl⟩ := Resolution.surjective φ.a x
    exact ⟨w,hx⟩
  have hi : I = φ.b.f ⁻¹ᵁ φ.ρ ⁻¹ᵁ V := by
    change (φ.a.f ≫ π) ⁻¹ᵁ V = (φ.b.f ≫ φ.ρ) ⁻¹ᵁ V
    rw [φ.overBase]
  have hY : ((φ.ρ ⁻¹ᵁ V) : Set φ.Y.S).Nonempty := by
    obtain ⟨w,hw⟩ := hI
    rw [hi] at hw
    exact ⟨φ.b.f w,hw⟩
  let X' := openPart X _ hX
  let Y' := openPart φ.Y _ hY
  let W' := openPart φ.W I hI
  let i : X'.S ⟶ X.S := (π ⁻¹ᵁ V).ι
  let j : Y'.S ⟶ φ.Y.S := (φ.ρ ⁻¹ᵁ V).ι
  let u : W'.S ⟶ φ.W.S := I.ι
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (π ⁻¹ᵁ V).ι)
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (φ.ρ ⁻¹ᵁ V).ι)
  have : IsOpenImmersion u := inferInstanceAs (IsOpenImmersion I.ι)
  obtain ⟨a,ha⟩ := cutModification φ.a _ I hX hI rfl
  obtain ⟨b,hb⟩ := cutModification φ.b _ I hY hI hi
  have ho : a.f ≫ cut π V hV hX = b.f ≫ cut φ.ρ V hV hY := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc,Category.assoc,cut,cut,morphismRestrict_ι,morphismRestrict_ι,
      ← Category.assoc,ha,Category.assoc,φ.overBase,← Category.assoc,← hb,Category.assoc]
  have hs (E : Prime W') : Order.coheight (b.f E.val) = 1 ↔ Order.coheight (a.f E.val) = 1 := by
    rw [← coheight_eq_of_isOpenImmersion j,← coheight_eq_of_isOpenImmersion i]
    change Order.coheight ((b.f ≫ j) E.val) = 1 ↔ Order.coheight ((a.f ≫ i) E.val) = 1
    rw [show b.f ≫ j = u ≫ φ.b.f from hb,show a.f ≫ i = u ≫ φ.a.f from ha]
    exact ⟨φ.noExtraction (prime u E),hφ.1 (prime u E)⟩
  have hy : IsNormal Y'.S := normalOpenPart φ.Y φ.normal _
  let χ : BirationalContraction (cut π V hV hX) :=
    ⟨Y',hy,_,cutProjective φ.projective V hV hY,W',normalOpenPart φ.W φ.normalW I,
      a,b,ho,fun E => (hs E).mp⟩
  refine ⟨χ,⟨fun E => (hs E).mpr,factorial j hφ.2⟩,?_⟩
  rintro D ⟨G,hG,hn⟩
  refine ⟨divisor j G,?_,Session4.onOpenNef φ.normal hy φ.projective χ.projective j rfl V.ι
    (morphismRestrict_ι _ _).symm hn⟩
  intro E P Q hp hq
  change G (prime j Q) = D (prime i P)
  apply hG (prime u E)
  · change (u ≫ φ.a.f) E.val = i P.val
    rw [← show a.f ≫ i = u ≫ φ.a.f from ha,Scheme.Hom.comp_apply]
    exact congrArg i hp
  · change (u ≫ φ.b.f) E.val = j Q.val
    rw [← show b.f ≫ j = u ≫ φ.b.f from hb,Scheme.Hom.comp_apply]
    exact congrArg j hq

/-- The two classes are ample on two small models of one common
restriction. A difference of pullbacks for *some* fixed trace on this
restriction certifies that their markings differ. -/
def DifferOnOpen (π : X.S ⟶ U.S) (A B : Divisor X) : Prop :=
  ∃ (V : U.S.Opens) (hv : (V : Set U.S).Nonempty)
    (hx : ((π ⁻¹ᵁ V) : Set X.S).Nonempty)
    (φ ψ : BirationalContraction (cut π V hv hx)), SmallFactorial φ ∧ SmallFactorial ψ ∧
      (∃ G, TransformsTo φ (divisor (Y := openPart X _ hx) (π ⁻¹ᵁ V).ι A) G ∧ Ample φ.ρ G) ∧
      (∃ H, TransformsTo ψ (divisor (Y := openPart X _ hx) (π ⁻¹ᵁ V).ι B) H ∧ Ample ψ.ρ H) ∧
      ∃ D, Differs D φ ψ

private theorem reverse_marking {φ ψ : BirationalContraction π} (h : SameMarking φ ψ) :
    SameMarking ψ φ := by
  obtain ⟨i,hi,T,a,b,he,hb⟩ := h
  refine ⟨i.symm,?_,T,b,a,he.symm,?_⟩
  · rw [← hi,Iso.symm_hom,Iso.inv_hom_id_assoc]
  · rw [← Category.assoc,← hb,Iso.symm_hom,Category.assoc,Category.assoc,
      Iso.hom_inv_id,Category.comp_id]

variable [IsAlgClosed k]

theorem common_nef (hx : IsNormal X.S) (χ : BirationalContraction π) (hχ : SmallFactorial χ)
    {A B : Divisor X} (ha : NefOn χ A) (hb : NefOn χ B) : ¬ DifferOnOpen π A B := by
  rintro ⟨V,hv,hX,φ,ψ,hφ,hψ,⟨G,hG,hg⟩,⟨H,hH,hh⟩,D,hD⟩
  obtain ⟨χ',hs,h⟩ := cutModel χ hχ V hv hX
  have hn : IsNormal (openPart X _ hX).S := normalOpenPart X hx _
  have he := Directed.marked_iso hn χ' φ hs hφ _ (h A ha) G hG hg
  have he' := Directed.marked_iso hn χ' ψ hs hψ _ (h B hb) H hH hh
  exact same_trace hn hψ (reverse_marking he) (reverse_marking he') D hD

/-- Generic small models can be compared on different common opens at
different pairs of indices. They need not all spread to a single open. -/
theorem stops_on_opens {p : ℕ} [CharP k p] (hp : p.Prime)
    (hπ : ProjectiveOver π) (hf : QFactorial X)
    (c : CartierCoordinates π) (K B : Divisor X) (cover : Cover π K)
    (hk : KltPair K B) (hb : Big π B)
    (D : ℕ → Divisor X) (hm : ∀ᶠ i in atTop, Movable π (D i))
    (hlim : Tendsto (fun i => c.coord (D i)) atTop (𝓝 (c.coord (K+B))))
    (changes : ℕ → Prop)
    (step : ∀ i, changes i → ∀ j > i, DifferOnOpen π (D i) (D j)) :
    ∀ᶠ i in atTop, ¬ changes i := by
  by_contra h
  have hh : ∃ᶠ i in atTop, changes i :=
    (not_eventually.mp h).mono fun _ h => not_not.mp h
  obtain ⟨ψ,hs,hψ⟩ := recurring hp hπ hf c K B cover hk hb D hm hlim changes hh
  obtain ⟨i,hi,hn⟩ := hψ.exists
  obtain ⟨j,⟨_,hn'⟩,hlt⟩ := (hψ.and_eventually (eventually_gt_atTop i)).exists
  exact common_nef hk.1.1 ψ hs hn hn' (step i hi j hlt)

end BCHM.Graphs.SmallModels
end
