module

public import BCHM.Session4.KeelLift
public import BCHM.Session4.Lengths
public import BCHM.Session4.OpenGeneration
public import BCHM.Session4.QuotientFrame
public import BCHM.Session4.PullLine
public import BCHM.Session4.StageLineCompare
public import BCHM.Session4.StageEquivalence
public import BCHM.Comparison
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.BPF
open Session3.Open Session1 Session4 Stacks.HProjective
variable {k : Type u} [Field k] {X U Y : Variety k} {π : X.S ⟶ U.S}
    {D E : Divisor X}

set_option backward.isDefEq.respectTransparency false in
theorem Presents.onOpen {L : Line X.S} (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (h : Presents L D) : Presents (L.pull i) (divisor i D) := by
  have := dominant i
  obtain ⟨t,ht,htr⟩ := h
  refine ⟨fun a => dominantFunctionFieldMap i (t a),fun a =>
    ⟨(map_ne_zero _).mpr (ht a).1,fun P hp => ?_⟩,fun a b hne => ?_⟩
  · rw [coeff,(ht a).2 (prime i P) hp,ord,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    rfl
  · have ho : Nonempty (i ⁻¹ᵁ (L.V a ⊓ L.V b)) := hne
    obtain ⟨y,hy⟩ := Classical.choice ho
    have : Nonempty (L.V a ⊓ L.V b : X.S.Opens) := ⟨⟨i y,hy⟩⟩
    change Y.S.germToFunctionField (i ⁻¹ᵁ (L.V a ⊓ L.V b))
      (i.app _ (L.u a b).val) = dominantFunctionFieldMap i (t a) / dominantFunctionFieldMap i (t b)
    rw [← map_div₀,← htr a b,
      ← X.S.algebraMap_germ_eq_germToFunctionField (U := L.V a ⊓ L.V b) (x := i y) hy,
      Graphs.dominant_stalk,i.germ_stalkMap_apply,
      Y.S.algebraMap_germ_eq_germToFunctionField hy]

theorem supportOnOpen (i : Y.S ⟶ X.S) [IsOpenImmersion i] (E : Divisor X) :
    i ⁻¹' support E = support (divisor i E) := by
  ext y
  constructor
  · intro h
    obtain ⟨P,hP,hsp⟩ := Set.mem_iUnion₂.mp (show i y ∈ support E from h)
    have hs : P.val ⤳ i y := specializes_iff_mem_closure.mpr hsp
    obtain ⟨Q,rfl⟩ := prime_of_image i P
      (hs.mem_open i.isOpenEmbedding.isOpen_range ⟨y,rfl⟩)
    refine Set.mem_iUnion₂.mpr ⟨Q,Finsupp.mem_support_iff.mpr ?_,?_⟩
    · exact (show E (prime i Q) ≠ 0 from Finsupp.mem_support_iff.mp hP)
    exact (i.isOpenEmbedding.isEmbedding.isInducing.specializes_iff.mp
      (show i Q.val ⤳ i y from hs)).mem_closure
  · intro h
    obtain ⟨Q,hQ,hsp⟩ := Set.mem_iUnion₂.mp h
    refine Set.mem_iUnion₂.mpr ⟨prime i Q,Finsupp.mem_support_iff.mpr ?_,
      ((specializes_iff_mem_closure.mpr hsp).map i.continuous).mem_closure⟩
    exact (show divisor i E Q ≠ 0 from Finsupp.mem_support_iff.mp hQ)

theorem generatedOnOpen (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hy : IsNormal Y.S)
    (A : U.S.affineOpens) (hr : Set.range i = π ⁻¹' (A.1 : Set U.S))
    (h : SemiOn π D (support E)) :
    Comparison.GeneratedOn (divisor i D) (support (divisor i E)) := by
  obtain ⟨m,L,T,j,hm,hL,hj,_,he,n,hn,hg⟩ := h
  have hp : Set.range (pullback.snd j i) = support (divisor i E) := by
    rw [← supportOnOpen,← he]
    simpa only [Set.preimage_univ, Set.image_univ] using
      Scheme.image_preimage_eq_of_isPullback (IsPullback.of_hasPullback j i) Set.univ
  have hr' (x : ↥(pullback j i)) : pullback.fst j i x ∈ (j ≫ π) ⁻¹ᵁ A.1 := by
    change (pullback.fst j i ≫ j) x ∈ π ⁻¹' (A.1 : Set U.S)
    rw [pullback.condition,← hr]
    exact ⟨_,rfl⟩
  have ht := hL.onOpen i
  rw [show divisor i (m • D) = m • divisor i D by ext; rfl] at ht
  apply generatedOnOfLine hy hp hm ht hn
  rw [generatesPull,← pullback.condition]
  exact (hg A).pullTopOfRange _ hr'

theorem qRelAmpleDifference [IsAlgClosed k] (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    {A : Divisor X} (hr : RCartier D) (he : QCartier E) (ha : Ample π A)
    (h : QRel π D (A+E)) : Ample π (D-E) := by
  obtain ⟨r,hr',ht⟩ := qRelIffTwist.mp h
  refine ampleOfRealEquivalent hx hπ (realSub hr (Session4.realOfQ he)) ha
    ⟨1,fun _ => (r:ℝ)⁻¹,fun _ => r • (D-(A+E)),fun _ => ht,?_⟩
  rw [Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr hr'.ne')]
  abel

/-- Keel extension localized over affine base opens, using a finite
common exponent on a cover of the total space. -/
theorem relativeKeel [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (hd : QCartier D) (hn : Nef π D) (he : QCartier E) (he' : 0 ≤ E)
    (ha : Ample π (D-E)) (hs : SemiOn π D (support E)) : SemiampleQ π D := by
  apply semiampleOfChartPower hx hd
  rintro ⟨A,hA⟩ hne
  by_cases ht : ((π ⁻¹ᵁ A) : Set X.S).Nonempty
  · let Y := openPart X (π ⁻¹ᵁ A) ht
    let V := openPart U A hne
    let i : Y.S ⟶ X.S := (π ⁻¹ᵁ A).ι
    let j : V.S ⟶ U.S := A.ι
    let ρ : Y.S ⟶ V.S := π ∣_ A
    have hy : IsNormal Y.S := normalOpenPart X hx _
    have hv : IsAffine V.S := hA
    have hρ : ProjectiveOver ρ := by
      refine ⟨IsHProjective.comp_isClosedImmersion (pullbackRestrictIsoRestrict π A).inv
        (IsProjectiveMorphism.baseChange hπ.1 A.ι),?_⟩
      change (π ∣_ A) ≫ A.ι ≫ U.toSpec = (π ⁻¹ᵁ A).ι ≫ X.toSpec
      rw [morphismRestrict_ι_assoc,hπ.2]
    have hc : i ≫ π = ρ ≫ j := (morphismRestrict_ι π A).symm
    have hr : Set.range i = π ⁻¹' Set.range j := by
      unfold i j
      rw [Scheme.Opens.range_ι,Scheme.Opens.range_ι]
      rfl
    have hq (G : Divisor X) (hg : QCartier G) : QCartier (divisor i G) := by
      obtain ⟨m,hm,h⟩ := hg
      exact ⟨m,hm,by rw [show m • divisor i G = divisor i (m • G) by ext; rfl]; exact cartier i h⟩
    have ha' := Session3.Open.ample i j hc hr ha
    rw [show divisor i (D-E) = divisor i D - divisor i E by ext; rfl] at ha'
    have hg := generatedOnOpen i hy ⟨A,hA⟩ (π ⁻¹ᵁ A).range_ι hs
    exact chartPowerOfOpen i hv A (π ⁻¹ᵁ A).range_ι
      (Comparison.frobeniusExtension hp hy ρ hρ hv _ _ (hq D hd)
        (onOpenNef hx hy hπ hρ i rfl j hc hn) (hq E he) (fun P => he' (prime i P)) ha' hg)
  · exact ⟨1,one_pos,fun x hx => (ht ⟨x,hx⟩).elim⟩

end BCHM.BPF
end
end
