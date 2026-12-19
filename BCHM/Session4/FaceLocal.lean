module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.FaceSmall
public import BCHM.Session4.OpenGeneration
public import BCHM.Session4.FaceTwist
public import BCHM.Session4.KeelOpen
import BCHM.Session5.IncidenceOpen
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 Session3.Open Session4
variable {k : Type u} [Field k] {X Y U V : Variety k} {π : X.S ⟶ U.S}
    {ρ : Y.S ⟶ V.S} {K B M C : Divisor X}

theorem semiOnOpen (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hv : IsAffine V.S)
    (ρ : Y.S ⟶ V.S) (A : U.S.affineOpens) (ha : Set.range i ⊆ π ⁻¹' (A.1 : Set U.S))
    {F : Set X.S} (hf : IsClosed F) (h : SemiOn π M F) : SemiOn ρ (divisor i M) (i ⁻¹' F) := by
  obtain ⟨m,P,T,u,hm,hP,hi,_,hr,n,hn,hg⟩ := h
  let J := Scheme.IdealSheafData.vanishingIdeal (⟨i ⁻¹' F,hf.preimage i.continuous⟩ : Closeds Y.S)
  let j := J.subschemeι
  have hj : Set.range j = i ⁻¹' F := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have hsub : Set.range (j ≫ i) ⊆ Set.range u := by
    rw [hr]
    rintro _ ⟨z,rfl⟩
    exact (show j z ∈ i ⁻¹' F from hj ▸ (show j z ∈ Set.range j from ⟨z,rfl⟩))
  obtain ⟨b,hb⟩ := liftReduced u _ hsub
  have hP' := Presents.onOpen i hP
  rw [show divisor i (m • M) = m • divisor i M by ext; rfl] at hP'
  refine ⟨m,P.pull i,J.subscheme,j,hm,hP',inferInstance,inferInstance,hj,
    (semiPullAffine ρ).mpr ⟨n,hn,?_⟩⟩
  rw [generatesPull]
  have h := (hg A).pullOpen b
  rw [← Scheme.Hom.comp_preimage,← Category.assoc,hb] at h
  have he : ((j ≫ i) ≫ π) ⁻¹ᵁ A.1 = ⊤ := top_unique fun z _ => ha ⟨j z,rfl⟩
  rwa [he] at h

variable [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]

theorem onOpen (hp : p.Prime) (h : FaceConditions π K B M C) (ha : HasAmplePart π B)
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (j : V.S ⟶ U.S) [IsOpenImmersion j]
    (hy : IsNormal Y.S) (hv : IsAffine V.S) (hρ : ProjectiveOver ρ)
    (hi : i ≫ X.toSpec = Y.toSpec) (he : i ≫ π = ρ ≫ j)
    (hr : Set.range i = π ⁻¹' Set.range j) (A : U.S.affineOpens)
    (hA : Set.range j = (A.1 : Set U.S)) :
    FaceConditions ρ (divisor i K) (divisor i B) (divisor i M) (divisor i C) ∧
      HasAmplePart ρ (divisor i B) := by
  obtain ⟨hπ,h,hq,hf,hm,hn,hc,hpos,hs,hr',hg⟩ := h
  have hx := h.1.2.1.1
  obtain ⟨τ,hτ,T,hT,hte⟩ := EtaleChange.pullDivisors i hx hy
  have ht (D : Divisor X) : T D = divisor i D := by
    ext P
    exact hT.prime D P (prime i P) rfl
  have hd := EtaleChange.dltPull hp i hi hy hτ T hT hte h
  have hfloor := EtaleChange.floorLocusPull i T hT B
  have hf' := EtaleChange.qCartierFloorPull i T hT hte B hf
  have hsup := EtaleChange.supportPull i T hT C
  have heq := EtaleChange.floorPull i T hT B
  simp only [ht] at hd hfloor hf' hsup heq
  have hqc {D : Divisor X} (hq : QCartier D) : QCartier (divisor i D) := by
    obtain ⟨r,hpos,hc⟩ := hq
    exact ⟨r,hpos,by rw [show r • divisor i D = divisor i (r • D) by ext; rfl]; exact cartier i hc⟩
  refine ⟨⟨hρ,hd,fun P => hq (prime i P),hf',hqc hm,onOpenNef hx hy hπ hρ i hi j he hn,
    hqc hc,fun P => hpos (prime i P),by rw [hsup,hs,hfloor],?_,?_⟩,?_⟩
  · have hh := EtaleChange.relPull i hτ T hte he hr'
    simp only [ht] at hh
    rwa [show divisor i (K+B) = divisor i K + divisor i B by ext; rfl,
      show divisor i (M-C) = divisor i M - divisor i C by ext; rfl] at hh
  · rw [hfloor]
    exact semiOnOpen i hv ρ A (by rw [hr,hA]) (hs ▸ Graphs.support_closed C) hg
  · obtain ⟨D,hD,hamp,hD₀,hDle⟩ := ha
    refine ⟨_,hqc hD,Session3.Open.ample i j he hr hamp,fun P => hD₀ (prime i P),?_⟩
    intro P
    change D (prime i P) ≤ B (prime i P) - _
    exact hDle (prime i P)

theorem localize (hp : p.Prime) (hd : InScope p X) (h : FaceConditions π K B M C)
    (ha : HasAmplePart π B)
    (localCase : ∀ {Y V : Variety k} {ρ : Y.S ⟶ V.S} {L G N F : Divisor Y},
      InScope p Y → topologicalKrullDim Y.S ≤ topologicalKrullDim X.S → IsAffine V.S → FaceConditions ρ L G N F → HasAmplePart ρ G →
        SemiampleQ ρ N) : SemiampleQ π M := by
  apply semiampleOfChartPower h.2.1.1.2.1.1 h.2.2.2.2.1
  rintro ⟨A,ha'⟩ hA
  by_cases hT : ((π ⁻¹ᵁ A) : Set X.S).Nonempty
  · let Y := openPart X (π ⁻¹ᵁ A) hT
    let V := openPart U A hA
    let i : Y.S ⟶ X.S := (π ⁻¹ᵁ A).ι
    let j : V.S ⟶ U.S := A.ι
    let ρ : Y.S ⟶ V.S := π ∣_ A
    have hy : IsNormal Y.S := normalOpenPart X h.2.1.1.2.1.1 _
    have hv : IsAffine V.S := ha'
    have hρ : ProjectiveOver ρ := by
      refine ⟨IsProjectiveMorphism.of_iso (pullbackRestrictIsoRestrict π A) (Iso.refl _)
        (by simp [ρ]) (IsProjectiveMorphism.baseChange h.1.1 A.ι),?_⟩
      change (π ∣_ A) ≫ A.ι ≫ U.toSpec = (π ⁻¹ᵁ A).ι ≫ X.toSpec
      rw [morphismRestrict_ι_assoc,h.1.2]
    have hd' : InScope p Y := ⟨hd.1,
      i.isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le.trans_lt hd.2⟩
    have he : i ≫ π = ρ ≫ j := (morphismRestrict_ι π A).symm
    have hr : Set.range i = π ⁻¹' Set.range j := by
      unfold i j
      rw [Scheme.Opens.range_ι,Scheme.Opens.range_ι]
      rfl
    obtain ⟨h',ha''⟩ := onOpen hp h ha i j hy hv hρ rfl he hr ⟨A,ha'⟩ A.range_ι
    exact chartPowerOfOpen i hv A (π ⁻¹ᵁ A).range_ι (localCase hd'
      i.isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le hv h' ha'')
  · exact ⟨1,one_pos,fun x hx => (hT ⟨x,hx⟩).elim⟩

end BCHM.BPF.Face
end
