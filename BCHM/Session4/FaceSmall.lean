module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.FaceAmple
public import BCHM.Session4.StageFaceFactorial
public import BCHM.Session4.DirAvoid
public import BCHM.Session4.StageSmall
public import BCHM.Session4.QuotientSupport
public import BCHM.Session4.NormalDescent
import BCHM.Session4.ExDimension
import BCHM.Session5.Twists
import BCHM.Session5.Vertices
import BCHM.Session3.GStepsSupport
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k}
    {K B M C : Divisor X} {L G N F : Divisor Y} {π : X.S ⟶ U.S} {p : ℕ} [InductionBound.{u} p] [CharP k p]

/-- Restriction to any reduced closed subset mapping into the old floor. -/
theorem semiOnPull (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hp : PullsTo a M N) {E : Set X.S} {H : Set Y.S} (hc : IsClosed H)
    (hmap : H ⊆ a.f ⁻¹' E) (hs : SemiOn π M E) : SemiOn (a.f ≫ π) N H := by
  obtain ⟨m,A,T,u,hm,hA,hi,_,hrange,n,hn,hgen⟩ := hs
  have hd : Cartier (m • M) := by
    obtain ⟨t,ht,_⟩ := hA
    intro x
    obtain ⟨i,h⟩ := Opens.mem_iSup.mp (show x ∈ iSup A.V from A.cover.symm ▸ (Opens.mem_top _))
    exact ⟨A.V i,t i,h,ht i⟩
  have hr := Directed.restrict_pull a hy hx hd
    (G := m • N) (by simpa only [Nat.cast_smul_eq_nsmul ℝ] using pullsSmul a hp (m:ℝ))
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨H,hc⟩ : Closeds Y.S)
  let i := I.subschemeι
  have he : Set.range i = H := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have hsub : Set.range (i ≫ a.f) ⊆ Set.range u := by
    rw [hrange]
    rintro _ ⟨x,rfl⟩
    exact hmap ((show i x ∈ Set.range i from ⟨x,rfl⟩) |> fun h => he ▸ h)
  obtain ⟨b,hb⟩ := liftReduced u _ hsub
  refine ⟨m,A.pull a.f,I.subscheme,i,hm,hA.pull hx (Resolution.surjective a) hr,
    inferInstance,inferInstance,he,n,hn,fun O => ?_⟩
  have hg := (hgen O).pullOpen b
  rw [← Scheme.Hom.comp_preimage,← Category.assoc,hb,Category.assoc] at hg
  rw [generatesPull]
  exact hg

theorem qRelPull (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hp : PullsTo a M N) (hc : PullsTo a C F) (hr : QRel π M C) :
    QRel (a.f ≫ π) N F := by
  obtain ⟨n,hn,ht⟩ := qRelIffTwist.mp hr
  obtain ⟨T,hT,hp'⟩ := upTwist a hx hy ht
  have h : PullsTo a (n • (M-C)) (n • (N-F)) := by
    simpa only [Nat.cast_smul_eq_nsmul ℝ] using pullsSmul a (pullsSub a hp hc) (n:ℝ)
  exact qRelIffTwist.mpr ⟨n,hn,samePullback a hx hy (realCartier ht.1) hp' h ▸ hT⟩

/-- Transfer to a small factorialization, followed by a replacement
of the rational boundary in its relative class. -/
theorem factorialize (hp : p.Prime) (hd : InScope p X) (hu : IsAffine U.S)
    (h : FaceConditions π K B M C) (ha : HasAmplePart π B) :
    ∃ (Y : Variety k) (v : Y.S ⟶ U.S) (L G N F : Divisor Y),
      InScope p Y ∧ topologicalKrullDim Y.S = topologicalKrullDim X.S ∧
      QFactorial Y ∧ FaceConditions v L G N F ∧ HasAmplePart v G ∧
      (SemiampleQ v N → SemiampleQ π M) := by
  obtain ⟨hπ,h,hq,hf,hm,hn,hc,he,hs,hr,hgen⟩ := h
  have hx := h.1.2.1.1
  have hs' (P : Prime X) : C P ≠ 0 ↔ B P = 1 := by
    rw [← Directed.in_support,hs,Directed.in_floor]
  obtain ⟨Y,a,L,G,hsmall,hfac,hg,hl,hp'⟩ :=
    Directed.weighted_small hp hd h (realOfQ hc) he hs'
  have hy := hg.1.2.1.1
  have hproj : ProjectiveOver (a.f ≫ π) := ⟨IsProjectiveMorphism.comp a.projective.1 hπ.1,
    by rw [Category.assoc,hπ.2,a.projective.2]⟩
  have ht : PushesTo a G B := by
    intro P E he
    have h := pullPush a hx hy h.1.2.1.2.2 hp' P E he
    rw [Finsupp.add_apply,Finsupp.add_apply,hl P E he] at h
    exact add_left_cancel h
  have hrat : RationalDiv G := fun E => by rw [ht ⟨_,hsmall E⟩ E rfl]; exact hq _
  obtain ⟨D,hD,hfl,hamp,hdq⟩ := ampleGap hp hπ hu h ha a hsmall hy hfac hl hg hp' hproj
  obtain ⟨G',hg',hG',hf',ha',hrel⟩ := restoreAmple hp hproj hfac hD hrat hfl hamp hdq
  obtain ⟨N,hN,_⟩ := pullbackExists hx hy a M hn.1
  obtain ⟨F,hF,_,hfF⟩ := pullbackExists hx hy a C (realOfQ hc)
  have hq' {A : Divisor X} {A' : Divisor Y} (hq : QCartier A) (h : PullsTo a A A') :
      QCartier A' := by
    obtain ⟨m,hm,hm'⟩ := hq
    refine ⟨m,hm,cartierPull a hx hy hm' ?_⟩
    simpa only [Nat.cast_smul_eq_nsmul ℝ] using pullsSmul a h (m:ℝ)
  have hNef : Nef (a.f ≫ π) N :=
    NV.nefAlong a hx hy _ hproj _ hπ (𝟙 _) (Category.comp_id _) hn hN
  have hFl : PullsTo a (Floor B) (Floor G') := by
    rw [hf']
    obtain ⟨T,hT,_,hT'⟩ := pullbackExists hx hy a _ (realOfQ hf)
    have hEq : T = Floor G := by
      ext E
      let P : Prime X := ⟨_,hsmall E⟩
      rw [hT' P E rfl]
      change (if B P = 1 then (1:ℝ) else 0) = if G E = 1 then 1 else 0
      rw [ht P E rfl]
    rwa [← hEq]
  have hsupport {Z : Variety k} (J : Divisor Z) : support (Floor J) = FloorLocus J := by
    ext z
    simp [support,FloorLocus,Finsupp.mem_support_iff,Floor]
  have hL : FloorLocus G' = a.f ⁻¹' FloorLocus B := by
    rw [← hsupport,← hsupport]
    exact Graphs.pull_support_eq hx hy hf (floorNonneg _) hFl
  have hR : QRel (a.f ≫ π) (L+G') (L+G) := by
    rw [qRelIffTwist,add_sub_add_left_eq_sub]
    exact qRelIffTwist.mp hrel
  refine ⟨Y,a.f ≫ π,L,G',N,F,⟨hd.1,by rw [dimensionOfModification a]; exact hd.2⟩,
    dimensionOfModification a,hfac,
    ⟨hproj,hg',hG',hq' hf hFl,hq' hm hN,hNef,hq' hc hF,
      effectivePullback a hx hy _ _ (realOfQ hc) he hF,?_,
      hR.compose (qRelPull a hx hy hp' (pullsSub a hN hF) hr),?_⟩,ha',semiampleOfPull a hx hy hm hN⟩
  · rw [hL,← hs]; exact Graphs.pull_support_eq hx hy hc he hF
  · apply semiOnPull a hx hy hN _ hL.le hgen
    rw [← hsupport]
    exact Graphs.support_closed _

end BCHM.BPF.Face
end
