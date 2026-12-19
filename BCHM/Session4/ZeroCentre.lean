module

public import BCHM.Session4.DirLow
public import BCHM.Session4.DirSupport
public import BCHM.Session4.NonLocus
public import BCHM.Session4.Centre
public import BCHM.Session2.DilutionRegular
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Y : Variety k} {K B : Divisor X}

private theorem logAway {D : Divisor X} {a : Modification W X} (hx : IsNormal X.S)
    {E : Prime W} (hn : a.f E.val ∉ support D) : PullbackCoeff a D E 0 := by
  let O : X.S.Opens := ⟨_,(supportClosed D).isOpen_compl⟩
  refine ⟨O,0,Fin.elim0,Fin.elim0,hn,fun i => i.elim0,fun P hP => ?_,by simp⟩
  have hz : D P = 0 := by
    by_contra hp
    exact hP (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hp,subset_closure rfl⟩)
  simp [hz]

/-- A discrepancy-zero place has centre on the reduced floor. After
resolving the dlt pair, delete the unit coefficients. The resulting
sub-pair is klt, so the place must meet one of the deleted components. -/
theorem zeroInFloor {p : ℕ} [CharP k p] (hp : p.Prime) (h : Dlt K B)
    (v : Place X) (hd : LogDiscrepancy v.a K B v.E 0) : v.center ∈ FloorLocus B := by
  obtain ⟨W,a,L,G,hsub,hl,hg,hs,hb,hfloor⟩ := Directed.resolve_dlt hp h
  have hx := h.1.2.1
  have hw := hsub.1
  obtain ⟨T,r,s,ht,hcomm⟩ := commonModel hx.1 a v.a
  obtain ⟨F,hF⟩ := (s.primeOver v.normal v.E).exists
  obtain ⟨M,hM,hm,hc⟩ := (crepantDiscrepancy a r (composeModification s v.a) hcomm ht
    K B L G hx hsub hl hg F 0).mpr (discrepancyOver hx hd s ht F hF)
  let H := G.mapRange (fun t => if t = 1 then 0 else t) (by simp)
  have he (P) : H P = if G P = 1 then 0 else G P := rfl
  have hh : SubPair L H := ⟨hw,hsub.2.1,Dilution.realCartierOnRegular hw (fun x => (hs x).1) _⟩
  have hk : Klt L H := by
    have hid : PullsTo (Modification.identity W) (L+H) (L+H) := by
      obtain ⟨D,hD,_,hD'⟩ := pullbackExists hw hw (Modification.identity W) _ hh.2.2
      rwa [show D = L+H from Finsupp.ext fun P => hD' P P rfl] at hD
    have hs' : ∀ x, SNCAt H x :=
      fun x => snc_of_subset H G (fun P hn hz => hn (by simp [he,hz])) x (hs x)
    apply (kltOnResolution _ _ hh _ hw L H hh.2.1 (fun _ _ e => congrArg L (Subtype.ext e))
      hid hs').mpr
    intro P
    rw [he]
    split
    · exact zero_lt_one
    · exact (hb P).lt_of_ne ‹_›
  by_contra hout
  have hz : r.f F.val ∉ support (H-G) := by
    intro hmem
    obtain ⟨P,hP,hsp⟩ := Set.mem_iUnion₂.mp hmem
    have h1 : G P = 1 := by
      by_contra hn
      exact Finsupp.mem_support_iff.mp hP (by simp [he,hn])
    obtain ⟨Q,hQ,hQ'⟩ := Set.mem_iUnion₂.mp (hfloor P h1)
    have hsp' := (specializes_iff_mem_closure.mpr hsp).map a.f.continuous
    have hcen : a.f (r.f F.val) = v.center := by
      rw [← Scheme.Hom.comp_apply,hcomm,Scheme.Hom.comp_apply,hF]
      rfl
    rw [hcen] at hsp'
    exact hout (Set.mem_iUnion₂.mpr ⟨Q,hQ,
      ((specializes_iff_mem_closure.mpr hQ').trans hsp').mem_closure⟩)
  obtain ⟨N,hN,hn,hN'⟩ := hk T ht r
  obtain ⟨d,hD,hd⟩ := hN' F
  have heq := (canonicalLift r hw ht L hh.2.1).unique ⟨hN,hn⟩ ⟨hM,hm⟩
  have he' := hc.add_smul (logAway hw hz) 1
  rw [one_smul,add_assoc,add_sub_cancel,one_mul,add_zero,sub_zero] at he'
  rw [heq,hD.unique he' hw] at hd
  exact lt_irrefl _ hd

/-- The error of a dlt modification vanishes at the centre of a place
outside the non-lc locus. Thus vanishing discrepancy passes to the model. -/
theorem liftCentre {p : ℕ} [CharP k p] (hp : p.Prime) (h : SubPair K B)
    (v : Place X) (hd : LogDiscrepancy v.a K B v.E 0) (hv : v.center ∉ NonLocus K B)
    {a : Modification Y X} {L G F : Divisor Y} (hy : Dlt L G) (hl : PushesTo a L K)
    (hg : PullsTo a (K+B) (L+G+F)) (hs : a.f '' support F ⊆ NonLocus K B) :
    ∃ P : Prime Y, G P = 1 ∧ v.center ∈ a.f '' P.locus := by
  have hY := hy.1.2.1
  obtain ⟨T,r,s,ht,hcomm⟩ := commonModel h.1 a v.a
  obtain ⟨E,hE⟩ := (s.primeOver v.normal v.E).exists
  have he : a.f (r.f E.val) = v.center := by
    rw [← Scheme.Hom.comp_apply,hcomm,Scheme.Hom.comp_apply,hE]
    rfl
  have hn : r.f E.val ∉ support F := fun hm => hv (hs ⟨_,hm,he⟩)
  have hsub : SubPair L (G+F) := ⟨hY.1,hY.2.1,by
    rw [← add_assoc]; exact pullRCartier a h.1 hY.1 h.2.2 hg⟩
  obtain ⟨M,hM,hm,hc⟩ := (crepantDiscrepancy a r (composeModification s v.a) hcomm ht
    K B L (G+F) h hsub hl (by rw [← add_assoc]; exact hg) E 0).mpr
      (discrepancyOver h hd s ht E hE)
  have hlog : LogDiscrepancy r L G E 0 := by
    refine ⟨M,hM,hm,?_⟩
    have hc' := hc.add_smul (logAway hY.1 hn) (-1)
    simpa only [neg_one_smul,add_neg_cancel_right,mul_zero,add_zero,← add_assoc,
      add_neg_cancel] using hc'
  obtain ⟨P,hP,hmem⟩ := Set.mem_iUnion₂.mp (zeroInFloor hp hy ⟨T,ht,r,E⟩ hlog)
  exact ⟨P,hP,_,hmem,he⟩

end BCHM.Session4
end
end
