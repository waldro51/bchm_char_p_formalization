module

public import BCHM.Session4.StageSupportSaturate
import BCHM.Session4.ExPullback
import BCHM.Session2.ResolutionStalk
import BCHM.Session4.StageDescend
import BCHM.Session1.SystemsOrders
import BCHM.Session3.GStepsSupport

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Bounded
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U : Variety k}
    {π : W.S ⟶ U.S}

private theorem imagePrimeLocus {T : Variety k} (g : T.S ⟶ X.S) [IsProper g]
    (P : Prime T) : g '' P.locus = closure {g P.val} := by
  rw [Prime.locus,← g.isClosedMap.closure_image_eq_of_continuous g.continuous,Set.image_singleton]

/-- The negative remainder keeps the same image under the comparison.
The zero coefficient survives away from that image. -/
theorem thresholdRemainderSurvives (φ : BirationalContraction π)
    (w : Modification W X) (g : Modification φ.Y X)
    (hcom : φ.a.f ≫ w.f = φ.b.f ≫ g.f) (hw : IsNormal W.S)
    {P C : Divisor W} {C' : Divisor φ.Y}
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hq : QCartier C')
    (hp : ∀ E, P E ≠ 0 → C E = 0)
    (ht : TransformsTo φ C C') (hr : RCartier (P-C))
    (hn : Negative φ (P-C) (-C'))
    (E : Prime W) (hPE : P E = 0) (hCE : C E = 0) (he : w.f E.val ∉ w.f '' support C) :
    g.f '' support C' = w.f '' support C ∧ ∃ (V : Prime φ.Y) (J : Prime φ.W),
      φ.a.f J.val = E.val ∧ φ.b.f J.val = V.val ∧ g.f V.val = w.f E.val := by
  have : IsProper w.f := isProper_of_isProjectiveMorphism _ w.projective.1
  have : IsProper g.f := isProper_of_isProjectiveMorphism _ g.projective.1
  obtain ⟨H,hH,_,_⟩ := pullbackExists φ.normal φ.normalW φ.b C' (qCartierReal hq)
  obtain ⟨A,hA,_,_⟩ := pullbackExists hw φ.normalW φ.a (P-C) hr
  have hH' : PullsTo φ.b (-C') (-H) := by
    simpa only [neg_one_smul] using pullsSmul φ.b hH (-1)
  have hsup := Graphs.pull_support_eq φ.normal φ.normalW hq hC' hH
  have hJpoint (J : Prime φ.W) (hJH : H J ≠ 0) : φ.b.f J.val ∈ support C' := by
    change J.val ∈ φ.b.f ⁻¹' support C'
    rw [← hsup]
    exact Set.mem_iUnion₂.mpr ⟨J,Finsupp.mem_support_iff.mpr hJH,subset_closure rfl⟩
  have hJmap (J : Prime φ.W) : w.f (φ.a.f J.val) = g.f (φ.b.f J.val) := by
    change (φ.a.f ≫ w.f) J.val = _
    rw [hcom,Scheme.Hom.comp_apply]
  have himage : g.f '' support C' = w.f '' support C := by
    apply Set.Subset.antisymm
    · rintro z ⟨y,hy,rfl⟩
      obtain ⟨Q,hQ,hyQ⟩ := Set.mem_iUnion₂.mp hy
      obtain ⟨J,hJ⟩ := (φ.b.primeOver φ.normal Q).exists
      let F : Prime W := ⟨_,φ.noExtraction J (by rw [hJ,Q.property])⟩
      have hF : F ∈ C.support := Finsupp.mem_support_iff.mpr
        (by rw [← ht J F Q rfl hJ]; exact Finsupp.mem_support_iff.mp hQ)
      have hpt : w.f F.val = g.f Q.val := by simpa only [F,hJ] using hJmap J
      have heq : g.f '' Q.locus = w.f '' F.locus := by rw [imagePrimeLocus,imagePrimeLocus,hpt]
      apply Set.image_mono (fun a ha => Set.mem_iUnion₂.mpr ⟨F,hF,ha⟩)
      rw [← heq]
      exact ⟨y,hyQ,rfl⟩
    · rintro z ⟨x,hx,rfl⟩
      obtain ⟨F,hF,hxF⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨J,hJ⟩ := (φ.a.primeOver hw F).exists
      obtain ⟨a,b,ha,hb,hab,_⟩ := hn.1.2 J
      have hbase : a = (P-C) F :=
        (ha.unique (hA J) hw).trans (pullPush φ.a hw φ.normalW hr hA F J hJ)
      have hb' := hb.unique (hH' J) φ.normal
      have hPF : P F = 0 := by
        by_contra hn
        exact Finsupp.mem_support_iff.mp hF (hp F hn)
      have hJH : H J ≠ 0 := by
        have hval : 0 < C F := lt_of_le_of_ne (hC F) (Finsupp.mem_support_iff.mp hF).symm
        rw [hbase,hb',Finsupp.sub_apply,Finsupp.neg_apply,hPF,zero_sub] at hab
        linarith
      have hpt : w.f F.val = g.f (φ.b.f J.val) := by rw [← hJ]; exact hJmap J
      have hFsub : w.f '' F.locus ⊆ g.f '' support C' := by
        rw [imagePrimeLocus,hpt]
        exact closure_minimal (Set.singleton_subset_iff.mpr ⟨_,hJpoint J hJH,rfl⟩)
          (g.f.isClosedMap _ (isClosedDivisorSupport C'))
      exact hFsub ⟨x,hxF,rfl⟩
  refine ⟨himage,?_⟩
  obtain ⟨J,hJ⟩ := (φ.a.primeOver hw E).exists
  have hex : Order.coheight (φ.b.f J.val) = 1 := by
    by_contra hb
    obtain ⟨a,b,ha,hb',hlt⟩ := hn.2 J (hJ.symm ▸ E.property) hb
    have ha' : a = (P-C) E :=
      (ha.unique (hA J) hw).trans (pullPush φ.a hw φ.normalW hr hA E J hJ)
    rw [ha',hb'.unique (hH' J) φ.normal,Finsupp.neg_apply,Finsupp.sub_apply,hPE,hCE,sub_self] at hlt
    have hHn : H J ≠ 0 := fun he => by rw [he,neg_zero] at hlt; exact (lt_irrefl _ hlt)
    have heq : g.f (φ.b.f J.val) = w.f E.val := by rw [← hJ]; exact (hJmap J).symm
    apply he
    rw [← himage]
    exact ⟨φ.b.f J.val,hJpoint J hHn,heq⟩
  let V : Prime φ.Y := ⟨_,hex⟩
  refine ⟨V,J,hJ,rfl,?_⟩
  change g.f (φ.b.f J.val) = _
  rw [← hJ]
  exact (hJmap J).symm

end BCHM.BPF
end
