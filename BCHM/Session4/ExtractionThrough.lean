module

public import BCHM.Session4.ExFloorExtractionCore
public import BCHM.Session4.ExFloorModification
public import BCHM.Session2.ResolutionProduct
import BCHM.Session4.NonLocus
import BCHM.Session4.Places

/-! Exact extraction during dimension induction. Both the small model
and the extraction above it use only the lower-dimensional program
and prime-floor flips in the current dimension. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
    {p n : ℕ} [CharP k p] {K B : Divisor X} {δ : ℝ}

/-- Extract any prescribed finite list of low exceptional places, without
appealing to the unconditional contraction or termination theorems. -/
theorem extractPlacesOfThrough (hp : p.Prime) (hr : InRange p X)
    (hd : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1)) (flip : PrimeFloorAt k p n)
    (K B : Divisor X) (h : KltPair K B) (F : Finset (Place X))
    (hl : ∀ v ∈ F, LowPlace K B v) :
    ∃ (Y : Variety k) (a : Modification Y X) (L G : Divisor Y),
      QFactorial Y ∧ KltPair L G ∧ PushesTo a L K ∧ PushesTo a G B ∧
      PullsTo a (K+B) (L+G) ∧ Extracts a F := by
  refine extractModelByFloorWith hp hr h F hl (fun _ he => ?_)
  exact ⟨fun s hs hs' => markedWallOfThrough hp hd ih flip s hs (hs'.trans he),
    fun r hr' hr'' => floorStopOfThrough hp hd ih r hr' (hr''.trans he)⟩

/-- Pass to a small Q-factorial model, then extract exactly the specified
exceptional place above it. The marking is recorded over the original base. -/
theorem extractOneOfThrough (hp : p.Prime) (hr : InRange p X)
    (hdim : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1)) (flip : PrimeFloorAt k p n)
    (hk : KltPair K B) (hw : IsNormal W.S) (a : Modification W X) (E : Prime W)
    (hex : Exceptional a E) (hd : LogDiscrepancy a K B E δ) (hle : δ ≤ 1) :
    ∃ (U Y : Variety k) (g : Modification U X) (f : Modification Y U) (Q : Prime Y),
      IsNormal U.S ∧ QFactorial U ∧ Small g ∧ IsNormal Y.S ∧ QFactorial Y ∧
      Exceptional f Q ∧ (∀ P, Exceptional f P → P = Q) ∧
      (∀ t, ord Q ((Resolution.compose g f).pull t) = ord E (a.pull t)) := by
  obtain ⟨U,g,J,G,hq,hg,hJ,_,hpp,hext⟩ :=
    extractPlacesOfThrough hp hr hdim ih flip K B hk ∅ (by simp)
  have hu := hg.1.1
  have hs : Small g := by
    intro P
    by_contra h
    obtain ⟨v,hv,_⟩ := hext.2 P h
    exact Finset.notMem_empty v hv
  have hrU : InRange p U := ⟨hr.1, (dimensionOfModification g).trans_lt hr.2⟩
  obtain ⟨T,c,b,ht,hcomm⟩ := commonModel hk.1.1 a g
  obtain ⟨F,hF,_⟩ := c.primeOver hw E
  have he : Exceptional b F := by
    intro h
    let P : Prime U := ⟨_,h⟩
    apply hex
    rw [← hF,← Scheme.Hom.comp_apply,hcomm,Scheme.Hom.comp_apply]
    exact hs P
  have hδ := (crepantDiscrepancy g b (composeModification c a) hcomm.symm ht K B J G
    hk.1 hg.1 hJ hpp F δ).mpr (discrepancyOver hk.1 (v := ⟨W,hw,a,E⟩) hd c ht F hF)
  let v : Place U := ⟨T,ht,b,F⟩
  obtain ⟨Y,f,L,A,hq',hL,_,_,_,hex'⟩ :=
    extractPlacesOfThrough hp hrU ((dimensionOfModification g).trans hdim) ih flip J G hg {v}
      (by simp only [Finset.mem_singleton]; rintro _ rfl; exact ⟨he,δ,hδ,hle⟩)
  obtain ⟨Q,hQ⟩ := hex'.1 v (Finset.mem_singleton_self _)
  have hy := hL.1.1
  refine ⟨U,Y,g,f,Q,hu,hq,hs,hy,hq',?_,?_,?_⟩
  · intro h
    let P : Prime U := ⟨_,h⟩
    exact exceptionalOrder hu v he P fun t => (hQ t).symm.trans (f.ord_pull hu hy Q P rfl t)
  · intro P hP
    obtain ⟨v',hv',hP'⟩ := hex'.2 P hP
    obtain rfl := Finset.mem_singleton.mp hv'
    apply Subtype.ext
    refine centreOfEqualOrder hy ⟨Y,hy,Modification.identity Y,P⟩ Q (fun t => ?_)
    obtain ⟨s,rfl⟩ := f.pull.surjective t
    exact (hP' s).trans (hQ s).symm
  intro t
  rw [← g.pull_comp f (Resolution.compose g f) rfl,hQ]
  change ord F (b.pull (g.pull t)) = _
  rw [g.pull_comp b (Resolution.compose a c) hcomm.symm,← a.pull_comp c (Resolution.compose a c) rfl,
    c.ord_pull hw ht F E hF]

end BCHM.Session4
end
