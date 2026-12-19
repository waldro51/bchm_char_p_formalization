module

public import BCHM.Session2.ResolutionFanNear
import BCHM.Session4.ExDltRestoration
import BCHM.Session4.ExRationalLC
import BCHM.Session4.DirSNC
import BCHM.Session4.NonLocus
import BCHM.Session4.ExDimension
import BCHM.Session3.GStepsSupport
import BCHM.Session2.ResolutionStalk
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Descent of the dlt pair along the joint contraction. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.FanBase
open Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z W : Variety k} {m : ℕ}

theorem dltDescends (g : Modification Y Z) {K B : Divisor Z} {L G : Divisor Y}
    (h : Dlt L G) (hSub : SubPair K B)
    (hK : PushesTo g L K) (hB : PushesTo g G B) (hPull : PullsTo g (K+B) (L+G))
    (hIso : ∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T Z) (E : Prime T),
      LogDiscrepancy a K B E 0 → IsoAt g.f (a.f E.val)) : Dlt K B := by
  have hLC : LC K B := by
    refine ⟨?_,subLCDescends g h.1.2.1.1 K B L G hSub hK hPull h.1.2⟩
    intro Q
    obtain ⟨P,hP⟩ := (g.primeOver hSub.1 Q).exists
    rw [← hB Q P hP]
    exact h.1.1 P
  obtain ⟨U,hU,hzero⟩ := h.2
  let O : Z.S.Opens := ⟨{x | IsoAt g.f x},by
    refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
    obtain ⟨V,hV,hi⟩ := hx
    exact ⟨V,fun y hy => ⟨V,hy,hi⟩,V.isOpen,hV⟩⟩
  have := isProper_of_isProjectiveMorphism g.f g.projective.1
  let V : Z.S.Opens := ⟨(g.f '' (U : Set Y.S)ᶜ)ᶜ,
    (g.f.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨hLC,O ⊓ V,fun z hz => ?_,fun T hT a E hd => ?_⟩
  · obtain ⟨y,rfl⟩ := Resolution.surjective g z
    exact Directed.snc_down g hSub.1 hB y hz.1
      (hU y (by_contra fun hn => hz.2 ⟨y,hn,rfl⟩))
  · obtain ⟨R,r,s,hR,he⟩ := commonModel hSub.1 g a
    obtain ⟨P,hP⟩ := (s.primeOver hT E).exists
    have hd' := discrepancyOver (v := ⟨T,hT,a,E⟩) hSub hd s hR P hP
    have he' : composeModification s a = composeModification r g :=
      modificationEqOfMap _ _ he.symm
    rw [he'] at hd'
    have hmem := hzero R hR r P
      ((crepantDiscrepancy g r _ rfl hR K B L G hSub h.1.2.1 hK hPull P 0).mpr hd')
    have hi := hIso T hT a E hd
    refine ⟨hi,?_⟩
    rintro ⟨y,hy,hye⟩
    have hce : g.f (r.f P.val) = a.f E.val := by
      rw [← Scheme.Hom.comp_apply,he,Scheme.Hom.comp_apply,hP]
    rw [← hce] at hi hye
    exact hy ((Directed.iso_injective g hi hye) ▸ hmem)

theorem near {p : ℕ} [CharP k p] (hp : p.Prime) (D : TwoFloors X W)
    (F : Fan m) (E : Fin (m+1) → Prime Y)
    (a : Modification Y X) (g : Modification Y Z) (q : Modification Z X)
    (he : g.f ≫ q.f = a.f) (hfac : QFactorial Z)
    (hj : ∀ i, ¬Exceptional g (E i))
    {L G : Divisor Y} (hdlt : Dlt L G) (hL : PushesTo a L D.K)
    (hPull : PullsTo a (D.K+(D.S.divisor + D.A.divisor + D.B)) (L+G))
    (hs : PullsTo a D.S.divisor (first F E)) (ha : PullsTo a D.A.divisor (second F E))
    {K B : Divisor Z} (hSub : SubPair K B) (hk : PushesTo q K D.K)
    (hP : PullsTo q (D.K+(D.S.divisor + D.A.divisor + D.B)) (K+B)) :
    ∀ (T : Variety k), IsNormal T.S → ∀ (b : Modification T Z) (R : Prime T),
      LogDiscrepancy b K B R 0 → IsoAt g.f (b.f R.val) := by
  intro T hT b R hd
  let c := composeModification b q
  have hX := D.dlt.1.2.1
  have hY := hdlt.1.2.1
  have hc := (crepantDiscrepancy q b c rfl hT _ _ _ _ hX hSub hk hP R 0).mp hd
  apply isoAtPlaceOutsideExceptional g hSub.1 hY.1 hfac b hT R
  rintro P hE ⟨y,hy,heq⟩
  have hP' : Exceptional a P := fun hu => hE (Resolution.coheight_one q hX.1 _
    (by rw [← Scheme.Hom.comp_apply,he]; exact hu))
  have hsp : a.f P.val ⤳ c.f R.val := by
    have ht : a.f y = c.f R.val := by
      rw [← he,Scheme.Hom.comp_apply,heq]; rfl
    exact ht ▸ (specializes_iff_mem_closure.mpr hy).map a.f.continuous
  obtain ⟨V,hV,hzero⟩ := D.dlt.2
  have hm := meets hY.1 hP' D.factorial hX hY.2.1 hL hdlt.1.1 hPull
    (hV _ (hsp.mem_open V.isOpen (hzero T hT c R hc)))
  have he' (i : Fin (m+1)) : E i ≠ P := by rintro rfl; exact hj i hE
  obtain ⟨Q,hQ,hq⟩ := Set.mem_iUnion₂.mp hm
  by_cases hu : D.S = Q
  · subst Q
    have hpos := positivePullbackAtPrime a hX.1 hY.1 D.factorial _ P hq (hs P)
    simp [first,Prime.divisor,he'] at hpos
  by_cases hv : D.A = Q
  · subst Q
    have hpos := positivePullbackAtPrime a hX.1 hY.1 D.factorial _ P hq (ha P)
    simp [second,Prime.divisor,he'] at hpos
  apply zeroPlaceOffFraction hp D.factorial D.dlt c hT R hc
  refine hsp.mem_closed (Graphs.support_closed _) (Set.mem_iUnion₂.mpr ⟨Q,?_,hq⟩)
  have h' := Finsupp.mem_support_iff.mp hQ
  rw [Finsupp.mem_support_iff,Fraction,Finsupp.filter_apply]
  simpa [Prime.divisor,hu,hv,(D.floor.2.2.2 Q).ne] using h'

end BCHM.Comparison.FanBase
end
end
