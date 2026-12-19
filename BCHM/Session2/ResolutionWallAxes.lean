module

public import BCHM.Session2.ResolutionWallPair
public import BCHM.Session2.ResolutionWallRay
import BCHM.Session2.ResolutionProduct
import BCHM.Session5.MovContractions
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Transport of all marked axes to the small opposite model.
Nonadjacent axes are disjoint over the isomorphism open, and no
pair except the two neighbours meets the remaining fibres. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallPair
open Session1 FanDescent
variable {k : Type u} [Field k] {X Y V W : Variety k}
    {m : ℕ} {F : Fan m} {T : FanModel F W} {i : Fin m}


open Stacks.HProjective
variable (A : WallChart.Datum T i)

def AdjacentFibres : Prop :=
  ∀ y : A.V.S, ¬IsoAt A.g.f y → ∃ j : Fin m, ∀ x, A.g.f x = y →
    ∀ l, x ∈ (T.E l).locus → l = j.castSucc ∨ l = j.succ

theorem adjacentFibresOfCover [IsAlgClosed k] (hy : IsNormal T.Y.S)
    (hc : ∀ y : A.V.S, ¬IsoAt A.g.f y → y ∈ A.chart) : AdjacentFibres A := by
  intro y hn
  refine ⟨i,fun x hx j hj => ?_⟩
  have ha := hc y hn
  rw [← hx] at ha
  change x ∉ A.g.f ⁻¹' support A.M at ha
  rw [← A.supportPull hy] at ha
  have hi₁ : i.castSucc.val = i.val := rfl
  have hi₂ : i.succ.val = i.val+1 := rfl
  by_contra h
  exact ha ((WallChart.support_iff x).mpr ⟨j,by omega,hj⟩)

private theorem image_axis (j : Fin (m+1)) (z : A.V.S)
    (h : A.g.f (T.E j).val ⤳ z) :
    ∃ x ∈ (T.E j).locus, A.g.f x = z := by
  have := isProper_of_isProjectiveMorphism _ A.g.projective.1
  exact h.mem_closed (A.g.f.isClosedMap _ (show IsClosed (T.E j).locus from isClosed_closure))
    ⟨_,subset_closure rfl,rfl⟩

private theorem unique_image (x y : T.Y.S)
    (h : A.g.f x = A.g.f y) (hiso : IsoAt A.g.f (A.g.f x)) : x = y := by
  obtain ⟨U,hu,hi⟩ := hiso
  let x' : A.g.f ⁻¹ᵁ U := ⟨x,hu⟩
  let y' : A.g.f ⁻¹ᵁ U := ⟨y,show A.g.f y ∈ U by rwa [← h]⟩
  have hh : (A.g.f ∣_ U) x' = (A.g.f ∣_ U) y' := Subtype.ext
    ((morphismRestrict_base_coe A.g.f U x').trans
      (h.trans (morphismRestrict_base_coe A.g.f U y').symm))
  exact congrArg Subtype.val ((A.g.f ∣_ U).homeomorph.injective hh)

private theorem apart (h : AdjacentFibres A) (b : Modification Y A.V)
    (E : Fin (m+1) → Prime Y) (hE : ∀ j, A.g.f (T.E j).val = b.f (E j).val) :
    separated E := by
  intro j l hjl
  apply Set.disjoint_left.mpr
  intro y hj hl
  obtain ⟨x,hx,ex⟩ := image_axis A j (b.f y)
    (by rw [hE];exact (specializes_iff_mem_closure.mpr hj).map b.f.continuous)
  obtain ⟨z,hz,ez⟩ := image_axis A l (b.f y)
    (by rw [hE];exact (specializes_iff_mem_closure.mpr hl).map b.f.continuous)
  by_cases hi : IsoAt A.g.f (A.g.f x)
  · obtain rfl := unique_image A x z (ex.trans ez.symm) hi
    exact Set.disjoint_left.mp (T.apart j l hjl) hx hz
  obtain ⟨p,hp⟩ := h _ hi
  have hi₁ : p.castSucc.val = p.val := rfl
  have hi₂ : p.succ.val = p.val+1 := rfl
  have hj' := hp x rfl j hx
  have hl' := hp z (ez.trans ex.symm) l hz
  omega

theorem transport [IsAlgClosed k] (h : AdjacentFibres A) (s : Source A.g (T.E i.castSucc))
    (b : Modification Y A.V) (hy : IsNormal Y.S) (hb : Small b) (G : Divisor Y)
    (hg : ∀ (P : Prime T.Y) (Q : Prime Y), A.g.f P.val = b.f Q.val →
      (T.E i.castSucc).divisor P = G Q) (ha : Ample b.f G) :
    ∃ U : FanModel F W, Nonempty (A.Opposite U) := by
  have hv := s.base
  choose E hE using fun j => (b.primeOver hv ⟨_,s.small (T.E j)⟩).exists
  have he (j) : b.f (E j).val = A.g.f (T.E j).val := hE j
  have hi : Function.Injective E := by
    intro j l ej
    apply T.distinct
    exact (A.g.primeOver hv ⟨_,s.small (T.E l)⟩).unique
      (by change A.g.f (T.E j).val = A.g.f (T.E l).val;rw [← he,← he,ej]) rfl
  let U : FanModel F W := ⟨Y,Resolution.compose A.v b,s.factorial hy hb G hg ha,E,hi,
    apart A h b E (fun j => (he j).symm)⟩
  refine ⟨U,⟨⟨hy,b,rfl,hb,NV.contractionOfModification b hv,?_,fun j => (he j).symm⟩⟩⟩
  have ht : IntegralDiv T.total := by
    intro P
    choose n hn using fun j => primeIntegral (T.E j) P
    exact ⟨∑ j, ((F.v j).1 : ℤ) * n j,by
      simp [FanModel.total,Finset.sum_apply',nsmul_eq_mul,hn]⟩
  refine s.ample hy hb G hg ha T.total ht A.negative.1 U.total ?_
  intro P Q e
  have heq (j) : (T.E j).divisor P = (E j).divisor Q := by
    have iff : T.E j = P ↔ E j = Q := by
      constructor
      · intro hj
        exact (b.primeOver hv ⟨_,hb Q⟩).unique ((he j).trans (by rwa [hj])) rfl
      intro hj
      exact (A.g.primeOver hv ⟨_,hb Q⟩).unique
        (by rw [← he,hj]) e
    simp [Prime.divisor,Finsupp.single_apply,iff]
  simp only [U,FanModel.total,Finsupp.finsetSum_apply,Finsupp.smul_apply,heq]

end BCHM.Comparison.WallPair
end
