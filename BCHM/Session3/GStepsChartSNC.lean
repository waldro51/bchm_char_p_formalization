module

public import BCHM.Types.Graphs
public import BCHM.Resolution
import BCHM.Divisors
import BCHM.Session3.Crossings
import BCHM.Session2.ResolutionTransport
import BCHM.Session4.DirDimension
import BCHM.Session4.FibreDimensions
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Algebra.CharP.Frobenius

/-! On every chart, the dimension of the ambient variety is unchanged.
Resolving the support and using the isomorphism over each codimension-one
point gives a neighbourhood with simple normal crossings. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y T : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

include alg ch in
theorem chart_dim (hp : p.Prime) (_hd : InRange p T) (Z : Chart T) :
    topologicalKrullDim Z.Y.S = topologicalKrullDim T.S :=
  Directed.dimension_eq_of_field_equiv hp Z.ι.symm
    (Session4.dimensionNatural Z.Y) (Session4.dimensionNatural T)

omit alg in
private theorem strict_at_iso (a : Modification Y X) (C : Closeds Y.S) (B : Closeds X.S)
    (he : (B : Set X.S) = a.f '' (C : Set Y.S)) {V : X.S.Opens} (hi : IsIso (a.f ∣_ V))
    (x : Y.S) (hx : a.f x ∈ V) (h : StrictAt Y.S C x) : StrictAt X.S B (a.f x) := by
  have hc (y : Y.S) (hy : a.f y ∈ V) : y ∈ C ↔ a.f y ∈ B := by
    change y ∈ C ↔ a.f y ∈ (B : Set X.S)
    rw [he]
    refine ⟨fun h => ⟨_,h,rfl⟩,?_⟩
    rintro ⟨z,hz,e⟩
    let y' : a.f ⁻¹ᵁ V := ⟨y,hy⟩
    let z' : a.f ⁻¹ᵁ V := ⟨z,show a.f z ∈ V by rwa [e]⟩
    have hh : z' = y' := by
      apply (a.f ∣_ V).isOpenEmbedding.injective
      exact Subtype.ext ((morphismRestrict_base_coe a.f V z').trans
        (e.trans (morphismRestrict_base_coe a.f V y').symm))
    have ez : z = y := congrArg (fun t : a.f ⁻¹ᵁ V => t.val) hh
    exact ez ▸ hz
  obtain ⟨hr,W,hw,d,t,I,hd,hgen,hI⟩ := h
  obtain ⟨U,hU,hu,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (a.f x))
  obtain ⟨hiso,hg⟩ := Resolution.restrict_germ B C a.f V hi hc x hx ⟨U,hU⟩ W hu hw
  let e := (asIso (a.f.stalkMap x)).commRingCatIsoToRingEquiv
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm,⟨U,hU⟩,hu,d,e.symm ∘ t,I,?_,?_,?_⟩
  · exact (ringKrullDim_eq_of_ringEquiv e).trans hd
  · rw [Set.range_comp,← Ideal.map_span,hgen,IsLocalRing.map_ringEquiv_maximalIdeal]
  apply e.idealComapOrderIso.symm.injective
  rw [RingEquiv.idealComapOrderIso_symm_apply,RingEquiv.idealComapOrderIso_symm_apply,
    Ideal.map_span,Set.image_singleton,map_prod]
  change _ = Ideal.span {∏ i ∈ I, e (e.symm (t i))}
  simp only [RingEquiv.apply_symm_apply]
  exact hg.trans hI

include alg ch in
theorem snc_at_prime (hp : p.Prime) (hx : IsNormal X.S) (P : Prime X) (D : Divisor X) :
    ∃ V : X.S.Opens, P.val ∈ V ∧ ∀ x ∈ V, SNCAt D x := by
  have : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let Z : Closeds X.S := ⟨support D,Session3.supportClosed _⟩
  have hnot : Z ≠ ⊤ := by
    intro he
    have hmem : genericPoint X.S ∈ Z := by rw [he]; trivial
    exact Session3.genericOutside D hmem
  let M : Markings X :=
    ⟨{Z},fun z hz => (Finset.mem_singleton.mp hz).symm ▸ hnot,∅,by simp,∅,∅,by simp⟩
  have hM : M.closedUnion = Z := by simp [M,Markings.closedUnion]
  have hgood : M.GoodOn ⊥ := by simp [Markings.GoodOn,M]
  obtain ⟨W,a,_,hw,_,_,_,⟨C,hC,-,hstrict⟩,_⟩ := simultaneousResolution hfrob hx M ⊥ hgood
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  let B : Closeds X.S := ⟨a.f '' (C : Set W.S),a.f.isClosedMap _ C.isClosed⟩
  have hB : support D ⊆ B := by
    intro x hx
    obtain ⟨y,rfl⟩ := Resolution.surjective a x
    rw [hM] at hC
    exact ⟨y,hC hx,rfl⟩
  obtain ⟨V,hV,hi⟩ := a.isoAtPrime hx P
  refine ⟨V,hV,fun x hx' => Session3.sncAtOfStrictAt finiteOrderSupport hx B _ hB x ?_⟩
  obtain ⟨y,rfl⟩ := Resolution.surjective a x
  exact strict_at_iso a C B rfl hi y hx' (hstrict y)

end BCHM.Graphs
end
