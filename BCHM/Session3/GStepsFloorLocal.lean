module

public import BCHM.Session3.GStepsFloorLifts
public import BCHM.Session3.FlipPositivity
public import BCHM.Session3.OpenDiscrepancy
import BCHM.Session1.BBRestriction
import BCHM.Session1.CurveBounds
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Localizing generation on the reduced prime, and applying affine
Frobenius extension to each nonempty inverse image of a base chart. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.FloorLifts
open BPF Comparison Session3.Open Session1
variable {k : Type u} [Field k] {X U Y W : Variety k} {D E : Divisor X}
    {ρ : Y.S ⟶ W.S} {π : X.S ⟶ U.S}

private theorem restrict_vanish (i : Y.S ⟶ X.S) [IsOpenImmersion i] [IsDominant i]
    (y : Y.S) {f : X.F} (h : Vanishes D (i y) f) :
    Vanishes (divisor i D) y (dominantFunctionFieldMap i f) := by
  rcases h with rfl|⟨P,hP,h⟩
  · exact Or.inl (map_zero _)
  have hp : P.val ∈ i.opensRange := hP.mem_open i.opensRange.isOpen (Set.mem_range_self y)
  obtain ⟨Q,rfl⟩ := prime_of_image i P hp
  refine Or.inr ⟨Q,i.isOpenEmbedding.isInducing.specializes_iff.mp hP,?_⟩
  rw [coeff,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
  exact h

theorem restrict_generation (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (h : GeneratedOn D (support E ∩ Set.range i)) :
    GeneratedOn (divisor i D) (support (divisor i E)) := by
  have := dominant i
  have subset (y) (hy : y ∈ support (divisor i E)) : i y ∈ support E ∩ Set.range i := by
    obtain ⟨Q,hQ,h⟩ := Set.mem_iUnion₂.mp hy
    have hQ' := Finsupp.mem_support_iff.mp hQ
    rw [coeff] at hQ'
    exact ⟨Set.mem_iUnion₂.mpr ⟨prime i Q,Finsupp.mem_support_iff.mpr
      hQ',specializes_iff_mem_closure.mp
        ((specializes_iff_mem_closure.mpr h).map i.continuous)⟩,Set.mem_range_self y⟩
  obtain ⟨d,I,V,n,f,hd,hc,hcov,hs,hg,hv⟩ := h
  refine ⟨d,I,fun l => i ⁻¹ᵁ V l,n,fun l j => dominantFunctionFieldMap i (f l j),hd,
    ?_,fun y hy => hcov _ (subset y hy),?_,?_,?_⟩
  · rw [show d • divisor i D = divisor i (d • D) by ext; rfl]
    exact cartier i hc
  · intro l j
    rcases hs l j with hz|h
    · exact Or.inl ((congrArg (dominantFunctionFieldMap i) hz).trans (map_zero _))
    refine Or.inr fun P hp => ?_
    rw [coeff,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    exact h (prime i P) hp
  · intro l y hy h'
    obtain ⟨j,hj⟩ := hg l _ (subset y hy) h'
    exact ⟨j,(generates i y).mpr hj⟩
  · intro l l' j y hy h' h''
    rw [← map_sub,show d • divisor i D = divisor i (d • D) by ext; rfl]
    exact restrict_vanish i y (hv l l' j _ (subset y hy) h' h'')

theorem restrict_nef [IsAlgClosed k] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hπ : ProjectiveOver π) (hρ : ProjectiveOver ρ)
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = Y.toSpec)
    (j : W.S ⟶ U.S) (he : i ≫ π = ρ ≫ j) (h : Nef π D) :
    Nef ρ (divisor i D) := by
  have hr := restrict_real i h.1
  have h' : RCartier (divisor i D) := by
    obtain ⟨r,c,A,L,hA,_,hL⟩ := hr
    exact ⟨r,c,L,fun l => (hA l).2.1,hL⟩
  refine (nefCurveCriterion _ hρ hy _ h').mpr fun C hv => ?_
  have hn : ∃ x y, i (C.f x) ≠ i (C.f y) := by
    obtain ⟨x,y,hxy⟩ := C.nonconstant
    exact ⟨x,y,fun h => hxy (i.isOpenEmbedding.injective h)⟩
  let F : Curve X := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ i,by rw [Category.assoc,hi,C.overK],hn⟩
  have hv' : F.Vertical π := by
    intro x y
    change (i ≫ π) (C.f x) = (i ≫ π) (C.f y)
    rw [he]
    exact congrArg j (hv x y)
  have hpos := (nefCurveCriterion _ hπ hx _ h.1).mp h F hv'
  obtain ⟨r,c,A,L,hA,hD,hL⟩ := hr
  choose B hB using fun l => restrictCartier_exists hx F.f (hA l).1
  have h1 : Restricts F.f D (∑ l, c l • B l) := ⟨r,c,A,B,hB,hD,rfl⟩
  have h2 : Restricts C.f (divisor i D) (∑ l, c l • B l) :=
    ⟨r,c,L,B,fun l => restrictCartierThrough hx (hA l) (hB l),hL,rfl⟩
  rw [degree_value hy C h2,← degree_value hx F h1]
  exact hpos

def Extension (k : Type u) [Field k] : Prop :=
  ∀ {X W : Variety k}, IsNormal X.S → ∀ π : X.S ⟶ W.S, ProjectiveOver π → IsAffine W.S →
    ∀ M E : Divisor X, QCartier M → Nef π M → QCartier E → 0 ≤ E →
      Ample π (M-E) → GeneratedOn M (support E) → SemiampleQ π M

def OverOpen (D : Divisor X) (V : X.S.Opens) (m : ℕ) : Prop :=
  ∀ x ∈ V, ∃ f : X.F, IsSection D V m f ∧ GeneratesAt D m f x

private theorem on_image (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (O : X.S.Opens) (he : Set.range i = (O : Set X.S))
    (hw : IsAffine W.S) (h : SemiampleQ ρ (divisor i D)) :
    ∃ m : ℕ, 0 < m ∧ OverOpen D O m := by
  have := dominant i
  obtain ⟨m,hm,_,hg⟩ := h
  refine ⟨m,hm,fun x hx => ?_⟩
  obtain ⟨y,rfl⟩ := (he.symm ▸ hx : x ∈ Set.range i)
  obtain ⟨g,hs,hg⟩ := hg ⟨⊤,isAffineOpen_top W.S⟩ y trivial
  have hsec : IsSection (divisor i D) ⊤ m g := by
    rw [sectionOn]
    intro z _
    simpa only [one_smul] using (sectionOn.mp hs z trivial)
  obtain ⟨f,rfl⟩ := (open_bijective i).2 g
  refine ⟨f,?_,(generates i y).mp ?_⟩
  · rcases hsec with h|h
    · exact Or.inl ((map_eq_zero_iff _ (dominantFunctionFieldMap i).injective).mp h)
    refine Or.inr fun P hp => ?_
    obtain ⟨Q,rfl⟩ := prime_of_image i P (he.symm ▸ hp)
    have hq := h Q trivial
    rw [coeff,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion] at hq
    exact hq
  · simpa only [GeneratesAt,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul] using hg

private theorem qc_open (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hc : QCartier D) :
    QCartier (divisor i D) := by
  obtain ⟨n,hn,h⟩ := hc
  refine ⟨n,hn,?_⟩
  rw [show n • divisor i D = divisor i (n • D) by ext; rfl]
  exact cartier i h

theorem local_extension [IsAlgClosed k] (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (hd : QCartier D) (hn : Nef π D) (he : QCartier E) (he' : 0 ≤ E)
    (ha : Ample π (D-E)) (S : Prime X) (hS : support E = S.locus)
    (h : SemiOn π D S.locus) (extend : Extension k) (A : U.S.affineOpens)
    (hO : ((π ⁻¹ᵁ A.val) : Set X.S).Nonempty) :
    ∃ m : ℕ, 0 < m ∧ OverOpen D (π ⁻¹ᵁ A.val) m := by
  let O := π ⁻¹ᵁ A.val
  have hA : (A.val : Set U.S).Nonempty := by obtain ⟨x,hx⟩ := hO;exact ⟨π x,hx⟩
  let Y := Session3.Open.openPart X O hO
  let W := Session3.Open.openPart U A.val hA
  let i : Y.S ⟶ X.S := O.ι
  let j : W.S ⟶ U.S := A.val.ι
  let ρ : Y.S ⟶ W.S := π ∣_ A.val
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion O.ι)
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion A.val.ι)
  have hr : Set.range i = π ⁻¹' Set.range j := by
    rw [show Set.range j = (A.val : Set U.S) from A.val.range_ι]
    exact O.range_ι
  have hc : i ≫ π = ρ ≫ j := (morphismRestrict_ι _ _).symm
  have hρ : ProjectiveOver ρ := by
    refine ⟨IsHProjective.comp_isClosedImmersion (pullbackRestrictIsoRestrict π A.val).inv
      (IsProjectiveMorphism.baseChange hπ.1 A.val.ι),?_⟩
    change ρ ≫ j ≫ U.toSpec = i ≫ X.toSpec
    rw [← Category.assoc,← hc,Category.assoc,hπ.2]
  have hy : IsNormal Y.S := normalOpenPart X hx O
  have ha' := ample i j hc hr ha
  rw [show divisor i (D-E) = divisor i D - divisor i E by ext; rfl] at ha'
  have hw : IsAffine W.S := A.property
  refine on_image (ρ := ρ) i O O.range_ι hw (extend hy ρ hρ hw _ _ (qc_open i hd)
    (restrict_nef hx hy hπ hρ i rfl j hc hn) (qc_open i he)
    (fun Q => he' (prime i Q)) ha' (restrict_generation i ?_))
  rw [hS,show Set.range i = (O : Set X.S) from O.range_ι]
  exact on_prime hx S h A

end BCHM.Graphs.FloorLifts
end
