module
public import BCHM.Session2.ResolutionWall
public import BCHM.Session3.GMainCut
import BCHM.Session3.ZeroNeighbourhood
import BCHM.Session3.GMainConnected
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import BCHM.Session2.ResolutionReturn
public import BCHM.Comparison
import BCHM.Session2.CrossingFrame
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session3.FlipPositivity
import BCHM.Session4.FibreDimensions
import BCHM.Session5.Ample
import BCHM.GraphsSteps
import Mathlib.Tactic.FieldSimp
import BCHM.Bridge
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen

/-! Restrict the two-floor pair to affine neighbourhoods of a single
crossing. This adapts Session 2's local argument with the single fan
specified only at the original dimension and slope. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Session3.Zero
open Session3.Open Comparison
variable {k : Type u} [Field k] {X Y V W : Variety k}

/-- The remaining affine fan input, on a single irreducible crossing
and at exactly the prescribed dimension and slope. -/
def SingleFan (k : Type u) [Field k] (p n : ℕ) (ρ : ℚ) : Prop :=
  ∀ {X V : Variety k}, InRange p X → 3 ≤ topologicalKrullDim X.S →
    topologicalKrullDim X.S = n → ∀ D : TwoFloors X V, RankOne D.f.f →
    D.ρ = ρ → 0 ≤ D.ρ → (D.ρ = 0 → OffSecond D) → ∀ C : Crossing D,
    FinitelyGeneratedOver D.f.f D.S.divisor

namespace Fan

private theorem principalOpen (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    {D : Divisor X} (h : QPrincipal D) : QPrincipal (divisor i D) := by
  have := dominant i
  obtain ⟨m,f,hm,hf,he⟩ := h
  refine ⟨m,dominantFunctionFieldMap i f,hm,(map_ne_zero _).mpr hf,fun P => ?_⟩
  rw [Finsupp.nsmul_apply,coeff,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
  exact he (prime i P)

private theorem locus (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    {P : Prime Y} {Q : Prime X} (e : prime i P = Q) (x : Y.S) :
    i x ∈ Q.locus ↔ x ∈ P.locus := by
  subst Q
  exact specializes_iff_mem_closure.symm.trans
    (i.isOpenEmbedding.isInducing.specializes_iff.trans specializes_iff_mem_closure)

private theorem pair [IsAlgClosed k] (D : TwoFloors X V) (a : Modification Y W)
    (i : Y.S ⟶ X.S) (j : W.S ⟶ V.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (hi : i ≫ X.toSpec = Y.toSpec) (hy : IsNormal Y.S)
    (hc : i ≫ D.f.f = a.f ≫ j) (hr : Set.range i = D.f.f ⁻¹' Set.range j)
    (ha : Contraction a.f) (hw : IsAffine W.S)
    (hS : D.S.val ∈ Set.range i) (hA : D.A.val ∈ Set.range i) :
    ∃ R : TwoFloors Y W, R.f = a ∧ prime i R.S = D.S ∧ prime i R.A = D.A ∧ R.ρ = D.ρ := by
  obtain ⟨S,hs⟩ := prime_of_image i D.S hS
  obtain ⟨A,ht⟩ := prime_of_image i D.A hA
  have hf := Session3.Open.factorial i D.factorial
  have hp (P : Prime Y) (Q : Prime X) (h : prime i P = Q) (E : Prime Y) :
      Q.divisor (prime i E) = P.divisor E := by
    simp [← h,Prime.divisor,Finsupp.single_apply,(prime i).injective.eq_iff]
  have hs' := hp S D.S hs
  have ht' := hp A D.A ht
  have ha' : Small a := by
    intro P
    have h := D.small (prime i P)
    change Order.coheight ((i ≫ D.f.f) P.val) = 1 at h
    rwa [hc,Scheme.Hom.comp_apply,coheight_eq_of_isOpenImmersion j] at h
  have hsa : S ≠ A := fun e => D.distinct (hs.symm.trans ((congrArg (prime i) e).trans ht))
  have hdl := Session3.Open.dlt i hi hy D.factorial hf D.dlt D.dlt.1.1 le_rfl
  rw [show divisor i (D.S.divisor+D.A.divisor+D.B) = S.divisor+A.divisor+divisor i D.B from
    Finsupp.ext fun P => by simp only [coeff,Finsupp.add_apply,hs',ht']] at hdl
  have hneg := Session3.Open.ample i j hc hr D.negative
  rw [show divisor i (-D.S.divisor) = -S.divisor from
    Finsupp.ext fun P => by simp only [coeff,Finsupp.neg_apply,hs']] at hneg
  have hrel := principalOpen i D.relation
  rw [show divisor i (D.A.divisor+(D.ρ:ℝ) • D.S.divisor) = A.divisor+(D.ρ:ℝ) • S.divisor from
    Finsupp.ext fun P => by simp only [coeff,Finsupp.add_apply,Finsupp.smul_apply,hs',ht']] at hrel
  have hadj := principalOpen i D.adjoint
  rw [show divisor i (D.K+D.S.divisor+D.A.divisor+D.B-(D.κ:ℝ) • D.S.divisor) =
      divisor i D.K+S.divisor+A.divisor+divisor i D.B-(D.κ:ℝ) • S.divisor from
    Finsupp.ext fun P => by
      simp only [coeff,Finsupp.add_apply,Finsupp.sub_apply,Finsupp.smul_apply,hs',ht']] at hadj
  refine ⟨⟨a,ha,hw,ha',hf,S,A,hsa,divisor i D.K,divisor i D.B,hdl,
    fun P => D.rational (prime i P),⟨fun P => D.floor.1 (prime i P),?_,?_,
      fun P => D.floor.2.2.2 (prime i P)⟩,hneg,D.ρ,D.κ,D.pos,hrel,hadj⟩,rfl,hs,ht,rfl⟩
  · rw [coeff,hs,D.floor.2.1]
  · rw [coeff,ht,D.floor.2.2.1]

private theorem weights (D : TwoFloors X V) (R : TwoFloors Y W)
    (i : Y.S ⟶ X.S) (j : W.S ⟶ V.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (hc : i ≫ D.f.f = R.f.f ≫ j) (hs : prime i R.S = D.S)
    (P : Prime X) (Q : Prime Y) (e : D.f.f P.val = j (R.f.f Q.val)) :
    D.S.divisor P = R.S.divisor Q := by
  have he : P = prime i Q := by
    apply (D.f.primeOver D.contr.2.1 ⟨_,D.small P⟩).unique rfl
    change (i ≫ D.f.f) Q.val = D.f.f P.val
    rw [hc]
    exact e.symm
  simp [he,← hs,Prime.divisor,Finsupp.single_apply,(prime i).injective.eq_iff]

private theorem offOpen (D : TwoFloors X V) (R : TwoFloors Y W)
    (i : Y.S ⟶ X.S) (j : W.S ⟶ V.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (hc : i ≫ D.f.f = R.f.f ≫ j) (hr : Set.range i = D.f.f ⁻¹' Set.range j)
    (hs : prime i R.S = D.S) (ht : prime i R.A = D.A) (off : OffSecond D) : OffSecond R := by
  have h : j ⁻¹' (D.f.f '' D.A.locus)ᶜ = (R.f.f '' R.A.locus)ᶜ := by
    rw [Set.preimage_compl]
    apply congrArg (fun A : Set W.S => Aᶜ)
    ext w
    constructor
    · rintro ⟨x,hx,he⟩
      have hi : x ∈ Set.range i := by rw [hr]; exact ⟨w,he.symm⟩
      obtain ⟨y,rfl⟩ := hi
      exact ⟨y,(locus i ht y).mp hx,j.isOpenEmbedding.injective
        ((congrArg (fun f : Y.S ⟶ V.S => f y) hc.symm).trans he)⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨i y,(locus i ht y).mpr hy,congrArg (fun f : Y.S ⟶ V.S => f y) hc⟩
  unfold OffSecond
  rw [← h]
  exact WallGeneration.restrict D.f D.contr.2.1 D.small R.f R.contr.2.1 R.small j _ _
    (weights D R i j hc hs) _ off



private theorem fromCut [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (D : TwoFloors X V)
    (rank : RankOne D.f.f) (pos : 0 ≤ D.ρ) (off : D.ρ = 0 → OffSecond D)
    {n : ℕ} (hn : topologicalKrullDim X.S = n) (ih : BCHM.Through.{u} p (n-1)) (fan : SingleFan k p n D.ρ)
    (a : Modification Y W) (i : Y.S ⟶ X.S) (j : W.S ⟶ V.S)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (hi : i ≫ X.toSpec = Y.toSpec) (hy : IsNormal Y.S)
    (hc : i ≫ D.f.f = a.f ≫ j) (hr : Set.range i = D.f.f ⁻¹' Set.range j)
    (ha : Contraction a.f) (hw : IsAffine W.S)
    (x : X.S) (hx : Order.coheight x = 2) (hx' : x ∈ Set.range i)
    (hs : x ∈ D.S.locus ∩ D.A.locus)
    (hcut : ∀ y : X.S, y ∈ Set.range i → y ∈ D.S.locus ∩ D.A.locus → x ⤳ y) :
    LocalFG D.f.f D.S.divisor j.opensRange := by
  have hS := (specializes_iff_mem_closure.mpr hs.1).mem_open i.isOpenEmbedding.isOpen_range hx'
  have hA := (specializes_iff_mem_closure.mpr hs.2).mem_open i.isOpenEmbedding.isOpen_range hx'
  obtain ⟨T,ht,h1,h2,hρ⟩ := pair D a i j hi hy hc hr ha hw hS hA
  subst a
  have := Session4.finiteTypeStructure X
  have hd' : topologicalKrullDim X.S = topologicalKrullDim Y.S :=
    (topologicalKrullDim_eq_of_isOpen k X.S X.toSpec _ i.isOpenEmbedding.isOpen_range
      (Set.range_nonempty i)).trans i.isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.symm
  have hr' : InRange p Y := ⟨range.1,hd'.symm.trans_lt range.2⟩
  apply WallGeneration.ofOpen D.f D.contr.2.1 D.small T.f ha.2.1 T.small j D.S.divisor
    T.S.divisor (weights D T i j hc h1)
  by_cases hnon : ∃ D : Divisor Y, ¬ NumEq T.f.f D 0
  · have hRank := Session3.Open.rank D.dlt.1.2.1.1 hy D.factorial i hi j hc rank hnon
    obtain ⟨y,rfl⟩ := hx'
    have hxy : Order.coheight y = 2 := (coheight_eq_of_isOpenImmersion i).symm.trans hx
    have hsy : y ∈ T.S.locus := (locus i h1 y).mp hs.1
    have hay : y ∈ T.A.locus := (locus i h2 y).mp hs.2
    have hC : T.S.locus ∩ T.A.locus = closure {y} := by
      apply Set.Subset.antisymm
      · intro z hz
        exact specializes_iff_mem_closure.mp (i.isOpenEmbedding.isInducing.specializes_iff.mp
          (hcut (i z) ⟨z,rfl⟩ ⟨(locus i h1 z).mpr hz.1,(locus i h2 z).mpr hz.2⟩))
      · exact closure_minimal (Set.singleton_subset_iff.mpr ⟨hsy,hay⟩)
          (isClosed_closure.inter isClosed_closure)
    obtain ⟨C,-⟩ := CrossingFrame.inRange hp hr' T y hxy hC
    exact fan hr' (hd.trans_eq hd') (hd'.symm.trans hn) T hRank hρ (by rwa [hρ])
      (fun hz => offOpen D T i j hc hr h1 h2 (off (hρ.symm.trans hz))) C
  · have hnum : NumEq T.f.f T.S.divisor 0 := Classical.byContradiction fun h => hnon ⟨_,h⟩
    exact semiampleAlgebra T.f.projective hy _
      (FanDescent.semiOfZero hp (hd'.symm.trans hn) ih hr' T (T.factorial _ (primeIntegral T.S))
        (fun C h => by simpa using hnum.2 C h))

private theorem affineCut [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (D : TwoFloors X V)
    (rank : RankOne D.f.f) (pos : 0 ≤ D.ρ) (off : D.ρ = 0 → OffSecond D)
    {n : ℕ} (hn : topologicalKrullDim X.S = n) (ih : BCHM.Through.{u} p (n-1)) (fan : SingleFan k p n D.ρ)
    (U : V.S.Opens) (hU : IsAffineOpen U) (x : X.S)
    (hx : Order.coheight x = 2) (hx' : D.f.f x ∈ U)
    (hs : x ∈ D.S.locus ∩ D.A.locus)
    (hcut : ∀ y : X.S, D.f.f y ∈ U → y ∈ D.S.locus ∩ D.A.locus → x ⤳ y) :
    LocalFG D.f.f D.S.divisor U := by
  let A := D.f.f ⁻¹ᵁ U
  have hu : (U : Set V.S).Nonempty := ⟨_,hx'⟩
  have hv : (A : Set X.S).Nonempty := ⟨x,hx'⟩
  obtain ⟨b,hb⟩ := openModel D.f U hu hv
  have ha : Contraction b.f := by rw [hb]; exact contractionOpen D.contr U hu hv
  have hi : Set.range A.ι = (A : Set X.S) := A.range_ι
  have hj : Set.range U.ι = (U : Set V.S) := U.range_ι
  have hcomm : A.ι ≫ D.f.f = b.f ≫ U.ι := by rw [hb,morphismRestrict_ι]
  have hr : Set.range A.ι = D.f.f ⁻¹' Set.range U.ι := by rw [hi,hj]; rfl
  have h := fromCut hp range hd D rank pos off hn ih fan b A.ι U.ι rfl
    (normalOpenPart X D.dlt.1.2.1.1 A) hcomm hr ha hU x hx
    (by rw [hi]; exact hx') hs (fun y h => hcut y (by rw [hi] at h; exact h))
  rwa [Scheme.Opens.opensRange_ι] at h

private theorem outsideSecond [IsAlgClosed k] (D : TwoFloors X V) (pos : 0 < D.ρ) (U : V.S.Opens)
    (h : D.f.f D.A.val ∉ U) : LocalFG D.f.f D.S.divisor U := by
  obtain ⟨n,f,hn,hf,he⟩ := D.relation
  have hnum := Rat.num_pos.mpr pos
  let r := D.ρ.num.natAbs
  have hr : 0 < r := Int.natAbs_pos.mpr hnum.ne'
  have ht : (D.ρ : ℝ) = r / (D.ρ.den:ℝ) := by
    have hq : (r : ℚ) / D.ρ.den = D.ρ := by
      unfold r
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos hnum,Rat.num_div_den]
    simpa using congrArg (fun t : ℚ => (t : ℝ)) hq.symm
  apply WallGeneration.fromEquation D.f D.dlt.1.2.1.1 _ U (n*r) (Nat.mul_pos hn hr)
    (f^D.ρ.den) (pow_ne_zero _ hf)
  intro P hp
  have hne : D.A ≠ P := by rintro rfl; exact h hp
  rw [Finsupp.nsmul_apply,ord,Scheme.ord_pow]
  push_cast
  rw [← show _ = (X.S.ord f P.val : ℝ) from he P]
  simp only [Finsupp.smul_apply,Finsupp.add_apply,smul_eq_mul,nsmul_eq_mul,Nat.cast_mul,
    show D.A.divisor P = 0 by simp [Prime.divisor,hne],zero_add,ht]
  have hd : (D.ρ.den : ℝ) ≠ 0 := by exact_mod_cast D.ρ.den_ne_zero
  field_simp

private theorem fromUniqueCut [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (D : TwoFloors X V)
    (rank : RankOne D.f.f) (pos : 0 ≤ D.ρ) (off : D.ρ = 0 → OffSecond D)
    {n : ℕ} (hn : topologicalKrullDim X.S = n) (ih : BCHM.Through.{u} p (n-1)) (fan : SingleFan k p n D.ρ)
    (hcut : ∀ y : V.S, IsClosed ({y} : Set V.S) → D.f.f ⁻¹' {y} ⊆ D.S.locus →
      y ∈ D.f.f '' D.A.locus → ∃ U : V.S.Opens, y ∈ U ∧ IsAffineOpen U ∧
        ∃ x : X.S, Order.coheight x = 2 ∧ D.f.f x ∈ U ∧ x ∈ D.S.locus ∩ D.A.locus ∧
        ∀ t : X.S, D.f.f t ∈ U → t ∈ D.S.locus ∩ D.A.locus → x ⤳ t) : HasFlip D := by
  have hx := D.dlt.1.2.1.1
  apply FanDescent.flipOfFG hp hn ih range D rank D.S.divisor (primeIntegral D.S)
    ⟨1,one_ne_zero,fun P => by simp [ord]⟩
  apply FiniteCover.glue hx D.f
  intro v
  have := Session4.finiteTypeStructure V
  have := LocallyOfFiniteType.jacobsonSpace V.toSpec
  obtain ⟨y,hy,hc⟩ := nonempty_inter_closedPoints
    (show (closure ({v} : Set V.S)).Nonempty from ⟨v,subset_closure (Set.mem_singleton _)⟩)
    isClosed_closure.isLocallyClosed
  have hv := specializes_iff_mem_closure.mpr hy
  have := isProper_of_isProjectiveMorphism _ D.f.projective.1
  by_cases hs : y ∈ D.f.f '' D.S.locus
  · by_cases ha : y ∈ D.f.f '' D.A.locus
    · have he : support D.S.divisor = D.S.locus := by
        ext x
        simp [support,Prime.divisor,Finsupp.mem_support_iff]
      have hS : D.f.f ⁻¹' {y} ⊆ D.S.locus := by
        rw [← he] at hs ⊢
        exact Graphs.saturatedSupport D.f D.contr hx _ (primeEffective D.S)
          (Session5.nefOfAmple D.negative) y hc hs
      obtain ⟨U,hu,ha',x,hx',hux,hsx,hU⟩ := hcut y hc hS ha
      exact ⟨U,hv.mem_open U.isOpen hu,affineCut hp range hd D rank pos off hn ih fan U ha' x hx' hux hsx hU⟩
    let U : V.S.Opens := ⟨(D.f.f '' D.A.locus)ᶜ,
      (D.f.f.isClosedMap _ isClosed_closure).isOpen_compl⟩
    refine ⟨U,hv.mem_open U.isOpen ha,?_⟩
    rcases pos.eq_or_lt with h|h
    · exact off h.symm
    exact outsideSecond D h U (fun t => t ⟨_,subset_closure (Set.mem_singleton _),rfl⟩)
  let U : V.S.Opens := ⟨(D.f.f '' D.S.locus)ᶜ,
    (D.f.f.isClosedMap _ isClosed_closure).isOpen_compl⟩
  refine ⟨U,hv.mem_open U.isOpen hs,WallGeneration.fromEquation D.f hx _ U 1 one_pos
    1 one_ne_zero fun P hP => ?_⟩
  have hne : D.S ≠ P := by
    rintro rfl
    exact hP ⟨_,subset_closure (Set.mem_singleton _),rfl⟩
  simp [ord,Prime.divisor,hne]

theorem opposite_of_fan [IsAlgClosed k] {p n : ℕ} [CharP k p] (hp : p.Prime)
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S)
    (hn : topologicalKrullDim X.S = n) (ih : BCHM.Through.{u} p (n-1))
    (D : TwoFloors X V) (rank : RankOne D.f.f)
    (pos : 0 ≤ D.ρ) (off : D.ρ = 0 → OffSecond D)
    (fan : SingleFan k p n D.ρ) : HasFlip D := by
  exact fromUniqueCut hp range hd D rank pos off hn ih fan
    (fun y _ => cutOverFibre hp range hn ih D y
      (Session3.connected_singleton D.contr y))

end Fan

end BCHM.Session3.Zero
end
end
