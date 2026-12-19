module

public import BCHM.Types.Graphs
public import BCHM.Session3.OpenSteps
public import BCHM.Session3.GStepsHorizontalThrough
public import BCHM.Session3.SmallModel
import BCHM.Session3.FactorialBase
import BCHM.Session3.NegativeOpen
import BCHM.Session3.ExtraBase
import BCHM.Session3.LocalFlips
public import BCHM.Session3.CharacterCharts
import BCHM.Session3.SpreadGeometry
import BCHM.Session3.SpreadRank
import BCHM.Session3.StratumWall
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # The second induction and termination with shrinking (§17) -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM
variable {k : Type u} [Field k]

-- This direction uses the semiample section algebra proved in Bridge.
-- @proof pre:proj | 687 | research
/-- A finite-type Veronese of an integral Weil algebra on a normal affine base
is equivalent to a small normal birational model with ample strict transform. -/
theorem smallAmpleModel [IsAlgClosed k] (X : Variety k) (h : IsNormal X.S)
    (ha : IsAffine X.S) (D : Divisor X) (hd : IntegralDiv D) :
    (∃ m : ℕ, 0 < m ∧ FinitelyGeneratedOver (X := X) (U := X) (𝟙 X.S) (m • D)) ↔
    ∃ (T : Variety k) (a : Modification T X) (G : Divisor T),
      IsNormal T.S ∧ Small a ∧ PushesTo a G D ∧ Ample a.f G := by
  constructor
  · rintro ⟨m,hm,hfg⟩
    exact Session3.Models.small_of_generation h D hd m hm hfg
  · rintro ⟨T,a,G,ht,hs,hg,hA⟩
    exact Session3.modelGeneration h D hd a G ht hs hg hA

end BCHM

namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y W U T : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

/-! ### Failure locus on the actual generic scheme -/

def GenericFailures (a : Modification X W) (K B : Divisor X) (f : W.S ⟶ U.S) :
    Set W.S := {w | f w = genericPoint U.S ∧ FailsAt a K B w}

-- @supports spread:main
-- @proof spread:closed | 8016 | standard
/-- The locus at which the flip fails on every neighbourhood is closed.
Its intersection with the generic scheme gives all the generic failures. -/
theorem failureClosed (a : Modification X W) (K B : Divisor X) :
    IsClosed {w : W.S | FailsAt a K B w} := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_forall_mem_open.mpr fun w hw => ?_
  change ¬ ∀ V : W.S.Opens, w ∈ V → ¬FlipOn a K B V at hw
  push Not at hw
  obtain ⟨V, hw, hV⟩ := hw
  exact ⟨V, fun _ hx h => h V hx hV, V.isOpen, hw⟩

include alg in
-- @supports spread:main
-- @proof spread:glue | 8290 | hard
/-- Local small ample models glue over the flip locus. If there are
no failures on the generic scheme, the glued model works over a nonempty
open of the base. -/
theorem glueOverOpen (a : Modification X W) (S : Prime X) (K B : Divisor X)
    (h : NegativeFloor a K S B) (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hd : DenseRange f) (he : GenericFailures a K (S.divisor+B) f = ∅) :
    ∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ FlipOn a K (S.divisor+B) (f ⁻¹ᵁ V) := by
  let Z := {w : W.S | FailsAt a K (S.divisor+B) w}
  obtain ⟨V,hn,hdis⟩ := shrinkOffClosed f Z (failureClosed a K _) (by
    intro y hy hfy
    have h' : y ∈ GenericFailures a K (S.divisor+B) f := ⟨hfy,hy⟩
    rw [he] at h'
    exact h')
  have hv : ((f ⁻¹ᵁ V) : Set W.S).Nonempty := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨w,hw⟩ := hd.exists_mem_open V.isOpen ⟨x,hx⟩
    exact ⟨w,hw⟩
  exact ⟨V,hn,Session3.Glue.on_open a K S B h _ hv
    (fun x hx hfail => Set.disjoint_left.mp hdis hfail hx)⟩

include alg in
-- @supports spread:main
-- @proof spread:smallDimension | 8015 | hard
/-- In relative dimension at most two a small birational contraction
cannot change anything over the generic point of the base. -/
theorem smallDimension (a : Modification X W) (hx : IsNormal X.S) (hs : Small a)
    (hc : Contraction a.f) (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hd : DenseRange f) (h : topologicalKrullDim X.S ≤ topologicalKrullDim U.S + 2) :
    ∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ IsIso (a.f ∣_ (f ⁻¹ᵁ V)) := by
  exact smallDimensionProof a hx hs hc f hf h

/-- The induction input for larger smooth bases in fixed total dimension. -/
def LargerBases (k : Type u) [Field k] (n b : ℕ) : Prop :=
  ∀ (X W U : Variety k) (a : Modification X W) (S : Prime X) (K B : Divisor X),
    topologicalKrullDim X.S = n → (b : WithBot ℕ∞) < topologicalKrullDim U.S →
    Regular U → NegativeFloor a K S B → ∀ f : W.S ⟶ U.S,
    f ≫ U.toSpec = W.toSpec → DenseRange f →
    ∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ FlipOn a K (S.divisor+B) (f ⁻¹ᵁ V)

include alg ch in
-- @supports spread:main
-- @proof spread:finiteFailures | 8018 | research
/-- The induction hypothesis on bases of larger dimension forces the
generic failure locus to be a finite set of closed points of that generic
scheme. A positive-dimensional component would dominate an extra affine line. -/
theorem finiteFailures (hp : p.Prime) (hd : InRange p X)
    (a : Modification X W) (S : Prime X) (K B : Divisor X) (h : NegativeFloor a K S B)
    (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec) (hs : Regular U) (hdom : DenseRange f)
    (n b : ℕ) (hn : topologicalKrullDim X.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b) :
    (GenericFailures a K (S.divisor+B) f).Finite ∧
      ∀ x ∈ GenericFailures a K (S.divisor+B) f,
        ∀ y ∈ closure ({x} : Set W.S), f y = genericPoint U.S → y = x := by
  let Z := {w : W.S | FailsAt a K (S.divisor+B) w}
  have hclosed (x : W.S) (hx : x ∈ Z) (hx' : f x = genericPoint U.S)
      (y : W.S) (hxy : x ⤳ y) (hy : f y = genericPoint U.S) : y = x := by
    by_contra hne
    obtain ⟨O,ho,hyO,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (f y))
    obtain ⟨V,hv,hyV,hsV⟩ := exists_isAffineOpen_mem_and_subset
      (show y ∈ f ⁻¹ᵁ O from hyO)
    let t : V.toScheme := ⟨x,hxy.mem_open V.isOpen hyV⟩
    let u : V.toScheme := ⟨y,hyV⟩
    let W' := Session3.Open.openPart W V ⟨x,t.property⟩
    have hv' : IsAffine W'.S := hv
    have ht : t ⤳ u := (subtype_specializes_iff t u).mpr hxy
    obtain ⟨T,g,hg,hg',hr,htdim⟩ := Session3.ExtraBase.extra (W := W') hs O ho hv'
      (V.ι ≫ f) (by rw [Category.assoc,hf]) (by rintro _ ⟨z,rfl⟩; exact hsV z.property)
      t u ht (fun he => hne (congrArg Subtype.val he)) hy
    obtain ⟨hpre,c,L,G,P,hc,hfail⟩ := Session3.Open.restrict_failure a K S B h V t hx
    let X' := Session3.Open.openPart X _ hpre
    have hdX : topologicalKrullDim X'.S = n := (Session3.ExtraBase.dimension X _ hpre).trans hn
    have hdT : (b : WithBot ℕ∞) < topologicalKrullDim T.S := by
      rw [htdim,hb]
      exact_mod_cast (Nat.lt_succ_self b)
    have hdom' : DenseRange g := by
      intro z
      exact closure_mono (show {genericPoint T.S} ⊆ Set.range g from Set.singleton_subset_iff.mpr ⟨t,hg'⟩)
        (specializes_iff_mem_closure.mp (genericPoint_specializes z))
    obtain ⟨A,⟨z,hz⟩,ha⟩ := hi X' W' T c P L G hdX hdT hr hc g hg hdom'
    apply hfail _ _ ha
    change g t ∈ A
    rw [hg']
    exact (genericPoint_specializes z).mem_open A.isOpen hz
  exact ⟨Session3.ExtraBase.finite f Z (failureClosed a K _) hclosed,
    fun x hx y hxy hy => hclosed x hx.2 hx.1 y (specializes_iff_mem_closure.mpr hxy) hy⟩

/-! ### Horizontal places, shrinking and restriction -/

-- @supports spread:2 spread:3 spread:5
-- @proof spread:removeVertical | 8057 | standard
/-- A fixed finite list of vertical primes can all be removed by
one shrinking without imposing a common open for an infinite sequence. -/
theorem removeVertical (f : X.S ⟶ U.S) (F : Finset (Prime X))
    (hv : ∀ P ∈ F, f P.val ≠ genericPoint U.S) :
    ∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧
      ∀ P ∈ F, Disjoint P.locus (f ⁻¹' (V : Set U.S)) := by
  let Z (P : Prime X) := closure ({f P.val} : Set U.S)
  have h : IsOpen (⋂ P ∈ F, (Z P)ᶜ) :=
    isOpen_biInter_finset fun _ _ => isClosed_closure.isOpen_compl
  refine ⟨⟨_, h⟩, ⟨genericPoint U.S, Set.mem_iInter₂.mpr fun P hP hp => ?_⟩,
    fun P hP => Set.disjoint_left.mpr fun x hx hfx => ?_⟩
  · exact hv P hP ((specializes_iff_mem_closure.mpr hp).antisymm
      ((genericPoint_spec U.S).specializes trivial)).eq
  · have hmem : f x ∈ ⋂ Q ∈ F, (Z Q)ᶜ := hfx
    exact Set.mem_iInter₂.mp hmem P hP
      ((specializes_iff_mem_closure.mpr hx).map f.continuous).mem_closure

include alg in
-- @supports spread:2 spread:3
-- @proof spread:extendClass | 8086 | hard
/-- A rational Cartier divisor on an open of a rationally factorial
variety extends as a rational Cartier divisor on the original variety. -/
theorem extendClass (hx : IsNormal X.S) (hf : QFactorial X)
    (i : Y.S ⟶ X.S) (hi : IsOpenImmersion i) (hk : i ≫ X.toSpec = Y.toSpec)
    (D : Divisor Y) (hd : QCartier D) :
    ∃ G : Divisor X, QCartier G ∧ ProperRestriction i G D := by
  exact extendOpenDivisor hf i D hd

include alg in
-- @supports spread:3
-- @proof spread:rankChange | 8196 | research
/-- Replacing a regular model by a dominating regular model increases
the relative numerical rank exactly by the number of exceptional primes. -/
theorem rankChange (a : Modification Y X) (hx : Regular X) (hy : Regular Y)
    (π : X.S ⟶ W.S) (hπ : ProjectiveOver π)
    (c : CartierCoordinates π) (d : CartierCoordinates (a.f ≫ π))
    {r : ℕ} (E : Fin r → Prime Y) (he : Enumerates a E) : d.rank = c.rank + r := by
  exact rankChangeProof a hx hy π hπ c d E he

include alg in
-- @supports spread:vertical spread:3
-- @proof spread:verticalPrime | 8230 | research
/-- For constant fibre dimension and irreducible fibres over a regular
base, a vertical prime is the entire support of the pullback of a base
prime, with a single positive multiplicity. -/
theorem verticalPrime (hx : IsNormal X.S) (hu : Regular U) (f : X.S ⟶ U.S)
    (hf : f ≫ U.toSpec = X.toSpec) (hd : DenseRange f) (e : ℕ)
    (h : ∀ y : U.S, IsIrreducible (f ⁻¹' {y}) ∧ topologicalKrullDim (f ⁻¹' {y}) = e)
    (P : Prime X) (hv : f P.val ≠ genericPoint U.S) :
    ∃ (Q : Prime U) (m : ℕ), f P.val = Q.val ∧ 0 < m ∧
      ProperRestriction f Q.divisor (m • P.divisor) := by
  exact verticalPrimeProof hx hu f hf hd e h P hv

include alg in
-- @supports spread:3
-- @proof spread:move | 8248 | hard
/-- A finite system with no horizontal fixed prime can be made free of
all fixed prime components by subtracting the minimum at each vertical
prime. This preserves its relative numerical class. -/
theorem removeFixed (π : X.S ⟶ W.S) (hπ : ProjectiveOver π) (f : W.S ⟶ U.S)
    (hx : IsNormal X.S) (hf : QFactorial X)
    (hz : ∀ P : Prime X, (π ≫ f) P.val ≠ genericPoint U.S → NumEq π P.divisor 0)
    (D : Divisor X) (hd : IntegralDiv D) (F : Finset X.F) (he : F.Nonempty)
    (hn : 0 ∉ F) (hh : ∀ P : Prime X, (π ≫ f) P.val = genericPoint U.S →
      IsLeast {z : ℝ | ∃ t ∈ F, z = D P + ord P t} 0) :
    ∃ G : Divisor X, IntegralDiv G ∧ NumEq π D G ∧
      ∀ P : Prime X, IsLeast {z : ℝ | ∃ t ∈ F, z = G P + ord P t} 0 := by
  choose t ht hmin using fun P : Prime X =>
    Finset.exists_min_image F (fun g => D P + (ord P g : ℝ)) he
  let m (P : Prime X) := D P + (ord P (t P) : ℝ)
  have hs : (Function.support m).Finite := by
    apply (D.support.finite_toSet.union (F.finite_toSet.biUnion
      fun g _ => finiteOrderSupport (X := X) g)).subset
    intro P hp
    by_contra h
    have hD : D P = 0 := Finsupp.notMem_support_iff.mp (fun h' => h (.inl h'))
    have hO : ord P (t P) = 0 := by
      by_contra h'
      exact h (.inr (Set.mem_biUnion (ht P) h'))
    exact hp (by simp [m, hD, hO])
  let H : Divisor X := Finsupp.ofSupportFinite m hs
  have hH (P : Prime X) : H P = m P := rfl
  have least (P : Prime X) :
      IsLeast {z : ℝ | ∃ t ∈ F, z = D P + ord P t} (H P) := by
    refine ⟨⟨t P, ht P, rfl⟩, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact hmin P g hg
  refine ⟨D - H, ?_, ?_, ?_⟩
  · intro P
    exact ⟨- ord P (t P), by simp [hH, m]⟩
  · rw [NumEq, sub_sub_cancel]
    refine ⟨realCartierOfFactorial hf _, fun C hv => ?_⟩
    have hsum : H = ∑ P ∈ H.support, H P • P.divisor := by
      simp only [Prime.divisor, Finsupp.smul_single, smul_eq_mul, mul_one]
      exact H.sum_single.symm
    conv_lhs => rw [hsum]
    rw [BCHM.Session1.degree_sum hx C _ _ (fun _ => realCartierOfFactorial hf _)]
    apply Finset.sum_eq_zero
    intro P hP
    have h0 := (hz P (fun e =>
      Finsupp.mem_support_iff.mp hP ((least P).unique (hh P e)))).2 C hv
    rw [sub_zero] at h0
    rw [BCHM.Session1.degree_smul hx C (realCartierOfFactorial hf _), h0, mul_zero]
  · intro P
    refine ⟨⟨t P, ht P, by simp [hH, m]⟩, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    rw [Finsupp.sub_apply, sub_add_eq_add_sub]
    exact sub_nonneg.mpr ((least P).2 ⟨g, hg, rfl⟩)

include alg in
-- @supports spread:3
-- @proof spread:smallIso | 8275 | hard
/-- A small projective birational morphism between normal varieties
to a rationally factorial target is an isomorphism. -/
theorem smallIso (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hs : Small a) (hf : QFactorial X) : IsIso a.f := by
  exact smallOverFactorial a hx hy hs hf

namespace OpenSteps
variable {f : W.S ⟶ U.S} (D : OpenSteps f)

-- @supports spread:3
-- @proof spread:commonOpen | 8052 | standard
/-- Any fixed finite prefix of the shrinking program is defined over
one common nonempty open of the smooth base. -/
theorem commonOpen (N : ℕ) :
    ∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧
      ∀ i ≤ N, f ⁻¹' (V : Set U.S) ⊆ Set.range (D.S i).j := by
  choose V hV using D.openBase
  have h : IsOpen (⋂ i ∈ Finset.range (N+1), (V i : Set U.S)) :=
    isOpen_biInter_finset fun i _ => (V i).isOpen
  refine ⟨⟨_, h⟩, ⟨genericPoint U.S, Set.mem_iInter₂.mpr fun i _ => ?_⟩,
    fun i hi x hx => ?_⟩
  · let y := genericPoint (D.S i).B.S
    have hy : (D.S i).j y ∈ Set.range (D.S i).j := Set.mem_range_self _
    rw [hV i] at hy
    exact ((genericPoint_spec U.S).specializes
      (Set.mem_univ (f ((D.S i).j y)))).mem_open (V i).isOpen hy
  · rw [hV i]
    exact Set.mem_iInter₂.mp (show f x ∈ ⋂ j ∈ Finset.range (N+1), (V j : Set U.S)
      from hx) i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

include alg ch in
-- @supports spread:3
-- @proof spread:smallTail | 8179 | hard
/-- After finitely many losses, every retained birational step on a
shrinking sequence is small. -/
theorem smallTail (hp : p.Prime) (hd : InRange p (D.S 0).stage.X) :
    ∀ᶠ i in atTop, Small (D.w i).f := by
  let c := fun i => (numericalLattice (D.S i).stage.π (D.S i).stage.proj
    (D.S i).stage.pair.1.2.1.1).some
  let d := fun i => (numericalLattice (D.R i).π (D.R i).proj (D.R i).pair.1.2.1.1).some
  let r := fun i => (c i).rank
  have hle (i) := Shrinking.rank_shrink (D.R i) (D.shrink i) (d i) (c (i+1))
  have hw (i) := Shrinking.rank_wall (D.w i) (c i) (d i)
  have hmono : Antitone r := antitone_nat_of_succ_le fun i => (hle i).trans (hw i).1
  obtain ⟨j,hj⟩ := Nat.sInf_mem (Set.range_nonempty r)
  refine eventually_atTop.2 ⟨j, fun i hi => ?_⟩
  by_contra hn
  have hlt : r (i+1) < r j := ((hle i).trans_lt ((hw i).2 hn)).trans_le (hmono hi)
  rw [hj] at hlt
  exact (not_lt_of_ge (Nat.sInf_le (s := Set.range r) (Set.mem_range_self (i+1)))) hlt

open Session3.Strata in
include alg ch in
-- @supports spread:3
-- @proof spread:horizontalStrata | 8185 | research
/-- Eventually every generic point of a horizontal stratum avoids the
changing locus, by discrepancy comparison and finite loss of strata. -/
theorem horizontalStrata (hp : p.Prime) (hd : InRange p (D.S 0).stage.X)
    (hf : f ≫ U.toSpec = W.toSpec) (hr : Regular U) (hdom : DenseRange f) :
    ∀ᶠ i in atTop, ∀ x, D.horizontal i x →
      Stratum (D.S i).stage.B (closure {x}) → IsoAt (D.w i).f.f ((D.w i).f.f x) := by
  have hdim (i : ℕ) : topologicalKrullDim (D.R i).X.S =
      topologicalKrullDim (D.S i).stage.X.S :=
    (Session4.dimensionOfModification (D.w i).g).trans
      (Session4.dimensionOfModification (D.w i).f).symm
  have hrange (i : ℕ) : InRange p (D.S i).stage.X := by
    induction i with
    | zero => exact hd
    | succ i ih =>
      obtain ⟨_,j,_,_,hj,_⟩ := D.shrink i
      exact ⟨ih.1,j.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans_lt
        ((hdim i).trans_lt ih.2)⟩
  let P (i : ℕ) := Points (D.S i).stage.B
  let n (i : ℕ) := Fintype.card (Points (D.S i).stage.B)
  have hstep (i : ℕ) : ∃ e : P (i+1) ↪ P i, ∀ y,
      IsoAt (D.w i).f.f ((D.w i).f.f (e y).val) := by
    let w := D.w i
    have ht : InRange p (D.R i).X := ⟨hd.1,(hdim i).trans_lt (hrange i).2⟩
    obtain ⟨e,he⟩ := injection w (generic_target hp (hrange i) ht w (D.pos i))
    obtain ⟨_,j,_,_,hj,_,_,_,hb,_⟩ := D.shrink i
    let g : P (i+1) ↪ Points (D.R i).B :=
      ⟨fun y => ⟨j y.val, open_transfer j hb y.val y.property⟩,
        fun _ _ h => Subtype.ext (j.isOpenEmbedding.injective (congrArg Subtype.val h))⟩
    exact ⟨g.trans e,fun y => he (g y)⟩
  choose e he using hstep
  obtain ⟨m,hm⟩ := Nat.sInf_mem (Set.range_nonempty n)
  have hmono : Antitone n := antitone_nat_of_succ_le fun i =>
    Fintype.card_le_of_injective (e i) (e i).injective
  refine eventually_atTop.2 ⟨m,fun i hi x _ hx => ?_⟩
  have heq : n (i+1) = n i := le_antisymm (hmono (Nat.le_succ _))
    ((hmono hi).trans (hm.trans_le (Nat.sInf_le (s := Set.range n) (Set.mem_range_self _))))
  obtain ⟨y,hy⟩ := ((Fintype.bijective_iff_injective_and_card (e i)).mpr
    ⟨(e i).injective,heq⟩).2 ⟨x,hx⟩
  simpa only [hy] using he i y

include alg ch in
/-- Base case of induction on the dimension of a horizontal stratum. -/
theorem avoidsSmallStrata (hp : p.Prime) (hd : InRange p (D.S 0).stage.X)
    (hf : f ≫ U.toSpec = W.toSpec) (hr : Regular U) (hdom : DenseRange f)
    (s : ℕ) (hs : (s : WithBot ℕ∞) ≤ topologicalKrullDim U.S) :
    ∀ᶠ i in atTop, ¬ D.touches i s := by
  filter_upwards [D.horizontalStrata hp hd hf hr hdom] with i hi
  rintro ⟨x,Z,hx,hz,h,hdim,hn⟩
  let S := D.S i
  have he : (S.stage.π ≫ S.j ≫ f) ≫ U.toSpec = S.stage.X.toSpec := by
    rw [Category.assoc,Category.assoc,hf,S.overK,S.stage.proj.2]
  exact hn (hi x hx (Session3.Strata.horizontal_point (S.stage.π ≫ S.j ≫ f) he x hx Z hz h
    (hdim.trans_le hs)))

include alg ch in
theorem low_relative (hp : p.Prime) (hd : InRange p (D.S 0).stage.X)
    (hf : f ≫ U.toSpec = W.toSpec)
    (h : topologicalKrullDim (D.S 0).stage.X.S ≤ topologicalKrullDim U.S + 2)
    (s : ℕ) : ∀ᶠ i in atTop, ¬ D.touches i s := by
  filter_upwards [D.smallTail hp hd] with i hi
  rintro ⟨x,Z,hx,_,_,_,hn⟩
  let w := D.w i
  let g := w.q ≫ (D.S i).j ≫ f
  have hg : g ≫ U.toSpec = w.Z.toSpec := by
    unfold g
    rw [Category.assoc,Category.assoc,hf,(D.S i).overK,w.proj.2]
  have hdim : topologicalKrullDim w.Z.S ≤ topologicalKrullDim U.S + 2 := by
    rw [← Session4.dimensionOfModification w.f]
    exact (D.dimension_le i).trans h
  have he : g (w.f.f x) = genericPoint U.S := by
    change (w.f.f ≫ w.q ≫ (D.S i).j ≫ f) x = _
    rw [← Category.assoc,w.left]
    exact hx
  exact hn (smallIsoAt w.f (D.S i).stage.pair.1.2.1.1 w.cf.2.1 hi _
    (.inl (horizontal_coheight g hg hdim _ he)))

/-- On a recurrent stratum the generic points correspond under every
wall, including the open restriction, and their images in W agree. -/
def follows (i : ℕ) (x : (D.S i).stage.X.S) (y : (D.S (i+1)).stage.X.S) : Prop :=
  IsoAt (D.w i).f.f ((D.w i).f.f x) ∧
    ∃ j : (D.S (i+1)).stage.X.S ⟶ (D.R i).X.S, IsOpenImmersion j ∧
      ProperRestriction j (D.R i).B (D.S (i+1)).stage.B ∧
      (D.w i).f.f x = (D.w i).g.f (j y) ∧ IsoAt (D.w i).g.f ((D.w i).g.f (j y)) ∧
      (D.S i).j ((D.S i).stage.π x) =
        (D.S (i+1)).j ((D.S (i+1)).stage.π y)

open Session3.Strata in
include alg ch in
theorem recurrent (hp : p.Prime) (hd : InRange p (D.S 0).stage.X)
    (s : ℕ) (h : ∃ᶠ i in atTop, D.touches i s) :
    ∃ z : ∀ i, (D.S i).stage.X.S, (∀ i, Stratum (D.S i).stage.B (closure {z i})) ∧
      (∀ i, D.follows i (z i) (z (i+1))) ∧ (∀ i, D.horizontal i (z i)) ∧
      ∃ᶠ i in atTop, topologicalKrullDim (closure {z i}) = s ∧
        ∃ x, D.horizontal i x ∧ z i ⤳ x ∧ ¬IsoAt (D.w i).f.f ((D.w i).f.f x) := by
  let A (i : ℕ) := Points (D.S i).stage.B
  have hstep (i : ℕ) : ∃ e : A (i+1) ↪ A i, ∀ y, D.follows i (e y).val y.val := by
    let w := D.w i
    have hi : InRange p (D.S i).stage.X := ⟨hd.1,(D.dimension_le i).trans_lt hd.2⟩
    have ht : InRange p (D.R i).X := ⟨hd.1,((Session4.dimensionOfModification w.g).trans
      (Session4.dimensionOfModification w.f).symm).trans_lt hi.2⟩
    obtain ⟨e,he⟩ := correspondence w (generic_target hp hi ht w (D.pos i))
    obtain ⟨u,j,_,hu,hj,heq,_,_,hb,_⟩ := D.shrink i
    let g : A (i+1) ↪ Points (D.R i).B :=
      ⟨fun y => ⟨j y.val,open_transfer j hb y.val y.property⟩,
        fun _ _ h => Subtype.ext (j.isOpenEmbedding.injective (congrArg Subtype.val h))⟩
    refine ⟨g.trans e,fun y => ?_⟩
    obtain ⟨hl,hr,hxy⟩ := he (g y)
    refine ⟨hl,j,hj,hb,hxy,hr,?_⟩
    change (D.S i).j ((D.S i).stage.π (e (g y)).val) = _
    rw [← w.left,Scheme.Hom.comp_apply,hxy]
    change (D.S i).j ((w.g.f ≫ w.q) (j y.val)) = _
    rw [w.right]
    change (D.S i).j ((j ≫ (D.R i).π) y.val) = _
    rw [heq,Scheme.Hom.comp_apply]
    change (u ≫ (D.S i).j) ((D.S (i+1)).stage.π y.val) = _
    rw [hu]
  choose e he using hstep
  let B (i : ℕ) (z : A i) := topologicalKrullDim (closure {z.val}) = s ∧
    ∃ x, D.horizontal i x ∧ z.val ⤳ x ∧ ¬IsoAt (D.w i).f.f ((D.w i).f.f x)
  have hb : ∃ᶠ i in atTop, ∃ z, B i z := by
    refine h.mono fun i hi => ?_
    obtain ⟨x,Z,hx,hz,hst,hdim,hn⟩ := hi
    have hst' := hst
    obtain ⟨_,_,_,hir,hsub,hmax⟩ := hst
    have hc : closure {hir.genericPoint} = Z := hir.genericPoint_closure_eq.trans
      (Set.Subset.antisymm (hmax _ hir.closure (fun P hp =>
        closure_minimal (hsub P hp) isClosed_closure) subset_closure) subset_closure)
    exact ⟨⟨hir.genericPoint,by rw [hc]; exact hst'⟩,by change topologicalKrullDim (closure {hir.genericPoint}) = _; rw [hc,hdim],x,hx,
      specializes_iff_mem_closure.mpr (hc.symm ▸ hz),hn⟩
  obtain ⟨z,hz,hf⟩ := compatible e B hb
  have hfollow (i) := show D.follows i (z i).val (z (i+1)).val by
    simpa only [hz] using he i (z (i+1))
  let r (i) := f ((D.S i).j ((D.S i).stage.π (z i).val))
  have hconst (i : ℕ) : r i = r 0 := by
    induction i with
    | zero => exact rfl
    | succ i ih =>
      obtain ⟨_,_,_,_,_,_,he⟩ := hfollow i
      exact (congrArg f he.symm).trans ih
  refine ⟨fun i => (z i).val,fun i => (z i).property,hfollow,fun i => ?_,hf⟩
  obtain ⟨j,_,x,hx,hzx,_⟩ := hf.exists
  unfold horizontal at hx
  have hg : r j ⤳ genericPoint U.S := hx ▸ hzx.map
    (f.continuous.comp ((D.S j).j.continuous.comp (D.S j).stage.π.continuous))
  exact ((hconst i).trans (hconst j).symm).trans (hg.antisymm (genericPoint_specializes _)).eq

-- Inside the induction use OpenSteps.stratum_of_through.
-- The unrestricted stratumInduction is in Session3.FloorConclusions.
include alg in
-- @supports spread:3
-- @proof spread:meetsFloor | 8280 | hard
/-- A changing fibre over the generic scheme of a floor-negative wall
lies in a horizontal unit stratum. -/
theorem meetsFloor (i : ℕ) (h : (D.w i).FloorNegative)
    (hc : ∃ x, D.horizontal i x ∧ ¬IsoAt (D.w i).f.f ((D.w i).f.f x)) :
    ∃ s : ℕ, D.touches i s ∧ (s : WithBot ℕ∞) < topologicalKrullDim (D.S i).stage.X.S := by
  obtain ⟨P,hp,ha⟩ := h
  obtain ⟨x,hx,hn⟩ := hc
  have hxP : x ∈ P.locus := by
    by_contra hh
    exact hn (isoOutsideNegativePrime (D.w i).cf (D.S i).stage.pair.1.2.1.1 P ha x hh)
  obtain ⟨s,hs,ht⟩ := primeDimension P
  exact ⟨s,⟨x,P.locus,hx,hxP,unitPrimeStratum _ P hp,hs,hn⟩,ht⟩

end OpenSteps


/-! ### Constants, characters and localization -/

-- The constant extension theorem is in BCHM.Session3.RankDescent.
-- Its fibre ampleness argument is independent of the induction on strata.

include alg in
-- @supports spread:main
-- @proof spread:descendFactorial | 8393 | research
/-- Rational factoriality descends under algebraically closed constant
extension by descent of invertibility for a divisorial multiple. -/
theorem descendFactorial (hx : IsNormal X.S)
    (K : Type u) [Field K] [IsAlgClosed K] (e : k →+* K)
    (X' : Variety K) (i : X'.S ⟶ X.S)
    (hi : IsPullback i X'.toSpec X.toSpec (Spec.map (CommRingCat.ofHom e)))
    (hf : QFactorial X') : QFactorial X := by
  exact Session3.FactorialDescent.descend hx e i hi hf

-- @supports spread:4 spread:main
-- @proof spread:conjugates | 8430 | hard
/-- A vector with entries independent over the fixed field has
conjugates spanning the whole coordinate space. Equivalently no nonzero
linear functional vanishes on all conjugates. -/
theorem conjugateSpan (K : Type u) [Field K] (F : Subfield K)
    (G : Subgroup (K ≃+* K)) (hfix : ∀ x : K, x ∈ F ↔ ∀ σ ∈ G, σ x = x)
    {r : ℕ} (a : Fin r → K)
    (hi : ∀ b : Fin r → F, ∑ i, (b i).val * a i = 0 → ∀ i, b i = 0)
    (c : Fin r → K) (hc : ∀ σ ∈ G, ∑ i, c i * σ (a i) = 0) : ∀ i, c i = 0 := by
  -- Eliminate one coefficient by normalizing it, then subtract each conjugate
  -- of the normalized relation. The difference has smaller support.
  suffices aux : ∀ s : Finset (Fin r), ∀ d : Fin r → K,
      (∀ i, i ∉ s → d i = 0) →
      (∀ σ ∈ G, ∑ i, d i * σ (a i) = 0) → ∀ i, d i = 0 from
    aux Finset.univ c (by simp) hc
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun d hz _ i => hz i (by simp)
  | @insert j s hj ih =>
    intro d hz hd
    by_cases hj0 : d j = 0
    · apply ih d _ hd
      intro i hi
      by_cases e : i = j
      · exact e.symm ▸ hj0
      · exact hz i (by simp [hi, e])
    let v (i : Fin r) := d i / d j
    have hv (σ : K ≃+* K) (hσ : σ ∈ G) : ∑ i, v i * σ (a i) = 0 := by
      simp only [v, div_mul_eq_mul_div, ← Finset.sum_div, hd σ hσ, zero_div]
    have hfixed (i : Fin r) : v i ∈ F := by
      refine (hfix _).mpr fun σ hσ => sub_eq_zero.mp ?_
      apply ih (fun p => σ (v p) - v p) _ _ i
      · intro l hl
        by_cases e : l = j
        · simp [e, v, hj0]
        · simp [v, hz l (by simp [e, hl])]
      · intro τ hτ
        have he := congrArg σ (hv (σ⁻¹ * τ) (G.mul_mem (G.inv_mem hσ) hτ))
        have hs (t : K) : σ ((σ⁻¹ * τ) t) = τ t := by
          change σ (σ.symm (τ t)) = τ t
          exact σ.apply_symm_apply _
        simp only [map_sum, map_mul, map_zero, hs] at he
        simp only [sub_mul, Finset.sum_sub_distrib, he, hv τ hτ, sub_zero]
    have hzero := hi (fun i => ⟨v i, hfixed i⟩) (hv 1 G.one_mem) j
    have : v j = 0 := congrArg Subtype.val hzero
    simp [v, hj0] at this

private theorem clearDenominators {K : Type u} [Field K] (R : Subring K) {s : K}
    (hs : s ∈ R) {E : Set K} (h : ∀ g ∈ E, ∃ n : ℕ, s^n*g ∈ R)
    {x : K} (hx : x ∈ Subring.closure E) : ∃ n : ℕ, s^n*x ∈ R := by
  induction hx using Subring.closure_induction with
  | mem y hy => exact h y hy
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨0, by simp⟩
  | neg y _ hy =>
    obtain ⟨m, hm⟩ := hy
    exact ⟨m, by rw [mul_neg]; exact R.neg_mem hm⟩
  | add y z _ _ hy hz =>
    obtain ⟨m, hm⟩ := hy
    obtain ⟨n, hn⟩ := hz
    refine ⟨m+n, ?_⟩
    rw [pow_add, mul_add, mul_assoc _ _ z, mul_right_comm (s^m) (s^n) y]
    exact R.add_mem (R.mul_mem hm (R.pow_mem hs _)) (R.mul_mem (R.pow_mem hs _) hn)
  | mul y z _ _ hy hz =>
    obtain ⟨m, hm⟩ := hy
    obtain ⟨n, hn⟩ := hz
    refine ⟨m+n, ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    exact R.mul_mem hm hn

omit alg in
/-- Each generator on the principal open has a numerator in the given ring. -/
theorem localNumerators (C : Set T.F) (s : C) (hc : FiniteType T (Invert C s.val)) :
    ∃ E : Finset T.F, (E : Set T.F) ⊆ C ∧
      ∀ R : Subring T.F, Set.range (scalar T) ⊆ R → s.val ∈ R → (E : Set T.F) ⊆ R →
        ∀ x ∈ C, ∃ n : ℕ, s.val^n*x ∈ R := by
  obtain ⟨G, hg⟩ := hc
  have hG (g : G) : ∃ n : ℕ, s.val^n*g.val ∈ C := by
    change g.val ∈ Invert C s.val
    rw [hg]
    exact Subring.subset_closure (.inr g.property)
  choose n hn using hG
  let num (g : G) := s.val ^ n g * g.val
  refine ⟨Finset.univ.image num, ?_, ?_⟩
  · intro x hx
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
    exact hn g
  intro R hr hs he x hx
  have hx' : x ∈ Invert C s.val := ⟨0, by simpa using hx⟩
  rw [hg] at hx'
  refine clearDenominators R hs ?_ hx'
  rintro g (hg' | hg')
  · exact ⟨0, by simpa using hr hg'⟩
  · let t : G := ⟨g, hg'⟩
    exact ⟨n t, he (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)⟩

-- @supports spread:4 spread:badPrime
-- @proof spread:finiteOpenCover | 8404 | hard
/-- Finite type of a subalgebra can be checked on a finite principal
cover. The functions generating the unit ideal are listed explicitly. -/
theorem finiteOpenCover (C : Subring T.F) (h : Set.range (scalar T) ⊆ (C : Set T.F))
    {r : ℕ} (f b : Fin r → C) (he : ∑ i, b i * f i = 1)
    (hz : ∀ i, f i ≠ 0) (hc : ∀ i, FiniteType T (Invert C (f i).val)) :
    FiniteType T C := by
  choose E hE hloc using fun i => localNumerators (C : Set T.F) (f i) (hc i)
  let G := Finset.univ.biUnion fun i => insert (f i).val (insert (b i).val (E i))
  let R := Subring.closure (Set.range (scalar T) ∪ (G : Set T.F))
  have hg (i : Fin r) : (↑(insert (f i).val (insert (b i).val (E i))) : Set T.F) ⊆ R :=
    fun _ hx => Subring.subset_closure (.inr
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩))
  let u (i : Fin r) : R := ⟨(f i).val, hg i (Finset.mem_insert_self ..)⟩
  let v (i : Fin r) : R := ⟨(b i).val,
    hg i (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))⟩
  have huv : ∑ i, v i * u i = 1 := by
    apply Subtype.ext
    have he' := congrArg C.subtype he
    change R.subtype (∑ i, v i * u i) = R.subtype 1
    simp only [map_sum, map_mul, map_one] at he' ⊢
    exact he'
  refine ⟨G, Set.Subset.antisymm ?_ (show R ≤ C from Subring.closure_le.mpr ?_)⟩
  · intro x hx
    -- The ideal of denominators contains a power of every cover element.
    let I : Ideal R := {
      carrier := {d : R | d.val*x ∈ R}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change (a.val + b.val)*x ∈ R
        rw [add_mul]
        exact R.add_mem ha hb
      smul_mem' := fun a b hb => by
        change a.val * b.val * x ∈ R
        rw [mul_assoc]
        exact R.mul_mem a.property hb }
    have hu (i : Fin r) : u i ∈ I.radical := by
      obtain ⟨m, hm⟩ := hloc i R (fun _ ha => Subring.subset_closure (.inl ha)) (u i).property
        (fun _ ht => hg i (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))) x hx
      exact ⟨m, hm⟩
    have h1 : (1 : R) ∈ I.radical := by
      rw [← huv]
      exact I.radical.sum_mem fun i _ => I.radical.mul_mem_left _ (hu i)
    obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp h1
    rw [one_pow] at hm
    change (1 : T.F)*x ∈ R at hm
    rwa [one_mul] at hm
  · rintro x (hx | hx)
    · exact h hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    simp only [Finset.mem_insert] at hi
    rcases hi with rfl | rfl | hi
    · exact (f i).property
    · exact (b i).property
    · exact hE i hi

/-- Finite generation after inverting the nonzero functions of the
base. The localized scalar field is kept explicit in the generating set. -/
def OverGeneric (A : Subring X.F) (C : Set X.F) : Prop :=
  ∃ E : Finset X.F, C = (Subring.closure (Localized (A : Set X.F) A ∪
    (E : Set X.F)) : Set X.F)

def GenericCharacter (A : Subring X.F) (C : Set X.F) (Ω : Type u) [Field Ω]
    (j : A →+* Ω) (χ : X.F → Ω) : Prop :=
  Function.Injective j ∧ (∀ t : A, χ t = j t) ∧
    (∀ f ∈ C, ∀ g ∈ C, χ (f+g) = χ f + χ g ∧ χ (f*g) = χ f * χ g) ∧
    (∀ f ∈ C, ∃ P : Polynomial A, P ≠ 0 ∧ P.eval₂ j (χ f) = 0) ∧
    ∀ s ∈ C, χ s ≠ 0 → ¬OverGeneric A (Invert C s)

def BaseCoordinates (a : Modification X W) (f : W.S ⟶ U.S) (A : Subring X.F) : Prop :=
  (A : Set X.F) = Set.range fun t : Γ(U.S, ⊤) =>
    a.pull (W.S.germToFunctionField ⊤ (f.appTop t))

open BCHM.Session3.Descent in
include alg in
-- @supports spread:main spread:4
-- @proof spread:genericCharacter | 8413 | research
/-- A localized complement not of finite type over the generic base
field admits a character with algebraic residue and no principal
finite-type neighbourhood, over countable large constants. -/
theorem localizedCharacter [Countable k] (hk : LargeConstants k)
    (a : Modification X W) (hw : IsNormal W.S) (ha : IsAffine W.S)
    (D : Prime W) (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hu : IsAffine U.S) (hd : DenseRange f) (A : Subring X.F)
    (hb : BaseCoordinates a f A) (hn : ¬ OverGeneric A (Localized (Complement a D) A)) :
    ∃ (Ω : Type u) (_ : Field Ω) (j : A →+* Ω) (χ : X.F → Ω),
      GenericCharacter A (Localized (Complement a D) A) Ω j χ := by
  let j := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop ≫
    X.S.germToFunctionField ⊤).hom
  obtain ⟨C,hC,hcharts,_⟩ := complement_charts hw a.pull j (fun t => a.pull_constants t) D
  change (C : Set X.F) = Complement a D at hC
  let g := (coord a.pull).comp f.appTop.hom
  have he : g.range = A := SetLike.coe_injective hb.symm
  have hA : FiniteOver (Set.range j) (A : Set X.F) := by
    rw [← he]
    apply affine_generators (W := U)
    intro t
    change a.pull (W.S.germToFunctionField ⊤
      ((f ≫ U.toSpec).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv t))) = j t
    rw [hf]
    exact a.pull_constants t
  have hle : A ≤ (coord a.pull).range := by
    rw [← he]
    rintro _ ⟨t,rfl⟩
    exact ⟨f.appTop t,rfl⟩
  rw [← hC] at hn ⊢
  obtain ⟨Ω,hΩ,e,χ,hi,hχ,hop,hpoly,hbad⟩ := hcharts.algebraicCharacter hk hle hA hn
  exact ⟨Ω,hΩ,e,χ,hi,hχ,hop,fun t _ => hpoly t,hbad⟩

-- @supports spread:main spread:5
-- @proof spread:residueUnion | 8467 | standard
/-- If each successive local residue extension is algebraic, each
representative from the increasing union still satisfies a polynomial
over the fixed base after reduction. -/
theorem algebraicUnion (A : Subring X.F) (C : ℕ → Set X.F) (v : X.F → ℝ)
    (h : ∀ i, ∀ f ∈ C i, AlgebraicResidue A v f) :
    ∀ f ∈ (⋃ i, C i), AlgebraicResidue A v f := by
  intro f hf
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hf
  exact h i f hi

/-- A failure persisting on the generic scheme with bare floor and
non-finite-type localized complement. -/
structure GenericChart (k : Type u) [Field k] where
  X : Variety k
  W : Variety k
  U : Variety k
  affine : IsAffine W.S
  baseAffine : IsAffine U.S
  smooth : Regular U
  a : Modification X W
  f : W.S ⟶ U.S
  overK : f ≫ U.toSpec = W.toSpec
  dominant : DenseRange f
  K : Divisor X
  S : Prime X
  data : NegativeFloor a K S 0
  slope : ∃ q : ℚ, Slope K S 0 q
  D : Prime W
  image : a.f S.val = D.val
  A : Subring X.F
  coords : BaseCoordinates a f A
  nonfinite : ¬OverGeneric A (Localized (Complement a D) A)
  failure : (GenericFailures a K S.divisor f).Nonempty

end BCHM.Graphs
end
end
