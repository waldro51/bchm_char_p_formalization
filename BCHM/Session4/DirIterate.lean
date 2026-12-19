module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.DirTraceModel
import BCHM.Session4.DirRank
import BCHM.Session3.GStepsSupport
import BCHM.Session4.ExPullback
import BCHM.Session5.MovContractions
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import BCHM.Session2.ResolutionGraph
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import BCHM.DirectedSteps
import Mathlib.Tactic.Abel

/-! Passing back and forth between a normalized stratum and its small
factorialization, retaining the images of all lower strata. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1 Session4 Strata
variable {k : Type u} [Field k] {X W : Variety k} {B K : Divisor X}
    {G L : Divisor W} {Z : Set X.S} {p : ℕ} [InductionBound.{u} p] [CharP k p]

structure NormalizedData (K B : Divisor X) (N : Normalization Z) (J F : Divisor N.T) : Prop where
  pair : Dlt J F
  restrict : Restricts N.map (K+B) (J+F)
  rational : QCartier (F-Fraction F)
  injective : Function.Injective N.map
  strata : ∀ T : Set N.T.S, Stratum F T ↔ Stratum B (N.map '' T) ∧ N.map '' T ⊂ Z
  floor : FloorLocus F = N.map ⁻¹' remaining B Z

variable [IsAlgClosed k] {N : Normalization Z} {a : Modification W N.T}

private theorem descend_trace (hp : p.Prime) (hr : InScope p X) (hf : QFactorial X)
    (hd : Dlt K B) (hz : Stratum B Z) (h : Dlt L G) (ht : TraceData B N a G)
    (hres : Restricts (traceMap N a) (K+B) (L+G)) :
    ∃ J F, NormalizedData K B N J F ∧ PushesTo a G F := by
  have hx := hd.1.2.1.1
  obtain ⟨J,F,hF,hR,_,hpF,_⟩ := descend_adjoint hp a N.normal h hx hres ht.iso
  have he : FloorLocus F = N.map ⁻¹' remaining B Z := by
    rw [pushed_floor a N.normal hpF ht.iso,ht.floor]
    change a.f '' (a.f ⁻¹' (N.map ⁻¹' remaining B Z)) = _
    exact Set.image_preimage_eq _ (Resolution.surjective a)
  refine ⟨J,F,⟨hF,hR,reduced_remaining hp hr hf hd hz N F he,ht.injective,?_,he⟩,hpF⟩
  have := N.finite
  have := N.closed
  have : AlgebraicGeometry.IsFinite N.map := by unfold Normalization.map; infer_instance
  have hu (x : N.T.S) :
      Stratum F (closure {x}) ↔ Stratum B (N.map '' closure {x}) ∧ N.map '' closure {x} ⊂ Z := by
    obtain ⟨w,rfl⟩ := Resolution.surjective a x
    rw [← descend_strata a N.normal hpF ht.iso (fun R hR u v hu he =>
      trace_unit_full hp hr hf hd hz h.1.2.1.1 ht R hR _ _ hu (congrArg N.map he)) w,
      ht.strata,image_closure _ N.map.isClosedMap]
    rfl
  intro T
  constructor
  · intro hT
    obtain ⟨x,rfl⟩ := generic_stratum hT
    exact (hu x).mp hT
  · rintro ⟨hT,hsub⟩
    obtain ⟨x,hx⟩ := generic_stratum hT
    obtain ⟨t,ht',he'⟩ := hx.symm.subset (subset_closure rfl)
    have hT' : T = closure {t} := by
      apply Set.image_injective.mpr ht.injective
      rw [hx,image_closure _ N.map.isClosedMap,he']
    rw [hT'] at hT hsub ⊢
    exact (hu _).mpr ⟨hT,hsub⟩

private theorem small_trace (hp : p.Prime) (hr : InScope p X) (hf : QFactorial X)
    (hd : Dlt K B) (hz : Stratum B Z) (hN : InScope p N.T)
    {J F : Divisor N.T} (h : NormalizedData K B N J F) :
    ∃ (W : Variety k) (a : Modification W N.T) (L G : Divisor W),
      InScope p W ∧ QFactorial W ∧ Dlt L G ∧ TraceData B N a G ∧
      Restricts (traceMap N a) (K+B) (L+G) ∧ ∀ Q, G Q ∈ Set.range F := by
  obtain ⟨W,a,L,G,hs,hfac,hG,hL,hP,hi⟩ := restore_on_stratum hp hr hf hd hz N hN
    h.pair h.rational (fun T hT => ((h.strata T).mp hT).1)
  have hw := hG.1.2.1.1
  have hd' : InScope p W := ⟨hN.1,by rw [dimensionOfModification a]; exact hN.2⟩
  have hpG : PushesTo a G F := by
    intro P Q he
    have hh := NV.pullPush a N.normal hP P Q he
    rw [Finsupp.add_apply,Finsupp.add_apply,hL P Q he] at hh
    exact add_left_cancel hh
  have hs' := small_stratum hp hd' a hs h.pair hfac hG hL hpG hP
  have := N.closed
  have := N.finite
  have : AlgebraicGeometry.IsFinite N.map := by unfold Normalization.map; infer_instance
  refine ⟨W,a,L,G,hd',hfac,hG,⟨h.injective,?_,fun x hx => hi _ (.inl (hs' x hx)),?_⟩,
    compose_restrictions hd.1.2.1.1 N.normal h.restrict
      (restrictsOfPull a N.normal hw h.pair.1.2.1.2.2 hP),
    fun Q => ⟨⟨_,hs Q⟩,(hpG _ _ rfl).symm⟩⟩
  · intro x
    have he := h.strata (closure {a.f x})
    rw [image_closure _ N.map.isClosedMap] at he
    change Stratum G (closure {x}) ↔ Stratum B (closure {N.map (a.f x)}) ∧
      closure {N.map (a.f x)} ⊂ Z
    rw [← he]
    exact ⟨hs' x,fun hh => (stratum_iso a N.normal hs hpG x (hi _ (.inl hh))).mpr hh⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨Q,hQ,hxQ⟩ := Set.mem_iUnion₂.mp hx
      let R : Prime N.T := ⟨_,hs Q⟩
      have hm : a.f x ∈ FloorLocus F := Set.mem_iUnion₂.mpr
        ⟨R,(hpG _ _ rfl).symm.trans hQ,
          ((specializes_iff_mem_closure.mpr hxQ).map a.f.continuous).mem_closure⟩
      exact h.floor.subset hm
    intro hx
    obtain ⟨P,⟨hP',hm⟩,hxP⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨D,hd,_,he,hsup⟩ := cut_support hf hd.1.2.1.1 N P hm
    obtain ⟨H,hH,_,_⟩ := pullbackExists N.normal hw a _ (realOfQ hd)
    have heq : support H = traceMap N a ⁻¹' P.locus := by
      rw [Graphs.pull_support_eq N.normal hw hd he hH,hsup]
      rfl
    obtain ⟨Q,hQ,hxQ⟩ := Set.mem_iUnion₂.mp (heq.symm.subset hxP)
    let R : Prime N.T := ⟨_,hs Q⟩
    have hR : F R = 1 := (in_floor R).mp <| h.floor.symm.subset <|
      Set.mem_iUnion₂.mpr ⟨P,⟨hP',hm⟩,heq.subset
        (Set.mem_iUnion₂.mpr ⟨Q,hQ,subset_closure rfl⟩)⟩
    exact Set.mem_iUnion₂.mpr ⟨Q,(hpG R Q rfl).trans hR,hxQ⟩

end BCHM.Directed
end

/-! One further step down a chain of normalized strata. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Directed
open Session1 Session4 Strata
variable {k : Type u} [Field k] {X W : Variety k} {B K : Divisor X}
    {G L : Divisor W} {Z Y : Set X.S} {p : ℕ} [InductionBound.{u} p] [CharP k p]

private theorem normalized_projective (N : Normalization Z) : ProjectiveOver N.map := by
  have := N.closed
  have := N.finite
  have : AlgebraicGeometry.IsFinite N.map := by unfold Normalization.map; infer_instance
  exact ⟨Resolution.finiteProjective _,by rw [Normalization.map,Category.assoc,N.base,N.a.projective.2]⟩

private theorem normalized_surjective (hx : IsNormal X.S) (hz : Stratum B Z)
    (N : Normalization Z) (x : N.T.S) (hs : SNCAt B (N.map x)) :
    Function.Surjective (N.map.stalkMap x) := by
  have := N.closed
  have hreg := regular_stratum hx N.i (by rw [N.image]; exact hz) (N.a.f x) hs
  have := iso_stalk N.a x (finite_regular_iso N.a N.finite _ hreg)
  rw [Normalization.map,Scheme.Hom.stalkMap_comp]
  exact (ConcreteCategory.bijective_of_isIso (N.a.f.stalkMap x)).2.comp
    (N.i.stalkMap_surjective _)

variable [IsAlgClosed k] {N : Normalization Z} {a : Modification W N.T} {Q : Prime W}

private theorem normalized_injective (hp : p.Prime) (hr : InScope p W) (hf : QFactorial W)
    (hd : Dlt L G) (hQ : G Q = 1) (M : Normalization Q.locus) :
    Function.Injective M.map := by
  have := M.closed
  let D := G-Q.divisor
  have he : Q.divisor+D = G := by unfold D; abel
  have hq : QCartier Q.divisor := by
    apply hf
    intro R
    by_cases h : Q = R
    · exact ⟨1,by simp [Prime.divisor,h]⟩
    exact ⟨0,by simp [Prime.divisor,h]⟩
  let U : PrimeNormalization Q :=
    ⟨M.V,M.T,M.i,M.closed,M.base,M.image,M.a,M.finite,M.normal⟩
  have : UniversallyInjective M.a.f := (unitNormalization hp hr.inRange L D (by rw [he]; exact hd)
    (by simp [D,hQ,Prime.divisor]) hq U).1
  exact M.i.isClosedEmbedding.injective.comp M.a.f.injective

private theorem next_model (hp : p.Prime) (hr : InScope p X) (hf : QFactorial X)
    (hd : Dlt K B) (hz : Stratum B Z) (hw : InScope p W) (hf' : QFactorial W)
    (hg : Dlt L G) (ht : TraceData B N a G)
    (hQ : G Q = 1) (hY : closure {traceMap N a Q.val} = Y)
    (M : Normalization Q.locus) (V : Normalization Y) :
    ∃ b : Modification M.T V.T, M.map ≫ traceMap N a = b.f ≫ V.map := by
  have he : M.map (genericPoint M.T.S) = Q.val := by
    have hcl := normalized_image M
    exact ((specializes_iff_mem_closure.mpr
      (hcl.subset (subset_closure rfl))).antisymm
        (specializes_iff_mem_closure.mpr (hcl.symm.subset (subset_closure rfl)))).eq.symm
  have hst := unit_locus G Q hQ
  have hpN := normalized_projective N
  have hpM := normalized_projective M
  have hp' : ProjectiveOver (M.map ≫ traceMap N a) := by
    refine ⟨IsProjectiveMorphism.comp hpM.1
      (IsProjectiveMorphism.comp a.projective.1 hpN.1),?_⟩
    exact (Category.assoc M.map (a.f ≫ N.map) X.toSpec).trans
      ((congrArg (M.map ≫ ·) ((Category.assoc a.f N.map X.toSpec).trans
        ((congrArg (a.f ≫ ·) hpN.2).trans a.projective.2))).trans hpM.2)
  apply normalized_modification V M.normal _ hp'
    (by rw [Scheme.Hom.comp_apply,he]; exact hY)
  have hsurj (w : W.S) (hs : Stratum G (closure {w})) :
      Function.Surjective ((traceMap N a).stalkMap w) := by
    have := iso_stalk a w (ht.iso _ hs)
    have hsnc := generic_snc hp hr hf hd _ ((ht.strata w).mp hs).1
    rw [traceMap,Scheme.Hom.stalkMap_comp]
    exact (ConcreteCategory.bijective_of_isIso (a.f.stalkMap w)).2.comp
      (normalized_surjective hd.1.2.1.1 hz N _ hsnc)
  rw [Scheme.Hom.stalkMap_comp]
  exact (normalized_surjective hg.1.2.1.1 hst M _
    (by rw [he]; exact generic_snc hp hw hf' hg _ hst)).comp
    (hsurj _ (by rw [he]; exact hst))

private theorem next_floor (hp : p.Prime) (hr : InScope p X) (hf : QFactorial X)
    (hd : Dlt K B) (hz : Stratum B Z) (hw : IsNormal W.S)
    (ht : TraceData B N a G) (hQ : G Q = 1) (hY : closure {traceMap N a Q.val} = Y)
    (w : W.S) (hwQ : w ∈ Q.locus) :
    w ∈ FloorLocus (G-Q.divisor) ↔ traceMap N a w ∈ remaining B Y := by
  have hsub : Y ⊆ Z := hY ▸ ((ht.strata Q.val).mp (unit_locus G Q hQ)).2.1
  have hmem : traceMap N a Q.val ∈ Y := hY.subset (subset_closure rfl)
  constructor
  · intro hx
    obtain ⟨R,hR,hwR⟩ := Set.mem_iUnion₂.mp hx
    have hne : R ≠ Q := by
      intro he
      subst R
      simp [Prime.divisor,hQ] at hR
    have hr' : G R = 1 := by simpa [Prime.divisor,Ne.symm hne] using hR
    have hrm := (in_floor R).mpr hr'
    rw [ht.floor] at hrm
    obtain ⟨P,⟨hP,hm⟩,hRP⟩ := Set.mem_iUnion₂.mp hrm
    have hn : ¬ Y ⊆ P.locus := fun hs =>
      (trace_full hp hr hf hd hz hw ht Q hQ P hP hm (hs hmem)).2 R hr' hne w hwQ hwR hRP
    exact Set.mem_iUnion₂.mpr ⟨P,⟨hP,hn⟩,
      ((specializes_iff_mem_closure.mpr hwR).map (traceMap N a).continuous).mem_closed
        isClosed_closure hRP⟩
  intro hx
  obtain ⟨P,⟨hP,hm⟩,hwP⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨I,hI,he⟩ := label_components hf hd.1.2.1.1 hw ht P hP
    (fun h => hm (hsub.trans h))
  obtain ⟨R,hR,hwR⟩ := Set.mem_iUnion₂.mp (he.subset hwP)
  have hne : Q ≠ R := by
    intro he'
    subst R
    apply hm
    rw [← hY]
    exact closure_minimal (Set.singleton_subset_iff.mpr
      (he.symm.subset (Set.mem_iUnion₂.mpr ⟨Q,hR,subset_closure rfl⟩))) isClosed_closure
  exact Set.mem_iUnion₂.mpr ⟨R,by simp [Prime.divisor,hne,hI _ hR],hwR⟩

private theorem next_trace (hp : p.Prime) (hr : InScope p X) (hf : QFactorial X)
    (hd : Dlt K B) (hz : Stratum B Z) (hw : IsNormal W.S)
    (ht : TraceData B N a G) (hQ : G Q = 1) (hY : closure {traceMap N a Q.val} = Y)
    (M : Normalization Q.locus) (V : Normalization Y)
    (b : Modification M.T V.T) (he : M.map ≫ traceMap N a = b.f ≫ V.map)
    (hi : Function.Injective M.map) (H : Divisor M.T)
    (hc : ∀ T : Set M.T.S, Stratum H T ↔ Stratum G (M.map '' T) ∧ M.map '' T ⊂ Q.locus)
    (hs : FloorLocus H = M.map ⁻¹' FloorLocus (G-Q.divisor)) :
    TraceData B V b H := by
  have := M.closed
  have := M.finite
  have := V.closed
  have := V.finite
  have : AlgebraicGeometry.IsFinite M.map := by unfold Normalization.map; infer_instance
  have : AlgebraicGeometry.IsFinite V.map := by unfold Normalization.map; infer_instance
  have hj (y : M.T.S) : traceMap V b y = traceMap N a (M.map y) :=
    congrArg (fun f : M.T.S ⟶ X.S => f y) he.symm
  have hq (y : M.T.S) : M.map y ∈ Q.locus :=
    (normalized_range M).subset (Set.mem_range_self _)
  have hsub : Y ⊂ Z := hY ▸ ((ht.strata Q.val).mp (unit_locus G Q hQ)).2
  refine ⟨finite_normalization_injective (ht.connected hw) Q
    (trace_unit_full hp hr hf hd hz hw ht Q hQ) M.map hi M.map.isClosedMap
    (normalized_range M) b V.map he,?_,?_,?_⟩
  · intro y
    rw [hc,image_closure _ M.map.isClosedMap,ht.strata,hj]
    have hy := specializes_iff_mem_closure.mpr (hq y)
    have hf := hy.map (traceMap N a).continuous
    constructor
    · rintro ⟨⟨hu,_⟩,hproper⟩
      refine ⟨hu,?_⟩
      rw [← hY]
      refine ⟨closure_minimal (Set.singleton_subset_iff.mpr hf.mem_closure) isClosed_closure,fun hn => ?_⟩
      have heq := ht.generic_injective _ (unit_locus G Q hQ) _
        ((specializes_iff_mem_closure.mpr (hn (subset_closure rfl))).antisymm hf).eq
      exact hproper.2 (by rw [heq]; exact Set.Subset.rfl)
    rintro ⟨hu,hproper⟩
    refine ⟨⟨hu,hproper.trans hsub⟩,closure_minimal (Set.singleton_subset_iff.mpr (hq y))
      isClosed_closure,fun hn => ?_⟩
    apply hproper.2
    rw [← hY]
    exact closure_minimal (Set.singleton_subset_iff.mpr
      ((specializes_iff_mem_closure.mpr (hn (subset_closure rfl))).map
        (traceMap N a).continuous).mem_closure) isClosed_closure
  · intro y hy
    obtain ⟨hw',_⟩ := (hc _).mp hy
    rw [image_closure _ M.map.isClosedMap] at hw'
    apply iso_of_finite_composition a b M.map V.normal y _ (ht.iso _ hw')
    intro t ht'
    apply ht.injective
    change traceMap N a (M.map t) = traceMap N a (M.map y)
    rw [← hj,← hj]
    exact congrArg V.map ht'
  · ext y
    rw [hs]
    exact (next_floor hp hr hf hd hz hw ht hQ hY _ (hq y)).trans
      (by change _ ↔ traceMap V b y ∈ remaining B Y; rw [hj])

end BCHM.Directed
end

/-! Induction up the finite specialization order of unit strata. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1 Session4 Strata
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {B K : Divisor X}
    {Z : Set X.S} {p : ℕ} [InductionBound.{u} p] [CharP k p]

private theorem normalize_parent {y : X.S} (hr : InScope p X) :
    ∃ N : Normalization (closure {y}), InScope p N.T := by
  obtain ⟨R,i,hi,hc,he⟩ := NV.pointClosure y
  obtain ⟨T,n,hn,hf⟩ := Resolution.normalization R
  let N : Normalization (closure {y}) := ⟨R,T,hn,i,hc,he,hi.2,n,hf⟩
  refine ⟨N,hr.1,?_⟩
  have hdim : topologicalKrullDim R.S = topologicalKrullDim (closure {y}) :=
    (i.isClosedEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr he)).isHomeomorph.topologicalKrullDim_eq
  change topologicalKrullDim T.S < _
  rw [dimensionOfModification n,hdim]
  exact (topologicalKrullDim_subspace_le _ _).trans_lt hr.2

private theorem prime_floor {P : Prime X} (hP : B P = 1) :
    FloorLocus (B-P.divisor) = remaining B P.locus := by
  ext x
  constructor
  · intro hx
    obtain ⟨Q,hQ,hxQ⟩ := Set.mem_iUnion₂.mp hx
    have hne : P ≠ Q := by
      intro he
      subst Q
      simp [Prime.divisor,hP] at hQ
    have hq : B Q = 1 := by simpa [Prime.divisor,hne] using hQ
    exact Set.mem_iUnion₂.mpr ⟨Q,⟨hq,fun he => hne (prime_locus_unique
      (he (subset_closure rfl)))⟩,hxQ⟩
  intro hx
  obtain ⟨Q,⟨hQ,hm⟩,hxQ⟩ := Set.mem_iUnion₂.mp hx
  have hne : P ≠ Q := fun he => hm (by rw [he])
  exact Set.mem_iUnion₂.mpr ⟨Q,by simp [Prime.divisor,hne,hQ],hxQ⟩

private theorem reaches_next {I J : Set ℝ} (h : I ⊆ J) : differences I ⊆ differences J := by
  rintro t (ht | ⟨m,n,b,hm,hb,hs,he⟩)
  · exact Or.inl ht
  exact Or.inr ⟨m,n,b,hm,fun i => h (hb i),hs,he⟩

private theorem normalized_induction (hp : p.Prime) (hr : InScope p X) (hf : QFactorial X)
    (hd : Dlt K B) (n : ℕ) :
    ∀ (z : X.S), (Order.coheight z).toNat = n → Stratum B (closure {z}) →
      ∀ N : Normalization (closure {z}), ∃ L G, NormalizedData K B N L G ∧
        ∀ Q : Prime N.T, G Q ∈ ⋃ i ≤ n, (differences^[i]) (insert 0 (Set.range B)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hn hz V
    rcases immediate_parent hz with ⟨P,hP,rfl⟩|⟨y,hy,hzy,hmax⟩
    · obtain ⟨L,G,hg,hres,hq,hc,hfloor,hcoeff⟩ := prime_adjoint hp hr hf hd hP V
      rw [prime_floor hP] at hfloor
      refine ⟨L,G,⟨hg,hres,hq,normalized_injective hp hr hf hd hP V,hc,hfloor⟩,fun Q =>
        Set.mem_iUnion₂.mpr ⟨1,?_,?_⟩⟩
      · rw [← hn,P.property]; simp
      · simpa using hcoeff Q
    let m := (Order.coheight y).toNat
    have hmn : m < n := (proper_depth hzy).trans_eq hn
    obtain ⟨N,hN⟩ := normalize_parent (y := y) hr
    obtain ⟨J,F,hF,hcoeff⟩ := ih m hmn y rfl hy N
    obtain ⟨W,a,L,G,hw,hf',hg,ht,hres,hGF⟩ := small_trace hp hr hf hd hy hN hF
    obtain ⟨w,hwz⟩ := (trace_range N a).symm.subset (hzy.1 (subset_closure rfl))
    have hs : Stratum G (closure {w}) := (ht.strata w).mpr (by rw [hwz]; exact ⟨hz,hzy⟩)
    obtain ⟨I,⟨Q,hQ⟩,hu,_⟩ := stratum_point.mp hs
    obtain ⟨hQG,hwQ⟩ := hu Q hQ
    have hchild := (ht.strata _).mp (unit_locus G Q hQG)
    have he : closure {traceMap N a Q.val} = closure {z} := by
      apply hmax _ hchild.1 _ hchild.2
      apply closure_minimal _ isClosed_closure
      rw [Set.singleton_subset_iff,← hwz]
      exact ((specializes_iff_mem_closure.mpr hwQ).map (traceMap N a).continuous).mem_closure
    obtain ⟨M,_,_⟩ := normalize Q hw
    obtain ⟨b,hb⟩ := next_model hp hr hf hd hy hw hf' hg ht hQG he M V
    obtain ⟨A,H,hH,hRH,_,hc,hfloor,hbound⟩ := prime_adjoint hp hw hf' hg hQG M
    have hT := next_trace hp hr hf hd hy hg.1.2.1.1 ht hQG he M V b hb
      (normalized_injective hp hw hf' hg hQG M) H hc hfloor
    have hR := compose_restrictions hd.1.2.1.1 hg.1.2.1.1 hres hRH
    rw [hb] at hR
    obtain ⟨K',B',hB',hpush⟩ := descend_trace hp hr hf hd hz hH hT hR
    refine ⟨K',B',hB',fun P => ?_⟩
    obtain ⟨R,hR'⟩ := (b.primeOver V.normal P).exists
    let S := insert 0 (Set.range B)
    have hi : S ⊆ Set.Icc 0 1 := by
      rintro t (ht | ⟨U,rfl⟩)
      · exact ht.symm ▸ Set.left_mem_Icc.mpr zero_le_one
      exact ⟨hd.1.1 U,coeff_le_one hd.1 U⟩
    have h0 : 0 ∈ S := Set.mem_insert _ _
    have hsub : insert 0 (Set.range G) ⊆ ⋃ i ≤ m, (differences^[i]) S := by
      rintro t (ht|⟨U,rfl⟩)
      · exact Set.mem_iUnion₂.mpr ⟨0,Nat.zero_le _,ht.symm ▸ h0⟩
      obtain ⟨U',hu⟩ := hGF U
      rw [← hu]
      exact hcoeff U'
    rw [← hpush P R hR']
    obtain ⟨i,hle,hi'⟩ := Set.mem_iUnion₂.mp
      (nextDifferent S m h0 hi (reaches_next hsub (hbound R)))
    exact Set.mem_iUnion₂.mpr ⟨i,hle.trans (Nat.succ_le_of_lt hmn),hi'⟩

theorem normalized_all (hp : p.Prime) (hr : InScope p X) (hf : QFactorial X)
    (hd : Dlt K B) (d : ℕ) (hdim : topologicalKrullDim X.S = d)
    (hz : Stratum B Z) (N : Normalization Z) :
    ∃ L G, NormalizedData K B N L G ∧
      ∀ Q : Prime N.T, G Q ∈ ⋃ i ≤ d, (differences^[i]) (insert 0 (Set.range B)) := by
  obtain ⟨z,rfl⟩ := generic_stratum hz
  obtain ⟨L,G,h,hG⟩ := normalized_induction hp hr hf hd _ z rfl hz N
  refine ⟨L,G,h,fun Q => ?_⟩
  obtain ⟨i,hi,hc⟩ := Set.mem_iUnion₂.mp (hG Q)
  exact Set.mem_iUnion₂.mpr ⟨i,hi.trans (depth_bound hdim z).1,hc⟩

end BCHM.Directed
end
