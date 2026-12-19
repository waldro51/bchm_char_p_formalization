module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.DirGeneric
public import BCHM.Session4.DirCuts
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import BCHM.Session5.MovContractions
import BCHM.Session3.GStepsSupport
import BCHM.Session4.ExPullback
import BCHM.BasePointFreeStages

/-! The remaining unit primes at each depth of normalized adjunction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1 Session4 Strata
variable {k : Type u} [Field k] {X W : Variety k} {B K : Divisor X}
    {Z : Set X.S} {p : ℕ} [InductionBound.{u} p] [CharP k p]

def remaining (B : Divisor X) (Z : Set X.S) : Set X.S :=
  ⋃ P : Prime X, ⋃ _ : B P = 1 ∧ ¬ Z ⊆ P.locus, P.locus

theorem normalized_image (N : Normalization Z) :
    closure {N.map (genericPoint N.T.S)} = Z := by
  have := N.closed
  have := N.finite
  have : AlgebraicGeometry.IsFinite N.map := by unfold Normalization.map; infer_instance
  rw [← image_closure _ N.map.isClosedMap,(genericPoint_spec _).def,Set.image_univ]
  change Set.range (N.a.f ≫ N.i) = Z
  rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,Set.range_eq_univ.mpr
    (Resolution.surjective N.a),Set.image_univ,N.image]

theorem misses_generic (N : Normalization Z) (P : Prime X) :
    N.map (genericPoint N.T.S) ∉ P.locus ↔ ¬ Z ⊆ P.locus := by
  have hv : closure {N.map (genericPoint N.T.S)} ⊆ P.locus ↔
      N.map (genericPoint N.T.S) ∈ P.locus := by
    rw [Prime.locus,isClosed_closure.closure_subset_iff,Set.singleton_subset_iff]
  rw [normalized_image] at hv
  exact not_congr hv.symm

variable [IsAlgClosed k]

private theorem label_unique (hp : p.Prime) (hr : InScope p X)
    (hf : QFactorial X) (h : Dlt K B) (hz : Stratum B Z) (N : Normalization Z)
    (Q : Prime N.T) (P : Prime X) (hP : B P = 1) (hm : ¬ Z ⊆ P.locus)
    (hx : N.map Q.val ∈ P.locus) (R : Prime X) (hR : B R = 1) (hn : ¬ Z ⊆ R.locus)
    (hy : N.map Q.val ∈ R.locus) : R = P := by
  have hZ : Stratum B (closure {N.map (genericPoint N.T.S)}) := by rwa [normalized_image]
  have hsp := (genericPoint_specializes Q.val).map N.map.continuous
  obtain ⟨n,hn'⟩ := dimensionNatural X
  have hv := supplementary_unit hp n hn' hr hf h P _ _ hP hZ ((misses_generic N P).mpr hm)
    hsp hx (finite_cut_maximal N P hm Q)
  obtain ⟨z,hz',hzP,hzx,_,hu⟩ :=
    least_cut h.1.2.1.1 (generic_snc hp hr hf h _ hv) hsp hZ P hP hx
  exact hu R hR ((misses_generic N R).mpr hn) (by rwa [finite_cut_maximal N P hm Q z hz' hzP hzx])

theorem reduced_remaining (hp : p.Prime) (hr : InScope p X)
    (hf : QFactorial X) (h : Dlt K B) (hz : Stratum B Z) (N : Normalization Z)
    (G : Divisor N.T) (he : FloorLocus G = N.map ⁻¹' remaining B Z) :
    QCartier (G-Fraction G) := by
  let I := B.support.filter (fun R => B R = 1 ∧ ¬ Z ⊆ R.locus)
  have hI (R) : R ∈ I ↔ B R = 1 ∧ ¬ Z ⊆ R.locus := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h =>
      Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_,h⟩⟩
    exact h.1.trans_ne one_ne_zero
  have cut (R : Prime X) : ∃ D : Divisor N.T, QCartier D ∧
      ∀ Q : Prime N.T, D Q = if R ∈ I ∧ N.map Q.val ∈ R.locus then 1 else 0 := by
    by_cases hR : R ∈ I
    · obtain ⟨hR',hmiss⟩ := (hI R).mp hR
      obtain ⟨D,hd,_,hs,hc⟩ := unitCuts_range hp hr hf K B h Z hz N R hR' hmiss
      refine ⟨D,hd,fun Q => ?_⟩
      have hm : Q ∈ D.support ↔ N.map Q.val ∈ R.locus := by rw [support_prime_iff,hs]; rfl
      by_cases hq : Q ∈ D.support
      · rw [ite_eq_left ⟨hR,hm.mp hq⟩]
        exact (hc Q hq).1
      rw [ite_eq_right (fun h => hq (hm.mpr h.2))]
      exact Finsupp.notMem_support_iff.mp hq
    exact ⟨0,⟨1,one_pos,by rw [one_smul]; exact (restrict_zero (𝟙 N.T.S)).1⟩,
      fun Q => by simp [hR]⟩
  choose D hd hD using cut
  suffices G-Fraction G = ∑ R ∈ I, D R by rw [this]; exact qCartier_sum I D (fun R _ => hd R)
  ext Q
  have heq : G Q = 1 ↔ N.map Q.val ∈ remaining B Z := by rw [unit_iff_floor,he]; rfl
  rw [Finsupp.sub_apply,Fraction,Finsupp.filter_apply,Finset.sum_apply']
  by_cases hg : G Q = 1
  · obtain ⟨R,hR,hq⟩ := Set.mem_iUnion₂.mp (heq.mp hg)
    have hR' := (hI R).mpr hR
    rw [Finset.sum_eq_single_of_mem R hR']
    · rw [ite_eq_right (not_not.mpr hg),sub_zero,hg,hD,ite_eq_left ⟨hR',hq⟩]
    intro S hS hne
    rw [hD,ite_eq_right]
    obtain ⟨hS₁,hS₂⟩ := (hI S).mp hS
    exact fun hs => hne (label_unique hp hr hf h hz N Q R hR.1 hR.2 hq S hS₁ hS₂ hs.2)
  rw [ite_eq_left hg,sub_self]
  symm
  apply Finset.sum_eq_zero
  intro R _
  rw [hD,ite_eq_right]
  exact fun h => hg (heq.mpr (Set.mem_iUnion₂.mpr ⟨R,(hI R).mp h.1,h.2⟩))

end BCHM.Directed
end

/-! A remaining unit cuts out disjoint branches on the chosen model.
At a hypothetical crossing, the generic image belongs to the strict SNC
open. The intersection there has just one branch. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1 Session4 Strata
variable {k : Type u} [Field k] {X W Y T : Variety k} {B K : Divisor X}
    {G : Divisor W} {z : X.S} {f : W.S ⟶ X.S} {P : Prime X}
    {I : Finset (Prime W)}

private theorem branch_maximal (hc : IsClosedMap f) (hr : Set.range f = closure {z})
    (hinj : ∀ x, Stratum G (closure {x}) → ∀ y, f y = f x → y = x)
    (hI : ∀ Q ∈ I, G Q = 1)
    (hcover : f ⁻¹' P.locus = ⋃ Q ∈ I, Q.locus) (R : Prime W) (hR : R ∈ I)
    (y : X.S) (hy : z ⤳ y) (hP : y ∈ P.locus) (h : y ⤳ f R.val) : y = f R.val := by
  obtain ⟨u,rfl⟩ := hr.symm.subset hy.mem_closure
  obtain ⟨v,huv,hv⟩ := lift_specialization f hc u h
  have he : v = R.val := hinj _ (unit_locus G R (hI _ hR)) _ hv
  subst v
  obtain ⟨S,hS,huS⟩ := Set.mem_iUnion₂.mp (hcover.subset (show u ∈ f ⁻¹' P.locus from hP))
  have he : R = S := prime_locus_unique (huv.mem_closed isClosed_closure huS)
  subst S
  exact congrArg f (huv.antisymm (specializes_iff_mem_closure.mpr huS)).eq

private theorem stratum_above {x : W.S} (I : Finset (Prime W))
    (hi : I.Nonempty) (hI : ∀ Q ∈ I, G Q = 1 ∧ x ∈ Q.locus) :
    ∃ y : W.S, y ⤳ x ∧ Stratum G (closure {y}) ∧ ∀ Q ∈ I, y ∈ Q.locus := by
  obtain ⟨y,hy,hyx,hm⟩ := generization_in (⋂ Q ∈ I,Q.locus)
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_closure)
    (Set.mem_iInter₂.mpr fun Q hQ => (hI Q hQ).2)
  have hv := Set.mem_iInter₂.mp hy
  exact ⟨y,hyx,stratum_point.mpr ⟨I,hi,fun Q hQ => ⟨(hI Q hQ).1,hv Q hQ⟩,
    fun t ht hu => hm t (Set.mem_iInter₂.mpr hu) ht⟩,hv⟩

theorem disjoint_branches (hx : IsNormal X.S) (hZ : Stratum B (closure {z}))
    (hc : IsClosedMap f) (hr : Set.range f = closure {z})
    (hsnc : ∀ x, Stratum G (closure {x}) → SNCAt B (f x))
    (hinj : ∀ x, Stratum G (closure {x}) → ∀ y, f y = f x → y = x)
    (hP : B P = 1) (hI : ∀ Q ∈ I, G Q = 1)
    (hcover : f ⁻¹' P.locus = ⋃ Q ∈ I, Q.locus)
    (R Q : Prime W) (hr' : R ∈ I) (hq : Q ∈ I)
    (x : W.S) (hxR : x ∈ R.locus) (hxQ : x ∈ Q.locus) : R = Q := by
  obtain ⟨w,_,hw,hmem⟩ := stratum_above (G := G) (x := x) {R,Q}
    (Finset.insert_nonempty _ _) (by
      intro S hS
      simp only [Finset.mem_insert,Finset.mem_singleton] at hS
      rcases hS with rfl|rfl
      · exact ⟨hI _ hr',hxR⟩
      · exact ⟨hI _ hq,hxQ⟩)
  have hwR := hmem R (Finset.mem_insert_self _ _)
  have hwQ := hmem Q (by simp)
  have hfw : f w ∈ P.locus := hcover.symm.subset (Set.mem_iUnion₂.mpr ⟨R,hr',hwR⟩)
  obtain ⟨y,hy,hyP,_,hm,_⟩ := least_cut hx (hsnc _ hw)
    (specializes_iff_mem_closure.mpr (hr.subset (Set.mem_range_self _))) hZ P hP hfw
  have he (S : Prime W) (hS : S ∈ I) (hwS : w ∈ S.locus) : y = f S.val := by
    have hv : f S.val ∈ P.locus := hcover.symm.subset
      (Set.mem_iUnion₂.mpr ⟨S,hS,subset_closure rfl⟩)
    exact branch_maximal hc hr hinj hI hcover S hS y hy hyP (hm _
      (specializes_iff_mem_closure.mpr (hr.subset (Set.mem_range_self _))) hv
      ((specializes_iff_mem_closure.mpr hwS).map f.continuous))
  exact Subtype.ext (hinj _ (unit_locus G Q (hI _ hq)) _
    ((he R hr' hwR).symm.trans (he Q hq hwQ)))

theorem branch_fibre (hconn : ∀ y : X.S, _root_.IsPreconnected (f ⁻¹' {y}))
    (hcover : f ⁻¹' P.locus = ⋃ Q ∈ I, Q.locus)
    (hdis : ∀ R Q : Prime W, R ∈ I → Q ∈ I →
      ∀ x : W.S, x ∈ R.locus → x ∈ Q.locus → R = Q)
    (R : Prime W) (hr : R ∈ I) (x y : W.S) (hx : x ∈ R.locus) (he : f y = f x) :
    y ∈ R.locus := by
  by_contra hyn
  let C := ⋃ Q ∈ I.erase R, Q.locus
  have hC : IsClosed C := (I.erase R).finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure
  have hp : f x ∈ P.locus := hcover.symm.subset (Set.mem_iUnion₂.mpr ⟨R,hr,hx⟩)
  have hsub : f ⁻¹' {f x} ⊆ R.locus ∪ C := by
    intro w hw
    have h : f w ∈ P.locus := (show f w = f x from hw).symm ▸ hp
    obtain ⟨S,hS,hwS⟩ := Set.mem_iUnion₂.mp (hcover.subset h)
    by_cases hSR : S = R
    · exact Or.inl (hSR ▸ hwS)
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨S,Finset.mem_erase.mpr ⟨hSR,hS⟩,hwS⟩)
  obtain ⟨w,_,hwR,hwC⟩ := isPreconnected_closed_iff.mp (hconn (f x))
    _ _ isClosed_closure hC hsub ⟨x,rfl,hx⟩ ⟨y,he,(hsub he).resolve_left hyn⟩
  obtain ⟨Q,hQ,hwQ⟩ := Set.mem_iUnion₂.mp hwC
  exact (Finset.mem_erase.mp hQ).1 (hdis Q R (Finset.mem_erase.mp hQ).2 hr w hwQ hwR)

theorem finite_normalization_injective (hconn : ∀ y : X.S, _root_.IsPreconnected (f ⁻¹' {y}))
    (R : Prime W) (hfull : ∀ x y : W.S, x ∈ R.locus → f y = f x → y ∈ R.locus)
    (g : Y.S ⟶ W.S) (hg : Function.Injective g) (hgc : IsClosedMap g)
    (hgr : Set.range g = R.locus) (b : Modification Y T)
    (i : T.S ⟶ X.S) [AlgebraicGeometry.IsFinite i] (he : g ≫ f = b.f ≫ i) :
    Function.Injective i := by
  intro t u h
  have hsub : f ⁻¹' {i t} ⊆ Set.range g := by
    obtain ⟨w,hw⟩ := Resolution.surjective b t
    rw [hgr]
    intro y hy
    refine hfull (g w) y (hgr.subset (Set.mem_range_self _)) ?_
    rw [← Scheme.Hom.comp_apply,he,Scheme.Hom.comp_apply,hw]
    exact hy
  have hc := (hconn (i t)).preimage_of_isClosedMap hg hgc hsub
  have hf := hc.image b.f b.f.continuous.continuousOn
  have heq : b.f '' (g ⁻¹' (f ⁻¹' {i t})) = i ⁻¹' {i t} := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      change i (b.f w) = i t
      rw [← Scheme.Hom.comp_apply,← he]
      exact hw
    · intro hz
      obtain ⟨w,rfl⟩ := Resolution.surjective b z
      refine ⟨w,?_,rfl⟩
      change f (g w) = i t
      rw [← Scheme.Hom.comp_apply,he]
      exact hz
  rw [heq] at hf
  have : DiscreteTopology (i.fiber (i t)) := IsLocallyArtinian.discreteTopology (X := i.fiber (i t))
  have hd := isDiscrete_iff_discreteTopology.mpr (i.fiberHomeo (i t)).discreteTopology
  exact hf.isDiscrete_iff_subsingleton.mp hd (Set.mem_preimage.mpr (Set.mem_singleton _))
    (show u ∈ i ⁻¹' {i t} from h.symm)

end BCHM.Directed
end

/-! Strata descend across a modification which is isomorphic over their
generic points and preserves the whole inverse image of each unit. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1 Session4 Strata
variable {k : Type u} [Field k] {X W Y T : Variety k} {B K : Divisor X}
    {G L : Divisor W} {F : Divisor Y} {z : X.S} {f : W.S ⟶ X.S}

theorem descend_strata (a : Modification W Y) (hy : IsNormal Y.S)
    (hpush : PushesTo a G F) (hi : ∀ x, Stratum G (closure {x}) → IsoAt a.f (a.f x))
    (hfull : ∀ R : Prime W, G R = 1 → ∀ x y : W.S, x ∈ R.locus → a.f y = a.f x → y ∈ R.locus)
    (x : W.S) : Stratum G (closure {x}) ↔ Stratum F (closure {a.f x}) := by
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  have hpre (R : Prime W) (hR : G R = 1) (y : W.S) :
      a.f y ∈ closure {a.f R.val} ↔ y ∈ R.locus := by
    rw [← image_closure _ a.f.isClosedMap]
    exact ⟨fun ⟨u,hu,he⟩ => hfull R hR u y hu he.symm,fun h => ⟨y,h,rfl⟩⟩
  constructor
  · intro hx
    have hix := hi x hx
    obtain ⟨J,hJ,hE,hmax⟩ := stratum_point.mp hx
    let q (R : J) : Prime Y := ⟨_,codim_of_iso a R.val
      (hi _ (unit_locus G _ (hE R R.property).1))⟩
    refine stratum_point.mpr ⟨J.attach.image q,hJ.attach.image q,?_,fun y hy' hY => ?_⟩
    · intro P hP
      obtain ⟨R,_,rfl⟩ := Finset.mem_image.mp hP
      have hR := hE R R.property
      exact ⟨(hpush _ _ rfl).symm.trans hR.1,(hpre _ hR.1 _).mpr hR.2⟩
    obtain ⟨t,rfl⟩ := Resolution.surjective a y
    have htx := specializes_of_iso a hix hy'
    exact congrArg a.f (hmax t htx (fun R hR => (hpre R (hE R hR).1 t).mp
      (hY _ (Finset.mem_image_of_mem q (Finset.mem_attach _ ⟨R,hR⟩)))))
  · intro hx
    obtain ⟨J,hJ,hP,hmax⟩ := stratum_point.mp hx
    choose r hr using fun P => (a.primeOver hy P).exists
    have hu (P) (hP' : P ∈ J) : G (r P) = 1 :=
      (hpush P _ (hr P)).trans (hP P hP').1
    obtain ⟨y,hyx,hs,hmem⟩ := stratum_above (G := G) (x := x)
      (J.image r) (hJ.image _) (by
        intro R hR
        obtain ⟨P,hP',rfl⟩ := Finset.mem_image.mp hR
        refine ⟨hu P hP',(hpre _ (hu P hP') x).mp ?_⟩
        rw [hr]; exact (hP P hP').2)
    have he : a.f y = a.f x := by
      apply hmax _ (hyx.map a.f.continuous)
      intro P hP'
      have h := (hpre _ (hu P hP') y).mpr (hmem _ (Finset.mem_image_of_mem r hP'))
      rw [hr] at h
      exact h
    exact (iso_injective a (hi _ hs) he.symm) ▸ hs

theorem pushed_floor (a : Modification W Y) (hy : IsNormal Y.S)
    (hpush : PushesTo a G F) (hi : ∀ x, Stratum G (closure {x}) → IsoAt a.f (a.f x)) :
    FloorLocus F = a.f '' FloorLocus G := by
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  ext x
  constructor
  · intro hx
    obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨Q,hQ⟩ := (a.primeOver hy P).exists
    have he : P.locus = a.f '' Q.locus := by
      rw [Prime.locus,Prime.locus,image_closure _ a.f.isClosedMap,hQ]
    obtain ⟨y,hy',rfl⟩ := he.subset hxP
    exact ⟨y,Set.mem_iUnion₂.mpr ⟨Q,(hpush _ _ hQ).trans hP,hy'⟩,rfl⟩
  rintro ⟨y,hy',rfl⟩
  obtain ⟨Q,hQ,hyQ⟩ := Set.mem_iUnion₂.mp hy'
  let P : Prime Y := ⟨_,codim_of_iso a Q (hi _ (unit_locus G Q hQ))⟩
  exact Set.mem_iUnion₂.mpr ⟨P,(hpush _ _ rfl).symm.trans hQ,
    ((specializes_iff_mem_closure.mpr hyQ).map a.f.continuous).mem_closure⟩

end BCHM.Directed
end

/-! Relate a stratum model to the original pair, retaining all
remaining unit labels, including at non-generic points. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1 Session4 Strata
variable {k : Type u} [Field k] {X W Y : Variety k} {B K : Divisor X}
    {G L : Divisor W} {Z : Set X.S} {p : ℕ} [InductionBound.{u} p] [CharP k p]

abbrev traceMap (N : Normalization Z) (a : Modification W N.T) := a.f ≫ N.map

structure TraceData (B : Divisor X) (N : Normalization Z) (a : Modification W N.T)
    (G : Divisor W) : Prop where
  injective : Function.Injective N.map
  strata : ∀ x, Stratum G (closure {x}) ↔ Stratum B (closure {traceMap N a x}) ∧
    closure {traceMap N a x} ⊂ Z
  iso : ∀ x, Stratum G (closure {x}) → IsoAt a.f (a.f x)
  floor : FloorLocus G = traceMap N a ⁻¹' remaining B Z

variable [IsAlgClosed k] {N : Normalization Z} {a : Modification W N.T}

theorem normalized_range (N : Normalization Z) : Set.range N.map = Z := by
  change Set.range (N.a.f ≫ N.i) = Z
  rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,Set.range_eq_univ.mpr
    (Resolution.surjective N.a),Set.image_univ,N.image]

theorem trace_range (N : Normalization Z) (a : Modification W N.T) :
    Set.range (traceMap N a) = Z := by
  rw [traceMap,Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,
    Set.range_eq_univ.mpr (Resolution.surjective a),Set.image_univ,normalized_range]

theorem trace_closed (N : Normalization Z) (a : Modification W N.T) :
    IsClosedMap (traceMap N a) := by
  have := N.closed
  have := N.finite
  have : AlgebraicGeometry.IsFinite N.map := by unfold Normalization.map; infer_instance
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  exact N.map.isClosedMap.comp a.f.isClosedMap

theorem TraceData.connected (h : TraceData B N a G) (hw : IsNormal W.S)
    (x : X.S) : _root_.IsPreconnected (traceMap N a ⁻¹' {x}) := by
  by_cases hx : x ∈ Z
  · obtain ⟨u,rfl⟩ := (normalized_range N).symm.subset hx
    have he : traceMap N a ⁻¹' {N.map u} = a.f ⁻¹' {u} := by
      ext y
      exact h.injective.eq_iff
    rw [he]
    have := isProper_of_isProjectiveMorphism _ a.projective.1
    exact (BPF.connectedSingleton hw (NV.contractionOfModification a N.normal) u).2
  have he : traceMap N a ⁻¹' {x} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    exact fun y hy => hx ((trace_range N a).subset ⟨y,hy⟩)
  rw [he]; exact isPreconnected_empty

theorem TraceData.generic_injective (h : TraceData B N a G)
    (x : W.S) (hx : Stratum G (closure {x})) (y : W.S)
    (he : traceMap N a y = traceMap N a x) : y = x :=
  (iso_injective a (h.iso x hx) (h.injective he)).symm

theorem label_components (hf : QFactorial X) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (h : TraceData B N a G)
    (P : Prime X) (hP : B P = 1) (hm : ¬ Z ⊆ P.locus) :
    ∃ I : Finset (Prime W), (∀ Q ∈ I, G Q = 1) ∧
      traceMap N a ⁻¹' P.locus = ⋃ Q ∈ I,Q.locus := by
  obtain ⟨D,hd,_,he,hs⟩ := cut_support hf hx N P hm
  obtain ⟨H,hH,_,_⟩ := pullbackExists N.normal hw a _ (realOfQ hd)
  have heq : support H = traceMap N a ⁻¹' P.locus := by
    rw [Graphs.pull_support_eq N.normal hw hd he hH,hs]
    rfl
  refine ⟨H.support,?_,heq.symm⟩
  intro Q hQ
  apply (in_floor _).mp
  rw [h.floor]
  have hq : traceMap N a Q.val ∈ P.locus := heq.subset
    (Set.mem_iUnion₂.mpr ⟨Q,hQ,subset_closure rfl⟩)
  exact Set.mem_iUnion₂.mpr ⟨P,⟨hP,hm⟩,hq⟩

theorem trace_full (hp : p.Prime) (hr : InScope p X) (hf : QFactorial X)
    (hd : Dlt K B) (hz : Stratum B Z) (hw : IsNormal W.S) (h : TraceData B N a G)
    (Q : Prime W) (hQ : G Q = 1) (P : Prime X) (hP : B P = 1) (hm : ¬ Z ⊆ P.locus)
    (ht : traceMap N a Q.val ∈ P.locus) :
    (∀ x y, x ∈ Q.locus → traceMap N a y = traceMap N a x → y ∈ Q.locus) ∧
    (∀ R : Prime W, G R = 1 → R ≠ Q → ∀ x ∈ Q.locus, x ∈ R.locus →
      traceMap N a R.val ∉ P.locus) := by
  obtain ⟨I,hI,he⟩ := label_components hf hd.1.2.1.1 hw h P hP hm
  have hmem (R : Prime W) (hR : traceMap N a R.val ∈ P.locus) : R ∈ I := by
    obtain ⟨S,hS,he'⟩ := Set.mem_iUnion₂.mp (he.subset hR)
    exact (prime_locus_unique he').symm ▸ hS
  obtain ⟨z,rfl⟩ := generic_stratum hz
  have hdis := disjoint_branches hd.1.2.1.1 hz (trace_closed N a) (trace_range N a)
    (fun x hx => generic_snc hp hr hf hd _ ((h.strata x).mp hx).1)
    h.generic_injective hP hI he
  exact ⟨branch_fibre (h.connected hw) he hdis _ (hmem Q ht),
    fun R _ hne x hx hx' hR => hne (hdis _ _ (hmem R hR) (hmem Q ht) x hx' hx)⟩

theorem trace_unit_full (hp : p.Prime) (hr : InScope p X) (hf : QFactorial X)
    (hd : Dlt K B) (hz : Stratum B Z) (hw : IsNormal W.S) (h : TraceData B N a G)
    (Q : Prime W) (hQ : G Q = 1) (x y : W.S)
    (hx : x ∈ Q.locus) (he : traceMap N a y = traceMap N a x) : y ∈ Q.locus := by
  have hmem : Q.val ∈ FloorLocus G := (in_floor Q).mpr hQ
  rw [h.floor] at hmem
  obtain ⟨P,⟨hP,hm⟩,ht⟩ := Set.mem_iUnion₂.mp hmem
  exact (trace_full hp hr hf hd hz hw h Q hQ P hP hm ht).1 x y hx he

end BCHM.Directed
end
