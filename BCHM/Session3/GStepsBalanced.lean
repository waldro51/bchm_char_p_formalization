module

public import BCHM.Session3.GStepsCluster
public import BCHM.Session3.ValOrder
import BCHM.Numerical
import BCHM.Session1.CurveBounds
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Evaluation of a log canonical boundary near the centre of a weight. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {T X : Variety k}

lemma Along.pair_nonneg [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {K B : Divisor X} {Z : Set X.S} {strict : Bool} (h : Along K B Z strict)
    {v : X.F → ℝ} {x : X.S} {d : ℝ} (hd : PairDiscrepancy K B v d)
    (hc : Center X v x) (hx : x ∈ Z) : 0 ≤ d := by
  obtain ⟨hs,V,hV,hlog⟩ := h
  obtain ⟨W,a,L,G,H,hw,hL,hK,hG,_,hsnc⟩ :=
    Session3.resolvePencil hp hs (K+B) hs.2.2
  have hsm (y : W.S) : SNCAt G y := by simpa using hsnc 0 y
  have hr : Regular W := fun y => (hsm y).1
  obtain ⟨hv,y,hy⟩ := hd.2.1.pull a
  have he := hd.2.1.1.center_unique (hy.downstairs a) hc
  have hyV : a.f y ∈ V := he.symm ▸ hV hx
  have hb (P : Prime W) (hP : y ∈ P.locus) : G P ≤ 1 := by
    have hPV := (specializes_iff_mem_closure.mpr hP).mem_open (a.f ⁻¹ᵁ V).isOpen hyV
    obtain ⟨e,⟨M,hm,hk,hE⟩,hn,-⟩ := hlog W hw a P hPV
    have hML := (canonicalLift a hs.1 hw K hs.2.1).unique ⟨hm,hk⟩ ⟨hL,hK⟩
    rw [hML] at hE
    have h' := (hG P).unique hE hs.1
    rw [Finsupp.add_apply] at h'
    linarith
  obtain ⟨C⟩ := CrossingChart.of_snc (hsm y)
  have hu := C.upper_at hb hv hy
  let b := C.evaluation G (C.parameters (v ∘ a.pull.symm))
  have hval : Value (v ∘ a.pull.symm) (L-(L+G)) (-b) := by
    simpa [b] using (C.value G (fun _ h => h) hy).boundary_smul (-1)
  have ht : Test K B v (-b + ∑ i, C.parameters (v ∘ a.pull.symm) i) :=
    ⟨W,hr,a,L,L+G,hL,hK,hG,y,C.n,C.t,-b,hy,C.dim,C.span,hval,rfl⟩
  exact (show 0 ≤ -b + ∑ i, C.parameters (v ∘ a.pull.symm) i by
    rw [add_comm, ← sub_eq_add_neg]
    exact sub_nonneg.mpr hu).trans (hd.2.2.1 ht)

lemma Chart.center_at_point (Y : Chart T) {w : T.F → ℝ} {x : Y.Y.S}
    (hc : Center Y.Y (w ∘ Y.ι.symm) x) (hw : Y.AtPoint w) : Y.a.f x = Y.w := by
  by_contra h
  have := Y.affine
  let V : Y.W.S.Opens := ⟨{Y.w}ᶜ,Y.closed.isOpen_compl⟩
  obtain ⟨r,hr,hrx⟩ := (isAffineOpen_top Y.W.S).exists_basicOpen_le (V := V)
    ⟨Y.a.f x,h⟩ trivial
  let f := Y.ι.symm (Y.a.pull (Y.W.S.germToFunctionField ⊤ r))
  have eq (y : Y.W.S) : germ Y.W y (Y.W.S.presheaf.germ ⊤ y trivial r) =
      Y.a.pull.symm (Y.ι f) := by
    simp only [f, RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply]
    exact Y.W.S.algebraMap_germ_eq_germToFunctionField trivial _
  have hA : f ∈ Y.A := by
    refine Or.inr fun P _ => ?_
    have := primeStalkDVR Y.data.2.2.2.2.2.2.1.2.1 P
    have hn : 0 ≤ Scheme.ord (Y.a.pull.symm (Y.ι f)) P.val :=
      (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp ⟨_,eq P.val⟩
    simpa [ord] using hn
  have hm : f ∈ Y.m := by
    refine ⟨hA,_,fun hu => ?_,eq Y.w⟩
    exact (hr ((Y.W.S.mem_basicOpen r Y.w trivial).mpr hu)) rfl
  have hx := (Y.W.S.mem_basicOpen r (Y.a.f x) trivial).mp hrx
  have ht : Y.ι.symm (germ Y.Y x (Y.a.f.stalkMap x
      (Y.W.S.presheaf.germ ⊤ (Y.a.f x) trivial r))) = f := by
    rw [germ,Y.a.pull_stalk,show algebraMap _ _ _ = _ from eq (Y.a.f x),
      RingEquiv.apply_symm_apply,RingEquiv.symm_apply_apply]
  have hne : f ≠ 0 := by
    intro e
    have h' := eq (Y.a.f x)
    rw [e,map_zero,map_zero] at h'
    exact Scheme.algebraMap_functionField_ne_zero hx.ne_zero h'
  have hu := hx.map (Y.a.f.stalkMap x).hom
  have hzero := (hc _ hu.ne_zero).2
  rw [Function.comp_apply,ht] at hzero
  exact hzero.mp ((hw.2 _ hA hne).mpr hm) hu

lemma Chart.floor_data [IsAlgClosed k] (Y : Chart T) :
    0 ≤ Y.S.divisor ∧ Nef Y.a.f (-Y.S.divisor) ∧ Y.w ∈ Y.a.f '' support Y.S.divisor ∧
      support Y.S.divisor = Y.S.locus := by
  have hx := Y.barePair.1
  have rc := realCartierOfFactorial Y.data.1
  have ha := Y.data.2.2.2.2.2.2.2.2.1
  have hsup : support Y.S.divisor = Y.S.locus := by
    ext y
    simp [support, Prime.divisor]
  refine ⟨by simpa using Y.data.2.1.1.1,?_,?_,hsup⟩
  · apply (nefCurveCriterion Y.a.f Y.a.projective hx _ (rc _)).mpr
    intro C hh
    by_cases hz : C.cls = 0
    · simpa [Curve.cls,rc] using (congrFun hz (-Y.S.divisor)).ge
    exact le_of_lt (by simpa [Curve.cls,rc] using
      (ampleConeCriterion Y.a.f Y.a.projective hx _ (rc _)).mp ha C.cls (Session1.curve_mem hh) hz)
  · rw [hsup]
    have := isProper_of_isProjectiveMorphism _ Y.a.projective.1
    refine closure_minimal (Set.singleton_subset_iff.mpr ?_)
      (Y.a.f.isClosedMap _ (show IsClosed Y.S.locus from isClosed_closure)) Y.onFloor
    exact ⟨Y.S.val,subset_closure rfl,Y.image⟩

lemma Value.plus {v : X.F → ℝ} (hw : Weight X v) {D E : Divisor X} {a b : ℝ}
    (ha : Value v D a) (hb : Value v E b) : Value v (D+E) (a+b) := by
  simpa using ha.sub hw (hb.boundary_smul (-1))

lemma Chart.residual_value (Y : Chart T) {w : T.F → ℝ} {x : Y.Y.S}
    (hc : Center Y.Y (w ∘ Y.ι.symm) x) {n : ℕ} (f : Fin n → T.F)
    (M : Fin n → Divisor Y.Y) (c : Fin n → ℝ) (h : ∀ i, Residual Y (f i) (M i)) :
    Value (w ∘ Y.ι.symm) ((∑ i, c i • M i) + (∑ i, c i * Y.v (f i)) • Y.S.divisor)
      (∑ i, c i*w (f i)) := by
  refine ⟨x,⊤,n,c,fun i => Y.ι (f i),hc,trivial,fun i => (h i).2.1,?_,by simp⟩
  intro P _
  simp only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
    Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (h i).2.2 P,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  ring

lemma Chart.span_order (Y : Chart T) {w : T.F → ℝ} {d : ℝ} (hq : Y.Q w d)
    {I : Finset T.F} {g : T.F} (hg : g ∈ spanOf T I) (hn : g ≠ 0) :
    idealOrder (I : Set T.F) w ≤ w g := by
  obtain ⟨_,_,⟨_,_,⟨hw,_⟩,_⟩,_⟩ := hq
  obtain ⟨a,he⟩ := hg
  let b := fun f => Y.ι (scalar T (a f)) * Y.ι f
  have he' : Y.ι g = ∑ f ∈ I, b f := by rw [he,map_sum]; simp [b]
  have hh : ∑ f ∈ I, b f ≠ 0 := he' ▸ (map_ne_zero Y.ι).mpr hn
  obtain ⟨f,hf,hfn,hle⟩ := hw.term_of_sum I b hh
  have hb : BddBelow {t | ∃ f ∈ (I : Set T.F), f ≠ 0 ∧ t = w f} := by
    apply ((I.finite_toSet.image w).bddBelow).mono
    rintro t ⟨g,hg,_,rfl⟩
    exact ⟨g,hg,rfl⟩
  unfold b at hfn
  have hne := right_ne_zero_of_mul hfn
  have heq : (w ∘ Y.ι.symm) (Y.ι (scalar T (a f))) = 0 := by
    rw [Y.const]
    exact hw.2.1 _
  rw [← he',show b f = Y.ι (scalar T (a f)) * Y.ι f from rfl,
    hw.2.2.1 _ _ (left_ne_zero_of_mul hfn) hne,heq] at hle
  simp only [zero_add,Function.comp_apply,RingEquiv.symm_apply_apply] at hle
  exact (csInf_le hb ⟨f,hf,(map_ne_zero Y.ι).mp hne,rfl⟩).trans hle

end BCHM.Graphs
end
end
