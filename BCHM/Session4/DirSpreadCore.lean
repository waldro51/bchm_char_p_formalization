module

public import BCHM.GraphsSpread
public import BCHM.Session3.GStepsHorizontalThrough
import BCHM.Session3.GStepsFullRun
import BCHM.Session4.DirIso
import BCHM.Session4.DirShiftBase
public import BCHM.Types.Directed
import BCHM.Session4.ExDimension
import BCHM.Session5.DesModels
import BCHM.Session1.Restriction
import StacksFrontier.AlgebraicGeometry.Divisors.PuncturedSpectrumAffineCriterion
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Regard a fixed program as an open program over the single point of the ground field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.Directed
open Filter
variable {k : Type u} [Field k] {X W : Variety k}

private def pointBase (k : Type u) [Field k] : Variety k where
  S := Spec (.of k)
  toSpec := 𝟙 _
  quasiProjective := IsHProjective.isHQuasiProjective
    ⟨0, (projectiveSpaceOver.zeroIsoBase _).inv, inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩

private instance : Subsingleton (pointBase k).S := inferInstanceAs (Subsingleton (PrimeSpectrum k))

private theorem point_regular : Graphs.Regular (pointBase k) := by
  intro x
  rw [Subsingleton.elim x (genericPoint (pointBase k).S)]
  change IsRegularLocalRing (pointBase k).S.functionField
  infer_instance

private theorem point_dense :
    DenseRange (show W.S ⟶ (pointBase k).S from W.toSpec) := by
  apply Function.Surjective.denseRange
  exact fun _ => ⟨genericPoint W.S, Subsingleton.elim (α := (pointBase k).S) _ _⟩

private theorem self_proper (s : Stage W) (D : Divisor s.X) :
    ProperRestriction (𝟙 s.X.S) D D := by
  have hd := realCartierOfFactorial s.fac D
  have hx := s.pair.1.2.1.1
  obtain ⟨G, hg, _, hp⟩ := pullbackExists hx hx (Modification.identity s.X) D hd
  have he : G = D := Finsupp.ext fun F => hp F F rfl
  subst G
  exact NV.pullProper (Modification.identity s.X) hx hx hd hg

private def fullSpread (s : Stage W) : Graphs.Spread W :=
  ⟨W,𝟙 _,inferInstance,Category.id_comp _,s⟩

private def fullSteps (r : Run W) :
    Graphs.OpenSteps (show W.S ⟶ (pointBase k).S from W.toSpec) where
  S i := fullSpread (r.s i)
  r := r.u
  pos := r.pos
  mono := r.mono
  openBase _ := ⟨⊤, Set.ext fun x => ⟨fun _ => trivial, fun _ => ⟨x,rfl⟩⟩⟩
  R i := r.s (i+1)
  w := r.w
  shrink i := by
    let s := r.s (i+1)
    refine ⟨𝟙 W.S, 𝟙 s.X.S, inferInstanceAs (IsOpenImmersion (𝟙 W.S)), Category.id_comp _,
      inferInstanceAs (IsOpenImmersion (𝟙 s.X.S)), ?_, ?_,
      self_proper s s.K, self_proper s s.B, self_proper s s.C⟩
    · exact (Category.id_comp s.π).trans (Category.comp_id _).symm
    · exact Set.ext fun x => ⟨fun _ => ⟨_,rfl⟩, fun _ => ⟨x,rfl⟩⟩

private theorem horizontal (r : Run W) (i : ℕ) (x : (r.s i).X.S) :
    (fullSteps r).horizontal i x := Subsingleton.elim (α := (pointBase k).S) _ _

variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p] (hp : p.Prime)
    (r : Run W) (hr : InRange p (r.s 0).X)
include alg ch hp hr

theorem source_strata :
    ∀ᶠ i in atTop, ∀ x, Stratum (r.s i).B (closure {x}) → IsoAt (r.w i).f.f ((r.w i).f.f x) := by
  filter_upwards [(fullSteps r).horizontalStrata hp hr (Category.comp_id _) point_regular
    point_dense] with i hi
  exact fun x => hi x (horizontal r i x)

private theorem prime_dimension (s : Stage W) (P : Prime s.X) :
    ∃ n : ℕ, topologicalKrullDim P.locus = n := by
  obtain ⟨r,hr, _⟩ := s.pair.1.2.1.2.1
  have ht : topologicalKrullDim P.locus ≠ ⊤ :=
    ne_of_lt (Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans_lt
      (hr.trans_lt (lt_top_iff_ne_top.mpr (natCast_ne_top_withBot _))))
  have hb : topologicalKrullDim P.locus ≠ ⊥ := fun e =>
    ((topologicalKrullDim_eq_bot_iff_isEmpty _).mp e).false
      ⟨P.val,subset_closure (Set.mem_singleton _)⟩
  exact ⟨_, eq_natCast_unbotD_toNat hb ht⟩

theorem source_floor_from_strata
    (avoid : ∀ {U : Variety k} {f : W.S ⟶ U.S} (D : Graphs.OpenSteps f),
    InRange p (D.S 0).stage.X → topologicalKrullDim (D.S 0).stage.X.S = topologicalKrullDim (r.s 0).X.S →
    f ≫ U.toSpec = W.toSpec → Graphs.Regular U → DenseRange f →
    ∀ t, D.controlled t → ∀ d, ∀ᶠ i in atTop, ¬ D.touches i d)
    (hc : r.Controlled) {t : ℝ} (hu : Tendsto r.u atTop (𝓝 t))
    (hd : Dlt (r.s 0).K ((r.s 0).B+t • (r.s 0).C))
    (ha : AmpleFraction (r.s 0).π ((r.s 0).B+t • (r.s 0).C)) :
    ∀ᶠ i in atTop, ∀ x ∈ FloorLocus (r.s i).B, IsoAt (r.w i).f.f ((r.w i).f.f x) := by
  have hall (d : ℕ) : ∀ᶠ i in atTop, ¬ (fullSteps r).touches i d :=
    avoid (fullSteps r) hr rfl (Category.comp_id _) point_regular point_dense t ⟨hc.1,hc.2,hu,hd,ha⟩ d
  have hev : ∀ᶠ i in atTop, ∀ d ∈ Finset.range (p+1), ¬ (fullSteps r).touches i d :=
    (eventually_all_finset _).mpr fun d _ => hall d
  have hbound (i : ℕ) : InRange p (r.s i).X := by
    induction i with
    | zero => exact hr
    | succ i ih =>
      have he := (Session4.dimensionOfModification (r.w i).b).symm.trans
        (Session4.dimensionOfModification (r.w i).a)
      exact ⟨hr.1, he.trans_lt ih.2⟩
  filter_upwards [hev] with i hi
  intro x hx
  obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨n,hn⟩ := prime_dimension hp r hr (r.s i) P
  have hle : (n : WithBot ℕ∞) ≤ p := hn.symm.le.trans
    ((topologicalKrullDim_subspace_le _ _).trans (hbound i).2.le)
  have hm : n ≤ p := by exact_mod_cast hle
  have hs : Stratum (r.s i).B P.locus := by
    refine ⟨{P},Finset.singleton_nonempty P,by simpa using hP,
      isIrreducible_singleton.closure,?_,fun _ _ h _ => h P (Finset.mem_singleton_self _)⟩
    simp
  by_contra hn'
  exact hi n (Finset.mem_range.mpr (by omega))
    ⟨x,P.locus,horizontal r i x,hx,hs,hn,hn'⟩

theorem source_floor_of_through {n : ℕ} (ih : Through.{u} p (n-1))
    (dim : topologicalKrullDim (r.s 0).X.S = n)
    (hc : r.Controlled) {t : ℝ} (hu : Tendsto r.u atTop (𝓝 t))
    (hd : Dlt (r.s 0).K ((r.s 0).B+t • (r.s 0).C))
    (ha : AmpleFraction (r.s 0).π ((r.s 0).B+t • (r.s 0).C)) :
    ∀ᶠ i in atTop, ∀ x ∈ FloorLocus (r.s i).B, IsoAt (r.w i).f.f ((r.w i).f.f x) := by
  exact source_floor_from_strata hp r hr
    (fun D hd he _ _ _ t hc d => D.stratum_of_through hp ih hd (he.trans dim) t hc d)
    hc hu hd ha

/-- Only the lower-dimensional program enters the stopping argument.
The two sides of the wall agree away from the changing locus. -/
theorem no_floor_run_of_through {n : ℕ} (ih : Through.{u} p (n-1))
    (dim : topologicalKrullDim (r.s 0).X.S = n)
    (hc : r.Controlled) {t : ℝ} (hu : Tendsto r.u atTop (𝓝 t))
    (hd : Dlt (r.s 0).K ((r.s 0).B+t • (r.s 0).C))
    (ha : AmpleFraction (r.s 0).π ((r.s 0).B+t • (r.s 0).C)) :
    ¬ ∀ i, (r.w i).FloorNegative := by
  obtain ⟨i,hi⟩ := (source_floor_of_through hp r hr ih dim hc hu hd ha).exists
  intro hn
  apply Graphs.not_negative_of_avoids (r.w i) _ (hn i)
  refine ⟨hi,?_⟩
  intro y hy
  obtain ⟨Q,hQ,hy⟩ := Set.mem_iUnion₂.mp hy
  let w := r.w i
  have := isProper_of_isProjectiveMorphism _ w.b.projective.1
  have he : w.b.f '' (overPrime w Q).locus = Q.locus := by
    rw [Prime.locus,Prime.locus,← w.b.f.isClosedMap.closure_image_eq_of_continuous
      w.b.f.continuous,Set.image_singleton,overPrime_eq]
  rw [← he] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  apply iso_other w
  rw [← Scheme.Hom.comp_apply,← w.comm,Scheme.Hom.comp_apply]
  apply hi
  exact Set.mem_iUnion₂.mpr ⟨preceding w Q,(preceding_coeff w Q).symm.trans hQ,
    ((specializes_iff_mem_closure.mpr hz).map w.a.f.continuous).mem_closure⟩

end BCHM.Directed
end
