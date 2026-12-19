module

public import BCHM.ComparisonStages
public import BCHM.Session2.WallPassed
import BCHM.Session2.WallContraction
import BCHM.Session2.ResolutionPencilAffine
public import BCHM.Session2.FinalFan
public import BCHM.Session3.GStepsSupport
import BCHM.Session5.AmpleSums
import BCHM.Session5.SteinBase
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The affine complement of the wall. On a contracted curve the current
component has negative degree. At an interior step the next one has positive
degree, so the curve meets both. No other component passes through such a
point. At the initial step separation from the current component suffices. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
open Session1 WallStart WallNumbers
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {m : ℕ} {F : Fan m} {i : Fin m} {T : FanModel F W}

theorem effective (T : FanModel F W) (i : Fin m) : 0 ≤ wall F T.E i := by
  unfold wall
  exact Finset.sum_nonneg fun j _ => by
    split
    · exact le_rfl
    split
    · exact FanBase.left_eff _ _ _
    exact FanBase.right_eff _ _ _

theorem index [IsAlgClosed k] (x : T.Y.S) (hx : x ∈ support (wall F T.E i)) :
    ∃ l, (l < i.castSucc ∨ i.succ < l) ∧ x ∈ (T.E l).locus := by
  obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp hx
  rw [Finsupp.mem_support_iff,wall,Finsupp.finsetSum_apply] at hP
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
  split at hj
  · exact (hj rfl).elim
  split at hj
  next h =>
    obtain ⟨l,hl,he⟩ := leftIndex T j x (Set.mem_iUnion₂.mpr
      ⟨P,Finsupp.mem_support_iff.mpr hj,hx⟩)
    exact ⟨l,Or.inl (hl.trans_le h),he⟩
  next h =>
    obtain ⟨l,hl,he⟩ := rightIndex T j x (Set.mem_iUnion₂.mpr
      ⟨P,Finsupp.mem_support_iff.mpr hj,hx⟩)
    exact ⟨l,Or.inr (lt_of_le_of_lt (show i.succ ≤ j from lt_of_not_ge h) hl),he⟩

theorem support_iff [IsAlgClosed k] (x : T.Y.S) :
    x ∈ support (wall F T.E i) ↔ ∃ l, (l < i.castSucc ∨ i.succ < l) ∧ x ∈ (T.E l).locus := by
  refine ⟨index _,?_⟩
  rintro ⟨l,hl,hx⟩
  refine Set.mem_iUnion₂.mpr ⟨T.E l,Finsupp.mem_support_iff.mpr ?_,hx⟩
  intro he
  let φ : Divisor T.Y →ₗ[ℝ] ℝ := Finsupp.lapply (T.E l)
  change φ (∑ j, term F T.E i j) = 0 at he
  rw [map_sum] at he
  have hnn (j) (_ : j ∈ Finset.univ) : 0 ≤ φ (term F T.E i j) := by
    unfold term
    split
    · simp
    split
    · exact FanBase.left_eff F T.E j (T.E l)
    exact FanBase.right_eff F T.E j (T.E l)
  have hz (j) := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp he j (Finset.mem_univ _)
  have hh : φ (T.E l).divisor = 0 := hl.elim (leftZero _ φ hz l) (rightZero _ φ hz l)
  change (T.E l).divisor (T.E l) = 0 at hh
  simp [Prime.divisor] at hh

theorem awayPair [IsAlgClosed k] (x : T.Y.S) (hx : x ∈ (T.E i.castSucc).locus)
    (hx' : i.val = 0 ∨ x ∈ (T.E i.succ).locus) :
    x ∉ support (wall F T.E i) := by
  intro he
  obtain ⟨j,hj,h⟩ := index x he
  have hi : i.castSucc.val = i.val := rfl
  have hi' : i.succ.val = i.val + 1 := rfl
  rcases hj with hj|hj
  · exact Set.disjoint_left.mp (T.apart j i.succ (by omega)) h (hx'.resolve_left (by omega))
  exact Set.disjoint_left.mp (T.apart i.castSucc j (by omega)) hx h


/-- The chart depends only on the support of the wall. -/
structure Datum (T : FanModel F W) (i : Fin m) where
  V : Variety k
  g : Modification T.Y V
  v : Modification V W
  M : Divisor V
  comm : g.f ≫ v.f = T.f.f
  proper : Small g ∧ Contraction g.f ∧ (IsIso g.f ∨ RankOne g.f)
  negative : Ample g.f (-T.total) ∧ Ample g.f (-(T.E i.castSucc).divisor)
  H : Divisor T.Y
  wallClass : Ample v.f M ∧ PullsTo g M H
  rational : RationalDiv H
  eff : 0 ≤ H
  supp : support H = support (wall F T.E i)

def datum (A : WallMap T i) : Datum T i :=
  ⟨A.V,A.g,A.v,A.M,A.comm,A.proper,A.negative,_,A.wallClass,
    FinalFan.wallRational T i,effective T i,rfl⟩

namespace Datum
variable (A : Datum T i)

theorem ample (hy : IsNormal T.Y.S) : ∃ d : ℕ, 0 < d ∧ AmpleCartier A.v.f (d • A.M) := by
  apply Session5.ampleMultiple _ A.wallClass.1
  intro P
  obtain ⟨Q,hQ⟩ := (A.g.primeOver A.proper.2.1.2.1 P).exists
  rw [← A.wallClass.2.pushesTo A.proper.2.1.2.1 hy P Q hQ]
  exact A.rational Q

theorem nonneg (hy : IsNormal T.Y.S) : 0 ≤ A.M := by
  intro P
  obtain ⟨Q,hQ⟩ := (A.g.primeOver A.proper.2.1.2.1 P).exists
  rw [← A.wallClass.2.pushesTo A.proper.2.1.2.1 hy P Q hQ]
  exact A.eff Q

theorem supportPull (hy : IsNormal T.Y.S) :
    support (wall F T.E i) = A.g.f ⁻¹' support A.M := by
  obtain ⟨d,hd,ha⟩ := ample A hy
  rw [← A.supp]
  exact Graphs.pull_support_eq A.proper.2.1.2.1 hy ⟨d,hd,ha.1⟩ (nonneg A hy) A.wallClass.2

def chart : A.V.S.Opens := ⟨_,(Graphs.support_closed A.M).isOpen_compl⟩

theorem contains [IsAlgClosed k] (hy : IsNormal T.Y.S) (j : Fin (m+1)) (hj : j = i.castSucc ∨ j = i.succ) :
    A.g.f (T.E j).val ∈ chart A := by
  change (T.E j).val ∉ A.g.f ⁻¹' support A.M
  rw [← supportPull A hy]
  intro h
  obtain ⟨l,hl,he⟩ := index _ h
  have hle := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr he)
  have hlt := lt_of_le_not_ge hle (fun hge => by
    have e := T.distinct (Subtype.ext ((Scheme.le_iff_specializes.mp hle).antisymm
      (Scheme.le_iff_specializes.mp hge)).eq)
    have hi : i.castSucc.val = i.val := rfl
    have hi' : i.succ.val = i.val + 1 := rfl
    omega)
  have := Order.coheight_add_one_le hlt
  rw [(T.E j).property,(T.E l).property] at this
  norm_num at this

theorem affine [IsAlgClosed k] [IsAffine W.S] (hy : IsNormal T.Y.S) : IsAffineOpen (chart A) := by
  have := isProper_of_isProjectiveMorphism A.v.f A.v.projective.1
  have : Nonempty (chart A) := ⟨⟨_,contains A hy i.castSucc (.inl rfl)⟩⟩
  obtain ⟨d,hd,ha⟩ := ample A hy
  obtain ⟨n,hn,hN⟩ := PencilReturn.amplePower ha
  have hs : IsSection (n • d • A.M) ⊤ 1 1 := by
    apply (unroundedSectionTest _ _ _ _ one_ne_zero).mpr
    intro P _
    simpa [ord] using (show 0 ≤ (n • d • A.M) P from nsmul_nonneg (nsmul_nonneg (nonneg A hy) d) n P)
  apply PencilReturn.affine_of_system A.proper.2.1.2.1 A.v.f hN one_ne_zero hs
  intro x
  constructor
  · intro hx
    refine ⟨one_ne_zero,chart A,hx,fun P hP => ?_⟩
    have he : A.M P = 0 := by_contra fun hh => hP (Graphs.support_of_coeff hh)
    simp [ord,he]
  rintro ⟨_,V,hV,he⟩ hx
  obtain ⟨P,hP,hx'⟩ := Set.mem_iUnion₂.mp hx
  have hv := he P ((specializes_iff_mem_closure.mpr hx').mem_open V.isOpen hV)
  exact Finsupp.mem_support_iff.mp hP (by simpa [ord,nsmul_eq_mul,hn.ne',hd.ne'] using hv)



end Datum

variable (A : WallMap T i)

def chart : A.V.S.Opens := (datum A).chart

theorem ample (hy : IsNormal T.Y.S) : ∃ d : ℕ, 0 < d ∧ AmpleCartier A.v.f (d • A.M) :=
  (datum A).ample hy

theorem nonneg (hy : IsNormal T.Y.S) : 0 ≤ A.M := (datum A).nonneg hy

theorem supportPull (hy : IsNormal T.Y.S) :
    support (wall F T.E i) = A.g.f ⁻¹' support A.M := (datum A).supportPull hy

theorem contains [IsAlgClosed k] (hy : IsNormal T.Y.S) (j : Fin (m+1)) (hj : j = i.castSucc ∨ j = i.succ) :
    A.g.f (T.E j).val ∈ chart A := (datum A).contains hy j hj

theorem affine [IsAlgClosed k] [IsAffine W.S] (hy : IsNormal T.Y.S) : IsAffineOpen (chart A) :=
  (datum A).affine hy

private theorem primeLocus (P : Prime X) : support P.divisor = P.locus := by
  ext x
  simp [support,Prime.divisor,Finsupp.mem_support_iff]

theorem meets [IsAlgClosed k] (s : State D T i.castSucc) (pos : 0 ≤ D.ρ)
    (C : Curve T.Y) (hc : C.Vertical A.g.f) :
    ∃ x : C.T.S, A.g.f (C.f x) ∈ chart A := by
  let L := standard (s.stage pos)
  have hy := s.dlt.1.2.1.1
  have hv := A.proper.2.1.2.1
  obtain ⟨hL,hE⟩ := signs L A.g A.v hv A.comm A.wallClass.1 A.wallClass.2 hc
  have ht : C.f (genericPoint C.T.S) ∈ (T.E i.castSucc).locus := by
    by_contra he
    exact hE.not_ge (effective_degree hy C (realCartierOfFactorial T.fac _)
      (primeEffective _) (by rw [primeLocus]; exact he))
  have hm (x : C.T.S) : C.f x ∈ (T.E i.castSucc).locus :=
    ((genericPoint_specializes x).map C.f.continuous).mem_closed isClosed_closure ht
  suffices ∃ x : C.T.S, i.val = 0 ∨ C.f x ∈ (T.E i.succ).locus by
    obtain ⟨x,hx⟩ := this
    refine ⟨x,?_⟩
    change C.f x ∉ A.g.f ⁻¹' support A.M
    rw [← supportPull A hy]
    exact awayPair _ (hm x) hx
  by_cases hi : i.val = 0
  · exact ⟨genericPoint C.T.S,.inl hi⟩
  obtain ⟨h,hw⟩ := face L A.g A.v hv A.comm A.wallClass.1 A.wallClass.2 (curve_mem hc)
  have hd := (degrees L h hw).2
  simp only [Curve.cls,if_pos (realCartierOfFactorial T.fac _)] at hd
  have hp : 0 < degree C (T.E i.succ).divisor :=
    hd.symm ▸ mul_pos (slopePos F D.ρ pos i.castSucc (show 0 < i.val from Nat.pos_of_ne_zero hi)) hL
  by_contra! hh
  exact hp.ne' (zeroAway hy C _ (T.fac _ (primeIntegral _)) (fun x => by
    rw [primeLocus]; exact (hh x).2))

set_option backward.isDefEq.respectTransparency false in
theorem isoAtOfFiniteFibre (g : X.S ⟶ Y.S) (hc : Contraction g)
    (y : Y.S) (h : (g ⁻¹' {y}).Finite) : IsoAt g y := by
  have := isProper_of_isProjectiveMorphism _ hc.1.1
  obtain ⟨O,ho,hh⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton g y h
  obtain ⟨V,hV,hy,hs⟩ := exists_isAffineOpen_mem_and_subset ho
  have hfin : AlgebraicGeometry.IsFinite (g ∣_ V) := by
    have hh' := IsZariskiLocalAtTarget.restrict (P := @AlgebraicGeometry.IsFinite)
      hh (O.ι ⁻¹ᵁ V)
    rw [MorphismProperty.arrow_mk_iso_iff (P := @AlgebraicGeometry.IsFinite)
      (morphismRestrictRestrict _ _ _), Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι,inf_eq_right.mpr (show V ≤ O from hs)] at hh'
    exact hh'
  let := hfin
  have : IsAffine V.toScheme := hV
  have hu := isAffine_of_isAffineHom (g ∣_ V)
  have hiff : IsIso (g ∣_ V) ↔ IsIso (g.app V) := by
    refine (HasAffineProperty.iff_of_isAffine (P := .isomorphisms _)).trans <|
      (and_iff_right hu).trans ?_
    rw [Scheme.Hom.app_eq_appLE]
    simp only [morphismRestrict_app', TopologicalSpace.Opens.map_top]
    congr! <;> simp [Scheme.Opens.toScheme_presheaf_obj]
  exact ⟨V,hy,hiff.mpr (hc.2.2.2 V)⟩


theorem Datum.coversOfMeets [IsAlgClosed k] (B' : Datum T i)
    (hm : ∀ C : Curve T.Y, C.Vertical B'.g.f → ∃ x : C.T.S, B'.g.f (C.f x) ∈ B'.chart)
    (y : B'.V.S) (hy : ¬ IsoAt B'.g.f y) : y ∈ B'.chart := by
  let B : B'.V.S.Opens := ⟨{y | IsoAt B'.g.f y},isOpen_iff_forall_mem_open.mpr (by
    rintro z ⟨V,hz,hV⟩
    exact ⟨V,fun _ ht => ⟨V,ht,hV⟩,V.isOpen,hz⟩)⟩
  by_contra hn
  have := NR.varietyFiniteType B'.V
  have := LocallyOfFiniteType.jacobsonSpace B'.V.toSpec
  obtain ⟨z,⟨hz,hz'⟩,hzc⟩ := nonempty_inter_closedPoints
    (Z := (B : Set B'.V.S)ᶜ ∩ (B'.chart : Set B'.V.S)ᶜ) ⟨y,hy,hn⟩
    ((B.isOpen.isClosed_compl.inter (B'.chart).isOpen.isClosed_compl).isLocallyClosed)
  apply hz
  apply isoAtOfFiniteFibre _ B'.proper.2.1
  apply NV.finiteFibreNoCurve B'.g.projective z hzc
  intro C hc
  obtain ⟨x,hx⟩ := hm C (fun a b => (hc a).trans (hc b).symm)
  exact hz' (hc x ▸ hx)

theorem covers [IsAlgClosed k] (s : State D T i.castSucc) (pos : 0 ≤ D.ρ)
    (y : A.V.S) (hy : ¬ IsoAt A.g.f y) : y ∈ chart A :=
  (datum A).coversOfMeets (meets A s pos) y hy

end BCHM.Comparison.WallChart
end
