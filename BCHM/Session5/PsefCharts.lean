module

public import BCHM.Session5.DesTwist
public import BCHM.Session1.BBAffine
public import BCHM.Session1.ChartDivisor
import BCHM.Session1.BBLocal
import BCHM.Session1.BoundedAmple
import BCHM.Session1.ProjectiveAmple
import BCHM.Session5.Avoid
import BCHM.Session5.Centre
import StacksFrontier.AlgebraicGeometry.SectionExtension.Ample
import StacksFrontier.AlgebraicGeometry.Blowup.BlowUpIsProjective
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.Tactic.Linarith

/-! Relative homogeneous coordinates over an arbitrary quasi-projective
base. Start with affine nonvanishing charts. Add the generators of each
chart ring as ratios of sections. Properness over the base gives the
inverse ratios needed on the extra charts, after adjoining the base field
of rational functions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Standard
open BB
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X U Y : Variety k}

open Stacks.Ample Stacks.SectionExtension Stacks.ProjectiveFromSections
  Session1.ChartDivisor in
theorem affineSystemExists (hx : IsNormal X.S) : ∃ D : Divisor X, AffineSystem D := by
  obtain ⟨_,L,hL,hA⟩ :=
    Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective X.toSpec X.quasiProjective
  have ha := Stacks.HProjective.isAmple_of_isRelativelyAmple_of_isAffine X.toSpec L hA
  obtain ⟨n,a,hn,_⟩ := exists_pos_affine_nvOpen L ha (genericPoint X.S)
  obtain ⟨N,_,F,c,_,_,_,haff,hcov⟩ := exists_common_degree_affine_cover L ha hn a
  choose z hz using fun i => exists_tensorPow_section_nonvanishingLocus_eq L N (c i)
  have hc (x : X.S) : ∃ i, x ∈ nvCover z i := by
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hcov (show x ∈ (⊤ : X.S.Opens) from trivial))
    have hi' : x ∈ Stacks.AmpleFiniteAvoidance.nvLocus L (c i) := hi
    rw [← hz i] at hi'
    exact ⟨i,hi'⟩
  obtain ⟨b,_⟩ := live_cover z hc (genericPoint X.S)
  obtain ⟨D,he⟩ := exists_divisor z hc b
  refine ⟨D,fun x => ?_,fun x => ?_⟩
  · obtain ⟨i,hi⟩ := live_cover z hc x
    exact ⟨_,_,hi,quot_ne z i b,he i⟩
  · obtain ⟨j,hj⟩ := live_cover z hc x
    refine ⟨quot z b j,nvCover z j.val,hj,quot_ne _ _ _,Or.inr ?_,?_,
      fun y => (generates_iff z hx hc b j he y).symm⟩
    · intro P _
      obtain ⟨i,hi⟩ := live_cover z hc P.val
      rw [Nat.cast_one,one_mul,he i P hi,Int.floor_intCast,add_comm]
      have h := quot_ord z i j P hi
      rw [← quot_mul z i b j,ord,Scheme.ord_mul (quot_ne z _ _) (quot_ne z _ _)] at h
      exact h
    · have eq : nvCover z j.val = Stacks.AmpleFiniteAvoidance.nvOpen L (c j.val) :=
        Opens.ext (hz j.val)
      rw [eq]
      exact haff _

theorem affineSystemAmple {A : Divisor X} (ha : AffineSystem A) (π : X.S ⟶ U.S) :
    Ample π A := by
  refine Session1.ampleOfCartier ⟨ha.1,fun V x hx => ?_⟩
  obtain ⟨s,O,ho,_,hs,hO,hg⟩ := ha.2 x
  have : IsAffine O := hO
  have := U.quasiProjective.isSeparated
  have h : IsAffineHom (O.ι ≫ π) := IsAffineHom.of_comp _ U.toSpec
  exact ⟨1,s,O ⊓ π ⁻¹ᵁ V.val,one_pos,hs.imp_right (fun h P _ => h P trivial),
    ⟨ho,hx⟩,Session1.affine_inter_chart h V,
    fun y => and_comm.trans (and_congr_right fun _ => hg y)⟩

private theorem generators (U : X.S.Opens) [Nonempty U]
    (hu : IsAffineOpen U) :
    ∃ s : Finset X.F, (∀ z ∈ s, z ≠ 0 ∧ ∃ t : Γ(X.S,U), X.S.germToFunctionField U t = z) ∧
      ∀ y : Γ(X.S,U), X.S.germToFunctionField U y ∈ Algebra.adjoin k (s : Set X.F) := by
  have := NR.varietyFiniteType X
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let a := X.toSpec.appLE ⊤ U (by simp)
  let g := a.hom.comp e.hom
  let : Algebra k Γ(X.S,U) := g.toAlgebra
  have he : e.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso e).2
  have hf : Algebra.FiniteType k Γ(X.S,U) :=
    (X.toSpec.finiteType_appLE (isAffineOpen_top _) hu _).comp he
  let f := (X.S.germToFunctionField U).hom
  have hc (z : k) : f (algebraMap k Γ(X.S,U) z) = algebraMap k X.F z :=
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  obtain ⟨s,hs⟩ := hf.1
  let T := (s.image f).erase 0
  let F := Algebra.adjoin k (T : Set X.F)
  refine ⟨T, fun z hz => ?_, fun y => ?_⟩
  · obtain ⟨hn, h⟩ := Finset.mem_erase.mp hz
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    exact ⟨hn, x, hx⟩
  · change f y ∈ F
    have h : y ∈ Algebra.adjoin k (s : Set Γ(X.S,U)) := by rw [hs]; trivial
    induction h using Algebra.adjoin_induction with
    | mem y hy =>
      by_cases h0 : f y = 0
      · rw [h0]; exact F.zero_mem
      exact Algebra.subset_adjoin (Finset.mem_erase.mpr ⟨h0, Finset.mem_image_of_mem f hy⟩)
    | algebraMap z => rw [hc]; exact F.algebraMap_mem z
    | add x y _ _ hx hy => rw [map_add]; exact F.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact F.mul_mem hx hy

variable {H : Divisor X}

theorem extendAffine {s z : X.F} {U : X.S.Opens} [Nonempty U]
    (hs : Chart H s U) (hz : z ≠ 0) (hr : ∃ t : Γ(X.S,U), X.S.germToFunctionField U t = z) :
    ∀ᶠ n : ℕ in atTop, IsSection (n • H) ⊤ 1 (z*s^n) := by
  obtain ⟨t,ht⟩ := hr
  have ht0 : t ≠ 0 := by intro h; apply hz; rw [← ht, h, map_zero]
  obtain ⟨hs0,hs',_,he⟩ := hs
  have h (P : Prime X) : 0 ≤ (ord P s : ℝ) + H P := by
    simpa using (unroundedSectionTest _ _ _ _ hs0).mp hs' P trivial
  have hP (P : Prime X) : ∀ᶠ n : ℕ in atTop,
      0 ≤ (ord P z : ℝ) + (n : ℝ)*((ord P s : ℝ) + H P) := by
    by_cases hu : P.val ∈ U
    · have ho : 0 ≤ ord P z := by
        rw [← ht]
        exact Scheme.ord_algebraMap_section_nonneg (⟨P.val,hu⟩ : U) ht0
      exact Eventually.of_forall fun n => add_nonneg (by exact_mod_cast ho)
        (mul_nonneg (Nat.cast_nonneg n) (h P))
    have hp := (h P).lt_of_ne fun hh => hu ((he _).mpr
      (Bounded.generatesAtPrime hs0 (by simpa using hh.symm)))
    have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_mul_const hp
    exact (ht.eventually (eventually_ge_atTop (-(ord P z : ℝ)))).mono fun _ hn =>
      neg_le_iff_add_nonneg'.mp hn
  filter_upwards [(finiteOrderSupport z).eventually_all.mpr fun P _ => hP P] with n hn
  apply (unroundedSectionTest _ _ _ _ (mul_ne_zero hz (pow_ne_zero _ hs0))).mpr
  intro P _
  have hh : 0 ≤ (ord P z : ℝ) + (n : ℝ)*((ord P s : ℝ) + H P) := by
    by_cases h0 : ord P z = 0
    · simpa [h0] using mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (h P)
    exact hn P h0
  unfold ord at *
  rw [Scheme.ord_mul hz (pow_ne_zero _ hs0), Scheme.ord_pow, Finsupp.smul_apply, nsmul_eq_mul]
  push_cast
  linarith

variable {f : X.S ⟶ Y.S} [Algebra Y.F X.F]

private theorem inverseRelative (hx : IsNormal X.S) (hf : ProjectiveOver f)
    (h : Compat f)
    (T : Set X.F) (gen : ∀ x : X.S, ∃ w ∈ T, GeneratesAt H 1 w x)
    {s u : X.F} (hs : s ∈ T) (hs0 : s ≠ 0) (hu0 : u ≠ 0)
    (hu : IsSection H ⊤ 1 (u^2/s)) :
    u/s ∈ Algebra.adjoin Y.F ((· / u) '' T) := by
  let A := Algebra.adjoin Y.F ((· / u) '' T)
  let a : A.toSubring := ⟨s/u, Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩
  suffices h : IsUnit a by
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
    have he : s/u * (b.val : X.F) = 1 := congrArg Subtype.val hb
    rw [← inv_div, inv_eq_of_mul_eq_one_right he]
    exact b.property
  by_contra hn
  obtain ⟨V, hA, hV⟩ := Ideal.image_subset_nonunits_valuationSubring
    (Ideal.span {a}) (mt Ideal.span_singleton_eq_top.mp hn)
  have hnu : s/u ∈ V.nonunits := hV ⟨a, Ideal.subset_span (Set.mem_singleton a), rfl⟩
  have := isProper_of_isProjectiveMorphism f hf.1
  obtain ⟨O,hO,hf',_⟩ := exists_isAffineOpen_mem_and_subset
    (show f (genericPoint X.S) ∈ (⊤ : Y.S.Opens) from trivial)
  have : Nonempty O := ⟨⟨_,hf'⟩⟩
  have : Nonempty (f ⁻¹ᵁ O) := ⟨⟨_,hf'⟩⟩
  obtain ⟨x,_,hx'⟩ := Residues.centre f ⟨O,hO⟩ (RingHom.id X.F) V
    (fun c => by
      change X.S.germToFunctionField _ (f.app O c) ∈ V
      rw [← h.section]
      exact hA (A.algebraMap_mem _))
  change ∀ a : X.S.presheaf.stalk x, algebraMap _ X.S.functionField a ∈ V at hx'
  obtain ⟨w, hw, hw0, U, hxU, he⟩ := gen x
  obtain ⟨r, hr⟩ := Session1.germ_of_order_nonneg hx hxU (u^2/s/w)
    (fun P hP => ratioOrder hw0 (div_ne_zero (pow_ne_zero _ hu0) hs0) hu P (he P hP))
  have hw' : w/u ∈ V := hA (Algebra.subset_adjoin (s := (· / u) '' T) ⟨w, hw, rfl⟩)
  have hu' := hx' r
  rw [hr] at hu'
  have hi : u^2/s/w * (w/u) ∈ V := mul_mem hu' hw'
  rw [div_mul_div_cancel₀ hw0, div_right_comm, sq, mul_div_cancel_right₀ _ hu0] at hi
  exact (V.inv_mem_nonunits_iff.mp (by rw [inv_div]; exact hnu)).elim
    (div_ne_zero hu0 hs0) (fun h => h hi)

set_option maxHeartbeats 1500000 in
theorem chartsExist (hx : IsNormal X.S) (hf : ProjectiveOver f) (h : Compat f) :
    ∃ (A : Divisor X) (n : ℕ) (s : Fin n → X.F), AffineSystem A ∧ RelativeCharts f A s := by
  obtain ⟨D,hD⟩ := affineSystemExists hx
  choose s U hxU hs using hD.2
  have : ∀ x, Nonempty (U x) := fun x => ⟨⟨x, hxU x⟩⟩
  have hc (x : X.S) : ∃ S : Finset X.F, 1 ∈ S ∧
      (∀ z ∈ S, z ≠ 0 ∧ ∃ t : Γ(X.S,U x), X.S.germToFunctionField (U x) t = z) ∧
      ∀ y : Γ(X.S,U x), X.S.germToFunctionField (U x) y ∈ Algebra.adjoin k (S : Set X.F) := by
    have : Nonempty (U x) := this x
    obtain ⟨S,hS,hr⟩ := generators _ (hs x).2.2.1
    refine ⟨insert 1 S, Finset.mem_insert_self _ _, fun z hz => ?_, fun y => ?_⟩
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨one_ne_zero,1,map_one (X.S.germToFunctionField _).hom⟩
      exact hS z hz
    · exact Algebra.adjoin_mono (show (S : Set X.F) ⊆ ↑(insert 1 S) from
        fun _ h => Finset.mem_insert_of_mem h) (hr y)
  choose S h1 hS hr using hc
  have := X.compact
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (U x : Set X.S)) (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ I, ∀ z ∈ S i,
      IsSection (n • D) ⊤ 1 (z * s i ^ n) ∧ IsSection (n • D) ⊤ 1 (z^2 * s i ^ n) := by
    refine I.finite_toSet.eventually_all.mpr fun i _ =>
      (S i).finite_toSet.eventually_all.mpr fun z hz => ?_
    obtain ⟨hz0, t, ht⟩ := hS i z hz
    exact (extendAffine (hs i) hz0 ⟨t, ht⟩).and
      (extendAffine (hs i) (pow_ne_zero 2 hz0) ⟨t^2, by rw [map_pow, ht]⟩)
  obtain ⟨n, hn, hn0⟩ := (hall.and (eventually_gt_atTop 0)).exists
  let T := I.biUnion fun i => (S i).image (fun z => z * s i ^ n)
  let w := fun j => (T.equivFin.symm j).val
  have hw : Set.range w = (T : Set X.F) := by
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      exact (T.equivFin.symm j).property
    · intro hz
      exact ⟨T.equivFin ⟨z,hz⟩, by simp [w]⟩
  have hmem (i) (hi : i ∈ I) (z) (hz : z ∈ S i) : z * s i^n ∈ T :=
    Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image_of_mem _ hz⟩
  have hbase (i) (hi : i ∈ I) : s i^n ∈ T := by simpa using hmem i hi 1 (h1 i)
  have ht (u) (hu : u ∈ (T : Set X.F)) : u ≠ 0 ∧ IsSection (n • D) ⊤ 1 u := by
    obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    exact ⟨mul_ne_zero (hS i z hz).1 (pow_ne_zero _ (hs i).1), (hn i hi z hz).1⟩
  have gen (x : X.S) : ∃ u ∈ (T : Set X.F), GeneratesAt (n • D) 1 u x := by
    obtain ⟨i,hi,hx'⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ x))
    exact ⟨_,hbase i hi, (((hs i).power hn0).2.2.2 x).mp hx'⟩
  refine ⟨n • D,T.card,w,hD.power hn0,fun j => ht _ (T.equivFin.symm j).property,
    fun x => ?_,fun j B hB d x hx' => ?_⟩
  · obtain ⟨u,hu,hg⟩ := gen x
    obtain ⟨j,rfl⟩ := (show u ∈ Set.range w from hw.symm ▸ hu)
    exact ⟨j,hg⟩
  · have hu : w j ∈ T := (T.equivFin.symm j).property
    obtain ⟨i,hi,h'⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h'
    have hsq : IsSection (n • D) ⊤ 1 ((w j)^2 / (s i^n)) := by
      rw [← he, mul_pow, sq (s i^n), ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ (hs i).1)]
      exact (hn i hi z hz).2
    have heq : Set.range (fun l => w l / w j) = (· / w j) '' (T : Set X.F) := by
      rw [← hw, ← Set.range_comp]
      rfl
    simp only [heq]
    let R := Algebra.adjoin Y.F ((· / w j) '' (T : Set X.F))
    have hw0 := (ht _ hu).1
    have hs0 := pow_ne_zero n (hs i).1
    have hu' := inverseRelative hx hf h (T : Set X.F) gen (hbase i hi) hs0 hw0 hsq
    have hadj (y : Γ(X.S,U i)) : X.S.germToFunctionField (U i) y ∈ R := by
      have hm := hr i y
      generalize X.S.germToFunctionField (U i) y = a at hm ⊢
      induction hm using Algebra.adjoin_induction with
      | mem a ha =>
        have heq : (a * s i^n) / w j * (w j / s i^n) = a := by
          rw [div_mul_div_cancel₀ hw0,mul_div_cancel_right₀ _ hs0]
        exact heq ▸ R.mul_mem (Algebra.subset_adjoin ⟨_,hmem i hi _ ha,rfl⟩) hu'
      | algebraMap c => rw [← h.scalar hf.2]; exact R.algebraMap_mem _
      | add _ _ _ _ hx hy => exact add_mem hx hy
      | mul _ _ _ _ hx hy => exact mul_mem hx hy
    have hm : x / (s i^n)^d ∈ R := by
      apply genericAlgebra h (hs i).2.2.1 _ hadj
      intro p hp
      exact quotientGerm hx (show p.val ∈ f ⁻¹ᵁ B by change f p.val ∈ B; rwa [hp]) hx'
        ((((hs i).power hn0).2.2.2 _).mp p.property)
    have heq' : x / (s i^n)^d * (s i^n / w j)^d = x / w j^d := by
      rw [div_pow,div_mul_div_cancel₀ (pow_ne_zero _ hs0)]
    exact heq' ▸ R.mul_mem hm (R.pow_mem (Algebra.subset_adjoin ⟨_,hbase i hi,rfl⟩) _)

end BCHM.NV.Standard
end
