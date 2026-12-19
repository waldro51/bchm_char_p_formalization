module

public import BCHM.Session1.BBDegree
public import BCHM.Session1.BBHits
public import BCHM.Session1.BBProdAll
public import BCHM.Session1.BBSystem
public import BCHM.Session1.BoundedAmple
public import BCHM.Session1.ChartClearing
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.JacobsonSpace
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ClosedPoint
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
public import StacksFrontier.RingTheory.UniqueFactorizationDomain.HeightOneOrders

/-! An ample divisor relative to a projective variety becomes ample
after adding sufficiently many copies of a pulled-back polarization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Line Products Bounded
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y : Variety k} {f : Y.S ⟶ X.S} {i : X.F →ₐ[k] Y.F}
    {D A : Divisor Y} {H : Divisor X}

theorem pull_chart (h : Pull f i H A) (hy : IsNormal Y.S) {x : X.F} {U : X.S.Opens}
    (hx : Chart H x U) :
    i x ≠ 0 ∧ IsSection A ⊤ 1 (i x) ∧
      ∀ y : Y.S, y ∈ f ⁻¹ᵁ U ↔ GeneratesAt A 1 (i x) y := by
  have ha : i x ≠ 0 := (map_ne_zero_iff _ i.injective).mpr hx.1
  have hv (y : Y.S) : ∃ t : X.F, LocalEquation H (f y) t ∧ LocalEquation A y (i t) ∧
      ∃ u : X.S.presheaf.stalk (f y), algebraMap _ X.S.functionField u = t*x ∧
        algebraMap _ Y.S.functionField (f.stalkMap y u) = i t * i x := by
    obtain ⟨t,ht⟩ := frames_of_cartier h.source (f y)
    obtain ⟨u,hu⟩ := Pairing.section_germ h.normal ht hx.2.1
    have he := h.comp.germ y u
    rw [hu] at he
    exact ⟨t,ht,h.frame ht,u,hu,he.symm.trans (map_mul i t x)⟩
  refine ⟨ha,(unroundedSectionTest _ _ _ _ ha).mpr ?_,fun y => ?_⟩
  · intro Q _
    obtain ⟨t,_,⟨Z,hZ,hn,he⟩,u,_,hu⟩ := hv Q.val
    have hw : f.stalkMap Q.val u ≠ 0 :=
      fun hz => (mul_ne_zero hn ha) (by rw [← hu,hz,map_zero])
    rw [Nat.cast_one,one_mul,he Q hZ,add_comm,← Int.cast_add,ord,ord,
      ← Scheme.ord_mul hn ha,← hu]
    exact_mod_cast Scheme.ord_algebraMap_nonneg hw
  obtain ⟨t,ht,ht',u,hu,hu'⟩ := hv y
  change f y ∈ U ↔ _
  rw [hx.2.2.2,unitIff hy ht' _ hu',unitIff h.normal ht _ hu]
  exact (isUnit_map_iff (f.stalkMap y).hom u).symm

set_option maxHeartbeats 800000 in
private theorem extend_chart {s t : Y.F} {U V : Y.S.Opens} {m : ℕ}
    (hs : s ≠ 0) (hs' : IsSection A ⊤ 1 s)
    (hU : ∀ y : Y.S, y ∈ U ↔ GeneratesAt A 1 s y)
    (hm : 0 < m) (ht : t ≠ 0) (ht' : IsSection D U m t) (hv : IsAffineOpen V)
    (hV : ∀ y : Y.S, y ∈ V ↔ y ∈ U ∧ GeneratesAt D m t y) :
    ∀ᶠ n : ℕ in atTop, ∃ z : Y.F, Chart (m • (D+n • A)) z V := by
  have hc (P : Prime Y) (hp : P.val ∈ U) : 0 ≤ (ord P t : ℝ) + (m • D) P := by
    simpa only [Finsupp.smul_apply,nsmul_eq_mul] using (unroundedSectionTest _ _ _ _ ht).mp ht' P hp
  have hz (P : Prime Y) (hp : P.val ∈ U) : (ord P s : ℝ) + A P = 0 := by
    obtain ⟨_,W,hW,hw⟩ := (hU _).mp hp
    simpa using hw P hW
  have hp (P : Prime Y) (_ : P.val ∈ (⊤ : Y.S.Opens)) (h : P.val ∉ U) :
      0 < (ord P s : ℝ) + A P := by
    refine lt_of_le_of_ne (by simpa using (unroundedSectionTest _ _ _ _ hs).mp hs' P trivial)
      (fun he => h ((hU _).mpr (generatesAtPrime hs ?_)))
    simpa using he.symm
  obtain ⟨l,hl⟩ := clear_poles (m • D) A t s ht hs hc hz hp
  have he (n : ℕ) (P : Prime Y) :
      (ord P (t*s^n) : ℝ) + ((m • D)+n • A) P =
        (ord P t : ℝ) + m * D P + n * ((ord P s : ℝ) + A P) := by
    simp only [ord,Scheme.ord_mul ht (pow_ne_zero _ hs),Scheme.ord_pow,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul]
    ring
  filter_upwards [eventually_gt_atTop l] with n hn
  have he' (P : Prime Y) : (ord P (t*s^(m*n)) : ℝ) + (↑(1:ℕ) : ℝ) * (m • (D+n • A)) P =
      (ord P t : ℝ) + m * D P + (↑(m*n):ℝ) * ((ord P s : ℝ) + A P) := by
    rw [Nat.cast_one,one_mul,smul_add,← mul_smul,he]
  have he'' (P : Prime Y) :
      0 ≤ (ord P (t*s^(m*n)) : ℝ) + (↑(1:ℕ) : ℝ) * (m • (D+n • A)) P ∧
      ((ord P (t*s^(m*n)) : ℝ) + (↑(1:ℕ) : ℝ) * (m • (D+n • A)) P = 0 ↔
        P.val ∈ U ∧ (ord P t : ℝ) + m * D P = 0) := by
    rw [he']
    by_cases h : P.val ∈ U
    · simpa [hz P h,h,Finsupp.smul_apply,nsmul_eq_mul] using hc P h
    have hh := hl P trivial
    rw [he] at hh
    have hmn : l < m*n := hn.trans_le (Nat.le_mul_of_pos_left _ hm)
    have hw := mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℝ) |>.mpr hmn) (hp P trivial h)
    refine ⟨by linarith,fun hzero => ?_,fun he => (h he.1).elim⟩
    linarith
  have htt := mul_ne_zero ht (pow_ne_zero (m*n) hs)
  refine ⟨_,htt,(unroundedSectionTest _ _ _ _ htt).mpr (fun P _ => (he'' P).1),hv,fun y => ?_⟩
  rw [hV]
  constructor
  · rintro ⟨hy,_,W,hW,hw⟩
    exact ⟨htt,U ⊓ W,⟨hy,hW⟩,fun P hP => (he'' P).2.mpr ⟨hP.1,hw P hP.2⟩⟩
  rintro ⟨_,W,hW,hw⟩
  have hg (P : Prime Y) (hP : P.val ∈ W) := (he'' P).2.mp (hw P hP)
  exact ⟨(hU y).mpr ⟨hs,W,hW,fun P hP => by simpa using hz P (hg P hP).1⟩,
    ht,W,hW,fun P hP => (hg P hP).2⟩

theorem relative_shift (h : Pull f i H A) (hy : IsNormal Y.S)
    (ha : AffineSystem H) (hd : AmpleCartier f D) :
    ∀ᶠ n : ℕ in atTop, WithAffinePower (D+n • A) := by
  have localChart (y : Y.S) :
      ∃ (m : ℕ) (V : Y.S.Opens), 0 < m ∧ y ∈ V ∧
        ∀ᶠ n : ℕ in atTop, ∃ z : Y.F, Chart (m • (D+n • A)) z V := by
    obtain ⟨s,U,hU,hs⟩ := ha.2 (f y)
    obtain ⟨m,t,V,hm,ht,hV,hv,hV'⟩ := hd.2 ⟨U,hs.2.2.1⟩ y hU
    obtain ⟨hs₀,hs₁,hgen⟩ := pull_chart h hy hs
    exact ⟨m,V,hm,hV,extend_chart hs₀ hs₁ hgen hm ((hV' y).mp hV).2.1 ht hv hV'⟩
  choose m V hm hv ht using localChart
  have := Y.compact
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover
    (fun y => (V y : Set Y.S)) (fun y => (V y).isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y,hv y⟩)
  let d := ∏ y ∈ F, m y
  have hd' : 0 < d := Finset.prod_pos fun y _ => hm y
  filter_upwards [F.finite_toSet.eventually_all.mpr (fun y _ => ht y)] with n hn
  refine ⟨d,hd',Comparison.cartierNat (cartier_add hd.1 (Comparison.cartierNat h.target _)) _,
    fun y => ?_⟩
  obtain ⟨u,hu,hyu⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ y))
  obtain ⟨z,hz⟩ := hn u hu
  obtain ⟨l,he⟩ := (show m u ∣ d from Finset.dvd_prod_of_mem m hu)
  have hl : 0 < l := Nat.pos_of_ne_zero fun e => hd'.ne' (by rw [he,e,mul_zero])
  rw [he,Nat.mul_comm,mul_smul]
  exact ⟨_,_,hyu,hz.power hl⟩
end BCHM.BB.Centres
end

/-! Linear systems with no divisorial base component on a surface. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Products
variable {k : Type u} [Field k] {X Y : Variety k} {ι : Type} {D : Divisor X}

theorem dimension_closed (hd : topologicalKrullDim X.S = 2)
    (x : X.S) (hc : IsClosed ({x} : Set X.S)) :
    ringKrullDim (X.S.presheaf.stalk x) = 2 := by
  have := X.locallyFiniteType
  rw [← topologicalKrullDimAt_eq_krullDimOfRing_stalk k X.S X.toSpec x hc,
    ← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X.S X.toSpec,hd]

theorem primeNotClosed (hd : topologicalKrullDim X.S = 2) (P : Prime X) :
    ¬ IsClosed ({P.val} : Set X.S) := by
  intro hc
  have h := dimension_closed hd P.val hc
  rw [ringKrullDim_stalk_eq_coheight,P.property] at h
  norm_num at h

theorem coheight_of_not_closed (hd : topologicalKrullDim X.S = 2)
    {x : X.S} (hx : ¬ IsClosed ({x} : Set X.S)) : Order.coheight x ≤ 1 := by
  have h : ¬ (closure ({x} : Set X.S)) ⊆ {x} :=
    fun e => hx (Set.Subset.antisymm e subset_closure ▸ isClosed_closure)
  obtain ⟨z,hz,hne⟩ := Set.not_subset.mp h
  have hsp := specializes_iff_mem_closure.mpr hz
  have hlt : z < x := ⟨Scheme.le_iff_specializes.mpr hsp,
    fun hr => hne (Specializes.antisymm (Scheme.le_iff_specializes.mp hr) hsp).eq⟩
  have hle : (Order.coheight z : WithBot ℕ∞) ≤ 2 := by
    rw [← hd,topologicalKrullDim,Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
    exact Order.coheight_le_krullDim _
  have h₂ : Order.coheight x + 1 ≤ (1:ℕ∞) + 1 :=
    (Order.coheight_add_one_le hlt).trans (WithBot.coe_le_coe.mp (by rw [WithBot.coe_add,WithBot.coe_one,one_add_one_eq_two]; exact hle))
  exact (ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp h₂

theorem finiteComplement {Z : Set X.S} (hz : IsClosed Z) (h : Z.Finite)
    {x : X.S} (hx : ¬ IsClosed ({x} : Set X.S)) : x ∉ Z := by
  intro hm
  have := X.locallyFiniteType
  have : JacobsonSpace X.S := LocallyOfFiniteType.jacobsonSpace X.toSpec
  have ht : (closure ({x} : Set X.S) ∩ closedPoints X.S).Finite :=
    h.subset (Set.inter_subset_left.trans (closure_minimal (Set.singleton_subset_iff.mpr hm) hz))
  have he : IsClosed (closure ({x} : Set X.S) ∩ closedPoints X.S) := by
    rw [← Set.biUnion_of_singleton (closure ({x} : Set X.S) ∩ closedPoints X.S)]
    exact ht.isClosed_biUnion fun _ h => h.2
  have hc := JacobsonSpace.closure_inter_closedPoints_eq_closure
    (isClosed_closure (s := ({x} : Set X.S))).isLocallyClosed
  rw [he.closure_eq,closure_closure] at hc
  exact hx (show x ∈ closedPoints X.S from
    (show x ∈ closure ({x} : Set X.S) ∩ closedPoints X.S from hc.symm ▸ subset_closure
      (Set.mem_singleton x)).2)

structure Mobile (D : Divisor X) (w : ι → X.F) : Prop where
  cartier : Cartier D
  sections : ∀ i, IsSection D ⊤ 1 (w i)
  generic : ∃ i, GeneratesAt D 1 (w i) (genericPoint X.S)
  prime : ∀ P : Prime X, ∃ i, GeneratesAt D 1 (w i) P.val

variable {w : ι → X.F}

theorem Mobile.nef [IsAlgClosed k] (h : Mobile D w) (hx : IsNormal X.S)
    (hd : topologicalKrullDim X.S = 2) : AbsNef D := by
  refine ⟨realCartier h.cartier,fun C => ?_⟩
  let x := C.f (genericPoint C.T.S)
  have hc : ¬ IsClosed ({x} : Set X.S) := fun hc => generic_avoids C hc rfl
  have hg : ∃ i, GeneratesAt D 1 (w i) x := by
    by_cases he : x = genericPoint X.S
    · rw [he];exact h.generic
    have hlt : x < genericPoint X.S :=
      ⟨Scheme.le_iff_specializes.mpr (genericPoint_specializes _),fun h =>
        he (Specializes.antisymm (Scheme.le_iff_specializes.mp h) (genericPoint_specializes x)).eq⟩
    exact h.prime ⟨x,le_antisymm (coheight_of_not_closed hd hc)
      (le_trans le_add_self (Order.coheight_add_one_le hlt))⟩
  obtain ⟨i,hi⟩ := hg
  obtain ⟨F,hF⟩ := restrictCartier_exists hx C.f h.cartier
  obtain ⟨t,G,hG,hg⟩ := pulledSection hx hF (fun _ => trivial) hi.1 (h.sections i) hi
  have ht : 0 ≤ total C.T (G+F) := Finsupp.sum_nonneg fun P _ => (hg P).1
  rw [map_add,degree_principal C hG,zero_add] at ht
  rw [(degreeRestriction C D (realCartier h.cartier) hx).2 F
    ⟨1,fun _ => 1,fun _ => D,fun _ => F,fun _ => hF,by simp,by simp⟩]
  exact ht

theorem Mobile.centre [Fintype ι] (h : Mobile D w) (hb : ¬ ∀ y : X.S, ∃ i, GeneratesAt D 1 (w i) y) :
    ∃ x : X.S, IsClosed ({x} : Set X.S) ∧ ∀ i, ¬ GeneratesAt D 1 (w i) x := by
  have := X.locallyFiniteType
  have : JacobsonSpace X.S := LocallyOfFiniteType.jacobsonSpace X.toSpec
  push Not at hb
  obtain ⟨z,hz⟩ := hb
  obtain ⟨x,hx,hc⟩ := nonempty_inter_closedPoints
    (show ({y : X.S | ∃ i, GeneratesAt D 1 (w i) y}ᶜ : Set X.S).Nonempty from
      ⟨z,fun ⟨i,hi⟩ => hz i hi⟩) (genOpen D w).isClosed_compl.isLocallyClosed
  exact ⟨x,hc,fun i hi => hx ⟨i,hi⟩⟩

end BCHM.BB.Centres
end

/-! Subtract exactly the common exceptional order of the pulled tuple. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Products Bounded
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y : Variety k} {ι : Type} [Fintype ι] {D : Divisor X}
    {f : Y.S ⟶ X.S} {e : X.F →ₐ[k] Y.F} {M : Divisor Y} {w : ι → X.F}

theorem pull_coeff (h : Pull f e D M) (hy : IsNormal Y.S) {t : X.F} (ht : t ≠ 0)
    (hs : IsSection D ⊤ 1 t) (Q : Prime Y) :
    ∃ d : ℕ, (ord Q (e t) : ℝ) + M Q = d ∧
      (d = 0 ↔ GeneratesAt D 1 t (f Q.val)) := by
  obtain ⟨a,ha⟩ := frames_of_cartier h.source (f Q.val)
  obtain ⟨u,hu⟩ := Pairing.section_germ h.normal ha hs
  have he : algebraMap _ Y.S.functionField (f.stalkMap Q.val u) = e a * e t :=
    (h.comp.germ Q.val u).symm.trans (by rw [hu];exact map_mul e a t)
  have hz : e t ≠ 0 := (map_ne_zero_iff _ e.injective).mpr ht
  obtain ⟨U,hU,hn,hq⟩ := h.frame ha
  have hu' : f.stalkMap Q.val u ≠ 0 :=
    fun hh => (mul_ne_zero hn hz) (by rw [← he,hh,map_zero])
  have hnon := Scheme.ord_algebraMap_nonneg hu'
  let r := ord Q (algebraMap _ Y.S.functionField (f.stalkMap Q.val u))
  have he' : (ord Q (e t) : ℝ) + M Q = r.toNat := by
    rw [show (r.toNat : ℝ) = (r : ℝ) by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ r from hnon),hq Q hU]
    unfold r
    rw [he,ord,ord,ord,Scheme.ord_mul hn hz,Int.cast_add,add_comm]
  refine ⟨_,he',?_⟩
  rw [unitIff h.normal ha _ hu,← isUnit_map_iff (f.stalkMap Q.val).hom]
  have := primeStalkDVR hy Q
  have hpos : ¬ IsUnit (f.stalkMap Q.val u) ↔ 1 ≤ r :=
    Scheme.mem_maximalIdeal_iff_one_le_ord hu'
  rw [← not_iff_not,hpos]
  have : 0 ≤ r := hnon
  omega

theorem Mobile.adjust (h : Mobile D w) (hy : IsNormal Y.S)
    (hh : Pull f e D M) (Q : Prime Y) (hc : Cartier Q.divisor)
    (hbad : ∀ j, ¬ GeneratesAt D 1 (w j) (f Q.val))
    (hother : ∀ P : Prime Y, P ≠ Q → ∃ R : Prime X, f P.val = R.val) :
    ∃ d : ℕ, 0 < d ∧ Mobile (M - d • Q.divisor) (e ∘ w) := by
  let J := Finset.univ.filter (fun j => w j ≠ 0)
  have hJ (j : ι) : j ∈ J ↔ w j ≠ 0 := by simp [J]
  have hj : J.Nonempty := by
    obtain ⟨j,hj⟩ := h.generic
    exact ⟨j,(hJ j).mpr hj.1⟩
  choose b hb hb' using fun (P : Prime Y) (j : J) =>
    pull_coeff hh hy ((hJ j).mp j.property) (h.sections j) P
  letI : Nonempty J := Finset.nonempty_coe_sort.mpr hj
  obtain ⟨l,_,hl⟩ := Finset.exists_min_image Finset.univ (b Q) Finset.univ_nonempty
  let d := b Q l
  have hd : 0 < d := Nat.pos_of_ne_zero fun hz => hbad _ ((hb' Q l).mp hz)
  let A := M-d • Q.divisor
  have he (P : Prime Y) (j : J) :
      (ord P (e (w j)) : ℝ) + (↑(1:ℕ) : ℝ) * A P =
        (b P j : ℝ) - (if P = Q then (d:ℝ) else 0) := by
    simp only [A,Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,
      one_mul,← add_sub_assoc,hb]
    by_cases hp : P = Q
    · simp [hp,Prime.divisor]
    simp [hp,Ne.symm hp,Prime.divisor]
  have gen (P : Prime Y) : ∃ j, GeneratesAt A 1 ((e ∘ w) j) P.val := by
    by_cases hp : P = Q
    · subst P
      refine ⟨l, generatesAtPrime ((map_ne_zero_iff e e.injective).mpr
        ((hJ _).mp l.property)) ?_⟩
      rw [Function.comp_apply,he Q l,if_pos rfl,sub_self]
    obtain ⟨R,hR⟩ := hother P hp
    obtain ⟨j,hj⟩ := h.prime R
    let i : J := ⟨j,(hJ j).mpr hj.1⟩
    have hn : b P i = 0 := (hb' _ _).mpr (by rw [hR];exact hj)
    refine ⟨i,generatesAtPrime ((map_ne_zero_iff e e.injective).mpr hj.1) ?_⟩
    rw [Function.comp_apply,he P i,if_neg hp,hn,Nat.cast_zero,sub_zero]
  refine ⟨d,hd,Pairing.sub_cartier hh.target (Comparison.cartierNat hc _),?_,?_,gen⟩
  · intro j
    by_cases hj : w j = 0
    · exact Or.inl (by simp [hj])
    apply (unroundedSectionTest _ _ _ _ ((map_ne_zero_iff e e.injective).mpr hj)).mpr
    intro P _
    let v : J := ⟨j,(hJ j).mpr hj⟩
    change 0 ≤ (ord P (e (w v)) : ℝ) + (1:ℕ) * A P
    rw [he P v]
    split
    · rename_i hp
      subst P
      exact sub_nonneg.mpr (Nat.cast_le.mpr (hl v (Finset.mem_univ _)))
    · exact sub_nonneg.mpr (Nat.cast_nonneg _)
  obtain ⟨i,hi,U,hU,he⟩ := gen Q
  exact ⟨i,hi,U,(genericPoint_specializes _).mem_open U.isOpen hU,he⟩

end BCHM.BB.Centres
end

/-! A moving tuple on a surface, with its rational map identified over
an initial dense open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Products Bounded Line
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X V S Y : Variety k} {H : Divisor X} {N : ℕ}
  {s : Fin N → X.F} {g : V.S ⟶ X.S} {j : V.S ⟶ S.S} {M : Divisor S}

structure Display (H : Divisor X) (s : Fin N → X.F) (g : V.S ⟶ X.S)
    (j : V.S ⟶ S.S) (M : Divisor S) where
  w : Fin N → S.F
  mob : Mobile M w
  immersion : IsOpenImmersion j
  e : S.F ≃ₐ[k] V.F
  comp : Degree.Compatible j e.toAlgHom.toRingHom
  agrees : ∀ y : V.S, ∃ i, GeneratesAt M 1 (w i) (j y)
  idx : Fin N
  unit : GeneratesAt H 1 (s idx) (g (genericPoint V.S))
  nz : w idx ≠ 0
  ratio : ∀ l, RestrictsFunction g (s l / s idx) (e (w l / w idx))

theorem genericDominant (V : Variety k) :
    IsDominant (V.S.fromSpecStalk (genericPoint V.S)) := by
  constructor
  have h : genericPoint V.S ∈ Set.range (V.S.fromSpecStalk (genericPoint V.S)) :=
    ⟨_,Scheme.fromSpecStalk_closedPoint⟩
  exact fun y => closure_mono (Set.singleton_subset_iff.mpr h)
    (specializes_iff_mem_closure.mp (genericPoint_specializes y))

theorem Display.resolve (h : Display H s g j M) (he : Embedding H s) (hn : IsNormal S.S)
    (hg : g ≫ X.toSpec = V.toSpec) (hgen : ∀ y, ∃ i, GeneratesAt M 1 (h.w i) y) :
    ∃ p : S.S ⟶ X.S, p ≫ X.toSpec = S.toSpec ∧ j ≫ p = g ∧ RestrictsCartier p H M := by
  obtain ⟨C⟩ := patch he h.idx
  have hx := (C.gen _).mpr h.unit
  let a := coords g C.U hx
  have ha : a.comp (scalarMap X C.U) = algebraMap k V.F := by
    have h₁ : Spec.map (CommRingCat.ofHom (a.comp (scalarMap X C.U))) =
        Spec.map (CommRingCat.ofHom (algebraMap k V.F)) := by
      rw [← chartPoint_scalar,show chartPoint C.U a = _ from chartPoint_coords g C.U hx,
        Category.assoc,hg,genericScalars]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h₁)
  let b := h.e.symm.toAlgHom.toRingHom.comp a
  have hb : b.comp (scalarMap X C.U) = algebraMap k S.F := by
    unfold b
    rw [RingHom.comp_assoc,ha]
    exact RingHom.ext h.e.symm.commutes
  have hr (l) : b (C.w l) = h.w l / h.w h.idx := by
    have hx' : RestrictsFunction g (s l / s h.idx) (a (C.w l)) :=
      ⟨_,C.germ hx l,rfl⟩
    exact h.e.symm_apply_eq.mpr (restrict_unique hx' (h.ratio l))
  let q := chartPoint C.U b
  have hq : q ≫ X.toSpec = S.S.fromSpecStalk (genericPoint S.S) ≫ S.toSpec := by
    unfold q
    rw [chartPoint_scalar,hb,genericScalars]
  obtain ⟨p,hp,hp',hr',_⟩ := mapOfPoint hn he q hq (allPatches he h.nz C b hb hr)
    h.mob.cartier h.mob.sections hgen
  refine ⟨p,hp,?_,hr'⟩
  have := genericDominant V
  have := separated X
  apply ext_of_isDominant (V.S.fromSpecStalk (genericPoint V.S))
  have heq : h.e.toAlgHom.toRingHom.comp b = a := by
    ext x
    exact h.e.apply_symm_apply _
  rw [← Category.assoc,show V.S.fromSpecStalk _ ≫ j = _ from h.comp,Category.assoc,hp']
  exact ((chartPoint_pre C.U b h.e.toAlgHom.toRingHom).symm.trans
    (congrArg (chartPoint C.U) heq)).trans (chartPoint_coords _ _ _)

theorem liftOpen (a : Modification Y S) (hj : IsOpenImmersion j)
    (W : S.S.Opens) (hw : IsIso (a.f ∣_ W)) (hW : ∀ v, j v ∈ W) :
    ∃ b : V.S ⟶ Y.S, IsOpenImmersion b ∧ b ≫ a.f = j := by
  let q := IsOpenImmersion.lift W.ι j (by
    rintro _ ⟨v,rfl⟩
    exact ⟨⟨_,hW v⟩,rfl⟩)
  have hq : IsOpenImmersion (q ≫ W.ι) := by
    exact (congrArg (fun f : V.S ⟶ S.S => IsOpenImmersion f)
      (show q ≫ W.ι = j from IsOpenImmersion.lift_fac W.ι j _)).mpr hj
  have : IsOpenImmersion q := IsOpenImmersion.of_comp q W.ι
  refine ⟨q ≫ inv (a.f ∣_ W) ≫ (a.f ⁻¹ᵁ W).ι,inferInstance,?_⟩
  rw [Category.assoc,Category.assoc,← morphismRestrict_ι,IsIso.inv_hom_id_assoc]
  exact IsOpenImmersion.lift_fac _ _ _

def fieldEquiv (a : Modification Y S) : S.F ≃ₐ[k] Y.F :=
  AlgEquiv.ofCommutes a.pull (Degree.Compatible.scalars (e := a.pull.toRingHom) a.generic a.projective.2)

theorem compLift (a : Modification Y S) {b : V.S ⟶ Y.S} [IsOpenImmersion b] (hb : b ≫ a.f = j)
    (h : Display H s g j M) :
    Degree.Compatible b ((fieldEquiv a).symm.trans h.e).toAlgHom.toRingHom := by
  unfold Degree.Compatible
  have he : V.S.fromSpecStalk (genericPoint V.S) ≫ j =
      Spec.map (CommRingCat.ofHom h.e.toAlgHom.toRingHom) ≫
        S.S.fromSpecStalk (genericPoint S.S) := h.comp
  let b' := ((fieldEquiv a).symm.trans h.e).toAlgHom.toRingHom
  have hm : CommRingCat.ofHom a.pull.toRingHom ≫ CommRingCat.ofHom b' =
      CommRingCat.ofHom h.e.toAlgHom.toRingHom := by
    apply CommRingCat.hom_ext
    ext u
    exact congrArg h.e ((fieldEquiv a).symm_apply_apply u)
  have hh : (V.S.fromSpecStalk (genericPoint V.S) ≫ b) ≫ a.f =
      (Spec.map (CommRingCat.ofHom b') ≫ Y.S.fromSpecStalk (genericPoint Y.S)) ≫ a.f := by
    rw [Category.assoc,hb,he,Category.assoc,a.generic,← Category.assoc,← Spec.map_comp,hm]
  have : IsDominant b := ⟨b.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty b)⟩
  have hb' := functionFieldMap_fromSpecStalk b
  rw [← hb',Category.assoc,Category.assoc,a.generic,← Category.assoc,
    ← Category.assoc,← Spec.map_comp,← Spec.map_comp,cancel_mono] at hh
  have hb'' : functionFieldMap b = b' := by
    apply RingHom.ext
    intro y
    obtain ⟨x,rfl⟩ := a.pull.surjective y
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hh)) x
  rw [← hb',hb'']
end BCHM.BB.Centres
end

/-! Transforming the displayed moving system under one point blowup. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Products Bounded Line
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X V S Y : Variety k} {H : Divisor X} {N : ℕ}
  {s : Fin N → X.F} {g : V.S ⟶ X.S} {j : V.S ⟶ S.S} {M : Divisor S}

theorem away_gen {D E : Divisor Y} {w : Y.F} {y : Y.S}
    (hg : GeneratesAt D 1 w y) (he : LocalEquation E y 1) (d : ℕ) :
    GeneratesAt (D-d • E) 1 w y := by
  obtain ⟨hw,U,hu,hU⟩ := hg
  obtain ⟨V,hv,_,hV⟩ := he
  exact ⟨hw,U ⊓ V,⟨hu,hv⟩,fun P hp => by
    simpa only [Finsupp.sub_apply,Finsupp.smul_apply,hV P hp.2,ord,Scheme.ord_one,
      Pi.zero_apply,Int.cast_zero,smul_zero,sub_zero] using hU P hp.1⟩

theorem Display.step (h : Display H s g j M) (hy : IsNormal Y.S)
    (a : Modification Y S) {M' : Divisor Y} (hh : Pull a.f (fieldEquiv a).toAlgHom M M')
    (Q : Prime Y) (hc : Cartier Q.divisor) (hQ : IsClosed ({a.f Q.val} : Set S.S))
    (hf : PointFrames a (a.f Q.val) Q.divisor)
    (hiso : IsIso (a.f ∣_ (⟨{a.f Q.val}ᶜ,hQ.isOpen_compl⟩ : S.S.Opens)))
    (hbad : ∀ l, ¬ GeneratesAt M 1 (h.w l) (a.f Q.val))
    (hother : ∀ P : Prime Y, P ≠ Q → ∃ R : Prime S, a.f P.val = R.val) :
    ∃ (d : ℕ) (b : V.S ⟶ Y.S), 0 < d ∧ b ≫ a.f = j ∧
      Nonempty (Display H s g b (M'-d • Q.divisor)) := by
  let W : S.S.Opens := ⟨{a.f Q.val}ᶜ,hQ.isOpen_compl⟩
  have hw (y : V.S) : j y ∈ W := by
    obtain ⟨l,hl⟩ := h.agrees y
    intro e
    exact hbad l ((show j y = a.f Q.val from e) ▸ hl)
  obtain ⟨b,hb,he⟩ := liftOpen a h.immersion W hiso hw
  obtain ⟨d,hd,hnew⟩ := h.mob.adjust hy hh Q hc hbad hother
  let e := fieldEquiv a
  refine ⟨d,b,hd,he,⟨e ∘ h.w,hnew,hb,e.symm.trans h.e,compLift a he h,
    fun y => ?_,h.idx,h.unit,(map_ne_zero_iff _ e.injective).mpr h.nz,fun l => ?_⟩⟩
  · obtain ⟨l,hl⟩ := h.agrees y
    have hv : a.f (b y) = j y := congrArg (fun f : V.S ⟶ S.S => f y) he
    refine ⟨l,away_gen (genPull hh (x := b y) (by rw [hv];exact hl)) ?_ d⟩
    exact trivial_away hf hQ (by rw [hv];exact hw y)
  change RestrictsFunction g _ (h.e (e.symm (e (h.w l) / e (h.w h.idx))))
  rw [← map_div₀,e.symm_apply_apply]
  exact h.ratio l
end BCHM.BB.Centres
end

/-! Transport a tuple of coordinates across the complement of finitely
many closed points. The rational frame changes by a common scalar. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Products Bounded
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X V S : Variety k} {H : Divisor X} {N : ℕ}
  {s : Fin N → X.F} {g : V.S ⟶ X.S} {j : V.S ⟶ S.S} {M : Divisor S} {G : Divisor V}

theorem openOrder (hj : IsOpenImmersion j) (y : V.S) (hp : Order.coheight (j y) = 1)
    {e : S.F ≃ₐ[k] V.F} (h : Degree.Compatible j e.toAlgHom.toRingHom) :
    ∃ P : Prime V, P.val = y ∧ ∀ t : S.F, ord P (e t) = S.S.ord t (j y) := by
  let A := S.S.presheaf.stalk (j y)
  let B := V.S.presheaf.stalk y
  let a := (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv
  have hy : Order.coheight y = 1 := by
    have he := ringKrullDim_eq_of_ringEquiv a
    rw [ringKrullDim_stalk_eq_coheight,ringKrullDim_stalk_eq_coheight,hp] at he
    exact WithBot.coe_injective he.symm
  refine ⟨⟨y,hy⟩,rfl,fun t => ?_⟩
  have : Ring.KrullDimLE 1 A := krullDimLE_of_coheight_le hp.le
  have : Ring.KrullDimLE 1 B := krullDimLE_of_coheight_le hy.le
  have hord (r : A) :
      Ring.ordFrac B (e (algebraMap A S.S.functionField r)) =
        Ring.ordFrac A (algebraMap A S.S.functionField r) := by
    change Ring.ordFrac B (e.toAlgHom.toRingHom _) = _
    rw [h.germ,Ring.ordFrac_eq_ord,Ring.ordFrac_eq_ord]
    exact Stacks.RingTheory.HeightOneOrders.ordMonoidWithZeroHom_ringEquiv a r
  have ht : Ring.ordFrac B (e t) = Ring.ordFrac A t := by
    obtain ⟨u,v,_,rfl⟩ := IsFractionRing.div_surjective A t
    simp only [map_div₀,hord]
  change V.S.ord (e t) y = _
  rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hy,Scheme.ord_eq_ordHom_of_coheight_eq_one hp]
  change Multiplicative.toAdd ((Ring.ordFrac B (e t)).unzeroD 1) = _
  rw [ht]
  rfl

theorem Display.start (hn : IsNormal S.S) (hd : topologicalKrullDim S.S = 2)
    (hj : IsOpenImmersion j) (hk : j ≫ S.toSpec = V.toSpec)
    (hf : (Set.range j)ᶜ.Finite) (hm : RestrictsCartier j M G)
    (w : Fin N → V.F) (hw : ∀ i, IsSection G ⊤ 1 (w i))
    (hgen : ∀ y, ∃ i, GeneratesAt G 1 (w i) y)
    (i : Fin N) (hi : GeneratesAt H 1 (s i) (g (genericPoint V.S)))
    (hwi : w i ≠ 0) (hr : ∀ l, RestrictsFunction g (s l / s i) (w l / w i)) :
    Nonempty (Display H s g j M) := by
  have hdom : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty j)⟩
  have hb : Function.Bijective (functionFieldMap j) := by
    unfold functionFieldMap
    exact ConcreteCategory.bijective_of_isIso _
  have hc : Degree.Compatible j (functionFieldMap j) := (functionFieldMap_fromSpecStalk j).symm
  let e : S.F ≃ₐ[k] V.F := AlgEquiv.ofCommutes
    (RingEquiv.ofBijective (functionFieldMap j) hb) (hc.scalars hk)
  have he : Degree.Compatible j e.toAlgHom.toRingHom := hc
  obtain ⟨a,ha,ht⟩ := he.change_frame hn hm
  let v (l) := e.symm (w l / a)
  have nz (l) (hl : w l ≠ 0) : v l ≠ 0 :=
    (map_ne_zero_iff e.symm e.symm.injective).mpr (div_ne_zero hl ha)
  have orders (Q : Prime S) (y : V.S) (hy : j y = Q.val) :
      ∃ P : Prime V, P.val = y ∧ ∀ l, w l ≠ 0 →
      (ord Q (v l) : ℝ) + M Q = (ord P (w l) : ℝ) + G P := by
    obtain ⟨P,hp,hord⟩ := openOrder hj y (hy.symm ▸ Q.property) he
    obtain ⟨t,U,hu,hnt,hU⟩ := frames_of_cartier hm.1 (j P.val)
    have ht' : G P + (ord P a : ℝ) = (ord Q t : ℝ) := by
      have eq := ht P t ⟨U,hu,hnt,hU⟩
      change G P + (ord P a : ℝ) = (ord P (e t) : ℝ) at eq
      rw [hord,hy] at eq
      exact eq
    refine ⟨P,hp,fun l hl => ?_⟩
    have hv := hord (v l)
    rw [hy] at hv
    change ord P (e (v l)) = ord Q (v l) at hv
    rw [← hv,show e (v l) = _ from e.apply_symm_apply _,hU Q (by rwa [hp,hy] at hu)]
    rw [ord,Scheme.ord_div _ hl ha,Int.cast_sub]
    unfold ord at *
    linarith
  have range (Q : Prime S) : Q.val ∈ Set.range j :=
    not_not.mp (finiteComplement j.isOpenEmbedding.isOpen_range.isClosed_compl hf
      (primeNotClosed hd Q))
  have gen (y : V.S) : ∃ l, GeneratesAt M 1 (v l) (j y) := by
    obtain ⟨l,hl,U,hu,hU⟩ := hgen y
    let W : S.S.Opens := ⟨j '' (U : Set V.S),j.isOpenEmbedding.isOpenMap _ U.isOpen⟩
    refine ⟨l,nz _ hl,W,⟨y,hu,rfl⟩,fun Q hQ => ?_⟩
    obtain ⟨z,hz,heq⟩ := hQ
    obtain ⟨P,hP,hord⟩ := orders Q z heq
    simpa only [Nat.cast_one,one_mul,hord l hl] using
      (show (ord Q (v l) : ℝ) + M Q = 0 by
        rw [hord l hl]
        simpa using hU P (hP.symm ▸ hz))
  refine ⟨v,⟨hm.1,?_,?_,?_⟩,hj,e,he,gen,i,hi,nz _ hwi,fun l => ?_⟩
  · intro l
    by_cases hl : w l = 0
    · exact Or.inl (by simp [v,hl])
    apply (unroundedSectionTest _ _ _ _ (nz l hl)).mpr
    intro Q _
    obtain ⟨y,hy⟩ := range Q
    obtain ⟨P,_,hord⟩ := orders Q y hy
    rw [Nat.cast_one,one_mul,hord l hl]
    simpa using (unroundedSectionTest _ _ _ _ hl).mp (hw l) P trivial
  · rw [← he.generic]
    exact gen _
  · intro Q
    obtain ⟨y,hy⟩ := range Q
    rw [← hy]
    exact gen _
  simp only [v,map_div₀,e.apply_symm_apply,div_div_div_cancel_right₀ ha]
  exact hr l
end BCHM.BB.Centres
end
