module

public import BCHM.Types.BasePointFree
public import BCHM.Session2.ResolutionIdeal
import BCHM.Session4.RegularBlowup
import BCHM.Divisors
import StacksFrontier.AlgebraicGeometry.Blowup.ExceptionalChart
import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The exceptional ideal on the finite normalization of a blowup.
The chart test and composition argument here extend the corresponding
ones in ResolutionChart, ResolutionIdeal and ResolutionComposite. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open BPF Resolution

namespace Jet
open Resolution.Chart

/-- Affine preimages of the standard charts are precisely the loci
where the chosen section generates the exceptional ideal. The reverse
implication follows by uniqueness of the lift of the local spectrum. -/
theorem opens {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X) [AlgebraicGeometry.IsIntegral Y]
    (e : Y ⟶ blowUp I) [IsAffineHom e] (he : e ≫ blowUpToBase I = f)
    (U : X.affineOpens) (x : Y) (hx : f x ∈ U.val) :
    ∃ (t : I.ideal U) (A : Y.Opens), t.val ≠ 0 ∧ x ∈ A ∧ IsAffineOpen A ∧
      A ≤ f ⁻¹ᵁ U.val ∧ ∀ (y : Y) (hy : f y ∈ U.val),
        atPoint f U y hy t.val ≠ 0 → (y ∈ A ↔
          (I.ideal U).map (atPoint f U y hy).hom = Ideal.span {atPoint f U y hy t.val}) := by
  obtain ⟨t, z, hz⟩ := exists_mem_range_blowUpAffineChart_of_mem I U (e x)
    (show (e ≫ blowUpToBase I) x ∈ U.val by rwa [he])
  let B := CommRingCat.of (blowUpAffineChartRing I U t)
  let q : Γ(X,U.val) ⟶ B := CommRingCat.ofHom (algebraMap Γ(X,U.val) (blowUpAffineChartRing I U t))
  let j : Spec B ⟶ blowUp I := blowUpAffineChart I U t
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (blowUpAffineChart I U t))
  have hj : j ≫ blowUpToBase I = Spec.map q ≫ U.property.fromSpec :=
    blowUpAffineChart_comp_blowUpToBase I U t
  have ht : t.val ≠ 0 := fun h => (isEmpty_spec_blowUpAffineChartRing_of_eq_zero I U t h).false z
  refine ⟨t, e ⁻¹ᵁ j.opensRange, ht, ⟨z,hz⟩, (isAffineOpen_opensRange j).preimage e, ?_, ?_⟩
  · intro y hy
    obtain ⟨w, hw⟩ : ∃ w, j w = e y := hy
    change f y ∈ U.val
    rw [← he, Scheme.Hom.comp_apply, ← hw, ← Scheme.Hom.comp_apply, hj]
    exact U.property.opensRange_fromSpec.le ⟨_, rfl⟩
  intro y hy hn
  let R := Y.presheaf.stalk y
  let φ := atPoint f U y hy
  have hbase (g : B ⟶ R) : q ≫ g = φ ↔
      (Spec.map g ≫ j) ≫ blowUpToBase I = Y.fromSpecStalk y ≫ f := by
    let hU : IsAffineOpen U.val := U.property
    have : Mono U.property.fromSpec := inferInstanceAs (Mono hU.fromSpec)
    rw [Category.assoc, hj, ← Spec.map_comp_assoc, ← over_stalk f U y hy, cancel_mono]
    exact ⟨fun h => congrArg Spec.map h, fun h => Spec.map_injective h⟩
  constructor
  · intro h
    let l : Spec R ⟶ blowUp I := Y.fromSpecStalk y ≫ e
    have hr : Set.range l ⊆ Set.range j := by
      have he' := Scheme.preimage_eq_top_of_closedPoint_mem l
        (U := j.opensRange) (by
          change e (Y.fromSpecStalk y (IsLocalRing.closedPoint R)) ∈ j.opensRange
          rw [Scheme.fromSpecStalk_closedPoint]
          exact h)
      rintro _ ⟨w, rfl⟩
      exact he'.ge (show w ∈ (⊤ : (Spec R).Opens) from trivial)
    obtain ⟨g, hg⟩ := Scheme.Spec.map_surjective (IsOpenImmersion.lift j l hr)
    have hφ := (hbase g.unop).mpr (by
      change (Scheme.Spec.map g ≫ j) ≫ blowUpToBase I = _
      rw [hg]
      refine (congrArg (fun m : Spec R ⟶ blowUp I => m ≫ blowUpToBase I)
        (IsOpenImmersion.lift_fac j l hr)).trans ?_
      rw [show l = Y.fromSpecStalk y ≫ e from rfl,Category.assoc,he])
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun b hb => ?_)
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ t.property))
    change φ.hom b ∈ Ideal.span {φ.hom t.val}
    rw [← hφ]
    apply Ideal.mem_span_singleton.mpr
    refine ⟨g.unop (affineBlowupFraction _ _ _ hb), ?_⟩
    change g.unop (q b) = g.unop (q t.val) * g.unop _
    rw [← map_mul]
    exact congrArg g.unop (algebraMap_mul_affineBlowupFraction _ _ _ hb).symm
  · intro h
    obtain ⟨g,hg⟩ := lift (I.ideal U) t.val φ.hom hn h
    have hgf := (hbase (CommRingCat.ofHom g)).mp (CommRingCat.hom_ext hg)
    have hc := comap_local I f U y hy t.val h hn
    have eq : Spec.map (CommRingCat.ofHom g) ≫ j = Y.fromSpecStalk y ≫ e :=
      (blowUpLift_unique _ _ hc _ hgf).trans
        (blowUpLift_unique _ _ hc _ (by rw [Category.assoc,he])).symm
    refine ⟨Spec.map (CommRingCat.ofHom g) (IsLocalRing.closedPoint R), ?_⟩
    exact (congrArg (fun p : Spec R ⟶ blowUp I => p (IsLocalRing.closedPoint R)) eq).trans
      (congrArg e Scheme.fromSpecStalk_closedPoint)

open Resolution.ExceptionalDivisor
variable {k : Type u} [Field k] {X Y W : Variety k}

theorem negative (a : Modification Y X) (hy : IsNormal Y.S) (I : X.S.IdealSheafData)
    (hI : Stacks.Divisors.IsEffectiveCartierDivisor (I.comap a.f))
    (e : Y.S ⟶ blowUp I) [IsAffineHom e] (he : e ≫ blowUpToBase I = a.f)
    (G : Divisor Y) (hc : Cartier G)
    (hg : ∀ (P : Prime Y) (s : Y.F), s ≠ 0 →
      equation (Y := Y) (I.comap a.f) s P.val → G P = (ord P s : ℝ)) :
    AmpleCartier a.f (-G) := by
  refine ⟨by simpa using Comparison.cartierInt hc (-1), fun U x hx => ?_⟩
  obtain ⟨t, A, ht, ha, hA, hle, heq⟩ := Jet.opens I a.f e he U x hx
  have : Nonempty U.val := ⟨⟨a.f x, hx⟩⟩
  let s := a.pull (X.S.germToFunctionField U.val t.val)
  have hs : s ≠ 0 := (map_ne_zero_iff _ a.pull.injective).mpr
    ((map_ne_zero_iff _ (X.S.germToFunctionField_injective U.val)).mpr ht)
  have hφ (y : Y.S) (hu : a.f y ∈ U.val) :
      algebraMap (Y.S.presheaf.stalk y) Y.S.functionField (Chart.atPoint a.f U y hu t.val) = s := by
    unfold s
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hu, stalk_comm]
    rfl
  have hn (y : Y.S) (hu : a.f y ∈ U.val) : Chart.atPoint a.f U y hu t.val ≠ 0 :=
    fun h => hs ((hφ y hu).symm.trans (by rw [h, map_zero]))
  have hst (y : Y.S) (hu : a.f y ∈ U.val) : (I.ideal U).map (Chart.atPoint a.f U y hu).hom =
      IdealSheafData.stalk (I.comap a.f) y := by
    obtain ⟨V, hV, hv, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
    rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨V,hV⟩ hv]
    exact Chart.comap_germ I a.f U y hu ⟨V,hV⟩ hv
  refine ⟨1, s, A, one_pos, (section_iff _ _ _ _ hs).mpr ?_, ha, hA, fun y => ?_⟩
  · intro P hp
    obtain ⟨V, u, hv, hu, heu⟩ := local_equation (Y := Y) _ hI P.val
    have h := ord_le P u hu (heu _ hv) _ (hn P.val hp) (by
      rw [← hst P.val hp]
      exact Ideal.mem_map_of_mem _ t.property)
    rw [hφ P.val hp] at h
    rw [Finsupp.neg_apply, Nat.cast_one, one_mul, ← sub_eq_add_neg, hg P _ hu (heu _ hv)]
    exact sub_nonneg.mpr (Int.cast_le.mpr h)
  constructor
  · intro h
    refine ⟨hle h, hs, A, h, fun P hp => ?_⟩
    have hgen := (heq P.val (hle hp) (hn _ (hle hp))).mp hp
    rw [hst P.val (hle hp)] at hgen
    rw [Finsupp.neg_apply, Nat.cast_one, one_mul, hg P _ hs ⟨_, hφ P.val (hle hp), hgen⟩,
      add_neg_cancel]
  · rintro ⟨hu, h⟩
    obtain ⟨b,hb,hgen⟩ := generates_iff hy _ hI G hg s hs y h
    have hh := (FaithfulSMul.algebraMap_injective (Y.S.presheaf.stalk y) Y.S.functionField)
      ((hφ y hu).trans hb.symm)
    apply (heq y hu (hn y hu)).mpr
    rw [hst y hu, hh]
    exact hgen

theorem exceptional (q : Modification W X) (hw : IsNormal W.S)
    (g : Modification Y X) (b : W.S ⟶ Y.S) (hb : IsFinite b) (hq : b ≫ g.f = q.f)
    {I : X.S.IdealSheafData} (hg : BlowupOf I g.f)
    {E : Divisor W} (he : IdealDivisor (I.comap q.f) E) : AmpleCartier q.f (-E) := by
  obtain ⟨e,heq⟩ := isoOfBlowup hg
  have hI : Stacks.Divisors.IsEffectiveCartierDivisor (I.comap q.f) := by
    apply Stacks.Divisors.isEffectiveCartierDivisor_of_forall_exists_affineOpen
    intro x
    obtain ⟨A,hx,t,ht,hne,_⟩ := he x
    have : Nonempty A.val := ⟨⟨x,hx⟩⟩
    have : IsDomain Γ(W.S,A.val) := IsIntegral.component_integral _
    exact ⟨A.val,A.property,hx,t,isRegular_iff_ne_zero.mpr
      (fun h => hne (by rw [h,map_zero,map_zero])),ht⟩
  refine negative q hw I hI (b ≫ e.hom) (by rw [Category.assoc,heq,hq]) E ?_ ?_
  · intro x
    obtain ⟨A,hx,t,_,he⟩ := he x
    exact ⟨A.val,_,hx,he⟩
  intro P s hs h
  obtain ⟨A,hx,t,ht,hne,heq⟩ := he P.val
  have hg : equation (Y := W) (I.comap q.f)
      (algebraMap (W.S.presheaf.stalk P.val) W.S.functionField
        (W.S.presheaf.germ A.val P.val hx t)) P.val :=
    ⟨_,rfl,IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span (U := A) hx ht⟩
  rw [heq P hx,ord_eq P _ s hne hs hg h]

/-- It suffices to exhibit the affine generation opens locally on any
affine cover of the target. -/
theorem ampleOfCover (a : W.S ⟶ X.S) (hw : IsNormal W.S)
    (H : Divisor W) (hc : Cartier H)
    (h : ∀ x : W.S, ∃ (U : X.S.affineOpens) (m : ℕ) (s : W.F) (A : W.S.Opens),
      0 < m ∧ IsSection H (a ⁻¹ᵁ U.val) m s ∧ x ∈ A ∧ IsAffineOpen A ∧
      ∀ y : W.S, y ∈ A ↔ a y ∈ U.val ∧ GeneratesAt H m s y) : AmpleCartier a H := by
  refine ⟨hc, fun V x hx => ?_⟩
  obtain ⟨U, m, s, A, hm, hs, hA, ha, hg⟩ := h x
  obtain ⟨hu, hs0, _⟩ := (hg x).mp hA
  obtain ⟨g, g', he, hxg⟩ :=
    exists_basicOpen_le_affine_inter V.property U.property (a x) ⟨hx, hu⟩
  let r := a.app V.val g
  have hr : W.S.basicOpen r = a ⁻¹ᵁ X.S.basicOpen g := (a.preimage_basicOpen g).symm
  have hx' : x ∈ W.S.basicOpen r := by rw [hr]; exact hxg
  have hr0 : r ≠ 0 := fun h => by rw [h, Scheme.basicOpen_zero] at hx'; exact hx'.elim
  have hr' : W.S.basicOpen r = W.S.basicOpen (a.app U.val g') := by
    rw [hr, he, Scheme.preimage_basicOpen]
  have hle : W.S.basicOpen r ≤ a ⁻¹ᵁ U.val := hr'.le.trans (W.S.basicOpen_le _)
  have : Nonempty (a ⁻¹ᵁ V.val) := ⟨⟨x, hx⟩⟩
  have hsec := (section_iff H (W.S.basicOpen r) m s hs0).mpr fun P hP =>
    (section_iff _ _ _ _ hs0).mp hs P (hle hP)
  obtain ⟨t, ht, ht'⟩ := extend_basic hw H H _ r hr0 m s s hs0 hs0 hsec (by intros; rfl)
  refine ⟨m, t, A ⊓ W.S.basicOpen r, hm, ht, ⟨hA, hx'⟩, ?_, fun y => ?_⟩
  · have hA' : A ≤ a ⁻¹ᵁ U.val := fun z hz => ((hg z).mp hz).1
    rw [hr', ← W.S.basicOpen_res (a.app U.val g') (homOfLE hA').op]
    exact ha.basicOpen _
  · constructor
    · rintro ⟨hy, hy'⟩
      have hv := W.S.basicOpen_le r hy'
      exact ⟨hv, (ht' y hv).mpr ⟨hy', ((hg y).mp hy).2⟩⟩
    · rintro ⟨hv, hy⟩
      obtain ⟨h',h''⟩ := (ht' y hv).mp hy
      exact ⟨(hg y).mpr ⟨hle h', h''⟩, h'⟩

theorem compositeTail (u : Y.S ⟶ X.S) (v : Modification W Y) (a : W.S ⟶ X.S)
    (h : v.f ≫ u = a) (hy : IsNormal Y.S) (hw : IsNormal W.S)
    (D : Divisor Y) (F H : Divisor W) (hd : AmpleCartier u D)
    (hF : Cartier F) (hh : AmpleCartier v.f H)
    (hf : ∀ x : Y.S, ∃ (V : Y.S.Opens) (f : Y.F), x ∈ V ∧ f ≠ 0 ∧
      (∀ Q : Prime Y, Q.val ∈ V → D Q = (ord Q f : ℝ)) ∧
      (∀ P : Prime W, v.f P.val ∈ V → F P = (ord P (v.pull f) : ℝ))) :
    ∃ n : ℕ, ∀ N ≥ n, AmpleCartier a (H + N • F) := by
  have localChart (x : W.S) :
      ∃ (U : X.S.affineOpens) (A : W.S.Opens) (m M : ℕ), x ∈ A ∧ IsAffineOpen A ∧ 0 < m ∧
        ∀ N ≥ M, ∃ f : W.F, IsSection (H + N • F) (a ⁻¹ᵁ U.val) m f ∧
          ∀ y, y ∈ A ↔ a y ∈ U.val ∧ GeneratesAt (H + N • F) m f y := by
    obtain ⟨U, hU, hu, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (u (v.f x)))
    obtain ⟨m, s, V, hm, hs, hv, hV, hvs⟩ := hd.2 ⟨U,hU⟩ (v.f x) hu
    obtain ⟨n, t, A, hn, ht, ha, hA, hat⟩ := hh.2 ⟨V,hV⟩ x hv
    have hs0 := ((hvs _).mp hv).2.1
    have ht0 := ((hat _).mp ha).2.1
    obtain ⟨hsec, hgen⟩ := pull_section v hy hw D F _ m s hs0 hs hf
    have he (y : W.S) : y ∈ v.f ⁻¹ᵁ V ↔
        y ∈ v.f ⁻¹ᵁ u ⁻¹ᵁ U ∧ GeneratesAt F m (v.pull s) y := by
      rw [show (y ∈ v.f ⁻¹ᵁ V) = (v.f y ∈ V) from rfl, hvs]
      exact and_congr_right fun h => (hgen y h).symm
    obtain ⟨M, he'⟩ := extend_product F H hF _ _ A m n hm hn _ t
      ((map_ne_zero_iff _ v.pull.injective).mpr hs0) ht0 hsec ht he hat
    refine ⟨⟨U,hU⟩, A, m*n, M, ha, hA, Nat.mul_pos hm hn, ?_⟩
    rw [← h]
    exact he'
  choose U A m M hx ha hm hloc using localChart
  have := W.compact
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (A x : Set W.S))
    (fun x => (A x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨s.sup M, fun N hN => ampleOfCover a hw _ (Comparison.cartierAdd hh.1 (Comparison.cartierNat hF N)) ?_⟩
  intro y
  obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  obtain ⟨f, hsec, hg⟩ := hloc x N ((Finset.le_sup hxs).trans hN)
  exact ⟨U x, m x, f, A x, hm x, hsec, hyx, ha x, hg⟩

end Jet

variable {k : Type u} [Field k] {X Y Z U : Variety k} {π : X.S ⟶ U.S}

/-- Reserve half the ample summand on the normalized blowup. The
exceptional coefficient can be taken below any given positive bound. -/
theorem jetReserve (hx : IsNormal X.S) (hz : IsNormal Z.S)
    (q : Modification Z X) (g : Modification Y X) (b : Z.S ⟶ Y.S)
    (hb : IsFinite b) (hq : b ≫ g.f = q.f) {I : X.S.IdealSheafData}
    (hg : BlowupOf I g.f) {E : Divisor Z} (he : IdealDivisor (I.comap q.f) E)
    {A : Divisor X} {A' : Divisor Z} (hA : AmpleCartier π A) (hQA : PullsTo q A A')
    (c : ℚ) (hc : 0 < c) :
    ∃ ε : ℚ, 0 < ε ∧ ε < c ∧ Ample (q.f ≫ π) ((1/2 : ℝ) • A' - (ε : ℝ) • E) := by
  have hneg := Jet.exceptional q hz g b hb hq hg he
  obtain ⟨F,hF,hf⟩ := Resolution.pull_cartier q hx A hA.1
  have heq : A' = F := by
    ext P
    obtain ⟨V,f,hv,hne,heq,hord⟩ := hf (q.f P.val)
    rw [hord P hv]
    exact (hQA P).unique ((show EquationOn A V f from ⟨hne,heq⟩).pullCoeff q P hv) hx
  subst F
  obtain ⟨N,hN⟩ := Jet.compositeTail π q (q.f ≫ π) rfl hx hz A A' _ hA hF hneg hf
  obtain ⟨m,hm⟩ := exists_nat_gt (1/c)
  let n := m+N+1
  have hn : 0 < n := Nat.succ_pos _
  have hlt : 1/c < 2*(n : ℚ) := by
    have hmn : m ≤ n := Nat.le_trans (Nat.le_add_right m N) (Nat.le_succ _)
    exact hm.trans_le ((Nat.cast_le.mpr hmn).trans (by linarith [Nat.cast_nonneg (α := ℚ) n]))
  let ε := 1 / (2*(n : ℚ))
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε,hε,?_,0,fun _ => (ε : ℝ),fun _ => -E+n • A',
    fun _ => ⟨by change 0 < (ε : ℝ); exact_mod_cast hε,hN n (Nat.le_trans (Nat.le_add_left N m) (Nat.le_succ _))⟩,?_⟩
  · exact (div_lt_iff₀ (show 0 < 2*(n:ℚ) by positivity)).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ hc).mp hlt)
  · rw [Fin.sum_univ_one,smul_add,smul_neg,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    have ht : (ε : ℝ) * (n : ℝ) = 1/2 := by
      dsimp [ε]
      push_cast
      field_simp
    rw [ht,sub_eq_add_neg,add_comm]

end BCHM.Session4
end
end
