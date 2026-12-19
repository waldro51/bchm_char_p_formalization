module

public import BCHM.Basic
public import BCHM.Session1.BBRestriction
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Tactic.Push
public import BCHM.Session1.EffectiveDegree
public import BCHM.Session1.ProjectiveAmple
import Mathlib.Tactic.Linarith
import BCHM.Session1.Multisection
public import Mathlib.Topology.Instances.Real.Lemmas

/-! §12. Closed cones represented by intersection numbers on all real Cartier
divisors, extended by zero on the other Weil divisors. The topology is pointwise.
The image cone for a closed subset is computed in the ambient space, so that
the closed subset itself need not be normal. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y U : Variety k}

abbrev CurveClass (X : Variety k) := Divisor X → ℝ

def Curve.cls (C : Curve X) : CurveClass X :=
  fun D => if RCartier D then degree C D else 0

def ConeOn (π : X.S ⟶ U.S) (Z : Set X.S) : Set (CurveClass X) :=
  closure {α | ∃ (n : ℕ) (C : Fin n → Curve X) (r : Fin n → ℝ),
    (∀ i, (C i).Vertical π ∧ Set.range (C i).f ⊆ Z ∧ 0 ≤ r i) ∧
    α = ∑ i, r i • (C i).cls}

def Cone (π : X.S ⟶ U.S) : Set (CurveClass X) := ConeOn π Set.univ

def OnRay (α β : CurveClass X) : Prop := ∃ t : ℝ, 0 ≤ t ∧ β = t • α

def Extremal (π : X.S ⟶ U.S) (α : CurveClass X) : Prop :=
  α ∈ Cone π ∧ α ≠ 0 ∧ ∀ β ∈ Cone π, ∀ γ ∈ Cone π,
    α = β + γ → OnRay α β ∧ OnRay α γ

def Ray (π : X.S ⟶ U.S) (C : Curve X) : Prop := C.Vertical π ∧ Extremal π C.cls

def PushesClass (g : Y.S ⟶ X.S) (β : CurveClass Y) (α : CurveClass X) : Prop :=
  ∀ D G, Restricts g D G → β G = α D

variable [alg : IsAlgClosed k]
include alg


namespace Session1

theorem closed_cone_bound (hX : IsNormal X.S) {π : X.S ⟶ U.S}
    {H : Divisor X} (hH : AmpleCartier π H) :
    (∀ α ∈ Cone π, 0 ≤ α H) ∧
    ∀ D, ∃ M : ℝ, ∀ α ∈ Cone π, |α D| ≤ M * α H := by
  have hp : ∀ α ∈ Cone π, 0 ≤ α H := by
    intro α hα
    refine closure_minimal ?_ (isClosed_le continuous_const (continuous_apply H)) hα
    rintro _ ⟨n, C, r, hv, rfl⟩
    change 0 ≤ (∑ i, r i • (C i).cls) H
    rw [Finset.sum_apply]
    refine Finset.sum_nonneg fun i _ => ?_
    simpa only [Pi.smul_apply, smul_eq_mul, Curve.cls, ite_eq_left (Session1.realCartier hH.1)]
      using mul_nonneg (hv i).2.2 (Session1.ample_degree hX hH (hv i).1).le
  have bound (D : Divisor X) : ∃ M : ℝ, ∀ α ∈ Cone π, |α D| ≤ M * α H := by
    have hb : ∃ M : ℝ, ∀ C : Curve X, C.Vertical π → |C.cls D| ≤ M * C.cls H := by
      by_cases hd : RCartier D
      · obtain ⟨M, hm⟩ := Session1.bound_real hX hH hd
        exact ⟨M, fun C hc => by simpa [Curve.cls, hd, Session1.realCartier hH.1] using hm C hc⟩
      · exact ⟨0, fun C _ => by simp [Curve.cls, hd]⟩
    obtain ⟨M, hm⟩ := hb
    refine ⟨M, fun α hα => closure_minimal ?_ (isClosed_le (continuous_apply D).abs
      (continuous_const.mul (continuous_apply H))) hα⟩
    rintro _ ⟨n, C, r, hv, rfl⟩
    change |(∑ i, r i • (C i).cls) D| ≤ M * (∑ i, r i • (C i).cls) H
    rw [Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (hv i).2.2]
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (hm (C i) (hv i).1) (hv i).2.2
  exact ⟨hp, bound⟩

theorem compact_truncation (hX : IsNormal X.S) {π : X.S ⟶ U.S}
    {H : Divisor X} (hH : AmpleCartier π H) (R : ℝ) :
    IsCompact {α ∈ Cone π | α H ≤ R} := by
  obtain ⟨hp,hb⟩ := closed_cone_bound hX hH
  choose M hM using hb
  have hc := isCompact_pi_infinite (X := fun _ : Divisor X => ℝ)
    (s := fun D => Set.Icc (-(|M D| * R)) (|M D| * R)) fun _ => isCompact_Icc
  refine hc.of_isClosed_subset (isClosed_closure.inter
    (isClosed_le (continuous_apply H) continuous_const)) ?_
  rintro α ⟨hα, he⟩ D
  exact abs_le.mp ((hM D α hα).trans (mul_le_mul (le_abs_self _) he (hp α hα) (abs_nonneg _)))

end Session1

-- @proof conv:compact | 5720 | hard
/-- Intersecting the closed cone with the degree-one hyperplane of a relatively
ample Cartier divisor gives a compact slice. Degree is positive off the origin. -/
theorem compactBase (hX : IsNormal X.S) (π : X.S ⟶ U.S) (hπ : ProjectiveOver π)
    (H : Divisor X) (hH : AmpleCartier π H) :
    IsCompact {α ∈ Cone π | α H = 1} ∧ ∀ α ∈ Cone π, α ≠ 0 → 0 < α H := by
  obtain ⟨hp,hb⟩ := Session1.closed_cone_bound hX hH
  constructor
  · refine (Session1.compact_truncation hX hH 1).of_isClosed_subset
      (isClosed_closure.inter (isClosed_eq (continuous_apply H) continuous_const)) ?_
    exact fun _ h => ⟨h.1, le_of_eq h.2⟩
  · intro α hα h0
    refine lt_of_le_of_ne (hp α hα) fun he => h0 ?_
    funext D
    obtain ⟨M,hM⟩ := hb D
    exact abs_nonpos_iff.mp (by simpa only [← he, mul_zero] using hM α hα)


namespace Session1

omit alg in
theorem cone_on_mono {π : X.S ⟶ U.S} {V W : Set X.S} (hVW : V ⊆ W) :
    ConeOn π V ⊆ ConeOn π W := by
  refine closure_mono ?_
  rintro _ ⟨n,C,r,h,rfl⟩
  exact ⟨n,C,r,fun i => ⟨(h i).1, (h i).2.1.trans hVW, (h i).2.2⟩, rfl⟩

omit alg in
theorem cone_on_scale {π : X.S ⟶ U.S} {V : Set X.S} {α : CurveClass X}
    (ha : α ∈ ConeOn π V) {t : ℝ} (ht : 0 ≤ t) : t • α ∈ ConeOn π V := by
  unfold ConeOn at *
  refine Set.MapsTo.closure (f := fun x : CurveClass X => t • x) ?_
    (continuous_pi fun D => continuous_const.mul (continuous_apply D)) ha
  rintro _ ⟨n,C,c,h,rfl⟩
  exact ⟨n, C, fun i => t * c i, fun i =>
    ⟨(h i).1, (h i).2.1, mul_nonneg ht (h i).2.2⟩,
    by simp only [Finset.smul_sum, mul_smul]⟩

omit alg in
theorem partial_sum_on {π : X.S ⟶ U.S} {V : Set X.S} {n : ℕ}
    (C : Fin n → Curve X) (r : Fin n → ℝ) (T : Finset (Fin n))
    (h : ∀ i ∈ T, (C i).Vertical π ∧ Set.range (C i).f ⊆ V ∧ 0 ≤ r i) :
    (∑ i ∈ T, r i • (C i).cls) ∈ ConeOn π V := by
  let e := (Fintype.equivFin T).symm
  apply subset_closure
  refine ⟨_, fun i => C (e i), fun i => r (e i), fun i => h _ (e i).property, ?_⟩
  exact ((Equiv.sum_comp e (fun i : T => r i.val • (C i.val).cls)).trans
    (Finset.sum_coe_sort T (fun i => r i • (C i).cls))).symm

theorem negative_curve_component (hx : IsNormal X.S) {D : Divisor X}
    (hd : RCartier D) (he : 0 ≤ D) (C : Curve X) (hn : C.cls D < 0) :
    ∃ P ∈ D.support, Set.range C.f ⊆ P.locus := by
  have h : C.f (genericPoint C.T.S) ∈ support D := by
    by_contra h'
    rw [Curve.cls, ite_eq_left hd] at hn
    exact hn.not_ge (effective_degree hx C hd he h')
  obtain ⟨P, hp, hη⟩ := Set.mem_iUnion₂.mp h
  refine ⟨P, hp, ?_⟩
  rintro _ ⟨y,rfl⟩
  have hs := C.f.base.hom.map_specializes
    ((genericPoint_spec C.T.S).specializes (Set.mem_univ y))
  exact specializes_iff_mem_closure.mp
    ((specializes_iff_mem_closure.mpr hη).trans hs)

omit alg in
private theorem sum_component_bound {ι : Type*} (S : Finset ι) (b : ι → ℝ) (d : ℝ)
    (hd : d < 0) (hs : ∑ i ∈ S, b i ≤ d) : ∃ i ∈ S, S.card * b i ≤ d := by
  by_cases h : S.Nonempty
  · by_contra! ha
    have he := Finset.sum_lt_sum_of_nonempty h ha
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at he
    exact he.not_ge (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hs
    exact (hd.not_ge hs).elim

/-- Select all negative summands lying in one component. Double counting a
negative contribution only improves the upper bound. -/
theorem split_negative (hx : IsNormal X.S) {π : X.S ⟶ U.S} {D : Divisor X}
    (hd : RCartier D) (he : 0 ≤ D) {n : ℕ} (C : Fin n → Curve X) (r : Fin n → ℝ)
    (h : ∀ i, (C i).Vertical π ∧ Set.range (C i).f ⊆ Set.univ ∧ 0 ≤ r i)
    (hn : (∑ i, r i • (C i).cls) D < 0) :
    ∃ P ∈ D.support, ∃ β ∈ ConeOn π P.locus, ∃ γ ∈ Cone π,
      (∑ i, r i • (C i).cls) = β + γ ∧ D.support.card * β D ≤ (β + γ) D := by
  let F (P : Prime X) (i : Fin n) := (C i).cls D < 0 ∧ Set.range (C i).f ⊆ P.locus
  let a (i : Fin n) := r i • (C i).cls
  let B (P : Prime X) := ∑ i with F P i, a i
  have hsum : ∑ P ∈ D.support, B P D ≤ (∑ i, r i • (C i).cls) D := by
    change ∑ P ∈ D.support, (∑ i with F P i, a i) D ≤ (∑ i, a i) D
    simp only [Finset.sum_apply, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : (C i).cls D < 0
    · obtain ⟨P,hp,hc⟩ := negative_curve_component hx hd he (C i) hi
      have hf : F P i := ⟨hi,hc⟩
      have hm : ∀ Q ∈ D.support, Q ∉ ({P} : Finset (Prime X)) →
          (if F Q i then a i D else 0) ≤ 0 := by
        intro Q _ _
        exact ite_nonpos (mul_nonpos_of_nonneg_of_nonpos (h i).2.2 hi.le) le_rfl
      simpa only [Finset.sum_singleton, ite_eq_left hf] using
        Finset.sum_le_sum_of_subset_of_nonpos (Finset.singleton_subset_iff.mpr hp) hm
    · simpa [F, hi] using (show 0 ≤ a i D from mul_nonneg (h i).2.2 (le_of_not_gt hi))
  obtain ⟨P,hP,hb⟩ := sum_component_bound _ (fun P => B P D) _ hn hsum
  let G := ∑ i with ¬ F P i, a i
  have eq : (∑ i, r i • (C i).cls) = B P + G :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (F P) a).symm
  refine ⟨P,hP,B P,?_,G,?_,eq,eq ▸ hb⟩
  · exact partial_sum_on C r _ fun i hi =>
      ⟨(h i).1, ((Finset.mem_filter.mp hi).2 : F P i).2, (h i).2.2⟩
  · exact partial_sum_on C r _ fun i _ => h i

end Session1

-- @proof conv:neg | 5738 | hard
/-- A nonzero extremal class of negative degree against an effective real
Cartier divisor belongs to the image cone of a component of its support. -/
theorem negativeSupport (hX : IsNormal X.S) (π : X.S ⟶ U.S) (hπ : ProjectiveOver π)
    (α : CurveClass X) (hα : Extremal π α) (D : Divisor X)
    (hD : RCartier D) (he : 0 ≤ D) (hn : α D < 0) :
    ∃ P : Prime X, 0 < D P ∧ α ∈ ConeOn π P.locus := by
  obtain ⟨H,hH,_⟩ := Session1.effectiveAmple hX hπ
  let K : Set (CurveClass X) := {δ ∈ Cone π | δ H ≤ α H + 1}
  have hk : IsCompact K := Session1.compact_truncation hX hH _
  have hpos := (Session1.closed_cone_bound hX hH).1
  let W : Set (CurveClass X × CurveClass X) :=
    {p | D.support.card * p.1 D ≤ (p.1 + p.2) D}
  have hw : IsClosed W := isClosed_le
    (continuous_const.mul ((continuous_apply D).comp continuous_fst))
    ((continuous_apply D).comp (continuous_fst.add continuous_snd))
  let T (P : Prime X) : Set (CurveClass X × CurveClass X) :=
    ((K ∩ ConeOn π P.locus) ×ˢ K) ∩ W
  let V := ⋃ P ∈ D.support, (fun p : CurveClass X × CurveClass X => p.1 + p.2) '' T P
  have hv : IsClosed V := isClosed_biUnion_finset fun P _ =>
    (((((hk.inter_right isClosed_closure).prod hk).inter_right hw).image
      (continuous_fst.add continuous_snd))).isClosed
  let A : Set (CurveClass X) := {δ | δ H < α H + 1 ∧ δ D < 0}
  have ha : IsOpen A := (isOpen_lt (continuous_apply H) continuous_const).inter
    (isOpen_lt (continuous_apply D) continuous_const)
  have hai : α ∈ A := ⟨lt_add_one _, hn⟩
  have hαV : α ∈ V := by
    refine closure_minimal ?_ hv (ha.inter_closure ⟨hai, hα.1⟩)
    rintro _ ⟨⟨hR, hneg⟩, n,C,r,h,rfl⟩
    obtain ⟨P,hp,β,hb,γ,hg,e,hc⟩ := Session1.split_negative hX hD he C r h hneg
    have hb' : β ∈ Cone π := Session1.cone_on_mono (Set.subset_univ _) hb
    rw [e, Pi.add_apply] at hR
    exact Set.mem_iUnion₂.mpr ⟨P,hp,(β,γ),
      ⟨⟨⟨⟨hb', by linarith [hpos γ hg]⟩, hb⟩, ⟨hg, by linarith [hpos β hb']⟩⟩,hc⟩,e.symm⟩
  obtain ⟨P,hp,p,⟨⟨⟨hβ,hb⟩,hγ⟩,hW⟩,e⟩ := Set.mem_iUnion₂.mp hαV
  have hposP : 0 < D P := lt_of_le_of_ne (he P) (Ne.symm (Finsupp.mem_support_iff.mp hp))
  obtain ⟨t,ht,htβ⟩ := (hα.2.2 p.1 hβ.1 p.2 hγ.1 e.symm).1
  change (D.support.card : ℝ) * p.1 D ≤ (p.1 + p.2) D at hW
  change p.1 + p.2 = α at e
  rw [e] at hW
  have hne : t ≠ 0 := by
    intro h
    rw [htβ,h,zero_smul,Pi.zero_apply,mul_zero] at hW
    exact hn.not_ge hW
  refine ⟨P,hposP,?_⟩
  have h' := Session1.cone_on_scale hb (inv_nonneg.mpr ht)
  rwa [htβ, inv_smul_smul₀ hne] at h'

namespace Session1
omit alg in
theorem choose_restriction (hx : IsNormal X.S) (g : Y.S ⟶ X.S) :
    ∃ p : Divisor X → Divisor Y, ∀ D, RCartier D → Restricts g D (p D) := by
  suffices h : ∀ D : Divisor X, ∃ E, RCartier D → Restricts g D E by
    choose p hp using h
    exact ⟨p,hp⟩
  intro D
  by_cases hd : RCartier D
  · obtain ⟨n,c,A,hA,he⟩ := hd
    choose B hB using fun i => restrictCartier_exists hx g (hA i)
    exact ⟨_, fun _ => ⟨n,c,A,B,hB,he,rfl⟩⟩
  exact ⟨0, fun h => (hd h).elim⟩

end Session1

-- @proof conv:surjective | 5765 | hard
/-- Each class in the closed cone of the image of a projective map lifts
to a class in the closed cone of the source. -/
theorem pushClosedCone (hX : IsNormal X.S) (hY : IsNormal Y.S) (π : X.S ⟶ U.S)
    (hπ : ProjectiveOver π) (g : Y.S ⟶ X.S) (hg : ProjectiveOver g)
    (α : CurveClass X) (hα : α ∈ ConeOn π (Set.range g)) :
    ∃ β ∈ Cone (g ≫ π), PushesClass g β α := by
  obtain ⟨H,hH,_⟩ := Session1.effectiveAmple hX hπ
  have hcomp : ProjectiveOver (g ≫ π) :=
    ⟨IsProjectiveMorphism.comp hg.1 hπ.1,by rw [Category.assoc,hπ.2,hg.2]⟩
  obtain ⟨L,hL,_⟩ := Session1.effectiveAmple hY hcomp
  obtain ⟨M,hM⟩ := Session1.bounded_lifts hX hY hg hH hL.1
  obtain ⟨p,hp⟩ := Session1.choose_restriction hX g
  let F (v : CurveClass Y) (D : Divisor X) := if RCartier D then v (p D) else 0
  have hf : Continuous F := by
    refine continuous_pi fun D => ?_
    by_cases hd : RCartier D
    · simp only [F,ite_eq_left hd]
      exact continuous_apply _
    simp only [F,ite_eq_right hd]
    exact continuous_const
  have hclosed : IsClosed {v | PushesClass g v (F v)} := by
    simp only [PushesClass,Set.ofPred_forall]
    exact isClosed_iInter fun D => isClosed_iInter fun G => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply G) ((continuous_apply D).comp hf)
  let T := {v ∈ Cone (g ≫ π) | v L ≤ |M| * (α H + 1)}
  have ht : IsCompact T := Session1.compact_truncation hY hL _
  let A := {δ : CurveClass X | δ H < α H + 1}
  have ha : IsOpen A := isOpen_lt (continuous_apply H) continuous_const
  suffices h : α ∈ F '' (T ∩ {v | PushesClass g v (F v)}) by
    obtain ⟨v,⟨hv,hv'⟩,rfl⟩ := h
    exact ⟨v,hv.1,hv'⟩
  refine closure_minimal ?_ (((ht.inter_right hclosed).image hf).isClosed)
    (ha.inter_closure ⟨show α H < α H + 1 from lt_add_one _,hα⟩)
  rintro _ ⟨hR,n,C,r,h,rfl⟩
  unfold Session1.BoundedLift at hM
  choose B d hB hd hle he using fun i => hM (C i) (h i).1 (h i).2.1
  let s (i : Fin n) := r i / d i
  let v := ∑ i, s i • (B i).cls
  have hs (i) : 0 ≤ s i := div_nonneg (h i).2.2 (hd i).le
  have hp' : PushesClass g v (∑ i, r i • (C i).cls) := by
    intro D G hr
    have hc := hr
    obtain ⟨m,c,E,J,hE,hD,hG⟩ := hc
    have hD' : RCartier D := ⟨m,c,E,fun i => (hE i).1,hD⟩
    have hG' : RCartier G := ⟨m,c,J,fun i => (hE i).2.1,hG⟩
    unfold v
    rw [Finset.sum_apply,Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply,smul_eq_mul,Curve.cls,ite_eq_left hD',ite_eq_left hG',
      he i _ _ hr,s,← mul_assoc,div_mul_cancel₀ _ (hd i).ne']
  have heq : F v = ∑ i, r i • (C i).cls := by
    funext D
    by_cases hd : RCartier D
    · exact (ite_eq_left hd).trans (hp' D _ (hp D hd))
    simp [F,hd,Finset.sum_apply,Curve.cls]
  refine ⟨v,⟨⟨subset_closure ⟨n,B,s,fun i => ⟨hB i,Set.subset_univ _,hs i⟩,rfl⟩,?_⟩,
    show PushesClass g v (F v) from by rw [heq]; exact hp'⟩,heq⟩
  change (∑ i, r i • (C i).cls) H < α H + 1 at hR
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_of_lt hR) (abs_nonneg M))
  unfold v
  rw [Finset.sum_apply,Finset.sum_apply,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,Curve.cls,ite_eq_left (Session1.realCartier hL.1),
    ite_eq_left (Session1.realCartier hH.1)]
  refine (mul_le_mul_of_nonneg_left (hle i) (hs i)).trans ?_
  rw [mul_left_comm,← mul_assoc (s i),show s i * d i = r i from div_mul_cancel₀ _ (hd i).ne']
  exact mul_le_mul_of_nonneg_right (le_abs_self _)
    (mul_nonneg (h i).2.2 (Session1.ample_degree hX hH (h i).1).le)


namespace Session1

omit alg in
theorem zero_cone {π : X.S ⟶ U.S} : (0 : CurveClass X) ∈ Cone π := by
  exact subset_closure ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, by simp⟩

omit alg in
theorem cone_add_closed {π : X.S ⟶ U.S} {α β : CurveClass X}
    (ha : α ∈ Cone π) (hb : β ∈ Cone π) : α + β ∈ Cone π := by
  unfold Cone ConeOn at *
  refine closure_minimal ?_ (isClosed_closure.preimage (show Continuous
    (fun x : CurveClass X => x + β) from continuous_id.add continuous_const)) ha
  rintro _ ⟨n,C,r,hc,rfl⟩
  -- Keep the second summand in the closed cone until the first one is fixed.
  let a := ∑ i, r i • (C i).cls
  change a + β ∈ Cone π
  unfold Cone ConeOn
  refine Set.MapsTo.closure (f := fun x : CurveClass X => a + x) ?_
    (continuous_const.add continuous_id) hb
  rintro _ ⟨m,E,s,he,rfl⟩
  refine ⟨n+m, Fin.append C E, Fin.append r s, ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simpa using hc j
    · intro j; simpa using he j
  · simp [a, Fin.sum_univ_add]

omit alg in
theorem vanishes_off_cartier {π : X.S ⟶ U.S} {α : CurveClass X} (ha : α ∈ Cone π)
    {D : Divisor X} (hd : ¬RCartier D) : α D = 0 := by
  refine closure_minimal ?_ (isClosed_eq (continuous_apply D) continuous_const) ha
  rintro _ ⟨n,C,r,hc,rfl⟩
  change (∑ i, r i • (C i).cls) D = 0
  simp [Finset.sum_apply, Curve.cls, hd]

theorem push_curve_class (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {π : X.S ⟶ U.S} {g : Y.S ⟶ X.S} (hg : ProjectiveOver g)
    (C : Curve Y) (hv : C.Vertical (g ≫ π)) :
    ∃ α ∈ Cone π, PushesClass g C.cls α := by
  by_cases h : ∃ a b, g (C.f a) ≠ g (C.f b)
  · let E : Curve X := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ g,
      by rw [Category.assoc,hg.2,C.overK],h⟩
    refine ⟨E.cls, subset_closure ⟨1, fun _ => E, fun _ => 1, fun _ =>
      ⟨hv,Set.subset_univ _,zero_le_one⟩,by simp⟩, ?_⟩
    rintro D G ⟨n,c,A,L,hr,hd,hg'⟩
    choose B hB using fun i => restrictCartier_exists hx E.f (hr i).1
    have h1 : Restricts E.f D (∑ i, c i • B i) := ⟨n,c,A,B,hB,hd,rfl⟩
    have h2 : Restricts C.f G (∑ i, c i • B i) :=
      ⟨n,c,L,B,fun i => restrictCartierThrough hx (hr i) (hB i),hg',rfl⟩
    have hD : RCartier D := ⟨n,c,A,fun i => (hr i).1,hd⟩
    have hG : RCartier G := ⟨n,c,L,fun i => (hr i).2.1,hg'⟩
    rw [Curve.cls,Curve.cls,ite_eq_left hG,ite_eq_left hD,degree_value hy C h2,
      degree_value hx E h1]
  · push Not at h
    refine ⟨0,zero_cone,?_⟩
    rintro D G ⟨n,c,A,L,hr,hd,hg'⟩
    have hG : RCartier G := ⟨n,c,L,fun i => (hr i).2.1,hg'⟩
    have hB (i : Fin n) : RestrictsCartier (C.f ≫ g) (A i) 0 := by
      obtain ⟨W,t,hw,ht,he⟩ := (hr i).1 (g (C.f (genericPoint C.T.S)))
      have heq (x : C.T.S) : LocalEquation (A i) ((C.f ≫ g) x) t :=
        ⟨W, by rw [Scheme.Hom.comp_apply, h x (genericPoint C.T.S)]; exact hw,ht,he⟩
      refine ⟨(hr i).1,(restrict_zero C.f).2.1,t,1,heq _,one_ne_zero,fun Q =>
        ⟨t,1,heq _,⟨1,?_,?_⟩,one_ne_zero,?_⟩⟩
      · rw [map_one,div_self ht]
      · exact map_one ((C.f ≫ g).stalkMap _).hom
      · simp [ord]
    have h2 : Restricts C.f G 0 :=
      ⟨n,c,L,fun _ => 0,fun i => restrictCartierThrough hx (hr i) (hB i),hg',by simp⟩
    rw [Curve.cls,ite_eq_left hG,degree_value hy C h2,map_zero]
    rfl

theorem push_exists (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {π : X.S ⟶ U.S} {g : Y.S ⟶ X.S} (hg : ProjectiveOver g)
    {β : CurveClass Y} (hβ : β ∈ Cone (g ≫ π)) :
    ∃ α ∈ Cone π, PushesClass g β α := by
  obtain ⟨p,hp⟩ := choose_restriction hx g
  let F (v : CurveClass Y) (D : Divisor X) := if RCartier D then v (p D) else 0
  have hf : Continuous F := by
    refine continuous_pi fun D => ?_
    by_cases hd : RCartier D
    · simp only [F,ite_eq_left hd]
      exact continuous_apply _
    simp only [F,ite_eq_right hd]
    exact continuous_const
  have hclosed : IsClosed {v | PushesClass g v (F v)} := by
    simp only [PushesClass,Set.ofPred_forall]
    exact isClosed_iInter fun D => isClosed_iInter fun G => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply G) ((continuous_apply D).comp hf)
  have htotal : F β ∈ Cone π ∧ PushesClass g β (F β) := by
    refine closure_minimal ?_ ((isClosed_closure.preimage hf).inter hclosed) hβ
    rintro _ ⟨n,C,c,h,rfl⟩
    choose α ha hpush using fun i => push_curve_class hx hy hg (C i) (h i).1
    have heq : F (∑ i, c i • (C i).cls) = ∑ i, c i • α i := by
      ext D
      simp only [F, Finset.sum_apply, Pi.smul_apply]
      by_cases hd : RCartier D
      · simp only [ite_eq_left hd]
        exact Finset.sum_congr rfl fun i _ => congrArg (c i • ·) (hpush i D _ (hp D hd))
      · simp [hd, fun i => vanishes_off_cartier (ha i) hd]
    change F (∑ i, c i • (C i).cls) ∈ Cone π ∧ PushesClass g (∑ i, c i • (C i).cls) (F (∑ i, c i • (C i).cls))
    rw [heq]
    constructor
    · suffices hs : ∀ S : Finset (Fin n), (∑ i ∈ S, c i • α i) ∈ Cone π from hs _
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using (zero_cone (π := π))
      | @insert i S hi ih =>
        rw [Finset.sum_insert hi]
        exact cone_add_closed (cone_on_scale (ha i) (h i).2.2) ih
    · intro D G hr
      rw [Finset.sum_apply,Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => congrArg (c i • ·) (hpush i _ _ hr)
  exact ⟨F β, htotal⟩

omit alg in
theorem pushes_smul {g : Y.S ⟶ X.S} {α : CurveClass X} {β : CurveClass Y}
    (h : PushesClass g β α) (r : ℝ) : PushesClass g (r • β) (r • α) := by
  intro D G hr
  exact congrArg (r • ·) (h D G hr)

omit alg in
theorem pushes_unique {g : Y.S ⟶ X.S} {π : X.S ⟶ U.S} (hx : IsNormal X.S)
    {α α' : CurveClass X} {β : CurveClass Y} (ha : α ∈ Cone π) (ha' : α' ∈ Cone π)
    (h : PushesClass g β α) (h' : PushesClass g β α') : α = α' := by
  obtain ⟨p,hp⟩ := choose_restriction hx g
  ext D
  by_cases hd : RCartier D
  · exact (h D _ (hp D hd)).symm.trans (h' D _ (hp D hd))
  rw [vanishes_off_cartier ha hd,vanishes_off_cartier ha' hd]

end Session1

namespace Session1

omit alg in
theorem minimized_extreme {π : X.S ⟶ U.S} {g : Y.S ⟶ X.S}
    {α : CurveClass X} {H : Divisor Y}
    (hk : ∀ R : ℝ, IsCompact {β ∈ Cone (g ≫ π) | β H ≤ R})
    (h : ∃ β ∈ Cone (g ≫ π), PushesClass g β α) :
    ∃ β ∈ Cone (g ≫ π), PushesClass g β α ∧
      (∀ γ ∈ Cone (g ≫ π), PushesClass g γ α → β H ≤ γ H) ∧
      β ∈ Set.extremePoints ℝ {γ ∈ Cone (g ≫ π) | γ H ≤ β H ∧ PushesClass g γ α} := by
  obtain ⟨δ,hd,hp⟩ := h
  let S (R : ℝ) := {γ ∈ Cone (g ≫ π) | γ H ≤ R ∧ PushesClass g γ α}
  have hc (R : ℝ) : IsCompact (S R) := by
    have hcl : IsClosed {γ | PushesClass g γ α} := by
      simp only [PushesClass,Set.ofPred_forall]
      exact isClosed_iInter fun D => isClosed_iInter fun G => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply G) continuous_const
    have e : S R = {γ ∈ Cone (g ≫ π) | γ H ≤ R} ∩ {γ | PushesClass g γ α} := by
      ext; exact and_assoc.symm
    rw [e]
    exact (hk R).inter_right hcl
  obtain ⟨γ,hγ,hmin⟩ := (hc (δ H)).exists_isMinOn ⟨δ, hd, le_rfl, hp⟩
    (continuous_apply H).continuousOn
  have hlow (v) (hv : v ∈ Cone (g ≫ π)) (hpush : PushesClass g v α) : γ H ≤ v H := by
    by_cases h : v H ≤ δ H
    · exact hmin (show v ∈ S (δ H) from ⟨hv,h,hpush⟩)
    exact hγ.2.1.trans (le_of_not_ge h)
  obtain ⟨β,hb⟩ := (hc (γ H)).extremePoints_nonempty ⟨γ,hγ.1,le_rfl,hγ.2.2⟩
  have hβ := (mem_extremePoints.mp hb).1
  have heq := le_antisymm hβ.2.1 (hlow β hβ.1 hβ.2.2)
  refine ⟨β,hβ.1,hβ.2.2,fun v hv hp' => heq.le.trans (hlow v hv hp'), ?_⟩
  rw [heq]
  exact hb

omit alg in
theorem lift_on_ray {π : X.S ⟶ U.S} {g : Y.S ⟶ X.S} {α : CurveClass X}
    {β : CurveClass Y} {H : Divisor Y}
    (hp : ∀ γ ∈ Cone (g ≫ π), γ ≠ 0 → 0 < γ H)
    (hm : ∀ γ ∈ Cone (g ≫ π), PushesClass g γ α → β H ≤ γ H)
    (he : β ∈ Set.extremePoints ℝ {γ ∈ Cone (g ≫ π) | γ H ≤ β H ∧ PushesClass g γ α})
    {v w : CurveClass Y} (hv : v ∈ Cone (g ≫ π)) (hw : w ∈ Cone (g ≫ π))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hsum : s + t = 1)
    (hv' : PushesClass g v (s • α)) (hw' : PushesClass g w (t • α)) (eq : β = v + w) :
    OnRay β v ∧ OnRay β w := by
  have lower (x : CurveClass Y) (hx : x ∈ Cone (g ≫ π)) (r : ℝ) (hr : 0 ≤ r)
      (hp' : PushesClass g x (r • α)) : r * β H ≤ x H := by
    rcases hr.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      by_cases hz : x = 0
      · simp [hz]
      exact (hp x hx hz).le
    have h := pushes_smul hp' r⁻¹
    rw [inv_smul_smul₀ h0.ne'] at h
    have hh := hm _ (cone_on_scale hx (inv_pos.mpr h0).le) h
    exact (le_inv_mul_iff₀ h0).mp hh
  have a := lower v hv s hs hv'
  have b := lower w hw t ht hw'
  have htot : β H = v H + w H := congrFun eq H
  have hsum' : (s + t) * β H = β H := by rw [hsum, one_mul]
  have ev : s * β H = v H := by linarith
  have ew : t * β H = w H := by linarith
  rcases hs.eq_or_lt with h | h
  · have hz : v = 0 := by
      by_contra hn
      rw [← h, zero_mul] at ev
      exact (hp _ hv hn).ne ev
    exact ⟨⟨0,le_rfl,by rw [zero_smul,hz]⟩,⟨1,zero_le_one,by rw [one_smul,eq,hz,zero_add]⟩⟩
  rcases ht.eq_or_lt with j | j
  · have hz : w = 0 := by
      by_contra hn
      rw [← j, zero_mul] at ew
      exact (hp _ hw hn).ne ew
    exact ⟨⟨1,zero_le_one,by rw [one_smul,eq,hz,add_zero]⟩,⟨0,le_rfl,by rw [zero_smul,hz]⟩⟩
  have pv := pushes_smul hv' s⁻¹
  have pw := pushes_smul hw' t⁻¹
  rw [inv_smul_smul₀ h.ne'] at pv
  rw [inv_smul_smul₀ j.ne'] at pw
  obtain ⟨h₁,h₂⟩ := (mem_extremePoints.mp he).2 (s⁻¹ • v)
    ⟨cone_on_scale hv (inv_pos.mpr h).le, (inv_mul_le_iff₀ h).mpr ev.ge,pv⟩ (t⁻¹ • w)
    ⟨cone_on_scale hw (inv_pos.mpr j).le, (inv_mul_le_iff₀ j).mpr ew.ge,pw⟩
    ⟨s,t,h,j,hsum,by rw [smul_inv_smul₀ h.ne',smul_inv_smul₀ j.ne',← eq]⟩
  exact ⟨⟨s,hs,by rw [← h₁,smul_inv_smul₀ h.ne']⟩,⟨t,ht,by rw [← h₂,smul_inv_smul₀ j.ne']⟩⟩

end Session1

-- @proof conv:lift | 5758 | hard
/-- For a projective map of normal varieties an extremal class in the image
cone lifts to an extremal class on the source. No spanning curve is needed. -/
theorem liftRay (hX : IsNormal X.S) (hY : IsNormal Y.S) (π : X.S ⟶ U.S)
    (hπ : ProjectiveOver π) (g : Y.S ⟶ X.S) (hg : ProjectiveOver g)
    (α : CurveClass X) (he : Extremal π α) (hα : α ∈ ConeOn π (Set.range g)) :
    ∃ β, Extremal (g ≫ π) β ∧ PushesClass g β α := by
  have hgp : ProjectiveOver (g ≫ π) :=
    ⟨IsProjectiveMorphism.comp hg.1 hπ.1, by rw [Category.assoc,hπ.2,hg.2]⟩
  obtain ⟨H,hH,_⟩ := Session1.effectiveAmple hY hgp
  obtain ⟨β,hβ,hp,hm,hext⟩ := Session1.minimized_extreme
    (Session1.compact_truncation hY hH) (pushClosedCone hX hY π hπ g hg α hα)
  refine ⟨β, ⟨hβ, ?_, ?_⟩, hp⟩
  · intro hz
    rw [hz] at hp
    exact he.2.1 (Session1.pushes_unique hX he.1 Session1.zero_cone hp (fun _ _ _ => rfl))
  · intro v hv w hw eq
    obtain ⟨a,ha,hav⟩ := Session1.push_exists hX hY hg hv
    obtain ⟨b,hb,hbw⟩ := Session1.push_exists hX hY hg hw
    have hu : PushesClass g β (a+b) := by
      intro D G hr
      rw [eq, Pi.add_apply, Pi.add_apply, hav D G hr, hbw D G hr]
    have hα' := Session1.pushes_unique hX he.1 (Session1.cone_add_closed ha hb) hp hu
    obtain ⟨⟨s,hs,es⟩,⟨t,ht,et⟩⟩ := he.2.2 a ha b hb hα'
    subst a b
    rw [← add_smul] at hα'
    have heq : s + t = 1 :=
      smul_left_injective ℝ he.2.1 (hα'.symm.trans (one_smul ℝ α).symm)
    exact Session1.lift_on_ray (compactBase hY _ hgp H hH).2 hm hext hv hw hs ht heq
      hav hbw eq

end BCHM
end
end
