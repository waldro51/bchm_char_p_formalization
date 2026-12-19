module

public import BCHM.Session1.ProjectiveAmple
public import BCHM.Session1.CurveBounds
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceCharts.AffineOverBase
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Clearing poles over a proper closed subset of a quasi-projective base.
All twisting divisors have a trivial frame along each vertical curve. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.ProjectiveFromSections
open Stacks.AlgebraicGeometry.ProjectiveSpaceCharts
open Stacks.ProjectiveSpaceModuli Stacks.TwistPullbackPinned
open scoped Classical
universe u
namespace BCHM.Session1
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S} {D E : Divisor X}

def TrivialOnCurves (π : X.S ⟶ U.S) (D : Divisor X) : Prop :=
  Cartier D ∧ ∀ C : Curve X, C.Vertical π → RestrictsCartier C.f D 0

theorem TrivialOnCurves.add (h : TrivialOnCurves π D) (g : TrivialOnCurves π E) :
    TrivialOnCurves π (D+E) :=
  ⟨cartier_add h.1 g.1, fun C hv => by simpa using restrict_add (h.2 C hv) (g.2 C hv)⟩

theorem TrivialOnCurves.zero (π : X.S ⟶ U.S) : TrivialOnCurves π 0 :=
  ⟨(restrict_zero (𝟙 X.S)).1, fun C _ => restrict_zero C.f⟩

theorem TrivialOnCurves.nsmul (h : TrivialOnCurves π D) (m : ℕ) :
    TrivialOnCurves π (m • D) := by
  induction m with
  | zero => rw [zero_smul]; exact .zero π
  | succ m ih => rw [succ_nsmul]; exact ih.add h

theorem TrivialOnCurves.of_frame (hd : Cartier D)
    (h : ∀ C : Curve X, C.Vertical π → ∃ t, ∀ y, LocalEquation D (C.f y) t) :
    TrivialOnCurves π D := by
  refine ⟨hd, fun C hv => ?_⟩
  obtain ⟨t, ht⟩ := h C hv
  have ht₀ : t ≠ 0 := by obtain ⟨_,_,ht',_⟩ := ht (genericPoint C.T.S); exact ht'
  refine ⟨hd,(restrict_zero C.f).2.1,t,1,ht _,one_ne_zero,fun Q =>
    ⟨t,1,ht _,⟨1,?_,?_⟩,one_ne_zero,?_⟩⟩
  · rw [map_one, div_self ht₀]
  · exact map_one (C.f.stalkMap _).hom
  · simp [ord]

theorem TrivialOnCurves.of_principal {t : X.F} (h : Principal D t) :
    TrivialOnCurves π D :=
  of_frame (fun _ => ⟨⊤,t,trivial,h.1,fun P _ => h.2 P⟩)
    (fun _ _ => ⟨t,fun _ => ⟨⊤,trivial,h.1,fun P _ => h.2 P⟩⟩)

theorem TrivialOnCurves.degree_eq_zero [IsAlgClosed k] (hx : IsNormal X.S)
    (h : TrivialOnCurves π D) (C : Curve X) (hv : C.Vertical π) : degree C D = 0 := by
  rw [degree_cartier hx C (h.2 C hv), map_zero]

open ChartDivisor in
theorem trivial_chart {n : ℕ} (f : U.S ⟶ projectiveSpaceOver n (Spec (.of k)))
    (hx : IsNormal X.S) (b : Fin (n+1))
    (hb : f (π (genericPoint X.S)) ∈ coordChart n (Spec (.of k)) b) :
    ∃ D : Divisor X, TrivialOnCurves π D ∧ 0 ≤ D ∧
      ∀ P : Prime X, f (π P.val) ∉ coordChart n (Spec (.of k)) b → 0 < D P := by
  let g := (π ≫ f) ≫ projectiveSpaceOver.toIntegralAtUniverse n (Spec (.of k))
  let s := pullbackCoordSection g
  have hchart (i) (x : X.S) :
      x ∈ nvCover s i ↔ f (π x) ∈ coordChart n (Spec (.of k)) i := by
    unfold nvCover s
    rw [nvOpen_pullbackCoordSection]
    rfl
  have hc (x : X.S) : ∃ i, x ∈ nvCover s i := by
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ((iSup_coordChart_eq_top n (Spec (.of k))).ge
      (show f (π x) ∈ (⊤ : (projectiveSpaceOver n (Spec (.of k))).Opens) from trivial))
    exact ⟨i,(hchart i x).mpr hi⟩
  let b' : Live s := ⟨b,(hchart _ _).mpr hb⟩
  obtain ⟨D,hD⟩ := exists_divisor s hc b'
  have hd : Cartier D := by
    intro x
    obtain ⟨i, hi⟩ := live_cover s hc x
    exact ⟨_,_,hi,quot_ne s i b',hD i⟩
  have he : 0 ≤ D := by
    intro P
    obtain ⟨i,hi⟩ := live_cover s hc P.val
    rw [Finsupp.zero_apply,hD i P hi]
    exact_mod_cast quot_ord s i b' P hi
  refine ⟨D, TrivialOnCurves.of_frame hd ?_,he,fun P hp => ?_⟩
  · intro C hv
    obtain ⟨i,hi⟩ := live_cover s hc (C.f (genericPoint C.T.S))
    refine ⟨quot s i b',fun y => ⟨nvCover s i.val,?_,quot_ne s i b',hD i⟩⟩
    rw [hchart,hv y (genericPoint C.T.S)]
    exact (hchart _ _).mp hi
  · refine lt_of_le_of_ne (he P) fun hz => hp ?_
    have heq : D P = (ord P (1 : X.F) : ℝ) := by simpa [ord] using hz.symm
    obtain ⟨W,hw,_,hw'⟩ := eqn_at_prime one_ne_zero heq
    apply (hchart b P.val).mp
    apply (generates_iff s hx hc b' b' hD P.val).mp
    refine ⟨quot_ne s _ _,W,hw,fun Q h => ?_⟩
    have hself : quot s b' b' = 1 := by
      unfold ChartDivisor.quot
      rw [ratio_self]
      exact map_one (X.S.presheaf.germ _ _ _).hom
    simp [hself,hw' Q h,ord]

/-- A prime which does not dominate the image of X can be covered by a
numerically trivial effective Cartier divisor. No normality of U is used. -/
theorem cover_vertical_prime (hx : IsNormal X.S) (P : Prime X)
    (hp : π P.val ≠ π (genericPoint X.S)) :
    ∃ D : Divisor X, TrivialOnCurves π D ∧ 0 ≤ D ∧ 0 < D P := by
  obtain ⟨n,f,hf,_,_⟩ := U.quasiProjective
  let T := Spec (CommRingCat.of k)
  let i := π ≫ f
  obtain ⟨b,hb⟩ := Opens.mem_iSup.mp ((iSup_coordChart_eq_top n T).ge
    (show i (genericPoint X.S) ∈ (⊤ : (projectiveSpaceOver n T).Opens) from trivial))
  obtain ⟨D,hd,he,hpos⟩ := trivial_chart (π := π) f hx b hb
  let A := coordChart n T b
  by_cases h : i P.val ∈ A
  swap
  · exact ⟨D,hd,he,hpos P h⟩
  have ha : IsAffineOpen A := by
    have H := affine_inter_chart (isAffineHom_coordChart_structureMorphism n T b)
      ⟨⊤,isAffineOpen_top T⟩
    simpa [A] using H
  let W : (projectiveSpaceOver n T).Opens :=
    ⟨(closure {i P.val})ᶜ,isClosed_closure.isOpen_compl⟩
  have hw : i (genericPoint X.S) ∈ W := by
    intro ho
    have hs := specializes_iff_mem_closure.mpr (show i (genericPoint X.S) ∈ closure {i P.val} from ho)
    have hs' := ((genericPoint_spec X.S).specializes (Set.mem_univ P.val)).map i.continuous
    exact hp (f.isEmbedding.injective (hs.antisymm hs').eq)
  obtain ⟨a,haW,hax⟩ := ha.exists_basicOpen_le (V := W) ⟨_,hw⟩ hb
  let B := i ⁻¹ᵁ A
  let q : Γ(X.S,B) := i.app A a
  have hpre : i ⁻¹ᵁ (projectiveSpaceOver n T).basicOpen a = X.S.basicOpen q :=
    Scheme.preimage_basicOpen i a
  have hq : genericPoint X.S ∈ X.S.basicOpen q := hpre ▸ (show genericPoint X.S ∈
    i ⁻¹ᵁ (projectiveSpaceOver n T).basicOpen a from hax)
  have hP : P.val ∉ X.S.basicOpen q := by
    rw [← hpre]
    exact fun h' => (show i P.val ∉ W from fun z => z (subset_closure (Set.mem_singleton _))) (haW h')
  obtain ⟨g,hg,hz,hg'⟩ := basic_boundary hx q _ hq
  obtain ⟨E,hE,_⟩ := principalExists g hg
  have heB (Q : Prime X) (hQ : Q.val ∈ B) : 0 ≤ E Q := by
    rw [hE.2]
    by_cases hq' : Q.val ∈ X.S.basicOpen q
    · simp [hz Q hq']
    exact_mod_cast (hg' Q hQ hq').le
  have hav (Q : Prime X) : ∀ᶠ m : ℕ in atTop, 0 ≤ E Q + m * D Q := by
    by_cases hQ : Q.val ∈ B
    · exact Eventually.of_forall fun m => add_nonneg (heB Q hQ)
        (mul_nonneg (Nat.cast_nonneg _) (he Q))
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (hpos Q hQ)
    exact (ht.eventually (eventually_ge_atTop (-(E Q)))).mono fun _ hm =>
      neg_le_iff_add_nonneg'.mp hm
  obtain ⟨m,hm⟩ := (E.support.finite_toSet.eventually_all.mpr fun Q _ => hav Q).exists
  refine ⟨E + m • D, (TrivialOnCurves.of_principal hE).add (hd.nsmul m), ?_, ?_⟩
  · intro Q
    rw [Finsupp.zero_apply,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul]
    by_cases hm' : Q ∈ E.support
    · exact hm Q hm'
    rw [Finsupp.notMem_support_iff.mp hm',zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) (he Q)
  · rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,hE.2]
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast hg' P h hP)
      (mul_nonneg (Nat.cast_nonneg _) (he P))

/-- Add twists from the base to absorb a divisor whose negative
coefficients are all over proper closed subsets of the image. -/
theorem dominate_vertical (hx : IsNormal X.S) (π : X.S ⟶ U.S) (D : Divisor X)
    (h : ∀ P : Prime X, D P < 0 → π P.val ≠ π (genericPoint X.S)) :
    ∃ E : Divisor X, TrivialOnCurves π E ∧ 0 ≤ D + E := by
  have aux (P : Prime X) : ∃ E : Divisor X, TrivialOnCurves π E ∧
      0 ≤ E ∧ 0 ≤ D P + E P := by
    by_cases hn : D P < 0
    · obtain ⟨A,ha,he,hp⟩ := cover_vertical_prime hx P (h P hn)
      obtain ⟨n,hn⟩ := exists_nat_gt (-D P / A P)
      refine ⟨n • A,ha.nsmul n,nsmul_nonneg he _,?_⟩
      rw [Finsupp.smul_apply,nsmul_eq_mul]
      exact neg_le_iff_add_nonneg'.mp ((div_lt_iff₀ hp).mp hn).le
    exact ⟨0,.zero π,le_rfl,by simpa using le_of_not_gt hn⟩
  choose A ha he hp using aux
  have hT (S : Finset (Prime X)) : TrivialOnCurves π (∑ P ∈ S, A P) := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact .zero π
    | @insert a S h ih => rw [Finset.sum_insert h]; exact (ha a).add ih
  refine ⟨_, hT D.support, fun P => ?_⟩
  rw [Finsupp.zero_apply,Finsupp.add_apply,Finsupp.finsetSum_apply]
  by_cases hmem : P ∈ D.support
  · exact (hp P).trans (add_le_add_right
      (Finset.single_le_sum (f := fun Q => A Q P) (fun Q _ => he Q P) hmem) _)
  rw [Finsupp.notMem_support_iff.mp hmem, zero_add]
  exact Finset.sum_nonneg fun Q _ => he Q P

theorem ample_effective_twist (hx : IsNormal X.S) (h : AmpleCartier π D) :
    ∃ E : Divisor X, TrivialOnCurves π E ∧ ∃ m : ℕ, 0 < m ∧ 0 ≤ m • D + E := by
  obtain ⟨V,ha,hv,_⟩ := exists_isAffineOpen_mem_and_subset
    (show π (genericPoint X.S) ∈ (⊤ : U.S.Opens) from trivial)
  obtain ⟨m,s,W,hm,hs,hw,_,he⟩ := h.2 ⟨V,ha⟩ _ hv
  have hne := ((he _).mp hw).2.1
  obtain ⟨F,hF,_⟩ := principalExists s hne
  obtain ⟨G,hG,hpos⟩ := dominate_vertical hx π (m • D + F) (by
    intro P hn e
    have hP : π P.val ∈ V := by rwa [e]
    rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,hF.2,add_comm] at hn
    exact hn.not_ge ((unroundedSectionTest _ _ _ _ hne).mp hs P hP))
  exact ⟨F+G, (TrivialOnCurves.of_principal hF).add hG,m,hm, by rwa [← add_assoc]⟩

theorem prime_non_dominant (hx : IsNormal X.S) (a : Modification X U) (P : Prime X) :
    a.f P.val ≠ a.f (genericPoint X.S) := by
  intro he
  have h := a.birational
  rw [isBirational_iff, genericPoints_eq_singleton, genericPoints_eq_singleton,
    Set.bijOn_singleton] at h
  have he' := he.trans h.1
  have surj : Function.Surjective (algebraMap (U.S.presheaf.stalk (a.f P.val)) U.S.functionField) := by
    rw [he']
    intro t
    refine ⟨t, ?_⟩
    change U.S.presheaf.stalkSpecializes (specializes_refl (genericPoint U.S)) t = t
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  have := primeStalkDVR hx P
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  let u := algebraMap (X.S.presheaf.stalk P.val) X.S.functionField t
  obtain ⟨s,hs⟩ := a.pull.surjective u⁻¹
  obtain ⟨r,hr⟩ := surj s
  have h' : algebraMap (X.S.presheaf.stalk P.val) X.S.functionField (a.f.stalkMap P.val r) =
      u⁻¹ := by rw [a.pull_stalk, hr, hs]
  apply ht.not_isUnit
  refine isUnit_iff_exists_inv.mpr ⟨a.f.stalkMap P.val r, ?_⟩
  apply FaithfulSMul.algebraMap_injective _ X.S.functionField
  rw [map_mul,h',map_one]
  exact mul_inv_cancel₀ (Scheme.algebraMap_functionField_ne_zero ht.ne_zero)

end BCHM.Session1
end
