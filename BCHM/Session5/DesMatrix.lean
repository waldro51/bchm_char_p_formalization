module

import BCHM.Session1.ChartClearing
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import BCHM.Session5.DesExceptionSign
public import BCHM.Session5.DesProper
import BCHM.Session2.DilutionRegular
import BCHM.Session3.Rational
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import BCHM.Session5.DesCurveCut

/-! Test a vertical difference by moving curves of bounded degree. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X W V : Variety k}

private lemma localSection (hx : IsNormal X.S) {C : Curve X} {D : Divisor X}
    {E : Divisor C.T} (hE : RestrictsCartier C.f D E) {U : X.S.Opens} (hU : ∀ x, C.f x ∈ U)
    {s : X.F} (hs : IsSection D U 1 s)
    (hg : GeneratesAt D 1 s (C.f (genericPoint C.T.S))) : 0 ≤ weighted C.T E := by
  obtain ⟨w,G,hG,hp⟩ := pulledSection hx hE hU hg.1 hs hg
  have htot : 0 ≤ weighted C.T (G + E) := by
    rw [weighted_eq]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hp i).1
  rwa [map_add,weightedPrincipal C hG,zero_add] at htot

private lemma weightedLocal (hx : IsNormal X.S) (C : Curve X) {D : Divisor X} (U : X.S.Opens) (hU : ∀ x, C.f x ∈ U) (he : ∀ P : Prime X, P.val ∈ U → 0 ≤ D P)
    {E : Divisor C.T} (hr : Restricts C.f D E)
    (V : X.S.Opens) (hv : C.f (genericPoint C.T.S) ∈ V)
    (hz : ∀ P : Prime X, P.val ∈ V → D P = 0) : 0 ≤ weighted C.T E := by
  obtain ⟨r,c,A,B,h,hD,hE⟩ := hr
  by_contra! hneg
  let S := insert (-weighted C.T E) ((D.support.filter (fun P => P.val ∈ U)).image D)
  obtain ⟨φ,n,hφ,hn⟩ := integerFunctional c S (by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact neg_pos.mpr hneg
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hP,hPU⟩ := Finset.mem_filter.mp hP
    exact lt_of_le_of_ne (he P hPU) (Finsupp.mem_support_iff.mp hP).symm)
  have hf (w : Fin r → ℝ) (hw : ∀ i, ∃ z : ℤ, w i = z) :
      (φ (∑ i, c i*w i) : ℝ) = ∑ i, n i • w i := by
    simpa only [Nat.cast_one,one_mul] using
      clear_eval (c := c) (l := φ) (m := 1) (z := n) (by simpa using hn) w hw
  let M := ∑ i, n i • A i
  have hM (P : Prime X) : M P = (φ (D P) : ℝ) := by
    simp only [M,hD,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    exact (hf _ (fun i => coeff_integer (h i).1 P)).symm
  have hs : IsSection M U 1 1 := by
    refine (unroundedSectionTest _ _ _ _ one_ne_zero).mpr fun P hPU => ?_
    have hpos : 0 ≤ φ (D P) := by
      by_cases hp : D P = 0
      · simp [hp]
      exact (hφ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem D
        (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hp,hPU⟩)))).le
    simp [ord,hM,hpos]
  have hg : GeneratesAt M 1 1 (C.f (genericPoint C.T.S)) :=
    ⟨one_ne_zero,V,hv,fun P hp => by simp [ord,hM,hz P hp]⟩
  have hres := restrict_sum Finset.univ (fun i => n i • A i) (fun i => n i • B i)
    (fun i => restrict_int (h i) _)
  have hb := localSection hx hres hU hs hg
  simp only [map_sum,map_zsmul] at hb
  have hgt := hφ _ (Finset.mem_insert_self (-weighted C.T E) _)
  rw [map_neg,neg_pos,hE,map_sum] at hgt
  simp only [map_smul,smul_eq_mul] at hgt
  rw [← hf _ (fun i => weightedIntegral (h i).2.1)] at hb
  exact hgt.not_ge (by exact_mod_cast hb)

private lemma weightedCrossing (hx : IsNormal W.S) (C : Curve W)
    (F : Prime W) {E : Divisor C.T} (he : RestrictsCartier C.f F.divisor E)
    (hη : C.f (genericPoint C.T.S) ∉ closure {F.val})
    (P : Prime C.T) (hP : C.f P.val ∈ closure {F.val}) : fieldDegree C.T P ≤ weighted C.T E := by
  let U : W.S.Opens := ⟨(closure {F.val})ᶜ,isClosed_closure.isOpen_compl⟩
  have hg : GeneratesAt F.divisor 1 1 (C.f (genericPoint C.T.S)) := by
    refine ⟨one_ne_zero,U,hη,fun P hP => ?_⟩
    have hne : P ≠ F := fun he => hP (he.symm ▸ subset_closure (Set.mem_singleton _))
    simp [ord,Prime.divisor,Finsupp.single_eq_of_ne hne]
  have hs : IsSection F.divisor ⊤ 1 1 := by
    refine (unroundedSectionTest _ _ _ _ one_ne_zero).mpr fun P _ => ?_
    simp [ord,Prime.divisor,Finsupp.single_apply]
    split <;> norm_num
  obtain ⟨w,G,hG,hm⟩ := pulledSection hx he (fun _ => trivial) one_ne_zero hs hg
  have hpos : 0 < (G+E) P := by
    apply (hm P).2
    rintro ⟨_,V,hV,h⟩
    have ht := h F ((specializes_iff_mem_closure.mpr hP).mem_open V.isOpen hV)
    simp [Prime.divisor,ord] at ht
  have h₁ : 1 ≤ (G+E) P := by
    obtain ⟨n,hn⟩ := coeff_integer he.2.1 P
    rw [Finsupp.add_apply,hG.2,hn] at hpos ⊢
    exact_mod_cast Int.add_one_le_of_lt (show 0 < ord P w + n by exact_mod_cast hpos)
  have htot : fieldDegree C.T P ≤ weighted C.T (G + E) := by
    rw [weighted_eq]
    exact le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h₁)
      (Finset.single_le_sum (f:=fun Q => (fieldDegree C.T Q : ℝ)*(G+E) Q)
        (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hm i).1)
        (Finsupp.mem_support_iff.mpr hpos.ne'))
  rwa [map_add,weightedPrincipal C hG,zero_add] at htot

def CrossingBounds (g : W.S ⟶ V.S) (A : Divisor W) (F T : Prime W) (K : ℝ) : Prop :=
  ∀ U : W.S.Opens, F.val ∈ U →
    ∃ C : Curve W, C.Vertical g ∧ C.f (genericPoint C.T.S) ∈ U ∧
      ∃ P : Prime C.T, C.f P.val ∈ closure {T.val} ∧
      ∀ D, RestrictsCartier C.f A D → weighted C.T D ≤ K * fieldDegree C.T P

private lemma crossingPositive (hw : IsNormal W.S) {g : W.S ⟶ V.S}
    {F T : Prime W} {P A : Divisor W} (hm : ClosedMovable P)
    {L : Divisor W} (ha : AbsAmple L) {K : ℝ} (hc : CrossingBounds g A F T K)
    (U : W.S.Opens) (hu : F.val ∈ U) :
    ∃ C : Curve W, C.Vertical g ∧ C.f (genericPoint C.T.S) ∈ U ∧
      ∃ Q : Prime C.T, C.f Q.val ∈ closure {T.val} ∧
      (∀ D, RestrictsCartier C.f A D → weighted C.T D ≤ K * fieldDegree C.T Q) ∧
      ∀ D, Restricts C.f (P+L) D → 0 ≤ weighted C.T D := by
  obtain ⟨n,z,M,h,htr⟩ := hm.2 L ha
  choose s hs hs' using fun i => (h i).2.2 F
  choose B hb hg using fun i => (hs' i).2
  let O : W.S.Opens := ⟨⋂ i, (B i : Set W.S), isOpen_iInter_of_finite fun i => (B i).isOpen⟩
  obtain ⟨C,hc,hO,Q,hP,hK⟩ := hc (U ⊓ O) ⟨hu,Set.mem_iInter.mpr hb⟩
  refine ⟨C,hc,hO.1,Q,hP,hK,fun D hd => ?_⟩
  choose B' hb' using fun i => restrictCartier_exists hw C.f (h i).2.1
  have hnn (i) : 0 ≤ weighted C.T (B' i) :=
    weightedSection hw (hb' i) (hs i)
      ⟨(hs' i).1,B i,Set.mem_iInter.mp hO.2 i,hg i⟩
  obtain ⟨T,ht,ht'⟩ := htr.2 C
  have hM : Restricts C.f (∑ i, z i • M i) (∑ i, z i • B' i) := ⟨n,z,M,B',hb',rfl,rfl⟩
  have hD := restrictLinear ht hM 1
  rw [one_smul,one_smul,sub_add_cancel] at hD
  rw [weightedUnique hw C hd hD,map_add,show weighted C.T T = 0 from ht',zero_add,map_sum]
  exact Finset.sum_nonneg fun i _ => by
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg (h i).1 (hnn i)

variable {g : W.S ⟶ V.S} {Q : Prime V} {G P L R : Divisor W} {B : Divisor V}

private lemma verticalOpen (Q : Prime V) (E : Divisor W)
    (hv : ∀ F ∈ E.support, g F.val ≠ genericPoint V.S) :
    ∃ U : V.S.Opens, Q.val ∈ U ∧ ∀ F : Prime W, g F.val ∈ U → g F.val ≠ Q.val → E F = 0 := by
  let S := E.support.filter fun F => g F.val ≠ Q.val
  let U := (⋃ F : S, closure {g F.val.val})ᶜ
  have hU : IsOpen U := (isClosed_iUnion_of_finite (fun F : S =>
    isClosed_closure (s := {g F.val.val}))).isOpen_compl
  refine ⟨⟨U,hU⟩,fun h => ?_,fun F hF hn => ?_⟩
  · obtain ⟨F,hF⟩ := Set.mem_iUnion.mp h
    obtain ⟨hf,hne⟩ := Finset.mem_filter.mp F.property
    have hs := specializes_iff_mem_closure.mpr hF
    have hlt : Q.val < g F.val.val :=
      ⟨Scheme.le_iff_specializes.mpr hs,fun h => hne ((Scheme.le_iff_specializes.mp h).antisymm hs).eq.symm⟩
    have hdim := Order.coheight_add_one_le hlt
    rw [Q.property] at hdim
    have hz : Order.coheight (g F.val.val) = 0 := by
      by_contra hn
      have h₁ : 0 < Order.coheight (g F.val.val) := lt_of_le_of_ne bot_le (Ne.symm hn)
      have h₂ : 1 ≤ Order.coheight (g F.val.val) := by
        simpa using (ENat.add_one_le_iff (by decide : (0 : ℕ∞) ≠ ⊤)).mpr h₁
      have h₃ := (add_le_add_left h₂ (1:ℕ∞)).trans hdim
      norm_num at h₃
    have hge : g F.val.val ≤ genericPoint V.S :=
      Scheme.le_iff_specializes.mpr (genericPoint_specializes _)
    exact hv _ hf (Specializes.antisymm
      (Scheme.le_iff_specializes.mp ((Order.coheight_eq_zero.mp hz) hge))
      (genericPoint_specializes _)).eq
  by_contra h
  exact hF (Set.mem_iUnion.mpr
    ⟨⟨F,Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h,hn⟩⟩,subset_closure (Set.mem_singleton _)⟩)

private lemma contradictCrossing (hw : Regular W) (hp : IsHProjective W.toSpec)
    (hs : Function.Surjective g) (hv : IsNormal V.S)
    (hm : ClosedMovable P) (hl : Restricts g B L) (he : FieldTrivial (P-(L+R)))
    (hr : ∀ F ∈ R.support, g F.val ≠ genericPoint V.S)
    (hc : Cartier Q.divisor) (hg : ProperRestriction g Q.divisor G)
    {F T : Prime W} {a : ℝ} (hf : g F.val = Q.val) (hF : R F = a*G F)
    (ht : R T < a*G T) (hmax : ∀ Z : Prime W, g Z.val = Q.val → R Z ≤ a*G Z)
    {A : Divisor W} (ha : AmpleCartier (X := W) (U := specBase k) W.toSpec A)
    {K : ℝ} (hk : 0 < K) (hcross : CrossingBounds g A F T K) : False := by
  have hw' := normalOfRegular hw
  let d := a*G T-R T
  have hd : 0 < d := sub_pos.mpr ht
  have hne : F ≠ T := by rintro rfl; exact ht.ne hF
  let E := a • G-R-d • T.divisor
  have hn (Z : Prime W) (hz : g Z.val = genericPoint V.S) : E Z = 0 := by
    have h₁ : G Z = 0 := properHorizontal hs hg _ hz
    have h₂ : R Z = 0 := by_contra fun h => hr _ (Finsupp.mem_support_iff.mpr h) hz
    have h₃ : Z ≠ T := by rintro rfl; rw [h₁,h₂,mul_zero] at ht; exact lt_irrefl _ ht
    simp [E,h₁,h₂,Prime.divisor,Finsupp.single_eq_of_ne h₃]
  obtain ⟨U,hu,hU⟩ := verticalOpen (g := g) Q E
    (fun Z hz h => Finsupp.mem_support_iff.mp hz (hn _ h))
  have hE : ∀ Z : Prime W, Z.val ∈ g ⁻¹ᵁ U → 0 ≤ E Z := by
    intro Z hZ
    by_cases hz : g Z.val = Q.val
    · by_cases hzt : Z = T
      · subst Z
        simp [E,d,Prime.divisor]
      simpa [E,Prime.divisor,Finsupp.single_eq_of_ne hzt] using sub_nonneg.mpr (hmax Z hz)
    rw [hU Z hZ hz]
  have hz : E F = 0 := by simp [E,hF,Prime.divisor,Finsupp.single_eq_of_ne hne]
  obtain ⟨V',hv',_,hv''⟩ := eqn_at_prime (P := F) (D := E) (f := 1) one_ne_zero
    (by simp [ord,hz])
  let O : W.S.Opens := ⟨(closure {T.val})ᶜ,isClosed_closure.isOpen_compl⟩
  have ho : F.val ∈ O := by
    intro h
    have hs := specializes_iff_mem_closure.mpr h
    have hlt : F.val < T.val := ⟨Scheme.le_iff_specializes.mpr hs,
      fun h => hne (Subtype.ext ((Scheme.le_iff_specializes.mp h).antisymm hs).eq)⟩
    have hf := Order.coheight_add_one_le hlt
    rw [F.property,T.property] at hf
    norm_num at hf
  let t := d / (2*K)
  have ht' : 0 < t := div_pos hd (by positivity)
  have hpos : AbsAmple (t • A) :=
    ⟨specBase k,W.toSpec,inferInstanceAs (IsIso (𝟙 (Spec (.of k)))),overSpec W hp,
      scalePositive (ampleOfCartier ha) ht'⟩
  obtain ⟨C,hC,hV,Y,hP,hK,hpos'⟩ := crossingPositive hw' hm hpos hcross
    ((g ⁻¹ᵁ U) ⊓ V' ⊓ O) ⟨⟨show g F.val ∈ U by rwa [hf],hv'⟩,ho⟩
  have hr' (x : C.T.S) : C.f x ∈ g ⁻¹ᵁ U := by
    change g (C.f x) ∈ U
    rw [hC x (genericPoint C.T.S)]
    exact hV.1.1
  obtain ⟨M,hM⟩ := restrictCartier_exists hw' C.f ha.1
  obtain ⟨N,hN⟩ := restrictCartier_exists hw' C.f (Dilution.primeCartierOnRegular hw' hw T)
  have hA : Restricts C.f A M := ⟨1,fun _ => 1,fun _ => A,fun _ => M,
    fun _ => hM,by simp,by simp⟩
  have hT : Restricts C.f T.divisor N := ⟨1,fun _ => 1,fun _ => T.divisor,fun _ => N,
    fun _ => hN,by simp,by simp⟩
  have hN' := weightedCrossing hw' C T hN hV.2 Y hP
  have hG : Restricts g Q.divisor G := ⟨1,fun _ => 1,fun _ => Q.divisor,fun _ => G,
    fun _ => properRestricts hs hv hg hc,by simp,by simp⟩
  obtain ⟨Z,hZ,hz⟩ := he.2 C
  obtain ⟨D,hD⟩ := existsRestriction hw' C (Dilution.realCartierOnRegular hw' hw R)
  have hL := liftConstant hv hl C hC
  have hP := restrictLinear hZ (restrictLinear hL hD 1) 1
  simp only [one_smul,sub_add_cancel,zero_add] at hP
  have hzero : Restricts C.f 0 0 := ⟨0,0,0,0,fun i => Fin.elim0 i,by simp,by simp⟩
  have hG' := restrictLinear hzero (liftConstant hv hG C hC) a
  have hE' := restrictLinear (restrictLinear hG' hD (-1)) hT (-d)
  simp only [zero_add,smul_zero,neg_one_smul,neg_smul,one_smul,← sub_eq_add_neg,zero_sub] at hE'
  have h₁ := weightedLocal hw' C _ hr' hE hE' V' hV.1.2
    (fun Q hQ => by simp [hv'' Q hQ,ord])
  have h₂ := hpos' _ (restrictLinear hP hA t)
  have h₃ := mul_le_mul_of_nonneg_left (hK M hM) ht'.le
  have h₄ := mul_le_mul_of_nonneg_left hN' hd.le
  have h₅ : t*K = d/2 := by unfold t; field_simp
  simp only [map_add,map_sub,map_smul,smul_eq_mul,show weighted C.T Z = 0 from hz,map_neg] at h₁ h₂
  rw [← mul_assoc,h₅] at h₃
  have h₆ : 0 < d * fieldDegree C.T Y := mul_pos hd (by exact_mod_cast fieldDegreePos C Y)
  linarith only [h₁,h₂,h₃,h₄,h₆]

lemma matrixRatios {n : ℕ} (r z : Fin n → ℝ) (hz : ∀ i, 0 < z i)
    (a : ℝ) (hr : ∀ i, r i = a * z i) :
    ∃ M : Fin n → Fin n → ℝ, (∀ i j, M i j = M j i) ∧
      (∀ i j, i ≠ j → 0 < M i j) ∧
      (∀ i, ∑ j, M i j * z j = 0) ∧ ∀ i, 0 ≤ ∑ j, M i j * r j := by
  let t := ∑ j, z j * z j
  let M := fun i j => z i * z j - if i = j then t else 0
  have hM (i) : ∑ j, M i j * z j = 0 := by
    simp only [M,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,ite_mul,zero_mul]
    simp [t,mul_comm]
  refine ⟨M,fun i j => by simp [M,eq_comm,mul_comm],fun i j h => ?_,hM,fun i => ?_⟩
  · simpa [M,h] using mul_pos (hz i) (hz j)
  simp_rw [hr,mul_left_comm (M i _) a,← Finset.mul_sum,hM,mul_zero]
  exact le_rfl

lemma fibrePos (hs : Function.Surjective g) (hv : IsNormal V.S) (hw : IsNormal W.S)
    (hg : ProperRestriction g Q.divisor G) (F : Prime W) (hf : g F.val = Q.val) :
    0 < G F := by
  let D := Q.divisor
  have := primeStalkDVR hv Q
  have := primeStalkDVR hw F
  let R := V.S.presheaf.stalk (g F.val)
  have : IsDiscreteValuationRing R := by unfold R; rw [hf]; infer_instance
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  let r := algebraMap R V.S.functionField t
  have hr : r ≠ 0 := Scheme.algebraMap_functionField_ne_zero ht.ne_zero
  have hq : D Q = ord Q r := by
    change D Q = (Scheme.ord r Q.val : ℝ)
    simp only [D,Prime.divisor,Finsupp.single_eq_same]
    rw [← hf]
    exact_mod_cast (Scheme.ord_algebraMap_irreducible ht).symm
  obtain ⟨U,hu,hu'⟩ := eqn_at_prime (P := Q) hr hq
  have hU : LocalEquation D (g F.val) r := hf.symm ▸ (show LocalEquation D Q.val r from ⟨U,hu,hu'⟩)
  obtain ⟨φ,hφ,H⟩ := surjectiveFieldMap hs
  obtain ⟨_,hU',_,hG⟩ := properFrame hs hv hg φ hφ hU
  rw [hG F hU',ord,show φ r = _ from H F.val t]
  have hn : g.stalkMap F.val t ≠ 0 := fun hz =>
    (map_ne_zero φ).mpr hr (by rw [show φ r = _ from H F.val t,hz,map_zero])
  have hm := (Scheme.mem_maximalIdeal_iff_one_le_ord hn).mp
    (fun h => ht.not_isUnit ((isUnit_map_iff (g.stalkMap F.val).hom t).mp h))
  exact_mod_cast lt_of_lt_of_le zero_lt_one hm

lemma fibreSupport (hs : Function.Surjective g) (hv : IsNormal V.S) (hw : IsNormal W.S)
    (hg : ProperRestriction g Q.divisor G) (x : W.S) (hf : g x = Q.val) :
    ∃ F : Prime W, g F.val = Q.val ∧ x ∈ F.locus := by
  obtain ⟨O,ho,hO⟩ := verticalOpen Q G (g := g) (fun F hF h =>
    Finsupp.mem_support_iff.mp hF (properHorizontal hs hg _ h))
  suffices x ∈ support G by
    obtain ⟨F,h⟩ := Set.mem_iUnion.mp this
    obtain ⟨hF,h⟩ := Set.mem_iUnion.mp h
    have hq : g F.val ∈ O := ((specializes_iff_mem_closure.mpr h).map g.continuous).mem_open
      O.isOpen (hf.symm ▸ ho)
    exact ⟨F,by_contra (fun hn => Finsupp.mem_support_iff.mp hF (hO F hq hn)),h⟩
  by_contra hn
  let U : W.S.Opens := ⟨(support G)ᶜ,
    (isClosed_biUnion_finset (s := G.support) (fun _ _ => isClosed_closure)).isOpen_compl⟩
  let R := V.S.presheaf.stalk (g x)
  have : IsDiscreteValuationRing R := by unfold R; rw [hf]; exact primeStalkDVR hv Q
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  let r := algebraMap R V.S.functionField t
  have hr : r ≠ 0 := Scheme.algebraMap_functionField_ne_zero ht.ne_zero
  have hq : Q.divisor Q = ord Q r := by
    change Q.divisor Q = (Scheme.ord r Q.val : ℝ)
    simp only [Prime.divisor,Finsupp.single_eq_same]
    rw [← hf]
    exact_mod_cast (Scheme.ord_algebraMap_irreducible ht).symm
  obtain ⟨Z,hz,hz'⟩ := eqn_at_prime (P := Q) hr hq
  have hZ : LocalEquation Q.divisor (g x) r := hf.symm ▸ (show LocalEquation Q.divisor Q.val r from ⟨Z,hz,hz'⟩)
  obtain ⟨φ,hφ,H⟩ := surjectiveFieldMap hs
  obtain ⟨B,hB,hb,hG⟩ := properFrame hs hv hg φ hφ hZ
  have hzero (F : Prime W) (hF : F.val ∈ U ⊓ B) : ord F (φ r) = 0 := by
    have h : G F = 0 := by
      by_contra h'
      exact hF.1 (Set.mem_iUnion.mpr ⟨F,Set.mem_iUnion.mpr
        ⟨Finsupp.mem_support_iff.mpr h',subset_closure (Set.mem_singleton _)⟩⟩)
    exact_mod_cast (hG F hF.2).symm.trans h
  obtain ⟨b,hu,he⟩ := germ_unit_of_order_zero hw (V := U ⊓ B) (x := x) ⟨hn,hB⟩ (φ r) hb hzero
  have he' : b = g.stalkMap x t := FaithfulSMul.algebraMap_injective _ W.S.functionField (he.trans (H x t))
  exact ht.not_isUnit ((isUnit_map_iff (g.stalkMap x).hom t).mp (he' ▸ hu))

private lemma fibreCross (hconn : _root_.IsConnected (g ⁻¹' {Q.val})) (hc : Contraction g) (hw : IsNormal W.S)
    (hg : ProperRestriction g Q.divisor G) (J : Set (Prime W))
    (hJ : ∃ F ∈ J, g F.val = Q.val) (hJ' : ∃ F ∉ J, g F.val = Q.val) :
    ∃ F ∈ J, ∃ T ∉ J, g F.val = Q.val ∧ g T.val = Q.val ∧
      ∃ x : W.S, g x = Q.val ∧ x ∈ F.locus ∧ x ∈ T.locus := by
  have := isProper_of_isProjectiveMorphism _ hc.1.1
  let D := {F : Prime W | g F.val = Q.val}
  have hD : D.Finite := G.support.finite_toSet.subset (fun F hF =>
    Finsupp.mem_support_iff.mpr (fibrePos hc.2.2.1 hc.2.1 hw hg F hF).ne')
  let A := ⋃ F ∈ D ∩ J, F.locus
  let B := ⋃ F ∈ D \ J, F.locus
  have hA : IsClosed A := (hD.inter_of_left J).isClosed_biUnion fun _ _ => isClosed_closure
  have hB : IsClosed B := (show (D \ J).Finite from hD.sdiff).isClosed_biUnion fun _ _ => isClosed_closure
  have hsub : g ⁻¹' {Q.val} ⊆ A ∪ B := by
    intro x hx
    obtain ⟨F,hF,hx⟩ := fibreSupport hc.2.2.1 hc.2.1 hw hg x hx
    by_cases hj : F ∈ J
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨F,⟨hF,hj⟩,hx⟩)
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨F,⟨hF,hj⟩,hx⟩)
  obtain ⟨F,hF,hf⟩ := hJ
  obtain ⟨T,hT,ht⟩ := hJ'
  have h₁ : (g ⁻¹' {Q.val} ∩ A).Nonempty :=
    ⟨F.val,hf,Set.mem_iUnion₂.mpr ⟨F,⟨hf,hF⟩,subset_closure (Set.mem_singleton _)⟩⟩
  have h₂ : (g ⁻¹' {Q.val} ∩ B).Nonempty :=
    ⟨T.val,ht,Set.mem_iUnion₂.mpr ⟨T,⟨ht,hT⟩,subset_closure (Set.mem_singleton _)⟩⟩
  obtain ⟨x,hx,hxa,hxb⟩ := (isPreconnected_closed_iff.mp hconn.isPreconnected)
    A B hA hB hsub h₁ h₂
  obtain ⟨F,⟨hf,hF⟩,hxF⟩ := Set.mem_iUnion₂.mp hxa
  obtain ⟨T,⟨ht,hT⟩,hxT⟩ := Set.mem_iUnion₂.mp hxb
  exact ⟨F,hF,T,hT,hf,ht,x,hx,hxF,hxT⟩

lemma matrixExists (hconn : _root_.IsConnected (g ⁻¹' {Q.val})) (hw : Regular W) (hp : IsHProjective W.toSpec)
    (hc : Contraction g) (hm : ClosedMovable P) (hl : Restricts g B L)
    (he : FieldTrivial (P-(L+R))) (hr : ∀ F ∈ R.support, g F.val ≠ genericPoint V.S)
    (hQ : Cartier Q.divisor) (hg : ProperRestriction g Q.divisor G)
    {A : Divisor W} (ha : AmpleCartier (X := W) (U := specBase k) W.toSpec A)
    (hb : ∀ F T : Prime W, F ≠ T → g F.val = Q.val → g T.val = Q.val →
      (∃ x : W.S, g x = Q.val ∧ x ∈ F.locus ∧ x ∈ T.locus) →
        ∃ K, 0 < K ∧ CrossingBounds g A F T K) :
    ∃ (m : ℕ) (T : Fin m ↪ Prime W) (M : Fin m → Fin m → ℝ),
      Set.range T = {F | g F.val = Q.val} ∧
      (∀ i, 0 < G (T i)) ∧ (∀ i j, M i j = M j i) ∧
      (∀ i j, i ≠ j → 0 < M i j) ∧
      (∀ i, ∑ j, M i j * G (T j) = 0) ∧ ∀ i, 0 ≤ ∑ j, M i j * R (T j) := by
  have hw' := normalOfRegular hw
  let D := {F : Prime W | g F.val = Q.val}
  have hpos (F : Prime W) (hF : F ∈ D) : 0 < G F :=
    fibrePos hc.2.2.1 hc.2.1 hw' hg F hF
  have hD : D.Finite := G.support.finite_toSet.subset (fun F hF =>
    Finsupp.mem_support_iff.mpr (hpos F hF).ne')
  have : Fintype D := hD.fintype
  obtain ⟨x,hx⟩ := hc.2.2.1 Q.val
  obtain ⟨F,hF,_⟩ := fibreSupport hc.2.2.1 hc.2.1 hw' hg x hx
  obtain ⟨Z,hZ,hmax⟩ := Finset.exists_max_image hD.toFinset (fun F => R F / G F)
    ⟨F,hD.mem_toFinset.mpr hF⟩
  have hZ' := hD.mem_toFinset.mp hZ
  let a := R Z / G Z
  have hmax' (F : Prime W) (hF : F ∈ D) : R F ≤ a*G F :=
    (div_le_iff₀ (hpos _ hF)).mp (hmax F (hD.mem_toFinset.mpr hF))
  let J := {F : Prime W | R F = a*G F}
  have hJ : D ⊆ J := by
    intro T hT
    by_contra hn
    obtain ⟨F,hF,T,hT,hf,ht,h⟩ := fibreCross hconn hc hw' hg J
      ⟨Z,(div_mul_cancel₀ _ (hpos Z hZ').ne').symm,hZ'⟩ ⟨T,hn,hT⟩
    obtain ⟨K,hK,hcross⟩ := hb F T (fun e => hT (e ▸ hF)) hf ht h
    exact contradictCrossing hw hp hc.2.2.1 hc.2.1 hm hl he hr hQ hg hf hF
      (lt_of_le_of_ne (hmax' T ht) hT) hmax' ha hK hcross
  let e := (Fintype.equivFin D).symm
  let T : Fin (Fintype.card D) ↪ Prime W := ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective⟩
  have ht (i) : T i ∈ D := (e i).property
  obtain ⟨M,hM⟩ := matrixRatios (fun i => R (T i)) (fun i => G (T i)) (fun i => hpos _ (ht i)) a
    (fun i => hJ (ht i))
  refine ⟨_,T,M,Set.ext (fun F => ⟨?_,?_⟩),fun i => hpos _ (ht i),hM⟩
  · rintro ⟨i,rfl⟩
    exact ht i
  intro hF
  exact ⟨e.symm ⟨F,hF⟩,congrArg Subtype.val (e.apply_symm_apply ⟨F,hF⟩)⟩

end BCHM.NV
end

/-! Moving vertical curves with controlled degree, even over a
non-algebraically closed field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Cutting
open Session1
variable {k : Type u} [Field k] {X Y V : Variety k}
attribute [local instance] Variety.scalars

def inAmbient (C : Curve Y) {j : Y.S ⟶ X.S} [IsClosedImmersion j]
    (hj : j ≫ X.toSpec = Y.toSpec) : Curve X where
  T := C.T
  normal := C.normal
  dim := C.dim
  proper := C.proper
  f := C.f ≫ j
  overK := by rw [Category.assoc,hj,C.overK]
  nonconstant := by
    obtain ⟨x,y,h⟩ := C.nonconstant
    exact ⟨x,y,fun e => h (j.isEmbedding.injective e)⟩

lemma simultaneous {ι : Type*} [Finite ι] (x : X.S) (U : ι → X.S.Opens) (h : ∀ i, x ∈ U i) :
    ∃ O : X.S.Opens, x ∈ O ∧ ∀ y ∈ O, ∀ i, y ∈ U i :=
  ⟨⟨⋂ i, (U i : Set X.S),isOpen_iInter_of_finite fun i => (U i).isOpen⟩,
    Set.mem_iInter.mpr h,fun y hy => Set.mem_iInter.mp hy⟩

set_option maxHeartbeats 1500000 in
lemma crossingDegree (hx : IsNormal X.S) {D : Divisor X} {q : X.S} (A : Atlas D q)
    {j : Y.S ⟶ X.S} [IsClosedImmersion j] (hk : j ≫ X.toSpec = Y.toSpec)
    (hj : j (genericPoint Y.S) = q)
    {U : Y.S.Opens} [Nonempty U] {a b : A.ι → Γ(Y.S,U)}
    (hr : ∀ i, ∃ r : Y.F, RestrictsFunction j (A.t i / A.frame) r ∧ r ≠ 0 ∧
      Y.S.germToFunctionField U (a i) / Y.S.germToFunctionField U (b i) = r)
    (C : Curve Y) (P : Prime C.T) [IsAffineHom C.f]
    (hη : C.f (genericPoint C.T.S) ∈ U)
    (ht : ∀ i, j (C.f (genericPoint C.T.S)) ∈ A.U i)
    (hv : LocalEquation D (j (C.f (genericPoint C.T.S))) A.frame)
    (hb : ∀ i, C.f (genericPoint C.T.S) ∈ Y.S.basicOpen (b i))
    {d : ℕ} (he : Evaluates C P (fun i : A.ι × Bool => if i.2 then a i.1 else b i.1) d)
    (E : Divisor C.T) (hE : RestrictsCartier (C.f ≫ j) D E) :
    weighted C.T E ≤ (Fintype.card A.ι * ((d:ℝ)+d) + 1) * fieldDegree C.T P := by
  let B := inAmbient C hk
  have hs : q ⤳ B.f (genericPoint B.T.S) := hj ▸
    (genericPoint_specializes (C.f (genericPoint C.T.S))).map j.continuous
  have h (i : A.ι) : ∃ v : C.T.F, RestrictsFunction (C.f ≫ j) (A.t i/A.frame) v ∧
      v ≠ 0 ∧ PairBound k v (d * fieldDegree C.T P) := by
    obtain ⟨r,hrr,hr0,hreq⟩ := hr i
    obtain ⟨v,hv',hv''⟩ := he (i,true)
    obtain ⟨w,hw',hw''⟩ := he (i,false)
    have hne : w ≠ 0 := by
      rw [← hw'' hη]
      exact ((Y.S.mem_basicOpen _ _ hη).mp (hb i)).map (C.f.stalkMap _).hom |>.ne_zero
    obtain ⟨u,hu,hu'⟩ := ratio_unit (a:=A.t i) hx ⟨_,ht i,A.eqn i⟩ hv
    obtain ⟨h₁,h₂⟩ := restrictFraction (g:=C.f) hrr hr0 hη hreq
      (v:=v) (w:=w) (hv'' hη) (hw'' hη) hne hu hu'
    exact ⟨_,h₁,h₂,v,w,fun e => h₂ (by rw [e,zero_div]),hne,rfl,hv',hw'⟩
  choose v h₁ h₂ h₃ using h
  have : IsAffineHom B.f := show IsAffineHom (C.f ≫ j) by infer_instance
  refine (atlasBound hx A B hs hv v h₁ h₂ h₃ E hE).trans ?_
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) (fieldDegree C.T P)]

set_option maxHeartbeats 2400000 in
lemma crossingFamily {g : X.S ⟶ V.S} (hk : g ≫ V.toSpec = X.toSpec)
    (hx : Regular X) (hp : IsHProjective X.toSpec)
    (F T : Prime X) (hne : F ≠ T) (x : X.S) (hxg : g F.val = g x)
    (hxF : x ∈ F.locus) (hxT : x ∈ T.locus) {D : Divisor X} (hd : Cartier D) :
    ∃ K, 0 < K ∧ CrossingBounds g D F T K := by
  have hw := normalOfRegular hx
  obtain ⟨Y,j,hj,hc,he⟩ := pointClosure F.val
  have hjη := genericOfRange he
  obtain ⟨y,rfl⟩ := he.ge hxF
  obtain ⟨O,ho,hxO,_⟩ := exists_isAffineOpen_mem_and_subset
    (show g (j y) ∈ (⊤ : V.S.Opens) from trivial)
  let f := j ≫ g
  have hf : f ≫ V.toSpec = Y.toSpec := by unfold f;rw [Category.assoc,hk,hj.2]
  have hp' : IsHProjective Y.toSpec := by
    rw [← hj.2];exact IsProjectiveMorphism.comp hj.1 hp
  obtain ⟨U,hu,z,hz,hy,hU,hT⟩ := chartOnPrime hx hne hj.2 hjη y hxT (f ⁻¹ᵁ O) hxO
  have : Nonempty U := ⟨⟨y,hy⟩⟩
  have hy' : f (genericPoint Y.S) = f y := by unfold f;rw [Scheme.Hom.comp_apply,hjη];exact hxg
  obtain ⟨A⟩ := atlasExists hd F.val
  obtain ⟨a,b,hb,hr⟩ := ratios hu A hjη hw
  obtain ⟨d,hd⟩ := curvesThrough hf hp' hU hu ho ⟨y,hy⟩ hy' z hz ((hT _ hy).mpr hxT)
    (fun i : A.ι × Bool => if i.2 then a i.1 else b i.1)
  let K := (Fintype.card A.ι : ℝ) * ((d:ℝ)+d) + 1
  refine ⟨K,by unfold K; positivity,fun W hW => ?_⟩
  obtain ⟨V₀,hV₀,h₀⟩ := A.trivial
  obtain ⟨V₁,hV₁,h₁⟩ := simultaneous F.val A.U A.contains
  have hη : genericPoint Y.S ∈ U := (genericPoint_specializes y).mem_open U.isOpen hy
  obtain ⟨V₂,hV₂,h₂⟩ := simultaneous (genericPoint Y.S) (fun i => Y.S.basicOpen (b i)) (by
    intro i
    rw [hu.mem_basicOpen_iff_notMem_primeIdealOf ⟨genericPoint Y.S,hη⟩]
    exact fun h => hb i (primeGeneric hu _ rfl _ h))
  obtain ⟨C,P,hC,hv,hq,hpU,hpZ,heval⟩ := hd ((j ⁻¹ᵁ (W ⊓ V₀ ⊓ V₁)) ⊓ V₂)
    ⟨show j (genericPoint Y.S) ∈ W ⊓ V₀ ⊓ V₁ by rw [hjη]; exact ⟨⟨hW,hV₀⟩,hV₁⟩,hV₂⟩
  have hq' : j (C.f (genericPoint C.T.S)) ∈ W ⊓ V₀ ⊓ V₁ := hq.2.1
  exact ⟨inAmbient C hj.2,hv,hq'.1.1,P,(hT _ hpU).mp hpZ,
    crossingDegree hw A hj.2 hjη hr C P hq.1 (h₁ _ hq'.2) ⟨_,hq'.1.2,h₀⟩ (h₂ _ hq.2.2) heval⟩

end BCHM.NV.Cutting
end
