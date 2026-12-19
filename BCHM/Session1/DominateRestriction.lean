module

public import BCHM.Session1.BaseEquations
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.Basic
import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary.PrincipalCycle
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Analysis.SpecificLimits.Basic

/-! Bounding a divisor on a multisection by the restriction of a divisor
on the ambient variety. Charts are chosen to meet the generic image. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.ProjectiveFromSections
open Stacks.AlgebraicGeometry.ProjectiveSpaceCharts
open Stacks.ProjectiveSpaceModuli Stacks.TwistPullbackPinned
open scoped Classical
universe u
namespace BCHM.Session1
variable {k : Type u} [Field k] {X Y U : Variety k} {g : Y.S ⟶ X.S}

open ChartDivisor in
private theorem restrict_chart {L : X.S.Modules} [Stacks.Ample.IsInvertibleModule X.S L]
    {ι : Type*} [Finite ι] (s : ι → Γ(L, ⊤))
    (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hc : ∀ x : X.S, ∃ i, x ∈ nvCover s i)
    (b : ι) (hb : g (genericPoint Y.S) ∈ nvCover s b) :
    ∃ (D : Divisor X) (G : Divisor Y), RestrictsCartier g D G ∧ 0 ≤ G ∧
      ∀ P : Prime Y, g P.val ∉ nvCover s b → 0 < G P := by
  let b' : Live s := ⟨b,((genericPoint_spec X.S).specializes
    (Set.mem_univ _)).mem_open (nvCover s b).isOpen hb⟩
  obtain ⟨D,hD⟩ := exists_divisor s hc b'
  have hd : Cartier D := by
    intro x
    obtain ⟨i,hi⟩ := live_cover s hc x
    exact ⟨_,_,hi,quot_ne s i b',hD i⟩
  have ht : LocalEquation D (g (genericPoint Y.S)) 1 := by
    have he : quot s b' b' = 1 := by
      unfold ChartDivisor.quot
      rw [ratio_self]
      exact map_one (X.S.presheaf.germ _ _ _).hom
    exact ⟨nvCover s b,hb,one_ne_zero,by rw [← he]; exact hD b'⟩
  choose i hi using fun y : Y.S => live_cover s hc (g y)
  let a (y : Y.S) := quot s (i y) b'
  let u (y : Y.S) := X.S.presheaf.germ _ _ (hi y) (ratio s (i y).val b)
  let v (y : Y.S) := g.stalkMap y (u y)
  let t (y : Y.S) : Y.F := algebraMap (Y.S.presheaf.stalk y) Y.S.functionField (v y)
  have hr (y : Y.S) : RestrictsFunction g (a y / 1) (t y) := by
    rw [div_one,show a y = _ from (quot_germ s (i y) b' (hi y)).symm]
    exact restrict_germ g y (u y)
  have hne (y : Y.S) : t y ≠ 0 := by
    have hv : g (genericPoint Y.S) ∈ nvCover s (i y).val :=
      ((genericPoint_spec Y.S).specializes (Set.mem_univ y)).mem_open
        (g ⁻¹ᵁ nvCover s (i y).val).isOpen (hi y)
    obtain ⟨r,hr',hne⟩ := restrict_ratio hx
      (show LocalEquation D (g (genericPoint Y.S)) (a y) from
        ⟨_,hv,quot_ne s _ _,hD (i y)⟩) ht
    rwa [restrict_unique (hr y) hr']
  let w (P : Prime Y) : ℝ := ord P (t P.val)
  have hu (P : Prime Y) (hP : g P.val ∈ nvCover s b) : w P = 0 := by
    have h : IsUnit (u P.val) := (quot_unit s (i P.val) b' (hi _)).mp hP
    simp only [w,t,v,ord,Scheme.ord_algebraMap_eq_zero_of_isUnit
      (h.map (g.stalkMap P.val).hom),Int.cast_zero]
  have hfin : (Function.support w).Finite := by
    have := Y.compact
    have : AlgebraicGeometry.IsNoetherian Y.S := ⟨⟩
    have : Nonempty (g ⁻¹ᵁ nvCover s b) := ⟨⟨genericPoint Y.S,hb⟩⟩
    refine ((Stacks.Chow.finite_notMem_coheight_eq_one (g ⁻¹ᵁ nvCover s b)).preimage
      (Subtype.val_injective (p := fun x : Y.S => Order.coheight x = 1)).injOn).subset ?_
    exact fun P hp => ⟨fun h => hp (hu P h),P.property⟩
  have hx' (y : Y.S) (Q : Prime Y) (hQ : g Q.val ∈ nvCover s (i y).val) :
      w Q = (ord Q (t y) : ℝ) :=
    congrArg Int.cast (order_agreement hx Q
      (show LocalEquation D (g Q.val) (a Q.val) from
        ⟨_,hi _,quot_ne s _ _,hD (i Q.val)⟩)
      ⟨_,hQ,quot_ne s _ _,hD (i y)⟩ (quot_ne s _ _) (hr _) (hr y) (hne y))
  have hp (P : Prime Y) (h : g P.val ∉ nvCover s b) : 0 < w P := by
    have := primeStalkDVR hy P
    have h' : v P.val ≠ 0 := fun e => hne P.val (by unfold t; rw [e,map_zero])
    have hn : ¬ IsUnit (v P.val) := fun e =>
      h ((quot_unit s (i P.val) b' (hi _)).mpr ((isUnit_map_iff (g.stalkMap P.val).hom _).mp e))
    have hh : 0 < ord P (t P.val) := (Scheme.mem_maximalIdeal_iff_one_le_ord h').mp hn
    unfold w
    exact_mod_cast hh
  refine ⟨D,Finsupp.ofSupportFinite w hfin,⟨hd,?_,1,1,ht,one_ne_zero,fun Q => ?_⟩,
    fun P => ?_,hp⟩
  · exact fun y => ⟨g ⁻¹ᵁ nvCover s (i y).val,t y,hi y,hne y,fun Q hQ => hx' y Q hQ⟩
  · exact ⟨a Q.val,t Q.val,⟨_,hi _,quot_ne s _ _,hD (i Q.val)⟩,hr _,hne _,by rw [one_mul]; rfl⟩
  · change 0 ≤ w P
    by_cases h : g P.val ∈ nvCover s b
    · exact (hu P h).ge
    exact (hp P h).le

private theorem restrict_chart_over {n : ℕ}
    (f : X.S ⟶ projectiveSpaceOver n (Spec (.of k)))
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (b : Fin (n+1))
    (hb : f (g (genericPoint Y.S)) ∈ coordChart n (Spec (.of k)) b) :
    ∃ (D : Divisor X) (G : Divisor Y), RestrictsCartier g D G ∧ 0 ≤ G ∧
      ∀ P : Prime Y, f (g P.val) ∉ coordChart n (Spec (.of k)) b → 0 < G P := by
  let s := pullbackCoordSection (f ≫ projectiveSpaceOver.toIntegralAtUniverse n (Spec (.of k)))
  have hchart (i) (x : X.S) :
      x ∈ nvCover s i ↔ f x ∈ coordChart n (Spec (.of k)) i := by
    unfold nvCover s
    rw [nvOpen_pullbackCoordSection]
    rfl
  have hc (x : X.S) : ∃ i, x ∈ nvCover s i := by
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ((iSup_coordChart_eq_top n (Spec (.of k))).ge
      (show f x ∈ (⊤ : (projectiveSpaceOver n (Spec (.of k))).Opens) from trivial))
    exact ⟨i,(hchart i x).mpr hi⟩
  obtain ⟨D,G,h,e,hp⟩ := restrict_chart (g := g) s hx hy hc b ((hchart _ _).mpr hb)
  exact ⟨D,G,h,e,fun P hP => hp P (fun a => hP ((hchart _ _).mp a))⟩

private theorem restrict_principal_zero {u : Y.F} {H : Divisor Y} (h : Principal H u)
    (f : Y.S ⟶ X.S) : RestrictsCartier f 0 H := by
  have hd := TrivialOnCurves.of_principal (π := f) h
  refine ⟨(restrict_zero f).1,hd.1,1,u,⟨⊤,trivial,one_ne_zero,by simp [ord]⟩,h.1,
    fun P => ⟨1,1,⟨⊤,trivial,one_ne_zero,by simp [ord]⟩,⟨1,?_,?_⟩,one_ne_zero,?_⟩⟩
  · rw [one_div,inv_one,map_one]
  · exact map_one (f.stalkMap _).hom
  · rw [mul_one,h.2]

theorem cover_nondominant (hx : IsNormal X.S) (hy : IsNormal Y.S) (P : Prime Y)
    (hp : g P.val ≠ g (genericPoint Y.S)) :
    ∃ (D : Divisor X) (A : Divisor Y), RestrictsCartier g D A ∧ 0 ≤ A ∧ 0 < A P := by
  obtain ⟨n,f,hf,_,_⟩ := X.quasiProjective
  let T := Spec (CommRingCat.of k)
  let i := g ≫ f
  obtain ⟨b,hb⟩ := Opens.mem_iSup.mp ((iSup_coordChart_eq_top n T).ge
    (show i (genericPoint Y.S) ∈ (⊤ : (projectiveSpaceOver n T).Opens) from trivial))
  obtain ⟨B,D,hd,he,hpos⟩ := restrict_chart_over (g := g) f hx hy b hb
  let A := coordChart n T b
  by_cases h : i P.val ∈ A
  swap
  · exact ⟨B,D,hd,he,hpos P h⟩
  have ha : IsAffineOpen A := by
    have H := affine_inter_chart (isAffineHom_coordChart_structureMorphism n T b)
      ⟨⊤,isAffineOpen_top T⟩
    simpa [A] using H
  let W : (projectiveSpaceOver n T).Opens :=
    ⟨(closure {i P.val})ᶜ,isClosed_closure.isOpen_compl⟩
  have hw : i (genericPoint Y.S) ∈ W := by
    intro ho
    have hs := specializes_iff_mem_closure.mpr (show i (genericPoint Y.S) ∈ closure {i P.val} from ho)
    have hs' := ((genericPoint_spec Y.S).specializes (Set.mem_univ P.val)).map i.continuous
    exact hp (f.isEmbedding.injective (hs.antisymm hs').eq)
  obtain ⟨a,haW,hax⟩ := ha.exists_basicOpen_le (V := W) ⟨_,hw⟩ hb
  let C := i ⁻¹ᵁ A
  let q : Γ(Y.S,C) := i.app A a
  have hpre : i ⁻¹ᵁ (projectiveSpaceOver n T).basicOpen a = Y.S.basicOpen q :=
    Scheme.preimage_basicOpen i a
  have hq : genericPoint Y.S ∈ Y.S.basicOpen q := hpre ▸ (show genericPoint Y.S ∈
    i ⁻¹ᵁ (projectiveSpaceOver n T).basicOpen a from hax)
  have hP : P.val ∉ Y.S.basicOpen q := by
    rw [← hpre]
    exact fun h' => (show i P.val ∉ W from fun z => z (subset_closure (Set.mem_singleton _))) (haW h')
  obtain ⟨w,hg,hz,hg'⟩ := basic_boundary hy q _ hq
  obtain ⟨E,hE,_⟩ := principalExists w hg
  have heB (Q : Prime Y) (hQ : Q.val ∈ C) : 0 ≤ E Q := by
    rw [hE.2]
    by_cases hq' : Q.val ∈ Y.S.basicOpen q
    · simp [hz Q hq']
    exact_mod_cast (hg' Q hQ hq').le
  have hav (Q : Prime Y) : ∀ᶠ m : ℕ in atTop, 0 ≤ E Q + m * D Q := by
    by_cases hQ : Q.val ∈ C
    · exact Eventually.of_forall fun m => add_nonneg (heB Q hQ)
        (mul_nonneg (Nat.cast_nonneg _) (he Q))
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (hpos Q hQ)
    exact (ht.eventually (eventually_ge_atTop (-(E Q)))).mono fun _ hm =>
      neg_le_iff_add_nonneg'.mp hm
  obtain ⟨m,hm⟩ := (E.support.finite_toSet.eventually_all.mpr fun Q _ => hav Q).exists
  refine ⟨0 + m • B,E + m • D, restrict_add (restrict_principal_zero hE g) (restrict_nat hd m), ?_, ?_⟩
  · intro Q
    rw [Finsupp.zero_apply,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul]
    by_cases hm' : Q ∈ E.support
    · exact hm Q hm'
    rw [Finsupp.notMem_support_iff.mp hm',zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) (he Q)
  · rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,hE.2]
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast hg' P h hP)
      (mul_nonneg (Nat.cast_nonneg _) (he P))


/-- If the fibre over the generic image has no prime divisors, every
divisor is bounded above by a Cartier restriction. -/
theorem dominate_restriction (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hg : ∀ P : Prime Y, g P.val ≠ g (genericPoint Y.S)) (H : Divisor Y) :
    ∃ (D : Divisor X) (A : Divisor Y), RestrictsCartier g D A ∧ H ≤ A := by
  have h (P : Prime Y) : ∃ (D : Divisor X) (A : Divisor Y),
      RestrictsCartier g D A ∧ 0 ≤ A ∧ H P ≤ A P := by
    obtain ⟨D,A,ha,he,hp⟩ := cover_nondominant hx hy P (hg P)
    obtain ⟨m,hm⟩ := exists_nat_gt (H P / A P)
    exact ⟨_,_,restrict_nat ha m,nsmul_nonneg he _,by
      rw [Finsupp.smul_apply,nsmul_eq_mul]; exact ((div_lt_iff₀ hp).mp hm).le⟩
  choose D A hr he hp using h
  refine ⟨_,_,restrict_sum H.support D A hr,fun P => ?_⟩
  rw [Finsupp.finsetSum_apply]
  by_cases hP : P ∈ H.support
  · exact (hp P).trans (Finset.single_le_sum (f := fun Q => A Q P) (fun Q _ => he Q P) hP)
  rw [Finsupp.notMem_support_iff.mp hP]
  exact Finset.sum_nonneg fun Q _ => he Q P

end BCHM.Session1
end