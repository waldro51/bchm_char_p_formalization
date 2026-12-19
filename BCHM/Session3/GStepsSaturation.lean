module

public import BCHM.Numerical
import BCHM.Session1.BBDegree
import BCHM.Session1.EffectiveDegree
import BCHM.Session4.StageFibreCurve
import Mathlib.Tactic.Linarith

/-! A curve crossing the support of an effective real Cartier divisor
has strictly positive degree. We refine the rational functional argument
of Session1.EffectiveDegree, retaining the support when the initial degree
is zero. The coheight computation for a curve is from Session1.Cover. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1
variable {k : Type u} [Field k] {X Y : Variety k}

private theorem curve_prime_iff (C : Curve X) (x : C.T.S) :
    Order.coheight x = 1 ↔ x ≠ genericPoint C.T.S := by
  have hg (y : C.T.S) : y ≤ genericPoint C.T.S :=
    (genericPoint_spec C.T.S).specializes trivial
  have hle : Order.coheight x ≤ 1 := by
    have h : Order.krullDim C.T.S = 1 := by
      rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := C.T.S))]
      exact C.dim
    exact WithBot.coe_le_coe.mp ((Order.coheight_le_krullDim x).trans h.le)
  have hz : Order.coheight x = 0 ↔ x = genericPoint C.T.S := by
    rw [Order.coheight_eq_zero]
    exact ⟨fun h => (Specializes.antisymm (show x ⤳ genericPoint C.T.S from h (hg x))
      (hg x)).eq, fun e => e.symm ▸ (show IsMax (genericPoint C.T.S) from fun y _ => hg y)⟩
  rw [Ne, ← hz]
  constructor
  · exact fun h => h.trans_ne one_ne_zero
  · exact fun hn => le_antisymm hle (Order.one_le_iff_ne_zero.mpr hn)

theorem degree_positive_of_crossing [IsAlgClosed k] (hx : IsNormal X.S)
    (C : Curve X) {D : Divisor X} (hd : RCartier D) (he : 0 ≤ D)
    (hC : C.f (genericPoint C.T.S) ∉ support D)
    (hhit : (Set.range C.f ∩ support D).Nonempty) : 0 < degree C D := by
  obtain ⟨_,⟨x,rfl⟩,hxD⟩ := hhit
  have hne : x ≠ genericPoint C.T.S := fun h => hC (h ▸ hxD)
  let Q : Prime C.T := ⟨x,(curve_prime_iff C x).mpr hne⟩
  obtain ⟨R,hR,hRx⟩ := Set.mem_iUnion₂.mp hxD
  obtain ⟨n,c,A,hA,e⟩ := hd
  choose B hB using fun i => restrictCartier_exists hx C.f (hA i)
  have heq : Restricts C.f D (∑ i, c i • B i) := ⟨n, c, A, B, hB, e, rfl⟩
  rw [degree_value hx C heq, map_sum]
  by_contra! hneg
  obtain ⟨l,hl⟩ := sign_functional _
    ((D.support.finite_toSet.image D).insert (-(∑ i, total C.T (c i • B i))))
  have hlneg : l (∑ i, total C.T (c i • B i)) ≤ 0 := by
    rcases hneg.eq_or_lt with h|h
    · rw [h,map_zero]
    exact (neg_nonneg.mp (by
      rw [← map_neg]
      exact (hl _ (Set.mem_insert _ _) (neg_pos.mpr h)).le))
  obtain ⟨m,z,hm,hz⟩ := clear_values c l
  let E := ∑ i, z i • A i
  let G := ∑ i, z i • B i
  have hr : RestrictsCartier C.f E G :=
    restrict_sum Finset.univ (fun i => z i • A i) (fun i => z i • B i)
      (fun i => restrict_int (hB i) (z i))
  have hE (P : Prime X) : E P = ((m : ℚ) * l (D P) : ℚ) := by
    have he' := clear_eval hz (fun i => A i P) (fun i => coeff_integer (hA i) P)
    simpa only [E, e, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] using he'.symm
  have hE0 (P : Prime X) (h : D P = 0) : E P = 0 := by simp [hE, h]
  have hEpos (P : Prime X) : 0 ≤ E P := by
    by_cases hp : D P = 0
    · exact (hE0 P hp).ge
    have hp' := hl _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem D
      (show P ∈ (↑D.support : Set (Prime X)) from Finsupp.mem_support_iff.mpr hp)))
        (lt_of_le_of_ne (he P) (Ne.symm hp))
    rw [hE]
    exact_mod_cast mul_nonneg (Nat.cast_nonneg m : (0 : ℚ) ≤ m) hp'.le
  have hs : IsSection E ⊤ 1 1 := by
    rw [unroundedSectionTest _ _ _ _ one_ne_zero]
    intro P _
    simpa [ord] using hEpos P
  have hg : GeneratesAt E 1 1 (C.f (genericPoint C.T.S)) := by
    have hZ : IsClosed (support D) := isClosed_biUnion_finset fun _ _ => isClosed_closure
    refine ⟨one_ne_zero, ⟨_,hZ.isOpen_compl⟩, hC, fun P hp => ?_⟩
    have h : D P = 0 := by
      by_contra h
      exact (show P.val ∉ support D from hp) (Set.mem_iUnion₂.mpr
        ⟨P, Finsupp.mem_support_iff.mpr h, subset_closure (Set.mem_singleton P.val)⟩)
    simp [ord, hE0 P h]
  have hb : ¬ GeneratesAt E 1 1 (C.f Q.val) := by
    rintro ⟨_,V,hV,h⟩
    have hv : R.val ∈ V := (specializes_iff_mem_closure.mpr hRx).mem_open V.isOpen hV
    have he' : 0 < D R := lt_of_le_of_ne (he R) (Finsupp.mem_support_iff.mp hR).symm
    have hp := hl _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem D hR)) he'
    have hr' : 0 < E R := by
      rw [hE]
      exact_mod_cast mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm) : (0:ℚ) < m) hp
    exact hr'.ne' (by simpa [ord] using h R hv)
  obtain ⟨w,L,hl',ha⟩ := pulledSection hx hr (fun _ => trivial) one_ne_zero hs hg
  have hq := (ha Q).2 hb
  have hdeg : 0 < total C.T (L + G) := by
    rw [total_eq]
    exact Finset.sum_pos' (fun i _ => (ha i).1)
      ⟨Q,Finsupp.mem_support_iff.mpr hq.ne',hq⟩
  rw [map_add,degree_principal C hl',zero_add] at hdeg
  have ht := clear_eval hz (fun i => total C.T (B i))
    (fun i => total_integer (hB i).2.1)
  simp only [map_smul, smul_eq_mul, map_sum] at hlneg
  simp only [G, map_sum, map_zsmul, ← ht] at hdeg
  exact hdeg.not_ge (by
    exact_mod_cast mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m : (0 : ℚ) ≤ m) hlneg)

theorem saturated_on_connected_fibre [IsAlgClosed k] (a : Modification Y X)
    (hc : Contraction a.f) (hy : IsNormal Y.S) (D : Divisor Y)
    (he : 0 ≤ D) (hn : Nef a.f (-D)) (x : X.S) (hx : IsClosed ({x} : Set X.S))
    (hm : x ∈ a.f '' support D) (hconn : _root_.IsConnected (a.f ⁻¹' {x})) :
    a.f ⁻¹' {x} ⊆ support D := by
  obtain ⟨y,hy',heq⟩ := hm
  intro z hz
  by_contra h
  have hcl : IsClosed (support D) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  obtain ⟨C, hv, hhit, hout⟩ := BPF.exists_verticalCurve_crossing_of_connected hc x hx
    (support D) hcl hconn ⟨y,heq,hy'⟩ ⟨z,hz,h⟩
  have hC : C.f (genericPoint C.T.S) ∉ support D := by
    intro h
    apply hout
    rintro _ ⟨u,rfl⟩
    exact ((genericPoint_specializes u).map C.f.continuous).mem_closed hcl h
  have hd : RCartier D := by simpa using realSmul hn.1 (-1)
  have hpos := degree_positive_of_crossing hy C hd he hC hhit
  have hnon := (nefCurveCriterion _ a.projective hy (-D) hn.1).mp hn C hv
  have hneg : degree C (-D) = -degree C D := by
    simpa only [neg_one_smul, neg_one_mul] using degree_smul hy C hd (-1)
  exact hpos.not_ge (neg_nonneg.mp (hneg ▸ hnon : 0 ≤ -degree C D))

end BCHM.Graphs
end
