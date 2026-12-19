module

public import BCHM.BasePointFreeStages
public import BCHM.Session4.StageGenericLift
import BCHM.Session4.StageFlatGraph
import BCHM.Session3.OpenModel
import BCHM.Session5.DesDominant

import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.Chow
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session3.Open
variable {k : Type u} [Field k] {X U W Y : Variety k} {π : X.S ⟶ U.S}
variable {g : W.S ⟶ Y.S} {D : Divisor Y} {G : Divisor W}

private theorem restrictedFrame (hy : IsNormal Y.S) (hg : Function.Surjective g)
    (h : RestrictsCartier g D G) {V : Y.S.Opens} {a : Y.F} (ha : EquationOn D V a) :
    ∃ b : W.F, EquationOn G (g ⁻¹ᵁ V) b := by
  obtain ⟨_,_,t,s,⟨_,_,ht⟩,hs,hframes⟩ := h
  obtain ⟨φ,hφ,_⟩ := NV.surjectiveFieldMap hg
  have ha0 : φ (a/t) ≠ 0 := (map_ne_zero φ).mpr (div_ne_zero ha.1 ht.1)
  refine ⟨s * φ (a/t),mul_ne_zero hs ha0,fun E hE => ?_⟩
  obtain ⟨b,r,hb,hr,hr0,he⟩ := hframes E
  have hord := order_agreement hy E hb ⟨V,hE,ha⟩ ha.1 hr ((hφ _ _).mpr rfl) ha0
  unfold ord at *
  rw [he,Scheme.ord_mul hs hr0,Scheme.ord_mul hs ha0,hord]

/-- A rational pullback has a nowhere vanishing local frame over a
neighbourhood of every point of the quotient. -/
theorem qPullFrameNear (hy : IsNormal Y.S) (hg : Function.Surjective g)
    {M : Divisor W} {P : Divisor Y} (h : QPull g M P) (y : Y.S) :
    ∃ (n : ℕ) (V : Y.S.Opens) (t : W.F), 0 < n ∧ y ∈ V ∧
      EquationOn (n • M) (g ⁻¹ᵁ V) t := by
  obtain ⟨n,F,hn,hF,s,hs⟩ := h
  obtain ⟨V,a,hyV,ha⟩ := hF.1 y
  obtain ⟨b,hb⟩ := restrictedFrame hy hg hF ha
  refine ⟨n,V,s*b,hn,hyV,mul_ne_zero hs.1 hb.1,fun E hE => ?_⟩
  have he := hs.2 E
  rw [Finsupp.sub_apply,hb.2 E hE] at he
  rw [ord,Scheme.ord_mul hs.1 hb.1,Int.cast_add]
  unfold ord at he
  linarith

structure LocalQuotientData {L : Divisor X} (R : Quotient π L) where
  V : Variety k
  j : V.S ⟶ R.Y.S
  openBase : IsOpenImmersion j ∧ j ≫ R.Y.toSpec = V.toSpec ∧ IsAffine V.S
  sub : Set.range j ⊆ R.O
  z : V.S
  centre : j z = R.z
  T : Variety k
  normal : IsNormal T.S
  i : T.S ⟶ X.S
  openSource : IsOpenImmersion i ∧ i ≫ X.toSpec = T.toSpec
  image : Set.range i = R.a.f '' (R.b ⁻¹' Set.range j)
  f : T.S ⟶ V.S
  contraction : Contraction f
  agrees : ∀ w x, R.a.f w = i x → R.b w = j (f x)
  trivial : letI := openSource.1; QLin (divisor i L) 0

set_option maxHeartbeats 1100000 in
theorem localQuotientData {L : Divisor X} (R : Quotient π L) (hx : IsNormal X.S) :
    Nonempty (LocalQuotientData R) := by
  obtain ⟨M,hM,hMP⟩ := R.desc
  obtain ⟨m,W,s,hm,hzW,hs⟩ := qPullFrameNear R.contraction.2.1 R.contraction.2.2.1 hMP R.z
  obtain ⟨A,hAa,hzA,hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show R.z ∈ R.O ⊓ W from ⟨R.contains,hzW⟩)
  let V := openPart R.Y A ⟨R.z,hzA⟩
  let j : V.S ⟶ R.Y.S := A.ι
  have hne : ((R.b ⁻¹ᵁ A) : Set R.W.S).Nonempty := by
    obtain ⟨w,hw⟩ := R.contraction.2.2.1 R.z
    exact ⟨w,by change R.b w ∈ A; rwa [hw]⟩
  let T := openPart R.W (R.b ⁻¹ᵁ A) hne
  let l : T.S ⟶ R.W.S := (R.b ⁻¹ᵁ A).ι
  let i : T.S ⟶ X.S := l ≫ R.a.f
  let f : T.S ⟶ V.S := R.b ∣_ A
  let : IsOpenImmersion l := inferInstanceAs (IsOpenImmersion (R.b ⁻¹ᵁ A).ι)
  let : IsIntegral T.S := T.integral
  let : IsOpenImmersion i := by
    let B := R.b ⁻¹ᵁ R.O
    have hBA : R.b ⁻¹ᵁ A ≤ B := R.b.preimage_mono (hsub.trans inf_le_left)
    have hnormal : IsOpenImmersion (B.ι ≫ R.a.f) := by
      change IsOpenImmersion ((R.b ⁻¹ᵁ R.O).ι ≫ R.a.f)
      rw [← R.openGraph.2,← morphismRestrict_ι]
      have := R.openGraph.1
      infer_instance
    change IsOpenImmersion ((R.b ⁻¹ᵁ A).ι ≫ R.a.f)
    rw [← Scheme.homOfLE_ι R.W.S hBA,Category.assoc]
    infer_instance
  have hi : i ≫ X.toSpec = T.toSpec := by
    change (l ≫ R.a.f) ≫ X.toSpec = l ≫ R.W.toSpec
    rw [Category.assoc,R.a.projective.2]
  have hj : Set.range j = (A : Set R.Y.S) := A.range_ι
  have him : Set.range i = R.a.f '' (R.b ⁻¹' Set.range j) := by
    rw [hj]
    change Set.range (R.a.f ∘ l) = _
    rw [Set.range_comp,show Set.range l = ((R.b ⁻¹ᵁ A) : Set R.W.S) from (R.b ⁻¹ᵁ A).range_ι]
    rfl
  have hsafe (x : T.S) : R.a.f (l x) ∈ R.V := by
    change l x ∈ R.a.f ⁻¹ᵁ R.V
    rw [R.openGraph.2]
    exact (hsub x.property).1
  have htr : QLin (divisor i L) 0 := by
    rw [← pulledDivisorOnOpen R.a hx R.normal l i rfl hM]
    have := dominant l
    let b := dominantFunctionFieldMap l s
    refine ⟨m,hm,b,?_⟩
    rw [smul_zero,sub_zero]
    refine ⟨(map_ne_zero (dominantFunctionFieldMap l)).mpr hs.1,fun P => ?_⟩
    have hmem : (prime l P).val ∈ R.b ⁻¹ᵁ W := (hsub P.val.property).2
    rw [Finsupp.smul_apply,coeff,nsmul_eq_mul,ord]
    change (m : ℝ) * M (prime l P) = (Scheme.ord (dominantFunctionFieldMap l s) P.val : ℝ)
    rw [ord_dominantFunctionFieldMap_of_isOpenImmersion]
    have hP : (prime l P).val = l P.val := rfl
    simpa only [ord,hP,Finsupp.smul_apply,nsmul_eq_mul] using hs.2 _ hmem
  refine ⟨⟨V,j,⟨inferInstance,rfl,hAa⟩,by rw [hj]; exact hsub.trans inf_le_left,⟨R.z,hzA⟩,rfl,
    T,normalOpenPart R.W R.normal _,i,⟨inferInstance,hi⟩,him,f,contractionOpen R.contraction A _ hne,
    fun w x hw => ?_,htr⟩⟩
  have hwl : w = l x := modificationInjectiveOnOpen R.a R.V R.openGraph.1
    (show R.a.f w ∈ R.V by rw [hw]; exact hsafe x) (hsafe x) hw
  rw [hwl]
  exact (morphismRestrict_base_coe R.b A x).symm

end BCHM.BPF
end
