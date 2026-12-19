module
public import BCHM.Session1.FibreStructure
public import BCHM.Session1.FibreComparison
import BCHM.Session1.IntegralChange
import BCHM.Session1.Ordinary
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk

/-! Pullback to the normalized geometric fibre on Weil divisors.
At its height-one points the ordinary generic fibre has unchanged local
rings, and the second morphism is integral. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Generic
open Session1
variable {k Ω : Type u} [Field k] [Field Ω] {X U : Variety k}
  {T : Variety Ω} {π : X.S ⟶ U.S} {F : Normalized π T}
  {D E : Divisor X} {G H : Divisor T}

lemma GenericStage.stalk (S : GenericStage F) (x : S.Y.S) : IsIso (S.a.f.stalkMap x) := by
  have : Flat S.a.f := MorphismProperty.of_isPullback S.square.flip (flat_fromSpecStalk _ _)
  have : IsPreimmersion S.a.f := MorphismProperty.of_isPullback S.square.flip inferInstance
  exact isIso_stalkMap_of_flat_isPreimmersion S.a.f x

lemma GenericStage.integral (S : GenericStage F) : IsIntegralHom S.b.f := by
  rw [← S.b.proj]
  exact integral_constant_change S.b.b S.b.c S.b.j S.b.i₀ S.b.algebraic S.b.square S.b.finite

lemma GenericStage.primes (S : GenericStage F) (hx : IsNormal X.S) :
    F.totalMap.PreservesPrimes := by
  intro Q
  obtain ⟨P,e,hP⟩ := preservePrimes S.normal S.b Q
  have := S.stalk P.val
  have hdim := (asIso (S.a.f.stalkMap P.val)).commRingCatIsoToRingEquiv.ringKrullDim
  rw [ringKrullDim_stalk_eq_coheight,ringKrullDim_stalk_eq_coheight,P.property] at hdim
  have hd : Order.coheight (S.a.f P.val) = 1 := WithBot.coe_injective hdim
  obtain ⟨d,hd',hh⟩ := ramification_index hx S.normal (i := S.a.i) S.a.generic P hd
  refine ⟨⟨S.a.f P.val,hd⟩,e*d,mul_pos hP.1 hd',?_,fun z hz => ?_⟩
  · change F.map Q.val = _
    rw [Normalized.map,← S.over,Scheme.Hom.comp_apply,hP.2.1]
  change ord Q (F.incl z) = _
  rw [← S.functionField,RingHom.comp_apply,hP.2.2 _ ((map_ne_zero _).mpr hz),Nat.cast_mul,
    mul_assoc]
  unfold ord
  rw [hh z hz]

private lemma nonzeroOrder (hx : IsNormal X.S) (P : Prime X) :
    ∃ t : X.F, t ≠ 0 ∧ ord P t ≠ 0 := by
  have := primeStalkDVR hx P
  obtain ⟨s,hs⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  have h := (Scheme.mem_maximalIdeal_iff_one_le_ord hs.ne_zero).mp hs.not_isUnit
  exact ⟨_, Scheme.algebraMap_functionField_ne_zero hs.ne_zero, ne_of_gt (lt_of_lt_of_le zero_lt_one h)⟩

theorem GenericStage.weilMap (S : GenericStage F) (hx : IsNormal X.S) :
    ∃ L : Divisor X →ₗ[ℝ] Divisor T, ∀ D, F.totalMap.Weil D (L D) := by
  choose P e h using S.primes hx
  choose z hz hz' using nonzeroOrder hx
  let g (D : Divisor X) (Q : Prime T) := (e Q : ℝ) * D (P Q)
  have hfin (D : Divisor X) : (Function.support (g D)).Finite := by
    refine (D.support.finite_toSet.biUnion (fun R _ =>
      finiteOrderSupport (X := T) (F.incl (z R)))).subset ?_
    intro Q hQ
    have hm : P Q ∈ D.support := Finsupp.mem_support_iff.mpr fun h0 =>
      hQ (by simp [g, h0])
    refine Set.mem_iUnion₂.mpr ⟨P Q, hm, ?_⟩
    change ord Q (F.totalMap.i (z (P Q))) ≠ 0
    rw [(h Q).2.2 _ (hz _)]
    exact mul_ne_zero (by exact_mod_cast (h Q).1.ne') (hz' _)
  refine ⟨{ toFun := fun D => Finsupp.ofSupportFinite (g D) (hfin D)
            map_add' := ?_
            map_smul' := ?_ },fun D Q => ⟨P Q,e Q,h Q,rfl⟩⟩
  · intro D E
    ext Q
    change g (D+E) Q = g D Q + g E Q
    simp [g,mul_add]
  · intro t D
    ext Q
    change g (t • D) Q = t * g D Q
    simp [g,mul_left_comm]

lemma FieldMap.Weil.equation (h : F.totalMap.Weil D G)
    {x : T.S} {t : X.F} (he : LocalEquation D (F.map x) t) :
    LocalEquation G x (F.incl t) := by
  obtain ⟨V,hv,ht,he⟩ := he
  refine ⟨F.map ⁻¹ᵁ V,hv,(map_ne_zero _).mpr ht,fun Q hQ => ?_⟩
  obtain ⟨P,e,hP,hg⟩ := h Q
  rw [hg,he P (hP.2.1 ▸ (show F.totalMap.f Q.val ∈ V from hQ))]
  change _ = (ord Q (F.totalMap.i t) : ℝ)
  rw [hP.2.2 _ ht, Int.cast_mul, Int.cast_natCast]

lemma FieldMap.Weil.cartier (h : F.totalMap.Weil D G) (hd : Cartier D) : Cartier G := by
  apply cartier_of_frames
  intro x
  obtain ⟨t,ht⟩ := frames_of_cartier hd (F.map x)
  exact ⟨_,h.equation ht⟩

lemma FieldMap.Weil.pull (h : F.totalMap.Weil D G) (hd : RCartier D) : Pull F D G := by
  obtain ⟨n,c,A,hA,rfl⟩ := hd
  refine ⟨n,A,c,hA,rfl,fun Q => ?_⟩
  obtain ⟨P,e,hP,hg⟩ := h Q
  choose t ht using fun i => frames_of_cartier (hA i) (F.map Q.val)
  refine ⟨t,ht,?_⟩
  rw [hg,Finsupp.finsetSum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨V,hv,ht,he⟩ := ht i
  have hv' : P.val ∈ V := hP.2.1 ▸ (show F.totalMap.f Q.val ∈ V from hv)
  change _ = c i * (ord Q (F.totalMap.i (t i)) : ℝ)
  rw [Finsupp.smul_apply,smul_eq_mul,he P hv',hP.2.2 _ ht, Int.cast_mul,Int.cast_natCast,
    mul_left_comm]

lemma FieldMap.Weil.mono (h : F.totalMap.Weil D G) (g : F.totalMap.Weil E H) (hle : D ≤ E) :
    G ≤ H := by
  intro Q
  obtain ⟨P,e,hp,he⟩ := h Q
  obtain ⟨P',e',hp',he'⟩ := g Q
  obtain ⟨rfl,rfl⟩ := hp.unique hp'
  rw [he,he']
  exact mul_le_mul_of_nonneg_left (hle _) (Nat.cast_nonneg _)

end BCHM.Generic
end
