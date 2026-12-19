module
public import BCHM.Session2.AdjunctionGeneric
public import BCHM.Session2.AdjunctionPairChart
public import BCHM.Session2.AdjunctionTameFibre
import Mathlib.Tactic.Ring
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.Tactic.FieldSimp

/-! Lift a functional on the reduced branch through a polynomial
projection. On a free chart of the divisorial module choose dual
coefficients and lift the residue traces of the generators. -/
@[expose] public noncomputable section
open Module
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
open Duality
variable {S H A L F K : Type u} [CommRing S] [IsDomain S] [Field H]
  [CommRing A] [Field L] [Field F] [Field K] [Algebra S H] [IsFractionRing S H]
  [Algebra S A] [Algebra A L] [Algebra H L] [Algebra S L]
  [IsScalarTower S A L] [IsScalarTower S H L] [IsRegularRing S] [Module.Finite H L]

theorem traceExpansion (φ : L →ₗ[H] H) (hφ : ∃ t, φ t ≠ 0)
    (π : S →+* F) (ρ : A →+* K) (τ : K →+ F)
    (ht : ∀ (s : S) (x : K), τ (ρ (algebraMap S A s)*x) = π s * τ x)
    (E : Submodule S L) [Module.Finite S E] [Module.IsReflexive S E]
    [IsLocalizedModule (nonZeroDivisors S) E.subtype]
    (hs : ∀ a : S, a ≠ 0 → IsSMulRegular E a)
    (I : Ideal A) [I.IsPrime] (hI : (I.under S).height ≤ 2)
    (v : E →+ K) (hv : ∀ (s : S) (x : E), v (s • x) = ρ (algebraMap S A s)*v x)
    (z : K) (hl : ∀ x : E, ∃ a ∉ I, ∀ b : A, τ (ρ (b*a)*z*v x) ∈ Set.range π) :
    ∃ t ∉ I, ∃ η : L, ∀ x : E, ∃ r : S,
      φ (η*x.val) = algebraMap S H r ∧ π r = τ (ρ t*z*v x) := by
  obtain ⟨c,hc,ι,hι,e,w,he⟩ := decomposition E hs (I.under S) hI
  choose a ha ha' using fun i => hl (e i)
  let d := ∏ i, a i
  let t := d * algebraMap S A c
  have hd : d ∉ I := I.primeCompl.prod_mem (fun i _ => ha i)
  have htd : t ∉ I := I.primeCompl.mul_mem hd hc
  have hl' (i : ι) : τ (ρ d*z*v (e i)) ∈ Set.range π := by
    have h := ha' i (∏ j ∈ Finset.univ.erase i, a j)
    rwa [Finset.prod_erase_mul _ _ (Finset.mem_univ _)] at h
  choose l hl using hl'
  choose a' ha' using fun i => fieldCoordinates E (w i) φ hφ
  let r (x : E) := ∑ i, (w i x) * l i
  let η := ∑ i, algebraMap H L (algebraMap S H (l i)) * a' i
  refine ⟨t,htd,η,fun x => ⟨r x,?_,?_⟩⟩
  · unfold η r
    rw [Finset.sum_mul,map_sum,map_sum]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [mul_assoc,← Algebra.smul_def,map_smul,smul_eq_mul,ha',map_mul,mul_comm])
  have h' := congrArg v (he x)
  rw [hv,map_sum] at h'
  simp only [hv] at h'
  unfold r t
  rw [map_sum,map_mul ρ,show ρ d*ρ (algebraMap S A c)*z*v x =
    ρ d*z*(ρ (algebraMap S A c)*v x) by ring,h',Finset.mul_sum,map_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [map_mul π,hl,mul_left_comm (ρ d*z),ht])

end BCHM.Adjunction.Tame
end

/-! Clear poles away from one surface point by a function on the
ambient chart. This also applies to twisted sections. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
open Comparison Comparison.Frobenius Duality
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X}
  {ν : Normalization P Y} {U : X.S.Opens} [Nonempty U] [Nonempty (ν.ι ⁻¹ᵁ U)]

theorem clearBranch (hu : IsAffineOpen U) (x : X.S) (hx : x ∈ U) (hc : Order.coheight x = 2)
    (hp : P.val ⤳ x) (D : Divisor Y) (s : Y.F)
    (h : ∀ Q : Prime Y, ν.ι Q.val = x → Local D Q.val s) :
    ∃ a ∉ (hu.primeIdealOf ⟨x,hx⟩).asIdeal,
    ∀ b : Γ(X.S,U), On D (ν.ι ⁻¹ᵁ U) (branchMap ν U (b*a) * s) := by
  by_cases hs : s = 0
  · refine ⟨1,Ideal.IsPrime.one_notMem inferInstance,fun _ _ _ => .inl ?_⟩
    simp [hs]
  obtain ⟨G,hG,_⟩ := principalExists s hs
  let T := (G+D).support.filter fun Q => (G+D) Q < 0
  let S := ⋃ Q ∈ T, closure ({ν.ι Q.val} : Set X.S)
  have hS : IsClosed S := isClosed_biUnion_finset fun _ _ => isClosed_closure
  have hxc : x ∉ S := by
    intro he
    obtain ⟨Q,hQ,hx'⟩ := Set.mem_iUnion₂.mp he
    have heq := onlyBranchPrimes ν x hc Q (specializes_iff_mem_closure.mpr hx')
    have hq := (h Q heq).resolve_left hs Q (specializes_refl _)
    exact (Finset.mem_filter.mp hQ).2.not_ge (by rw [Finsupp.add_apply,hG.2];exact hq)
  obtain ⟨t,ht,hxt⟩ := hu.exists_basicOpen_le (V := ⟨_,hS.isOpen_compl⟩) ⟨x,hxc⟩ hx
  let w := ν.ι.app U t
  have hw : Y.S.basicOpen w = ν.ι ⁻¹ᵁ X.S.basicOpen t := (ν.ι.preimage_basicOpen _).symm
  have hg : genericPoint Y.S ∈ Y.S.basicOpen w := by
    rw [hw]
    change ν.ι (genericPoint Y.S) ∈ X.S.basicOpen t
    rw [ν.generic]
    exact hp.mem_open (X.S.basicOpen t).isOpen hxt
  have hg' := Y.S.basicOpen_le w hg
  have hw0 : w ≠ 0 := fun e => ((Y.S.mem_basicOpen w _ hg').mp hg).ne_zero (by rw [e,map_zero])
  have hon : On D (Y.S.basicOpen w) s := by
    apply onOfOrd
    intro Q hQ
    rw [← hG.2,← Finsupp.add_apply]
    by_contra! hneg
    have hm : Q ∈ T := Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hneg.ne,hneg⟩
    rw [hw] at hQ
    exact (show ν.ι Q.val ∉ S from ht hQ) (Set.mem_iUnion₂.mpr ⟨Q,hm,subset_closure rfl⟩)
  obtain ⟨N,hN⟩ := clearInput ν.normal (q := 1) zero_lt_one w hw0 hon
  rw [pow_one] at hN
  refine ⟨t^N,(hu.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl.pow_mem
    ((hu.mem_basicOpen_iff_notMem_primeIdealOf ⟨x,hx⟩ t).mp hxt) _,fun b y hy => ?_⟩
  rw [map_mul,map_pow,mul_assoc]
  change Local D y (Y.S.germToFunctionField _ (ν.ι.app U b) * (Y.S.germToFunctionField _ w ^ N * s))
  simpa using localMul (onSection (ν.ι.app U b) y hy) (hN y hy)

end BCHM.Adjunction.Tame
end

/-! The local lifting criterion in terms of the trace for a
finite projection and the trace on the distinguished branch. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
open Comparison Comparison.Frobenius Duality
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X}
  {ν : Normalization P Y}  {U : X.S.Opens} [Nonempty U]
  {S H F : Type u} [Field F] [CommRing S] [IsDomain S] [IsRegularRing S] [IsIntegrallyClosed S] [Field H]
  [Algebra S H] [IsFractionRing S H] [Algebra S Γ(X.S,U)]
  [Module.Finite S Γ(X.S,U)] [FaithfulSMul S Γ(X.S,U)] [Algebra H X.F]
  [Algebra S X.F] [IsScalarTower S Γ(X.S,U) X.F] [IsScalarTower S H X.F]
  [Module.Finite H X.F] [Nonempty (ν.ι ⁻¹ᵁ U)]

theorem liftOnChart (hx : IsNormal X.S) (hu : IsAffineOpen U)
    (x : X.S) (hx' : x ∈ U) (hc : Order.coheight x = 2) (hp : P.val ⤳ x)
    (C D : Divisor X) (G : Divisor Y) (hD : IntegralDiv D) (hd : D P = 0)
    (φ : X.F →ₗ[H] H) (hφ : ∃ v, φ v ≠ 0) (π : S →+* F) (τ : Y.F →+ F)
    (hτ : ∀ (s : S) (z : Y.F), τ (branchMap ν U (algebraMap S Γ(X.S,U) s)*z) = π s * τ z)
    (hi : ∀ z : Y.F, On G (ν.ι ⁻¹ᵁ U) z → τ z ∈ Set.range π)
    (he : ∀ (u : X.F) (w : Y.F), (∀ a : Γ(X.S,U), ∃ r : S,
      φ (u*algebraMap _ X.F a) = algebraMap S H r ∧ π r = τ (w*branchMap ν U a)) →
      u ∈ chart hx U C ∧ RestrictsFunction ν.ι u w)
    (z : Y.F) (hz : ∀ t ∈ chart hx U D, ∀ w, RestrictsFunction ν.ι t w →
      ∀ Q : Prime Y, ν.ι Q.val = x → Local G Q.val (z*w)) :
    z ∈ LocalImage ν (C-D) x := by
  have hp' := hp.mem_open U.isOpen hx'
  have : IsFractionRing Γ(X.S,U) X.F := functionField_isFractionRing_of_isAffineOpen _ _ hu
  have : IsNoetherianRing Γ(X.S,U) := IsLocallyNoetherian.component_noetherian ⟨U,hu⟩
  have := chartFinite hx hu D
  let E := (chart hx U D).restrictScalars S
  have : Module.Finite S E := by
    rw [Module.Finite.iff_fg]
    exact (Module.Finite.iff_fg.mp (chartFinite hx hu D)).restrictScalars
  have : IsLocalizedModule (nonZeroDivisors S) E.subtype :=
    genericLocalization H E (denominatorField S (chart hx U D) (chartNonzero hx hu D))
  have hs (s : S) (hs : s ≠ 0) : IsSMulRegular E s := by
    intro a b h
    have h' : algebraMap S X.F s*a.val = algebraMap S X.F s*b.val := by
      rw [← Algebra.smul_def,← Algebra.smul_def]
      exact congrArg Subtype.val h
    have hn : algebraMap S X.F s ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply S H X.F]
      exact (map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective S H)).mpr hs)
    exact Subtype.ext (mul_left_cancel₀ hn h')
  have : Module.IsTorsionFree S E := ⟨fun r h => hs r h.ne_zero⟩
  have : Module.IsReflexive S E := chartReflexive S hx hu D
  let I := (hu.primeIdealOf ⟨x,hx'⟩).asIdeal
  have hI : (I.under S).height ≤ 2 :=
    ((heightUnder S I).trans ((affineHeight hu _ hx').trans hc)).le
  let ρ := branchMap ν U
  choose r hr using fun y : E => chartRestrict hx ν hp' hd (z := y.val) y.property
  let v : E →+ Y.F := {
    toFun := r
    map_zero' := restrictUnique (hr 0) ⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩
    map_add' := fun a b => restrictUnique (hr (a+b)) (restrictAdd (hr a) (hr b)) }
  have hmul (y t : E) (a : Γ(X.S,U)) (h : t.val = a • y.val) : v t = ρ a * v y := by
    have h' := hr t
    rw [h] at h'
    exact restrictUnique h' (restrictMul (restrictChart ν U a) (hr y))
  have hv (s : S) (y : E) : v (s • y) = ρ (algebraMap _ _ s)*v y := by
    apply hmul
    rw [Submodule.coe_smul_of_tower,algebraMap_smul]
  have hl (y : E) : ∃ a ∉ I, ∀ b : Γ(X.S,U), τ (ρ (b*a)*z*v y) ∈ Set.range π := by
    obtain ⟨a,ha,ha'⟩ := clearBranch hu x hx' hc hp G _ (hz _ y.property _ (hr y))
    exact ⟨a,ha,fun b => hi _ (by rw [mul_assoc]; exact ha' b)⟩
  obtain ⟨a,ha,η,hη⟩ := traceExpansion φ hφ π ρ τ hτ E hs I hI v hv z hl
  have aux (y : E) : η*y.val ∈ chart hx U C ∧
      RestrictsFunction ν.ι (η*y.val) (ρ a*z*v y) := by
    apply he
    intro b
    let t : E := ⟨_,(chart hx U D).smul_mem b y.property⟩
    obtain ⟨s,hs,hs'⟩ := hη t
    have ht : t.val = b • y.val := rfl
    rw [ht,Algebra.smul_def,mul_comm (algebraMap _ X.F b),← mul_assoc] at hs
    rw [hmul y t b ht,mul_comm (ρ b),← mul_assoc] at hs'
    exact ⟨s,hs,hs'⟩
  obtain ⟨m,hm,hm0,ho⟩ := chartOrder hx hu hD P hp'
  rw [hd,add_zero,Int.cast_eq_zero] at ho
  obtain ⟨w,hw,hw0⟩ := restrictionOfOrder hx ν.generic hm0 ho
  let m' : E := ⟨m,hm⟩
  have h₁ := (aux m').2
  have h₂ : v m' = w := restrictUnique (hr m') hw
  rw [h₂] at h₁
  have h₃ := restrictMul h₁ (Session1.restrict_inv hw hw0)
  change RestrictsFunction ν.ι (η*m*m⁻¹) _ at h₃
  rw [mul_inv_cancel_right₀ hm0,mul_inv_cancel_right₀ hw0] at h₃
  have hη' : η ∈ chart hx U (C-D) := by
    by_cases h : η = 0
    · rw [h];exact Submodule.zero_mem _
    exact chartTest hx hu hD C η h (fun t ht => (aux ⟨t,ht⟩).1)
  have hax : x ∈ X.S.basicOpen a := (hu.mem_basicOpen_iff_notMem_primeIdealOf ⟨x,hx'⟩ a).mpr ha
  have haP := hp.mem_open (X.S.basicOpen a).isOpen hax
  obtain ⟨ha₀,hao⟩ := sectionOrder P haP
  have hρ : ρ a ≠ 0 := by
    intro h
    have h' : RestrictsFunction ν.ι (algebraMap _ X.F a) (ρ a) := restrictChart ν U a
    rw [h] at h'
    have := (restrictZeroIff hx ν ha₀).mp h'
    omega
  have ha' : Local 0 x (algebraMap _ X.F a)⁻¹ := by
    refine .inr fun Q hQ => ?_
    have h := (sectionOrder Q (hQ.mem_open (X.S.basicOpen a).isOpen hax)).2
    unfold ord at *
    simp [Scheme.ord_inv,h]
  refine ⟨(algebraMap _ X.F a)⁻¹*η,by simpa using localMul ha' (hη' _ hx'),?_⟩
  have h := restrictMul (Session1.restrict_inv (restrictChart ν U a) hρ) h₃
  change RestrictsFunction ν.ι _ ((ρ a)⁻¹*(ρ a*z)) at h
  rwa [inv_mul_cancel_left₀ hρ] at h

end BCHM.Adjunction.Tame
end

/-! Lifting through the two complementary trace descriptions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Module
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
open Comparison Comparison.Frobenius Duality
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X} {ν : Normalization P Y} {U : X.S.Opens} [Nonempty U] [Nonempty (ν.ι ⁻¹ᵁ U)]
  {S H : Type u} [CommRing S] [IsDomain S] [IsRegularRing S] [IsIntegrallyClosed S]
  [UniqueFactorizationMonoid S] [Field H]
  [Algebra S H] [IsFractionRing S H] [Algebra S Γ(X.S,U)]
  [Module.Finite S Γ(X.S,U)] [Module.IsTorsionFree S Γ(X.S,U)]
  [Algebra S X.F] [Algebra H X.F] [IsScalarTower S Γ(X.S,U) X.F] [IsScalarTower S H X.F]
  [Module.Finite H X.F]

set_option maxHeartbeats 650000 in
theorem dualLifting (H : Type u) [Field H] [Algebra S H] [IsFractionRing S H]
    [Algebra H X.F] [IsScalarTower S H X.F] [Module.Finite H X.F] [CharZero H]
    (hch : ∀ (I : Ideal S) [I.IsPrime], CharZero I.ResidueField)
    (hx : IsNormal X.S) (hu : IsAffineOpen U)
    (x : X.S) (hx' : x ∈ U) (hc : Order.coheight x = 2) (hp : P.val ⤳ x)
    (C D : Divisor X) (G : Divisor Y) (hC : C P = -1) (hD : IntegralDiv D) (hd : D P = 0)
    (I : Ideal S) [I.IsPrime] (hI : (hu.primeIdealOf ⟨P.val,hp.mem_open U.isOpen hx'⟩).asIdeal.under S = I)
    (q : S) (hq : I = Ideal.span {q}) [Algebra I.ResidueField Y.F] [Module.Finite I.ResidueField Y.F]
    (hρ : ∀ s, branchMap ν U (algebraMap S Γ(X.S,U) s) =
      algebraMap I.ResidueField Y.F (algebraMap S I.ResidueField s))
    (hh : ∀ t : Y.F, ∃ a b : Γ(X.S,U), branchMap ν U b ≠ 0 ∧
      branchMap ν U b*t = branchMap ν U a)
    {γ : X.F} (hγ : γ ≠ 0) (ho : volumeOrder S hu C γ)
    {η : Y.F} (hη : η ≠ 0) (hr : RestrictsFunction ν.ι (algebraMap S X.F q*γ) η)
    (ht : ∀ w : Y.F, On G (ν.ι ⁻¹ᵁ U) w →
      Algebra.trace I.ResidueField Y.F (η*w) ∈ Set.range (algebraMap S I.ResidueField))
    (z : Y.F) (hz : ∀ t ∈ chart hx U D, ∀ w, RestrictsFunction ν.ι t w →
      ∀ Q : Prime Y, ν.ι Q.val = x → Local G Q.val (z*w)) :
    z ∈ LocalImage ν (C+P.divisor-D) x := by
  have hp' := hp.mem_open U.isOpen hx'
  have : IsNoetherianRing Γ(X.S,U) := IsLocallyNoetherian.component_noetherian ⟨U,hu⟩
  have : IsIntegrallyClosed Γ(X.S,U) :=
    (isNormal_iff_forall_affineOpen_normal _).mp hx ⟨U,hu⟩ ‹Nonempty U›
  have := hch I
  have hi : I.height = 1 := by
    rw [← hI,heightUnder S,affineHeight hu,P.property]
  let ρ := branchMap ν U
  let π := algebraMap S I.ResidueField
  obtain ⟨d,hd',he⟩ := branchTrace I hi ρ hρ hh
  let b := algebraMap S X.F q * γ
  have hb : b ≠ 0 := mul_ne_zero (projectionNonzero H hu P hp' q (hI.trans hq)) hγ
  let φ := (Algebra.trace H X.F).comp (LinearMap.mul H X.F b)
  let τ := d • ((Algebra.trace I.ResidueField Y.F).comp
    (LinearMap.mul I.ResidueField Y.F η)).toAddMonoidHom
  have heτ (w : Y.F) : τ w = d • Algebra.trace I.ResidueField Y.F (η*w) := rfl
  have hφ : φ b⁻¹ ≠ 0 := by
    change Algebra.trace H X.F (b*b⁻¹) ≠ 0
    rw [mul_inv_cancel₀ hb,← map_one (algebraMap H X.F),Algebra.trace_algebraMap,
      nsmul_eq_mul,mul_one]
    exact Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hτ (s : S) (w : Y.F) : τ (ρ (algebraMap _ _ s)*w) = π s*τ w := by
    change τ (branchMap ν U (algebraMap S Γ(X.S,U) s)*w) = _
    rw [hρ,heτ,heτ,mul_left_comm,← Algebra.smul_def,map_smul,smul_eq_mul,← mul_smul_comm]
  refine liftOnChart hx hu x hx' hc hp _ D G hD hd φ ⟨_,hφ⟩ π τ hτ ?_ ?_ z hz
  · intro w hw
    obtain ⟨r,hr⟩ := ht w hw
    exact ⟨d • r,by rw [map_nsmul,heτ];exact congrArg (d • ·) hr⟩
  intro u w hu'
  have hu₁ : u ∈ chart hx U (C+P.divisor) := by
    apply poleFromTrace H hch hx hu hγ ho ν hp' q (hI.trans hq)
    intro a ha
    obtain ⟨r,hr,hr'⟩ := hu' a
    rw [ha,mul_zero,map_zero] at hr'
    exact ⟨r,hr,hq ▸ Ideal.algebraMap_residueField_eq_zero.mp hr'⟩
  obtain ⟨y,hy⟩ := chartRestrict hx ν hp' (by simp [Prime.divisor,hC]) hu₁
  refine ⟨hu₁,?_⟩
  suffices y = w by rwa [← this]
  apply detect I ρ hρ hh hd' hη
  intro a
  obtain ⟨r,hr',hτ'⟩ := hu' a
  have hres := restrictMul hr (restrictMul hy (restrictChart ν U a))
  refine Eq.trans ?_ ((show π r = τ (w*ρ a) from hτ').trans (heτ _))
  symm
  by_cases hn : b*(u*algebraMap _ X.F a) = 0
  · change Algebra.trace H X.F (b*(u*algebraMap _ X.F a)) = _ at hr'
    change RestrictsFunction ν.ι (b*(u*algebraMap _ X.F a)) (η*(y*ρ a)) at hres
    rw [hn] at hres hr'
    have h₀ : η*(y*ρ a)=0 :=
      restrictUnique hres ⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩
    rw [map_zero] at hr'
    have hr₀ : r = 0 := IsFractionRing.injective S H (hr'.symm.trans (map_zero _).symm)
    rw [hr₀,h₀,map_zero,map_zero,smul_zero]
  refine chartContribution hu hx hp' I hi hI _ _ hres ?_ π hρ d he
    (fun _ => Ideal.algebraMap_residueField_eq_zero) r hr'
  intro R hR hRI
  have h₁ := ho R hR q (hRI.trans hq)
  have h₂ : u*algebraMap _ X.F a ∈ chart hx U (C+P.divisor) := by
    rw [mul_comm,← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hu₁
  have h₃ := (h₂ _ hR).resolve_left (right_ne_zero_of_mul hn) R (specializes_refl _)
  have hq₀ := left_ne_zero_of_mul hb
  change algebraMap S X.F q ≠ 0 at hq₀
  change 0 ≤ ord R (b*(u*algebraMap _ X.F a)) ∧ (R ≠ P → 1 ≤ ord R (b*(u*algebraMap _ X.F a)))
  unfold b at *
  unfold ord at *
  rw [Scheme.ord_mul hb (right_ne_zero_of_mul hn),Scheme.ord_mul hq₀ hγ]
  rw [Finsupp.add_apply] at h₃
  by_cases hh : R = P
  · subst R
    simp [Prime.divisor] at h₃
    refine ⟨?_,fun hf => (hf rfl).elim⟩
    exact_mod_cast (show (0:ℝ) ≤ (Scheme.ord (algebraMap S X.F q) P.val:ℝ) +
      Scheme.ord γ P.val + Scheme.ord (u*algebraMap _ X.F a) P.val by linarith only [h₁,h₃])
  simp [Prime.divisor,Ne.symm hh] at h₃
  have h₀ : 1 ≤ Scheme.ord (algebraMap S X.F q) R.val + Scheme.ord γ R.val +
      Scheme.ord (u*algebraMap _ X.F a) R.val := by
    exact_mod_cast (show (1:ℝ) ≤ (Scheme.ord (algebraMap S X.F q) R.val:ℝ) +
      Scheme.ord γ R.val + Scheme.ord (u*algebraMap _ X.F a) R.val by linarith only [h₁,h₃])
  exact ⟨zero_le_one.trans h₀,fun _ => h₀⟩

end BCHM.Adjunction.Tame
end
