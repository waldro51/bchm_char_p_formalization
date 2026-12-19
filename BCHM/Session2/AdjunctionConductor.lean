module
public import BCHM.Session2.AdjunctionRestriction
public import BCHM.Session2.Residues
import BCHM.Session1.ChartClearing
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Clear the denominators of finitely many affine generators of a branch
normalization. The resulting conductor also clears a prescribed fixed
divisor avoiding the branch. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
open Comparison
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X}

theorem onlyBranchPrimes (ν : Normalization P Y) (x : X.S) (hx : Order.coheight x = 2)
    (Q : Prime Y) (hQ : ν.ι Q.val ⤳ x) : ν.ι Q.val = x := by
  have := ν.finite
  have hs : P.val ⤳ ν.ι Q.val := ν.generic ▸ (genericPoint_specializes Q.val).map ν.ι.continuous
  have hn : ν.ι Q.val ≠ P.val := by
    intro he
    let F := ν.ι ⁻¹' ({P.val} : Set X.S)
    have : DiscreteTopology F := isDiscrete_iff_discreteTopology.mp
      (ν.ι.isDiscrete_preimage_singleton P.val)
    have ht : (⟨genericPoint Y.S,ν.generic⟩ : F) ⤳ ⟨Q.val,he⟩ :=
      Topology.IsInducing.subtypeVal.specializes_iff.mp (genericPoint_specializes _)
    have heq : genericPoint Y.S = Q.val := congrArg Subtype.val ht.eq
    have hc := Q.property
    rw [← heq,show Order.coheight (genericPoint Y.S) = 0 from Order.coheight_top _] at hc
    exact zero_ne_one hc
  by_contra hne
  have h₁ := Order.coheight_add_one_le (show ν.ι Q.val < P.val from
    lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hs, fun h =>
      hn (Specializes.antisymm (Scheme.le_iff_specializes.mp h) hs).eq⟩)
  have h₂ := Order.coheight_add_one_le (show x < ν.ι Q.val from
    lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hQ, fun h =>
      hne (Specializes.antisymm (Scheme.le_iff_specializes.mp h) hQ).eq.symm⟩)
  have := (add_le_add_left h₁ 1).trans h₂
  rw [P.property,hx] at this
  norm_num at this

private theorem regOnChart (X : Variety k) (U : X.S.Opens) [Nonempty U]
    (t : Γ(X.S,U)) (x : X.S) (hx : x ∈ U) :
    Local (0 : Divisor X) x (X.S.germToFunctionField U t) := by
  by_cases ht : X.S.germToFunctionField U t = 0
  · exact .inl ht
  refine .inr fun Q hQ => ?_
  have hm := hQ.mem_open U.isOpen hx
  rw [← X.S.algebraMap_germ_eq_germToFunctionField hm] at ht ⊢
  rw [Finsupp.zero_apply,add_zero]
  apply Int.cast_nonneg
  exact Scheme.ord_algebraMap_nonneg (fun h => ht (by rw [h,map_zero]))

theorem restrictChart (ν : Normalization P Y) (U : X.S.Opens) [Nonempty U]
    [Nonempty (ν.ι ⁻¹ᵁ U)] (t : Γ(X.S,U)) :
    RestrictsFunction ν.ι (X.S.germToFunctionField U t)
      (Y.S.germToFunctionField _ (ν.ι.app U t)) := by
  obtain ⟨y,hy⟩ := Classical.choice (inferInstance : Nonempty (ν.ι ⁻¹ᵁ U))
  have h := Session1.restrict_germ ν.ι y (X.S.presheaf.germ U (ν.ι y) hy t)
  erw [X.S.algebraMap_germ_eq_germToFunctionField (U := U) (x := ν.ι y) hy,
    ν.ι.germ_stalkMap_apply U y hy,Y.S.algebraMap_germ_eq_germToFunctionField hy] at h
  exact h

theorem chartDenominator (ν : Normalization P Y) (U : X.S.Opens) (ha : IsAffineOpen U)
    [Nonempty U] [Nonempty (ν.ι ⁻¹ᵁ U)] (s : Y.F) :
    ∃ (b : Y.F) (u v : Γ(X.S,U)), b ≠ 0 ∧
      RestrictsFunction ν.ι (X.S.germToFunctionField U u) b ∧
      RestrictsFunction ν.ι (X.S.germToFunctionField U v) (b*s) := by
  let y := genericPoint Y.S
  obtain ⟨t,r,hr,hs⟩ := ν.birational s
  obtain ⟨z,hz⟩ := Classical.choice (inferInstance : Nonempty (ν.ι ⁻¹ᵁ U))
  let x : U := ⟨ν.ι y,(genericPoint_specializes z).mem_open (ν.ι ⁻¹ᵁ U).isOpen hz⟩
  let γ := X.S.presheaf.germ U x.val x.property
  let := X.S.presheaf.algebra_section_stalk x
  have := ha.isLocalization_stalk x
  obtain ⟨⟨v,c⟩,h⟩ := IsLocalization.surj (ha.primeIdealOf x).asIdeal.primeCompl r
  have hc : IsUnit (γ c.val) := IsLocalization.map_units _ c
  change r * γ c.val = γ v at h
  let φ := (ν.ι.stalkMap y).hom
  refine ⟨φ (γ c.val),c.val,v,(hc.map φ).ne_zero,⟨γ c.val,?_,rfl⟩,γ v,?_,?_⟩
  · exact X.S.algebraMap_germ_eq_germToFunctionField x.property _
  · exact X.S.algebraMap_germ_eq_germToFunctionField x.property _
  · change φ (γ v) = _ * s
    rw [← h,map_mul,mul_comm]
    exact congrArg (φ (γ c.val) * ·) hs

private theorem finiteDenominator (ν : Normalization P Y) (U : X.S.Opens) (ha : IsAffineOpen U)
    [Nonempty U] [Nonempty (ν.ι ⁻¹ᵁ U)] (S : Finset Y.F) :
    ∃ b : Y.F, b ≠ 0 ∧ ∀ s ∈ S, ∃ v : Γ(X.S,U),
      RestrictsFunction ν.ι (X.S.germToFunctionField U v) (b*s) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert s S _ ih =>
    obtain ⟨a,ha',h⟩ := ih
    obtain ⟨b,u,v,hb,hu,hv⟩ := chartDenominator ν U ha (a*s)
    refine ⟨b*a,mul_ne_zero hb ha',fun t ht => ?_⟩
    rw [mul_assoc]
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact ⟨v,hv⟩
    obtain ⟨z,hz⟩ := h t ht'
    exact ⟨u*z,by rw [map_mul]; exact restrictMul hu hz⟩

theorem chartConductor (ν : Normalization P Y) (U : X.S.Opens) (ha : IsAffineOpen U)
    [Nonempty U] [Nonempty (ν.ι ⁻¹ᵁ U)] :
    ∃ b : Y.F, b ≠ 0 ∧ ∀ s : Γ(Y.S,ν.ι ⁻¹ᵁ U), ∃ v : Γ(X.S,U),
      RestrictsFunction ν.ι (X.S.germToFunctionField U v)
        (b * Y.S.germToFunctionField _ s) := by
  have := ν.finite
  let V := ν.ι ⁻¹ᵁ U
  let := (ν.ι.app U).hom.toAlgebra
  have : Module.Finite Γ(X.S,U) Γ(Y.S,V) := ν.ι.finite_app U ha
  obtain ⟨S,hS⟩ := this.fg_top
  obtain ⟨b,hb,hs⟩ := finiteDenominator ν U ha (S.image (Y.S.germToFunctionField V))
  refine ⟨b,hb,fun s => ?_⟩
  have hm : s ∈ Submodule.span Γ(X.S,U) (S : Set Γ(Y.S,V)) := hS.symm ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem s hs' => exact hs _ (Finset.mem_image_of_mem _ hs')
  | zero =>
    refine ⟨0,?_⟩
    rw [map_zero,map_zero,mul_zero]
    exact ⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩
  | add s t _ _ h h' =>
    obtain ⟨v,hv⟩ := h
    obtain ⟨u,hu⟩ := h'
    exact ⟨v+u,by rw [map_add,map_add,mul_add]; exact restrictAdd hv hu⟩
  | smul a s _ h =>
    obtain ⟨v,hv⟩ := h
    refine ⟨a*v,?_⟩
    change RestrictsFunction _ _ (b * Y.S.germToFunctionField V (ν.ι.app U a * s))
    rw [map_mul,map_mul,mul_left_comm b]
    exact restrictMul (restrictChart ν U a) hv

theorem poleClear (ν : Normalization P Y) (U : X.S.Opens) (ha : IsAffineOpen U)
    (x : X.S) (hx : x ∈ U) (hc : Order.coheight x = 2) (hp : P.val ⤳ x)
    [Nonempty U] [Nonempty (ν.ι ⁻¹ᵁ U)] (s : Y.F) (hs : s ≠ 0)
    (h : ∀ Q : Prime Y, ν.ι Q.val = x → 0 ≤ ord Q s) :
    ∃ (a : X.F) (b : Y.F) (z : Γ(Y.S,ν.ι ⁻¹ᵁ U)),
      Local 0 x a ∧ RestrictsFunction ν.ι a b ∧
      b * Y.S.germToFunctionField _ z = s := by
  have := ν.finite
  obtain ⟨G,hG,_⟩ := principalExists s hs
  let T := G.support.filter fun Q => G Q < 0
  let S := ⋃ Q ∈ T, closure ({ν.ι Q.val} : Set X.S)
  have hS : IsClosed S := isClosed_biUnion_finset fun _ _ => isClosed_closure
  have hxc : x ∉ S := by
    intro he
    obtain ⟨Q,hQ,hx'⟩ := Set.mem_iUnion₂.mp he
    have heq := onlyBranchPrimes ν x hc Q (specializes_iff_mem_closure.mpr hx')
    exact (Finset.mem_filter.mp hQ).2.not_ge (by rw [hG.2];exact_mod_cast h Q heq)
  obtain ⟨t,ht,hxt⟩ := ha.exists_basicOpen_le (V := ⟨_,hS.isOpen_compl⟩) ⟨x,hxc⟩ hx
  let V := ν.ι ⁻¹ᵁ U
  let w := ν.ι.app U t
  let g := Y.S.germToFunctionField V w
  have hg : genericPoint Y.S ∈ Y.S.basicOpen w := by
    rw [show Y.S.basicOpen w = ν.ι ⁻¹ᵁ X.S.basicOpen t from (ν.ι.preimage_basicOpen _).symm]
    change ν.ι (genericPoint Y.S) ∈ X.S.basicOpen t
    rw [ν.generic]
    exact hp.mem_open (X.S.basicOpen t).isOpen hxt
  have hg0 : g ≠ 0 := by
    unfold g
    rw [← Y.S.algebraMap_germ_eq_germToFunctionField (Y.S.basicOpen_le w hg)]
    exact Scheme.algebraMap_functionField_ne_zero ((Y.S.mem_basicOpen _ _ _).mp hg).ne_zero
  have ht' (Q : Prime Y) (hQ : Q.val ∈ Y.S.basicOpen w) :
      0 ≤ (ord Q s : ℝ) + (0 : Divisor Y) Q := by
    rw [Finsupp.zero_apply,add_zero,← hG.2]
    by_contra! hneg
    have hm : Q ∈ T := Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hneg.ne,hneg⟩
    rw [show Y.S.basicOpen w = ν.ι ⁻¹ᵁ X.S.basicOpen t from (ν.ι.preimage_basicOpen _).symm] at hQ
    exact (show ν.ι Q.val ∉ S from ht hQ) (Set.mem_iUnion₂.mpr ⟨Q,hm,subset_closure rfl⟩)
  have h0 (Q : Prime Y) (hQ : Q.val ∈ Y.S.basicOpen w) :
      (ord Q g : ℝ) + (0 : Divisor Y) Q = 0 := by
    unfold g
    rw [ord,← Y.S.algebraMap_germ_eq_germToFunctionField (Y.S.basicOpen_le w hQ),
      Scheme.ord_algebraMap_eq_zero_of_isUnit ((Y.S.mem_basicOpen w _ _).mp hQ)]
    simp
  have hpos (Q : Prime Y) (hQ : Q.val ∈ V) (hn : Q.val ∉ Y.S.basicOpen w) :
      0 < (ord Q g : ℝ) + (0 : Divisor Y) Q := by
    have := primeStalkDVR ν.normal Q
    unfold g at hg0 ⊢
    rw [← Y.S.algebraMap_germ_eq_germToFunctionField hQ] at hg0 ⊢
    have hw : Y.S.presheaf.germ _ _ hQ w ≠ 0 := fun he => hg0 (by rw [he,map_zero])
    rw [Finsupp.zero_apply,add_zero,Int.cast_pos]
    exact (Scheme.mem_maximalIdeal_iff_one_le_ord hw).mp
      (fun hu => hn ((Y.S.mem_basicOpen w _ hQ).mpr hu))
  obtain ⟨n,hn⟩ := Session1.clear_poles 0 0 s g hs hg0 ht' h0 hpos
  obtain ⟨z,hz⟩ := exists_regular_section ν.normal V (s*g^n)
    (fun Q hQ => by simpa using hn Q hQ)
  let a := X.S.germToFunctionField U t
  have ha' : Local 0 x a⁻¹ := by
    refine .inr fun Q hQ => ?_
    have hh := hQ.mem_open (X.S.basicOpen t).isOpen hxt
    unfold a
    rw [ord,Scheme.ord_inv,← X.S.algebraMap_germ_eq_germToFunctionField (X.S.basicOpen_le t hh),
      Scheme.ord_algebraMap_eq_zero_of_isUnit ((X.S.mem_basicOpen t _ _).mp hh)]
    simp
  refine ⟨(a⁻¹)^n,(g⁻¹)^n,z,by simpa using localPow ha' n,
    restrictPow (Session1.restrict_inv (restrictChart ν U t) hg0) n,?_⟩
  rw [hz,inv_pow,mul_comm s,inv_mul_cancel_left₀ (pow_ne_zero _ hg0)]

theorem avoidingLocal (ν : Normalization P Y) (hn : IsNormal X.S)
    (x : X.S) (hp : P.val ⤳ x) (D : Divisor X) (hd : D P = 0) :
    ∃ b : Y.F, b ≠ 0 ∧ b ∈ LocalImage ν D x := by
  obtain ⟨A,ha,hxA,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  obtain ⟨V,hV,_,he⟩ := Session1.eqn_at_prime (D := D) (P := P) one_ne_zero
    (by simp [hd,ord])
  obtain ⟨q,hq,hxq⟩ := ha.exists_basicOpen_le (V := V) ⟨P.val,hV⟩
    (hp.mem_open A.isOpen hxA)
  obtain ⟨g,hg,hz,hpos⟩ := Session1.basic_boundary hn q _ hxq
  obtain ⟨n,hn'⟩ := Session1.clear_poles (V := X.S.basicOpen q) (W := A) D 0 1 g
    one_ne_zero hg (fun Q h => by simp [he Q (hq h),ord])
    (fun Q h => by simp [hz Q h]) (fun Q h h' => by simpa using hpos Q h h')
  obtain ⟨v,hv,hv'⟩ := restrictionOfOrder hn ν.generic hg (hz P hxq)
  refine ⟨v^n,pow_ne_zero _ hv',g^n,.inr fun Q hQ => ?_,restrictPow hv _⟩
  simpa only [one_mul,smul_zero,add_zero] using hn' Q (hQ.mem_open A.isOpen hxA)

theorem localConductor (ν : Normalization P Y) (hn : IsNormal X.S)
    (x : X.S) (hc : Order.coheight x = 2) (hp : P.val ⤳ x)
    (D : Divisor X) (hd : D P = 0) :
    ∃ b : Y.F, b ≠ 0 ∧ ∀ s : Y.F, s ≠ 0 →
      (∀ Q : Prime Y, ν.ι Q.val = x → ord Q b ≤ ord Q s) → s ∈ LocalImage ν D x := by
  obtain ⟨U,ha,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have : Nonempty U := ⟨⟨x,hx⟩⟩
  have : Nonempty (ν.ι ⁻¹ᵁ U) := ⟨⟨genericPoint Y.S, by
    change ν.ι _ ∈ U
    rw [ν.generic]
    exact hp.mem_open U.isOpen hx⟩⟩
  obtain ⟨b,hb,ht⟩ := chartConductor ν U ha
  obtain ⟨a,ha',f,hf,hr⟩ := avoidingLocal ν hn x hp D hd
  refine ⟨a*b,mul_ne_zero ha' hb,fun s hs h => ?_⟩
  have hn' := mul_ne_zero ha' hb
  have hz (Q : Prime Y) (hq : ν.ι Q.val = x) : 0 ≤ ord Q (s/(a*b)) := by
    rw [ord,Scheme.ord_div _ hs hn']
    exact sub_nonneg.mpr (h Q hq)
  obtain ⟨u,v,z,hu,hv,he⟩ := poleClear ν U ha x hx hc hp _ (div_ne_zero hs hn') hz
  obtain ⟨w,hw⟩ := ht z
  refine ⟨f*(u*X.S.germToFunctionField U w),?_,?_⟩
  · simpa using localMul hf (localMul hu (regOnChart X U w x hx))
  · have h' := restrictMul hr (restrictMul hv hw)
    rw [mul_left_comm v b,he,← mul_assoc a,mul_div_cancel₀ _ hn'] at h'
    exact h'

end BCHM.Adjunction
end
