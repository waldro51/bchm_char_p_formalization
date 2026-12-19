module

public import BCHM.Session1.BBExceptional
import BCHM.Session1.JetLength
import Mathlib.RingTheory.Length
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-! The order-n quotient of a surface local ring has length n(n+1)/2.
Only the direction with transcendental residue is needed for the
independence of the homogeneous monomials. -/
@[expose] public noncomputable section
open IsLocalRing
open scoped Classical Pointwise
universe u
namespace BCHM.BB.Centres
variable {k R B K : Type u} [Field k] [CommRing R] [CommRing B] [Field K]
  [IsLocalRing R] [IsLocalRing B] [Algebra k K] [Algebra k R]
  {u v : R} {φ : R →+* B} {ψ : B →+* K} {z : B}

def combination (u v : R) (n : ℕ) : (Fin (n+1) → k) →ₗ[k] R where
  toFun c := ∑ i, algebraMap k R (c i) * monomial2 u v n i
  map_add' a b := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' t a := by simp [Algebra.smul_def,mul_assoc,Finset.mul_sum]

theorem combination_mem (h : maximalIdeal R = Ideal.span {u,v}) (n : ℕ)
    (c : Fin (n+1) → k) : combination u v n c ∈ maximalIdeal R ^ n :=
  (powers h n).symm ▸ Ideal.mem_span_range_iff_exists_fun.mpr ⟨algebraMap k R ∘ c,rfl⟩

theorem combination_dense (h : maximalIdeal R = Ideal.span {u,v})
    (β : R →+* k) (hβ : ∀ c, β (algebraMap k R c) = c)
    (hk : ∀ r, β r = 0 ↔ r ∈ maximalIdeal R) (n : ℕ)
    (r : R) (hr : r ∈ maximalIdeal R ^ n) :
    ∃ c : Fin (n+1) → k, combination u v n c - r ∈ maximalIdeal R ^ (n+1) := by
  obtain ⟨a,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp (powers h n ▸ hr)
  refine ⟨β ∘ a,?_⟩
  simp only [combination,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,pow_succ',
    ← Finset.sum_sub_distrib,← sub_mul]
  apply Ideal.sum_mem
  intro i _
  apply Ideal.mul_mem_mul
  · rw [← hk,map_sub,hβ,sub_self]
  rw [powers h n]
  exact Ideal.subset_span (Set.mem_range_self i)

theorem combinations_independent [IsDomain B] (h : Direction k φ ψ u v z) (hn : φ u ≠ 0)
    (hc : ∀ c, ψ (φ (algebraMap k R c)) = algebraMap k K c)
    (n : ℕ) (c : Fin (n+1) → k)
    (he : combination u v n c ∈ maximalIdeal R ^ (n+1)) : c = 0 := by
  let b := ∑ i, φ (algebraMap k R (c i)) * z^i.val
  have hb : φ (combination u v n c) = φ u ^ n * b := by
    change φ (∑ i, algebraMap k R (c i) * monomial2 u v n i) = _
    unfold b
    rw [map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h₁ : φ u ^ (n-i.val) * φ u ^ i.val = φ u ^ n := by
      rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]
    simp only [monomial2,map_mul,map_pow,h.ratio,mul_pow]
    rw [← h₁]
    ring
  have hs : (maximalIdeal R).map φ = Ideal.span {φ u} := by
    rw [h.gen,Ideal.map_span,Set.image_pair,Ideal.span_pair_eq_span_left_iff_dvd]
    exact ⟨z,h.ratio⟩
  have hm := Ideal.mem_map_of_mem φ he
  rw [hb,Ideal.map_pow,hs,Ideal.span_singleton_pow,Ideal.mem_span_singleton,pow_succ] at hm
  obtain ⟨d,hd⟩ := hm
  have hb' : b = φ u*d := mul_left_cancel₀ (pow_ne_zero n hn) (hd.trans (mul_assoc ..))
  have hz : ψ b = 0 := by
    have hu := (h.kernel u).mpr (h.gen.symm ▸ Ideal.subset_span (by simp))
    rw [hb',map_mul,hu,zero_mul]
  simp only [b,map_sum,map_mul,map_pow,hc] at hz
  exact funext (coeff_zero _ h.trans c hz)

theorem lengthJets [IsDomain B] (h : Direction k φ ψ u v z) (hn : φ u ≠ 0)
    (hc : ∀ c, ψ (φ (algebraMap k R c)) = algebraMap k K c)
    (β : R →+* k) (hβ : ∀ c, β (algebraMap k R c) = c)
    (hk : ∀ r, β r = 0 ↔ r ∈ maximalIdeal R) (n : ℕ) :
    Module.length k (R ⧸ maximalIdeal R ^ n) = ∑ i ∈ Finset.range n, ((i:ℕ∞)+1) := by
  induction n with
  | zero =>
    rw [pow_zero,Ideal.one_eq_top,Finset.range_zero,Finset.sum_empty]
    exact Module.length_eq_zero_iff.mpr inferInstance
  | succ n ih =>
    let M := maximalIdeal R
    let f := ((M ^ (n+1)).mkQ.restrictScalars k).comp (combination (k := k) u v n)
    let π := (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right
      (I := M) (Nat.le_succ n))).toLinearMap
    have hi : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro c hc'
      exact combinations_independent h hn hc n c
        ((Submodule.Quotient.mk_eq_zero _).mp hc')
    have hs : Function.Surjective π := by
      intro x
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨Ideal.Quotient.mk _ r,rfl⟩
    have hex : Function.Exact f π := by
      intro y
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk (M^n) r = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem]
      constructor
      · intro hr
        obtain ⟨c,hc⟩ := combination_dense h.gen β hβ hk n r hr
        exact ⟨c,Ideal.Quotient.eq.mpr hc⟩
      rintro ⟨c,hc⟩
      have hx : f c - Ideal.Quotient.mk (M^(n+1)) r = 0 := sub_eq_zero.mpr hc
      rw [show f c = Ideal.Quotient.mk (M^(n+1)) (combination u v n c) from rfl,
        ← map_sub,Ideal.Quotient.eq_zero_iff_mem] at hx
      have he := (M^n).sub_mem (combination_mem h.gen n c)
        (Ideal.pow_le_pow_right (Nat.le_succ n) hx)
      rwa [sub_sub_cancel] at he
    rw [Module.length_eq_add_of_exact f π hi hs hex,ih,Module.length_eq_finrank,
      Module.finrank_pi,Fintype.card_fin,Finset.sum_range_succ,Nat.cast_succ,add_comm]
end BCHM.BB.Centres
end

/-! A section of the transform with n exceptional factors removed is a
section downstairs vanishing to order n at the centre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Line Products Bounded
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k} {a : Modification Y X}
  {x : X.S} {Q : Prime Y} {D : Divisor X} {M : Divisor Y} {f s : X.F}

theorem descendSection (h : Transform a D M) (hs : IsSection M ⊤ 1 (a.pull s)) :
    IsSection D ⊤ 1 s := by
  by_cases hz : s = 0
  · exact Or.inl hz
  have hne := (map_ne_zero_iff _ a.pull.injective).mpr hz
  apply (unroundedSectionTest _ _ _ _ hz).mpr
  intro P _
  obtain ⟨y,hy⟩ := Resolution.surjective a P.val
  have h₁ : Order.coheight (a.f y) = 1 := hy.symm ▸ P.property
  let Q : Prime Y := ⟨y,Resolution.coheight_one a h.normal y h₁⟩
  obtain ⟨t,ht⟩ := frames_of_cartier h.source (a.f y)
  obtain ⟨U,hu,_,hU⟩ := h.frame (y := y) ht
  have hm : M Q = D P := by
    obtain ⟨V,hv,_,hV⟩ := ht
    rw [hU Q hu,hV P (hy ▸ hv)]
    change (Y.S.ord (a.pull t) y : ℝ) = (X.S.ord t P.val : ℝ)
    rw [Resolution.ord_pull a h.normal y h₁ t,hy]
  have he : ord Q (a.pull s) = ord P s := by
    change Y.S.ord (a.pull s) y = _
    rw [Resolution.ord_pull a h.normal y h₁ s,hy]
    rfl
  simpa only [hm,he] using (unroundedSectionTest _ _ _ _ hne).mp hs Q trivial

theorem subtract_prime {t : Y.F} (ht : t ≠ 0) (n : ℕ) :
    IsSection (M - n • Q.divisor) ⊤ 1 t ↔
      IsSection M ⊤ 1 t ∧ (n:ℝ) ≤ ord Q t + M Q := by
  rw [unroundedSectionTest _ _ _ _ ht,unroundedSectionTest _ _ _ _ ht]
  simp only [Nat.cast_one,one_mul,Finsupp.sub_apply,Finsupp.smul_apply,
    nsmul_eq_mul,← add_sub_assoc,sub_nonneg]
  constructor
  · intro h
    exact ⟨fun P hp => le_trans (by
      apply mul_nonneg (Nat.cast_nonneg _)
      simp [Prime.divisor,Finsupp.single_apply]
      split <;> simp) (h P hp),by simpa [Prime.divisor] using h Q trivial⟩
  rintro ⟨h,hQ⟩ P hp
  by_cases he : P = Q
  · simpa [he,Prime.divisor] using hQ
  simpa [he,Ne.symm he,Prime.divisor] using h P hp

theorem jets_iff (h : Transform a D M) (hq : a.f Q.val = x)
    (ha : Adic a x Q) (hf : LocalEquation D x f)
    (hs : IsSection D ⊤ 1 s) {r : X.S.presheaf.stalk x}
    (hr : algebraMap _ X.S.functionField r = f*s) (n : ℕ) :
    IsSection (M - n • Q.divisor) ⊤ 1 (a.pull s) ↔ r ∈ maximalIdeal _ ^ n := by
  by_cases hz : s = 0
  · rw [hz,mul_zero] at hr
    have he : r = 0 := IsFractionRing.injective _ X.S.functionField (hr.trans (map_zero _).symm)
    rw [he]
    exact iff_of_true (Or.inl (by rw [hz,map_zero])) (Ideal.zero_mem _)
  have h0 : f ≠ 0 := hf.choose_spec.2.1
  have hn := (map_ne_zero_iff _ a.pull.injective).mpr hz
  have hf' : LocalEquation D (a.f Q.val) f := hq.symm ▸ hf
  obtain ⟨U,hu,_,hU⟩ := h.frame hf'
  have hr' : r ≠ 0 := fun he => (mul_ne_zero h0 hz) (by rw [← hr,he,map_zero])
  obtain ⟨m,hm,hm'⟩ := orderExists hr'
  have ho : (ord Q (a.pull s) : ℝ) + M Q = m := by
    rw [hU Q hu,add_comm,← Int.cast_add]
    change ((Y.S.ord (a.pull f) Q.val + Y.S.ord (a.pull s) Q.val : ℤ) : ℝ) = _
    rw [← Scheme.ord_mul ((map_ne_zero_iff _ a.pull.injective).mpr h0) hn,← map_mul,← hr,
      show Scheme.ord _ Q.val = (m:ℤ) from ha r m hm hm',Int.cast_natCast]
  rw [subtract_prime hn,and_iff_right (show IsSection M ⊤ 1 (a.pull s) from h.section hs),ho,Nat.cast_le]
  exact ⟨fun he => Ideal.pow_le_pow_right he hm,
    fun he => le_of_not_gt fun hn => hm' (Ideal.pow_le_pow_right hn he)⟩
end BCHM.BB.Centres
end

/-! The exact drop in the dimension of the complete linear system. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Line Products Bounded
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k} {a : Modification Y X}
  {x : X.S} {Q : Prime Y} {D : Divisor X} {M : Divisor Y} {f s : X.F}

theorem rank_drop (h : Transform a D M) (hp : IsHProjective X.toSpec)
    (hy : IsNormal Y.S) (hq : a.f Q.val = x) (ha : Adic a x Q)
    (α : k →+* X.S.presheaf.stalk x)
    (hα : ∀ c, algebraMap _ X.S.functionField (α c) = algebraMap k X.F c)
    (n : ℕ) (hl : letI := α.toAlgebra
      Module.length k (X.S.presheaf.stalk x ⧸ maximalIdeal (X.S.presheaf.stalk x) ^ n) =
        ∑ i ∈ Finset.range n, ((i:ℕ∞)+1))
    (hf : LocalEquation D x f) (hs : ∀ t : X.S.presheaf.stalk x,
      ∃ (s : X.F) (b : X.S.presheaf.stalk x), IsSection D ⊤ 1 s ∧
        algebraMap _ X.S.functionField b = f*s ∧ b-t ∈ maximalIdeal _ ^ n) :
    (hZero D : ℝ) = hZero (M - n • Q.divisor) + n*((n:ℝ)+1)/2 := by
  let R := X.S.presheaf.stalk x
  letI : Algebra k R := α.toAlgebra
  let g := algebraMap R X.S.functionField
  have gi : Function.Injective g := IsFractionRing.injective _ _
  let S := sections D 1
  have : Module.Finite k S := Module.Finite.of_fg
    (sections_finite h.normal (pointIso k) (pointProjective hp) D 1)
  choose b hb using fun t : S => Pairing.section_germ h.normal hf
    (section_span_mem h.normal D t.val t.property)
  let L : S →ₗ[k] R := {
    toFun := b
    map_add' := fun s t => gi (by rw [hb,map_add,hb,hb,Submodule.coe_add,mul_add])
    map_smul' := fun c s => gi (by
      change g (b (c • s)) = g (α c * b s)
      rw [hb,map_mul,hα,hb,Submodule.coe_smul_of_tower,Algebra.smul_def,mul_left_comm]) }
  let J := maximalIdeal R ^ n
  let T := (J.mkQ.restrictScalars k).comp L
  have ht : Function.Surjective T := by
    intro r
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨t,d,ht,he,hm⟩ := hs z
    let w : S := ⟨t,Submodule.subset_span ht⟩
    have hh : b w = d := gi ((hb w).trans he.symm)
    exact ⟨w,Ideal.Quotient.eq.mpr (by change b w - z ∈ J;rw [hh];exact hm)⟩
  have := Module.Finite.of_surjective T ht
  let W := LinearMap.ker T
  let Ψ := (fieldEquiv a).toAlgHom.toLinearMap.comp (S.subtype.comp W.subtype)
  have hi : Function.Injective Ψ := (fieldEquiv a).injective.comp
    (S.subtype_injective.comp W.subtype_injective)
  have he (w : S) : w ∈ W ↔ IsSection (M-n • Q.divisor) ⊤ 1 (a.pull w.val) := by
    rw [jets_iff h hq ha hf (section_span_mem h.normal _ _ w.property) (hb w) n]
    exact Submodule.Quotient.mk_eq_zero _
  have hr : LinearMap.range Ψ = sections (M-n • Q.divisor) 1 := by
    apply le_antisymm
    · rintro _ ⟨w,rfl⟩
      exact Submodule.subset_span ((he _).mp w.property)
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨t,rfl⟩ := a.pull.surjective z
    have ht : IsSection M ⊤ 1 (a.pull t) := by
      by_cases h₀ : a.pull t = 0
      · exact Or.inl h₀
      exact ((subtract_prime h₀ n).mp hz).1
    let w : S := ⟨t,Submodule.subset_span (descendSection h ht)⟩
    exact ⟨⟨w,(he _).mpr hz⟩,rfl⟩
  have hdim := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ht,finrank_top] at hdim
  have hL : Module.finrank k (R ⧸ J) = ∑ i ∈ Finset.range n, (i+1) := by
    rw [Module.length_eq_finrank] at hl
    exact_mod_cast hl
  have hsum (r : ℕ) : (∑ i ∈ Finset.range r, ((i:ℝ)+1)) = r*((r:ℝ)+1)/2 := by
    induction r with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ];ring
  have hr' : hZero (M - n • Q.divisor) = Module.finrank k W :=
    (congrArg (fun V : Submodule k Y.F => Module.finrank k V) hr).symm.trans
      (LinearMap.finrank_range_of_inj hi)
  have hD : hZero D = Module.finrank k S := rfl
  rw [hD,hr',← hdim,hL,← hsum]
  push_cast
  rw [add_comm]
end BCHM.BB.Centres
end

/-! The length computation determines the intersection pairing on the
exceptional summand. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing Filter
open scoped Classical Topology
universe u
namespace BCHM.BB.Centres
open Session1 Line Products Bounded
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k} {a : Modification Y X}
  {x : X.S} {Q : Prime Y} {D H : Divisor X} {M A : Divisor Y}

structure SurfacePoint (a : Modification Y X) (x : X.S) (Q : Prime Y) : Prop where
  normal : IsNormal X.S
  proj : IsHProjective X.toSpec
  normalY : IsNormal Y.S
  projY : IsHProjective Y.toSpec
  centre : a.f Q.val = x
  closed : IsClosed ({x} : Set X.S)
  reg : IsRegularLocalRing (X.S.presheaf.stalk x)
  dim : ringKrullDim (X.S.presheaf.stalk x) = 2
  frames : PointFrames a x Q.divisor
  charts : PointCharts a x
  ample : AmpleCartier a.f (-Q.divisor)
  adic : Adic a x Q

theorem abs_of_system (hp : IsHProjective X.toSpec) (h : AffineSystem H) : AbsAmple H :=
  ⟨_,_,pointIso k,pointProjective hp,ampleOfCartier
    (amplePower ⟨1,one_pos,by rwa [one_smul]⟩ h.1)⟩

namespace SurfacePoint
variable (P : SurfacePoint a x Q) (I : IntersectionForm X 2) (J : IntersectionForm Y 2)
include P

include J in
theorem rank (h : Transform a H A) (hs : AffineSystem H) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      (hZero (n • (l • H)) : ℝ) = hZero (n • (l • A - Q.divisor)) +
        n*((n:ℝ)+1)/2 := by
  have hY : topologicalKrullDim Y.S = 2 := by simpa using J.dimension
  obtain ⟨C,hC⟩ := traceCurve hY P.projY Q
  have he : a.f C.prime.val = x := by rw [hC,P.centre]
  obtain ⟨u,v,z,hn,hg,hD⟩ := direction C P.closed P.reg P.dim P.frames P.charts he
  obtain ⟨_,α,β,hα,hβ,hker,hsc⟩ := C.scalars he P.closed
  obtain ⟨g,hg⟩ := frames_of_cartier h.source x
  have hres := ampleResidues h.normal (abs_of_system P.proj hs) h.source hg P.closed hD.gen
  filter_upwards [hres,eventually_gt_atTop 0] with l hl hl'
  filter_upwards [hl,eventually_gt_atTop 0] with n hn' hn''
  rw [smul_sub]
  refine rank_drop ((h.mul hl').mul hn'') P.proj P.normalY P.centre P.adic α hα n ?_
    (frame_power (frame_power hg l) n) (fun t => ?_)
  · letI := α.toAlgebra
    exact lengthJets hD hn hsc β hβ hker n
  obtain ⟨b,⟨s,hs,hb⟩,ht⟩ := hn' t
  exact ⟨s,b,hs,hb,ht⟩

theorem diff (h : Transform a H A) (hs : AffineSystem H) :
    ∀ᶠ l : ℕ in atTop,
      J.value (fun _ => -Q.divisor+l • A) = I.value (fun _ => l • H) - 1 := by
  filter_upwards [relative_shift h P.normalY hs P.ample,P.rank J h hs,
    eventually_gt_atTop 0] with l hA hr hl
  have hcart := cartier_add P.ample.1 (Comparison.cartierNat h.target l)
  have ha : AbsAmple (-Q.divisor+l • A) :=
    ⟨_,_,pointIso k,pointProjective P.projY,ampleOfCartier (amplePower hA hcart)⟩
  have h₁ := J.normalized _ hcart ha
  have h₂ := I.normalized _ (Comparison.cartierNat h.source l)
    (abs_of_system P.proj (hs.power hl))
  have ht : Tendsto (fun n : ℕ => 1 + (n:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1:ℝ)) |>.add
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply tendsto_nhds_unique h₁
  apply (h₂.sub ht).congr'
  filter_upwards [hr,eventually_gt_atTop 0] with n hn hn'
  rw [add_comm (-Q.divisor),← sub_eq_add_neg,hn]
  have hne : (n:ℝ) ≠ 0 := by positivity
  norm_num [Nat.factorial]
  field_simp
  ring

end SurfacePoint
end BCHM.BB.Centres
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Products Line Bounded
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k} {a : Modification Y X}
  {x : X.S} {Q : Prime Y} {D H : Divisor X} {M A : Divisor Y} 
  (I : IntersectionForm X 2) (J : IntersectionForm Y 2)

theorem filler (M A B : Divisor Y) : J.pair M A B = J.pair 0 A B := by
  unfold IntersectionForm.pair
  congr 1
  funext j
  fin_cases j <;> rfl

namespace SurfacePoint
variable (P : SurfacePoint a x Q)
include P

theorem orth_affine (h : Transform a H A) (hs : AffineSystem H)
    (hcopy : ∀ {D M}, Transform a D M →
      J.value (fun _ => M) = I.value (fun _ => D)) :
    J.pair 0 Q.divisor Q.divisor = -1 ∧ J.pair 0 A Q.divisor = 0 := by
  have hq : RCartier Q.divisor := by simpa using realCartier (cartier_neg P.ample.1)
  have hm := realCartier h.target
  have hminus : RCartier (-Q.divisor) := realCartier P.ample.1
  have e (B) (hb : RCartier B) :
      J.pair 0 (-Q.divisor) B = -J.pair 0 Q.divisor B := by
    simpa [surfZero J realZero hb] using surfSub J realZero realZero hq hb
  have e' : J.pair 0 (-Q.divisor) (-Q.divisor) = J.pair 0 Q.divisor Q.divisor := by
    rw [e _ hminus,J.pair_comm 0 Q.divisor (-Q.divisor),e _ hq,neg_neg]
  have he : ∀ᶠ l : ℕ in atTop, J.pair 0 Q.divisor Q.divisor -
      2 * l * J.pair 0 A Q.divisor = -1 := by
    filter_upwards [P.diff I J h hs,eventually_gt_atTop 0] with l hl hl'
    have hL := realCartier (Comparison.cartierNat h.target l)
    rw [square_twist J hminus hm,e',e _ hm,J.pair_comm 0 Q.divisor A,
      ← hcopy (h.mul hl'),pair_value,surfNat J realZero hm hL,
      J.pair_comm 0 A (l • A),surfNat J realZero hm hm] at hl
    linarith only [hl]
  obtain ⟨l,hl⟩ := eventually_atTop.mp he
  have h₁ := hl l le_rfl
  have h₂ := hl (l+1) (by omega)
  push_cast at h₂
  have hb : J.pair 0 A Q.divisor = 0 := by linarith only [h₁,h₂]
  exact ⟨by simpa [hb] using h₁,hb⟩

theorem orth_all (hcopy : ∀ {D M}, Transform a D M →
      J.value (fun _ => M) = I.value (fun _ => D)) :
    J.pair 0 Q.divisor Q.divisor = -1 ∧
    ∀ {D M}, Transform a D M → J.pair 0 M Q.divisor = 0 := by
  obtain ⟨H,hH,_⟩ := effectiveAmple P.normal (pointProjective P.proj)
  obtain ⟨A,hA⟩ := transform a P.normal hH.1
  have hq : RCartier Q.divisor := by simpa using realCartier (cartier_neg P.ample.1)
  have aux {L B} (h : Transform a L B)
      (ha : IntegralAmple (X := X) (U := base k) X.toSpec L) :
      J.pair 0 Q.divisor Q.divisor = -1 ∧ J.pair 0 B Q.divisor = 0 := by
    obtain ⟨l,hl,hs⟩ := affinePowerOfIntegral ha
    obtain ⟨hh,he⟩ := P.orth_affine I J (h.mul hl) hs hcopy
    rw [surfNat J realZero (realCartier h.target) hq] at he
    exact ⟨hh,(mul_eq_zero.mp he).resolve_left (by positivity)⟩
  have hi := aux hA ⟨hH.1,ampleOfCartier hH⟩
  refine ⟨hi.1,fun {D M} h => ?_⟩
  obtain ⟨t,ht,ha⟩ := ((eventually_gt_atTop 0).and
    (ample_twists P.normal (pointIso k) ⟨hH.1,ampleOfCartier hH⟩ h.source)).exists
  have he := (aux (h.add (hA.mul ht)) ha).2
  rw [surfAdd J realZero (realCartier h.target) (realCartier (hA.mul ht).target) hq,
    surfNat J realZero (realCartier hA.target) hq,hi.2,mul_zero,add_zero] at he
  exact he

end SurfacePoint
end BCHM.BB.Centres
end

/-! A regular point blow-up on a projective regular surface gives a Step
with all numerical and geometric properties. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Products Line Bounded
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k} {a : Modification Y X}

theorem pair_copy (hp : IsHProjective X.toSpec) (hy : IsNormal Y.S) (hpy : IsHProjective Y.toSpec)
    (I : IntersectionForm X 2) (J : IntersectionForm Y 2)
    {D M A B S T} (h : Transform a D M) (hA : Transform a A B) (hS : Transform a S T) :
    J.pair M B T = I.pair D A S := by
  let e := a.pull.toRingHom
  letI := e.toAlgebra
  have hfin : Module.Finite X.F Y.F :=
    Module.Finite.of_surjective (Algebra.linearMap X.F Y.F) a.pull.surjective
  have heq : Module.finrank X.F Y.F = 1 :=
    Module.finrank_of_bijective_algebraMap (R := X.F) (S := Y.F) a.pull.bijective
  have aux {L K} (h : Transform a L K) : Restricts a.f L K :=
    ⟨1,fun _ => 1,fun _ => L,fun _ => K,fun _ => h.restrict,by simp,by simp⟩
  unfold IntersectionForm.pair
  refine (genericallyFiniteTopDegree h.normal hp I J hy hpy a.f a.projective.2 e a.generic hfin
    (Fin.cons A (Fin.cons S (fun _ => D))) _ ?_).trans ?_
  · intro i
    fin_cases i
    · exact aux hA
    · exact aux hS
  · rw [heq,Nat.cast_one,one_mul]

theorem pointStep (X : Variety k) (hreg : IsRegular X.S)
    (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X 2) (x : X.S)
    (hc : IsClosed ({x} : Set X.S)) : Nonempty (Step I x hc) := by
  have hd : topologicalKrullDim X.S = 2 := by simpa using I.dimension
  have hr := (((isRegular_tfae X.S).out 1 2 rfl rfl).mp hreg).2 x
  have dim := dimension_closed hd x hc
  have hη : genericPoint X.S ≠ x := by
    intro e
    rw [← e] at dim
    change ringKrullDim X.S.functionField = 2 at dim
    rw [ringKrullDim_eq_zero_of_isField (Field.toIsField _)] at dim
    norm_num at dim
  obtain ⟨Y,a,E,hy,hE,hpos,ha,hF,hA,hiso⟩ := enhancedModel x hc hη
  have hi := hiso hx
  have hpY : IsHProjective Y.toSpec := by
    rw [← a.projective.2]
    exact IsProjectiveMorphism.comp a.projective.1 hp
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  have hY := (a.birational.topologicalKrullDim_eq_of_isClosedMap a.f.isClosedMap).trans hd
  obtain ⟨J⟩ := intersectionExists hy hpY 2 (by simpa using hY)
  obtain ⟨Q,hQ⟩ := overPoint a hy hc hF
  have hoc := orderAt hy hpY hY hc hr dim hF hA
  obtain ⟨h1,had⟩ := hoc Q hQ
  have hne (P : Prime Y) (hne : P ≠ Q) : a.f P.val ≠ x :=
    fun he => hne (Adic.unique hy (hoc P he).2 had)
  have other (P : Prime Y) (hn : P ≠ Q) : ∃ R : Prime X, a.f P.val = R.val := by
    have := offIso hi P.val (hne P hn)
    refine ⟨⟨a.f P.val,?_⟩,rfl⟩
    have he := ringKrullDim_eq_of_ringEquiv (asIso (a.f.stalkMap P.val)).commRingCatIsoToRingEquiv
    rw [ringKrullDim_stalk_eq_coheight,ringKrullDim_stalk_eq_coheight,P.property] at he
    exact WithBot.coe_eq_coe.mp he
  have hEQ : E = Q.divisor := by
    ext P
    by_cases hn : P = Q
    · simp [hn,h1,Prime.divisor]
    obtain ⟨U,hu,_,hf⟩ := trivial_away hF hc (hne P hn)
    rw [hf P hu]
    simp [ord,Prime.divisor,hn,Ne.symm hn]
  subst E
  obtain ⟨C,rfl⟩ := traceCurve hY hpY Q
  obtain ⟨u,t,ratio⟩ := ratioAt C hc hr dim hF hA hQ
  obtain ⟨D,hrat,hcl,hdeg,him⟩ := ratio.curve hy hE
  have hconst (y : D.T.S) : a.f (D.f y) = x := by
    obtain ⟨z,hz⟩ := him y
    rw [←hz]
    exact C.above hQ hc z
  have hstep : SurfacePoint a x C.prime :=
    ⟨hx,hp,hy,hpY,hQ,hc,hr,dim,hF,hA,ha,had⟩
  have copy {D M A B S T} (h : Transform a D M) (hA : Transform a A B) (hS : Transform a S T) :
      J.pair M B T = I.pair D A S := pair_copy hp hy hpY I J h hA hS
  obtain ⟨hsq,horth⟩ := hstep.orth_all I J (by
    intro D M h
    rw [pair_value,pair_value]
    exact copy (trans_zero a hx) h h)
  refine ⟨⟨Y,C.surface hy ratio.normal hE hF hreg hc hi,hy,hpY,J,a,C.prime,hE,hQ,hF,hi,
    other,D,hcl,hrat,hconst,hdeg,copy,?_,?_⟩⟩
  · intro D M A B h h'
    rw [filler J M]
    exact horth h'
  · intro M
    rw [filler J M]
    exact hsq

end BCHM.BB.Centres
end
