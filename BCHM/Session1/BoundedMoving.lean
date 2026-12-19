module

public import BCHM.Session1.BoundedDescent
public import BCHM.Session1.BoundedOperator
public import BCHM.Session1.BoundedGeneration
public import BCHM.Session1.BoundedLoss
public import BCHM.Session1.BBAffine
public import BCHM.Session1.BBTraceOperator
import BCHM.Session1.Hilbert
import BCHM.Session1.HilbertBounds
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import BCHM.Session1.BoundedProducts
import BCHM.Session1.BoundedPairing
import BCHM.Session3.Frames
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
public import BCHM.Types.Bounded
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens
import StacksFrontier.RingTheory.KrullDimension.BaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import BCHM.Session1.BoundedGraphChange
import BCHM.Session1.BoundedChart
import BCHM.Session1.IntegralChange
import BCHM.Session1.BBVeryAmple
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.Nakayama

/-! Growth of the powers of a finite-dimensional vector subspace. -/
@[expose] public section
noncomputable section
open Filter Polynomial
open scoped Topology Classical Pointwise

universe u
namespace BCHM.Bounded.Moving
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private theorem growth_of_bound {h : ℕ → ℕ} {r c d D : ℕ}
    (hb : ∀ m : ℕ, h m ≤ r*(m*c+d+1)^D)
    (hg : ∃ P : Polynomial ℚ, ∀ᶠ m : ℕ in atTop, P.eval (m : ℚ) = h m) :
    ∃ v : ℝ, Growth h D v := by
  obtain ⟨p,hp⟩ := hg
  let P := p.map (algebraMap ℚ ℝ)
  have hP : ∀ᶠ m : ℕ in atTop, P.eval (m : ℝ) = h m := by
    filter_upwards [hp] with m hm
    have he := congrArg (algebraMap ℚ ℝ) hm
    rw [← Polynomial.eval_map_apply,map_natCast,map_natCast] at he
    exact he
  let Q : Polynomial ℝ := Polynomial.X^D
  have hd : P.degree ≤ Q.degree := by
    by_contra! hgt
    have hne : P ≠ 0 := by rintro he; simp [he] at hgt
    let n := P.natDegree
    have hn : D < n := by
      rw [degree_eq_natDegree hne] at hgt
      simpa [Q,n] using hgt
    have h₀ := (div_tendsto_atTop_leadingCoeff_div_of_degree_eq
      (P := P) (Q := Polynomial.X^n) (by rw [degree_eq_natDegree hne,degree_X_pow])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h₁ := (div_tendsto_atTop_zero_of_degree_lt
      (P := C (r : ℝ) * (Polynomial.X * C (c : ℝ) + C (d : ℝ) + 1)^D) (Q := Polynomial.X^n) (by
        rw [degree_X_pow]
        apply lt_of_le_of_lt degree_le_natDegree
        exact WithBot.coe_lt_coe.mpr (lt_of_le_of_lt (by
          have ha : natDegree (Polynomial.X * C (c : ℝ) + C (d : ℝ) + 1) ≤ 1 := by
            apply natDegree_add_le_of_degree_le
            · apply natDegree_add_le_of_degree_le
              · simpa using natDegree_mul_le (p := (Polynomial.X : Polynomial ℝ)) (q := C (c : ℝ))
              · simp
            · simp
          refine natDegree_mul_le.trans ?_
          rw [natDegree_C,zero_add,natDegree_pow]
          simpa using Nat.mul_le_mul_left D ha) hn))).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h₂ : Tendsto (fun m : ℕ => P.eval (m : ℝ) / (Polynomial.X^n : Polynomial ℝ).eval (m : ℝ))
        atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
      · filter_upwards [hP] with m hm
        rw [hm,eval_pow,eval_X]; positivity
      · filter_upwards [hP] with m hm
        simp only [Function.comp_apply,hm,eval_mul,eval_pow,eval_X,eval_add,eval_C,eval_one]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hb m) (by positivity)
    have he := tendsto_nhds_unique h₀ h₂
    simp [hne] at he
  obtain ⟨v,hv⟩ : ∃ v : ℝ, Tendsto (fun x => P.eval x / Q.eval x) atTop (𝓝 v) := by
    rcases hd.eq_or_lt with he|he
    · exact ⟨_,div_tendsto_atTop_leadingCoeff_div_of_degree_eq he⟩
    · exact ⟨_,div_tendsto_atTop_zero_of_degree_lt he⟩
  refine ⟨(D.factorial : ℝ)*v,?_⟩
  apply ((hv.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (D.factorial : ℝ)).congr'
  filter_upwards [hP] with m hm
  simp only [Function.comp_apply,hm,Q,eval_pow,eval_X,mul_div_assoc]

set_option maxHeartbeats 800000 in
theorem subspace (A : Submodule k F) (hA : A.FG) {D : ℕ} (hd : Algebra.trdeg k F ≤ D) :
    ∃ v : ℝ, Growth (fun n => Module.finrank k (A^n : Submodule k F)) D v := by
  obtain ⟨r,c,d,hb⟩ := Session1.Series.finrank_powers_le hA hd
  exact growth_of_bound hb (Session1.hilbert_submodule hA (fun n => A^n)
    (fun n => le_rfl) (fun n => (pow_succ' A n).symm.le))

end BCHM.Bounded.Moving
end
end

/-! The restriction Hilbert function grows like a polynomial of degree
at most the dimension of the closure. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Submodule
open scoped Classical Pointwise Topology
universe u
namespace BCHM.Bounded.Moving
open GrowthBound Loss
variable {k : Type u} [Field k] {X : Variety k} {H D : Divisor X} {n d : ℕ}
    {s : Fin n → X.F} {y : X.S} {t : X.F}
attribute [local instance] Variety.scalars

theorem eventually_products (hx : IsNormal X.S) (he : Embedding H s) :
    ∀ᶠ m : ℕ in atTop, complete H m ⊆ span k ((Set.range s)^m) := by
  let A := span k (Set.range s)
  let V (m : ℕ) : Set X.F := ↑(A^m : Submodule k X.F)
  have hg : Multiplicative V := by
    constructor
    · unfold V
      rw [pow_zero]
      exact Submodule.mem_one.mpr ⟨1,map_one _⟩
    · intro i j x hx y hy
      unfold V
      rw [pow_add]
      exact Submodule.mul_mem_mul hx hy
  have hh : CanEmbed (V 1) H := by
    refine ⟨_,s,he,?_⟩
    unfold V
    rw [pow_one]
    exact Submodule.subset_span
  have hv := embeddingProductsNormal V 1 hx hg
    (fun m x hx y hy => ⟨(A^m).add_mem hx hy,(fun a => (A^m).smul_mem a hx)⟩) H hh
  filter_upwards [hv] with m hm
  rw [Nat.mul_one] at hm
  rwa [← Submodule.span_pow]

private theorem span_germs (hx : IsNormal X.S) (ht : LocalEquation D y t)
    {V W : Set X.F} (hv : V ⊆ complete D 1) (hw : V ⊆ W) (hw' : W ⊆ span k V) :
    letI := stalkScalar X y
    span k (germs y W t) = span k (germs y V t) := by
  letI := stalkScalar X y
  let α := stalkInclusion X y
  let β : X.F →ₗ[k] X.F := LinearMap.mul k X.F t
  have hi : Function.Injective α := FaithfulSMul.algebraMap_injective _ _
  have he : α '' germs y V t = β '' V := by
    ext x
    constructor
    · rintro ⟨a,⟨s,hs,ha⟩,rfl⟩
      exact ⟨s,hs,ha.symm⟩
    · rintro ⟨s,hs,rfl⟩
      obtain ⟨a,ha⟩ := Pairing.section_germ hx ht (hv hs)
      exact ⟨a,⟨s,hs,ha⟩,ha⟩
  refine le_antisymm (span_le.mpr ?_) (span_mono ?_)
  · rintro a ⟨z,hz,ha⟩
    have hm : α a ∈ (span k V).map β := ⟨z,hw' hz,ha.symm⟩
    rw [map_span,← he] at hm
    change α a ∈ span k (α.toLinearMap '' germs y V t) at hm
    rw [← map_span] at hm
    obtain ⟨b,hb,h⟩ := hm
    exact hi h ▸ hb
  · exact fun a ⟨s,hs,ha⟩ => ⟨s,hw hs,ha⟩

private theorem restriction_dim (hx : IsNormal X.S) (he : Embedding H s)
    (ht : LocalEquation H y t) :
    letI := stalkScalar X y
    letI := residueScalar X y
    ∀ᶠ m : ℕ in atTop,
      span k (restrictions H m y (t^m)) =
      (((span k (germs y (Set.range s) t)).map (stalkResidue X y).toLinearMap)^m :
        Submodule k (X.S.residueField y)) := by
  letI := stalkScalar X y
  letI := residueScalar X y
  have hv : Set.range s ⊆ complete H 1 := by rintro _ ⟨i,rfl⟩; exact (he.2.1 i).2
  filter_upwards [eventually_products hx he] with m hm
  have he' : restrictions H m y (t^m) =
      (stalkResidue X y).toLinearMap '' germs y (complete H m) (t^m) := by
    ext z
    constructor
    · rintro ⟨u,hu,a,ha,rfl⟩
      exact ⟨a,⟨u,hu,by rw [ha,mul_comm]⟩,rfl⟩
    · rintro ⟨a,⟨u,hu,ha⟩,rfl⟩
      exact ⟨u,hu,a,by rw [ha,mul_comm],rfl⟩
  rw [he',← map_span,span_germs hx (power_equation ht m) (sections_pow hv m)
      (by rw [← nsmul_complete]; exact sections_pow hv m) hm,
    germs_pow hx ht hv,← Submodule.span_pow,Submodule.map_pow]

theorem degreeAt (hx : IsNormal X.S) (hd : topologicalKrullDim (closure ({y} : Set X.S)) = d)
    {h : ℕ} (hh : 0 < h) (he : Embedding (h • H) s) :
    ∃ v, DegreeAt H y d v := by
  have := X.locallyFiniteType
  letI := stalkScalar X y
  letI := residueScalar X y
  obtain ⟨i,hi⟩ := he.2.2.1 y
  let t := (s i)⁻¹
  have ht : LocalEquation (h • H) y t := by
    obtain ⟨hs,U,hU,h'⟩ := hi
    refine ⟨U,hU,inv_ne_zero hs,fun P hP => ?_⟩
    have ha := h' P hP
    rw [Nat.cast_one,one_mul] at ha
    rw [show t = (s i)⁻¹ from rfl,ord,Scheme.ord_inv,Int.cast_neg]
    exact eq_neg_of_add_eq_zero_right ha
  let α := stalkInclusion X y
  let ρ := stalkResidue X y
  let B := germs y (Set.range s) t
  have hi' : Function.Injective α := FaithfulSMul.algebraMap_injective _ _
  have hB : B.Finite :=
    Set.Finite.of_injOn (f := α) (t := Set.range (fun j => t * s j))
      (by rintro a ⟨_,⟨j,rfl⟩,ha⟩; exact ⟨j,ha.symm⟩)
      hi'.injOn (Set.finite_range _)
  have ht' : Algebra.trdeg k (X.S.residueField y) ≤ d := by
    rw [topologicalKrullDim_closure_singleton_eq_trdeg k X.S X.toSpec y] at hd
    exact (Cardinal.toENat_eq_natCast.mp (WithBot.coe_injective hd)).le
  obtain ⟨v,hv⟩ := subspace ((span k B).map ρ.toLinearMap) ((fg_span hB).map _) ht'
  refine ⟨v / (h:ℝ)^d,h,t,hh,he.1,?_,?_⟩
  · obtain ⟨U,hU,hne,h'⟩ := ht
    exact ⟨hne,U,hU,h'⟩
  rw [mul_div_cancel₀ _ (by positivity : (h:ℝ)^d ≠ 0)]
  apply Tendsto.congr' _ (show Tendsto _ atTop _ from hv)
  filter_upwards [restriction_dim hx he ht] with m hm
  have heq : complete H (m*h) = complete (h • H) m := by
    rw [← nsmul_complete,← nsmul_complete (h • H),mul_smul]
  unfold restrictions at *
  erw [heq,hm]
  rfl

end BCHM.Bounded.Moving
end
end

/-! Preservation of dimension and projectivity under extension to the diagonal field. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Moving
variable {k : Type u} [Field k] {X : Variety k} {K : Divisor X} {r : ℕ}
attribute [local instance] Variety.scalars

private theorem isField_spec (k : Type u) [Field k] :
    IsField Γ(Spec (CommRingCat.of k),⊤) := by
  let e := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  refine ⟨⟨0,1,fun he => zero_ne_one (by simpa using congrArg e he : (0:k) = 1)⟩,
    mul_comm,fun {a} ha => ⟨e.symm ((e a)⁻¹),e.injective ?_⟩⟩
  simp [ha]

private theorem affine_dim (X : Variety k) (U : X.S.Opens) (hU : IsAffineOpen U)
    (hne : (U : Set X.S).Nonempty) :
    topologicalKrullDim X.S = ringKrullDim Γ(X.S,U) := by
  have := X.locallyFiniteType
  rw [topologicalKrullDim_eq_of_isOpen k X.S X.toSpec _ U.isOpen hne]
  exact (IsHomeomorph.topologicalKrullDim_eq _
    hU.isoSpec.hom.homeomorph.isHomeomorph).trans (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)

private theorem pushout_dim {A B S T : CommRingCat.{u}} {f : A ⟶ S} {g : A ⟶ B}
    {i : S ⟶ T} {j : B ⟶ T} (h : IsPushout f g i j) (ha : IsField A) (hb : IsField B)
    (hf : f.hom.FiniteType) : ringKrullDim S = ringKrullDim T := by
  letI := ha.toField
  letI := hb.toField
  letI := f.hom.toAlgebra
  letI := g.hom.toAlgebra
  letI := i.hom.toAlgebra
  letI := j.hom.toAlgebra
  letI := (f ≫ i).hom.toAlgebra
  have : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w)
  have : Algebra.IsPushout A B S T :=
    (CommRingCat.isPushout_iff_isPushout (R := A) (S := S) (R' := B) (S' := T)).mp h.flip
  have : Algebra.FiniteType A S := hf
  exact Algebra.IsPushout.ringKrullDim_eq A B S T

theorem dimension (C : Diagonal K r) : topologicalKrullDim C.Y.S = topologicalKrullDim X.S := by
  have := X.locallyFiniteType
  obtain ⟨U,hu,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show C.π C.x ∈ (⊤ : X.S.Opens) from trivial)
  let V := C.π ⁻¹ᵁ U
  have h : V = C.π ⁻¹ᵁ U ⊓ C.Y.toSpec ⁻¹ᵁ ⊤ := by simp [V]
  have hv := IsAffineOpen.inf_preimage_of_isPullback C.base (isAffineOpen_top _) hu
    (by simp) (isAffineOpen_top _) (by simp) h
  have hp := isPushout_appLE_of_isPullback C.base (isAffineOpen_top _) hu
    (by simp) (isAffineOpen_top _) (by simp) h
  rw [affine_dim X U hu ⟨_,hx⟩,affine_dim C.Y V hv ⟨C.x,hx⟩]
  exact (pushout_dim hp (isField_spec k) (isField_spec X.F)
    (X.toSpec.finiteType_appLE (isAffineOpen_top _) hu _)).symm

theorem projective (C : Diagonal K r) (hp : IsHProjective X.toSpec) :
    IsHProjective C.Y.toSpec := by
  rw [← C.base.isoPullback_hom_snd]
  exact IsHProjective.comp_isClosedImmersion _
    (IsProjectiveMorphism.baseChange hp _)

end BCHM.Bounded.Moving
end
end

/-! Preservation of ampleness on the diagonal, by pulling back affine charts. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical
universe u
namespace BCHM.Bounded.Moving
open GrowthBound GraphChange
variable {k : Type u} [Field k] {X : Variety k} {K H : Divisor X} {r : ℕ}
attribute [local instance] Variety.scalars

theorem ample_scale (h : AbsoluteAmple H) (c : ℝ) (hc : 0 < c) : AbsoluteAmple (c • H) := by
  obtain ⟨Y,π,hi,hπ,n,a,A,hA,e⟩ := h
  refine ⟨Y,π,hi,hπ,n,fun i => c*a i,A,fun i => ⟨mul_pos hc (hA i).1,(hA i).2⟩,?_⟩
  simp only [e,Finset.smul_sum,mul_smul]

theorem ample_nsmul (h : AbsoluteAmple H) (c : ℕ) (hc : 0 < c) : AbsoluteAmple (c • H) := by
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact ample_scale h _ (Nat.cast_pos.mpr hc)

theorem ample_descent {m : ℕ} (hm : 0 < m) (h : AbsoluteAmple (m • H)) : AbsoluteAmple H := by
  simpa only [← Nat.cast_smul_eq_nsmul ℝ,← mul_smul,inv_mul_cancel₀
    (show (m:ℝ) ≠ 0 by positivity),one_smul] using ample_scale h (m:ℝ)⁻¹ (by positivity)

theorem ample_embedding (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (ha : AbsoluteAmple H) (hc : Cartier H) : ∀ᶠ m : ℕ in atTop,
      CanEmbed (complete (m • H) 1) (m • H) := by
  obtain ⟨n,J,s,he⟩ := Loss.embedding_of_ample hx hp ha
  have hfree := Generation.ample_shift hx ha (fun m => m • H - J)
    (fun m => Generation.cartier_sub (Generation.cartier_nat hc m) he.1) (J ⊔ -J)
    (fun m P => by
      simp only [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,Finsupp.sup_apply,
        Finsupp.neg_apply,← abs_eq_max_neg]
      rw [sub_right_comm,sub_self,zero_sub,abs_neg])
  filter_upwards [hfree] with m hm
  have e : J + (m • H - J) = m • H := add_sub_cancel _ _
  have h' : Cartier (J + (m • H - J)) := by rw [e]; exact Generation.cartier_nat hc _
  have h'' := ProductChart.product hx he h' (complete (J + (m • H - J)) 1)
    Set.Subset.rfl hm (fun i t ht => multiply (he.2.1 i).2 ht)
  rwa [e] at h''

theorem generic_x (C : Diagonal K r) : C.π C.x = genericPoint X.S := by
  obtain ⟨z,hz⟩ := C.image
  rw [← hz,← Scheme.Hom.comp_apply,C.generic]
  exact (congrArg _ (Subsingleton.elim (α := PrimeSpectrum X.F)
    z (IsLocalRing.closedPoint X.F))).trans Scheme.fromSpecStalk_closedPoint

theorem pull_chart (C : Diagonal K r) (τ : X.F →+* C.Y.F)
    (hτ : C.Y.S.fromSpecStalk (genericPoint C.Y.S) ≫ C.π =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    {D : Divisor C.Y} 
    (h : ∀ y : C.Y.S, ∃ w : X.F, LocalEquation H (C.π y) w ∧ LocalEquation D y (τ w))
    {s : X.F} {U : X.S.Opens} (hs : BB.Chart H s U) :
    BB.Chart D (τ s) (C.π ⁻¹ᵁ U) := by
  have hs' : τ s ≠ 0 := (map_ne_zero_iff _ τ.injective).mpr hs.1
  have germ (y : C.Y.S) (w : X.F) (hw : LocalEquation H (C.π y) w) :
      ∃ u : X.S.presheaf.stalk (C.π y),
        algebraMap _ X.S.functionField u = w*s ∧
        algebraMap _ C.Y.S.functionField (C.π.stalkMap y u) = τ w * τ s := by
    obtain ⟨u,hu⟩ := Pairing.section_germ (normal C) hw hs.2.1
    exact ⟨u,hu,by rw [Session1.compatible_stalk hτ,hu,map_mul]⟩
  refine ⟨hs',(unroundedSectionTest _ _ _ _ hs').mpr (fun Q _ => ?_),?_,fun y => ?_⟩
  · obtain ⟨w,hw',W,hW,hw'',hW'⟩ := h Q.val
    obtain ⟨u,_,hu⟩ := germ _ _ hw'
    rw [Nat.cast_one,one_mul,hW' Q hW,add_comm,ord,ord,← Int.cast_add,
      ← Scheme.ord_mul hw'' hs',← hu]
    have hu' : C.π.stalkMap Q.val u ≠ 0 := fun he => (mul_ne_zero hw'' hs') (by rw [← hu,he,map_zero])
    exact_mod_cast Scheme.ord_algebraMap_nonneg (X := C.Y.S) (x := Q.val) hu'
  · exact IsAffineOpen.inf_preimage_of_isPullback C.base (isAffineOpen_top _) hs.2.2.1
      (by simp) (isAffineOpen_top _) (by simp) (by simp)
  · change C.π y ∈ U ↔ _
    rw [hs.2.2.2]
    obtain ⟨w,hw',hw''⟩ := h y
    constructor
    · intro hg
      obtain ⟨u,hu,h'⟩ := Loss.gen_unit (normal C) hw' hg
      exact Pairing.unit_generates hw'' _ (hu.map (C.π.stalkMap y).hom)
        (by rw [Session1.compatible_stalk hτ,h',map_mul])
    intro hg
    obtain ⟨u,hu,hu'⟩ := germ _ _ hw'
    obtain ⟨v,hv,hv'⟩ := Loss.gen_unit C.normal hw'' hg
    have e : C.π.stalkMap y u = v :=
      FaithfulSMul.algebraMap_injective _ C.Y.S.functionField (hu'.trans hv'.symm)
    exact Pairing.unit_generates hw' u
      (isUnit_of_map_unit (C.π.stalkMap y).hom u (e.symm ▸ hv)) hu


theorem diagonal_ample (C : Diagonal K r) (hr : 0 < r)
    (hp : IsHProjective X.toSpec) (ha : AbsoluteAmple (-K)) : AbsoluteAmple C.L := by
  obtain ⟨n,hn,hc,hc',h⟩ := C.pull
  have hD := ample_nsmul (ample_nsmul ha r hr) n hn
  obtain ⟨m,hm,l,s,hs,_⟩ := ((eventually_gt_atTop 0).and
    (ample_embedding (normal C) hp hD hc')).exists
  obtain ⟨α,hα⟩ := from_generic (C.Y.S.fromSpecStalk C.x ≫ C.π) (by
    erw [Scheme.Hom.comp_apply,Scheme.fromSpecStalk_closedPoint,generic_x])
  let τ := (algebraMap (C.Y.S.presheaf.stalk C.x) C.Y.S.functionField).comp α
  have hτ := fields C C.x α hα.symm
  have hloc (y : C.Y.S) : ∃ w : X.F, LocalEquation (m • n • r • (-K)) (C.π y) w ∧
      LocalEquation (m • n • C.L) y (τ w) := by
    obtain ⟨U,t,hU,ht,h'⟩ := hc' (C.π y)
    have ht' : LocalEquation (n • r • (-K)) (C.π y) t := ⟨U,hU,ht,h'⟩
    refine ⟨t^m,Loss.power_equation ht' m,?_⟩
    rw [map_pow]
    apply Loss.power_equation
    refine ⟨C.π ⁻¹ᵁ U,hU,(map_ne_zero_iff _ τ.injective).mpr ht,fun Q hQ => ?_⟩
    exact pull_eq C τ hτ n Q t ⟨U,hQ,ht,h'⟩ (h Q)
  have he : BB.WithAffinePower (n • C.L) := by
    refine ⟨m,hm,Generation.cartier_nat hc m,fun y => ?_⟩
    obtain ⟨i,hi⟩ := hs.2.2.1 (C.π y)
    obtain ⟨U,_,hu,hg,_⟩ := hs.2.2.2 i
    exact ⟨τ (s i),C.π ⁻¹ᵁ U,(hg _).mpr hi,
      pull_chart C τ hτ hloc ⟨(hs.2.1 i).1,(hs.2.1 i).2,hu,hg⟩⟩
  have hpr := projective C hp
  obtain ⟨a,ha',he',b,v,hv⟩ := BB.veryAmplePower C.normal hpr he
  exact ample_descent hn (ample_descent ha' (ample hpr (show Embedding _ v from ⟨he',hv⟩)))

end BCHM.Bounded.Moving
end
end

/-! The diagonal rational point is regular. The differences of a separating
tuple of length d generate its maximal ideal by Nakayama's lemma. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Bounded.Moving
open GrowthBound GraphChange
variable {k : Type u} [Field k] {X : Variety k} {K : Divisor X} {p d r : ℕ}
attribute [local instance] Variety.scalars

theorem rational (C : Diagonal K r) : IsIso
    ((Scheme.ΓSpecIso (.of X.F)).inv ≫ C.Y.toSpec.appTop ≫ C.Y.S.Γevaluation C.x) := by
  obtain ⟨z,hz⟩ := C.image
  rw [← hz]
  let f := (Scheme.ΓSpecIso (.of X.F)).inv ≫ C.Y.toSpec.appTop ≫ C.Y.S.Γevaluation (C.σ z)
  let g := C.σ.residueFieldMap z
  have h : IsIso (f ≫ g) := by
    unfold f g
    rw [Category.assoc,Category.assoc,Scheme.Γevaluation_naturality,← Category.assoc
      C.Y.toSpec.appTop,← Scheme.Hom.comp_appTop,C.sectionMap]
    simp
    infer_instance
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨f.hom.injective,fun y => ?_⟩
  obtain ⟨x,hx⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp h).2 (g y)
  exact ⟨x,g.hom.injective hx⟩

theorem closed (C : Diagonal K r) : IsClosed ({C.x} : Set C.Y.S) := by
  have : Subsingleton (Spec (.of X.F)) := inferInstanceAs (Subsingleton (PrimeSpectrum X.F))
  have := isClosedImmersion_of_comp_eq_id _ _ C.sectionMap
  suffices e : Set.range C.σ = ({C.x} : Set C.Y.S) from e ▸ C.σ.isClosedEmbedding.isClosed_range
  exact Set.ext fun y => ⟨fun hy => Set.mem_singleton_iff.mpr
    (Set.subsingleton_range C.σ hy C.image),fun h => (Set.mem_singleton_iff.mp h).symm ▸ C.image⟩

private theorem frobenius_span [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hd : topologicalKrullDim X.S = d) : ∃ t : Fin d → X.F, BB.PowerCoordinates t p := by
  have := X.locallyFiniteType
  obtain ⟨z,_,hs,hc⟩ := Operator.closed_regular (X := X) (genericPoint X.S)
    (inferInstanceAs (IsRegularLocalRing X.F))
  obtain ⟨w,hw⟩ := BB.coordinatesAtClosed hp hd z hs hc 1 one_pos
  rw [pow_one] at hw
  exact ⟨_,BB.genericCoordinates (X := X) hp.pos hw⟩

private theorem span_kernel {F A : Type u} [Field F] [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [CharP F p] (hp : p.Prime) (t : Fin d → F)
    (ht : BB.PowerCoordinates t p) (α β : F →+* A) (ρ : A →+* F)
    (hα : ∀ s, ρ (α s) = s) (hβ : ∀ s, ρ (β s) = s)
    (h : ∀ (J : Ideal A), let q := Ideal.Quotient.mk J
         q.comp α = q.comp β → q = (q.comp β).comp ρ) :
    Ideal.span (Set.range fun i => α (t i) - β (t i)) = maximalIdeal A := by
  have : CharP A p := CharP.of_ringHom_of_ne_zero α p hp.ne_zero
  have : Fact p.Prime := ⟨hp⟩
  let m := RingHom.ker ρ
  let I := Ideal.span (Set.range fun i => α (t i) - β (t i))
  let J := I ⊔ m*m
  let q := Ideal.Quotient.mk J
  have he (i) : q (α (t i)) = q (β (t i)) :=
    Ideal.Quotient.eq.mpr (Submodule.mem_sup_left (Ideal.subset_span (Set.mem_range_self i)))
  have hq (a : F) : q (α a) ^ p = q (β a) ^ p := by
    rw [← map_pow q,← map_pow q]
    apply Ideal.Quotient.eq.mpr
    rw [← sub_pow_char]
    apply Submodule.mem_sup_right
    rw [← sq]
    exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (show α a - β a ∈ m by
      rw [RingHom.mem_ker,map_sub,hα,hβ,sub_self]) _)
  have hq' : q.comp α = q.comp β := by
    apply RingHom.ext
    intro a
    obtain ⟨c,hc⟩ := ht a
    rw [hc]
    simp only [RingHom.comp_apply,map_sum,map_prod,map_mul,map_pow,hq,he]
  have eq := h J hq'
  have hm : m = maximalIdeal A := eq_maximalIdeal
    (RingHom.ker_isMaximal_of_surjective ρ (fun y => ⟨α y,hα y⟩))
  rw [← hm]
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    exact RingHom.mem_ker.mpr (by rw [map_sub,hα,hβ,sub_self])
  · apply Submodule.le_of_le_smul_of_le_jacobson (I := m) (IsNoetherian.noetherian _)
      (by rw [ringJacobson_eq_maximalIdeal,hm])
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem (I := J) |>.mp
    exact (DFunLike.congr_fun eq a).trans (by rw [RingHom.comp_apply,RingHom.mem_ker.mp ha,map_zero])

theorem parameters [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hd : topologicalKrullDim X.S = d) (C : Diagonal K r) :
    let R := C.Y.S.presheaf.stalk C.x
    letI := stalkScalar C.Y C.x
    let β := algebraMap X.F R
    ∃ (t : Fin d → X.F) (α : X.F →+* R) (ρ : R →+* X.F), BB.PowerCoordinates t p ∧
      C.Y.S.fromSpecStalk C.x ≫ C.π = Spec.map (CommRingCat.ofHom α) ≫
        X.S.fromSpecStalk (genericPoint X.S) ∧
      (∀ s, ρ (α s) = s) ∧ (∀ s, ρ (β s) = s) ∧
      Ideal.span (Set.range fun i => α (t i) - β (t i)) = maximalIdeal R := by
  obtain ⟨t,ht⟩ := frobenius_span hp hd
  let R := C.Y.S.presheaf.stalk C.x
  let j := C.Y.S.fromSpecStalk C.x
  letI := stalkScalar C.Y C.x
  let β := algebraMap X.F R
  have hβ : j ≫ C.Y.toSpec = Spec.map (CommRingCat.ofHom β) := scalar_map C.Y C.x
  obtain ⟨α,hα⟩ := from_generic (j ≫ C.π) (by
    unfold j; erw [Scheme.Hom.comp_apply,Scheme.fromSpecStalk_closedPoint,generic_x])
  obtain ⟨ρ,hρ⟩ := from_local C.σ C.x (by
    obtain ⟨z,hz⟩ := C.image
    exact (congrArg C.σ (Subsingleton.elim (α := PrimeSpectrum X.F) _ z)).trans hz)
  have h₁ : ∀ s, ρ.hom (α s) = s := by
    have e : CommRingCat.ofHom α ≫ ρ = 𝟙 _ := by
      apply Spec.map_injective
      apply (cancel_mono (X.S.fromSpecStalk (genericPoint X.S))).mp
      rw [Spec.map_comp,Category.assoc,hα,← Category.assoc,hρ,C.generic,Spec.map_id,Category.id_comp]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e)
  have h₂ : ∀ s, ρ.hom (β s) = s := by
    have e : CommRingCat.ofHom β ≫ ρ = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp,← hβ,← Category.assoc,hρ,C.sectionMap,Spec.map_id]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e)
  have : CharP X.F p := charP_of_injective_algebraMap (algebraMap k X.F).injective _
  have he : Ideal.span (Set.range fun i => α (t i) - β (t i)) = maximalIdeal R := by
    refine span_kernel hp t ht α β ρ.hom h₁ h₂ ?_
    intro J q e
    have hq : CommRingCat.ofHom q = ρ ≫ CommRingCat.ofHom β ≫ CommRingCat.ofHom q := by
      apply Spec.map_injective
      apply (cancel_mono j).mp
      rw [Spec.map_comp,Spec.map_comp,Category.assoc,hρ]
      apply C.base.hom_ext
      · rw [Category.assoc,← hα,Category.assoc,C.generic,← Category.assoc,← Spec.map_comp]
        change Spec.map (CommRingCat.ofHom (q.comp α)) ≫ _ = _
        rw [e]
        exact congrArg (· ≫ X.S.fromSpecStalk (genericPoint X.S))
          (Spec.map_comp (CommRingCat.ofHom β) (CommRingCat.ofHom q))
      · rw [Category.assoc,hβ,Category.assoc,C.sectionMap,Category.comp_id]
    exact congrArg CommRingCat.Hom.hom hq
  exact ⟨t,α,ρ.hom,ht,hα.symm,h₁,h₂,he⟩

theorem regular [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hd : topologicalKrullDim X.S = d) (C : Diagonal K r) :
    IsRegularLocalRing (C.Y.S.presheaf.stalk C.x) := by
  let R := C.Y.S.presheaf.stalk C.x
  letI := stalkScalar C.Y C.x
  let β := algebraMap X.F R
  obtain ⟨t,α,_,_,_,_,_,he⟩ := parameters hp hd C
  have hd' := (Loss.codimension (dimension C |>.trans hd) (y := C.x) (f := 0)
    (by rw [(closed C).closure_eq]; exact topologicalKrullDim_eq_zero_of_subsingleton)).2
  rw [Nat.sub_zero] at hd'
  have hle : (maximalIdeal R).spanFinrank ≤ d := by
    rw [← he]
    apply (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans
    simpa using (Set.ncard_image_le (f := fun i => α (t i) - β (t i)) (Set.finite_univ))
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [hd']
  exact_mod_cast hle

end BCHM.Bounded.Moving
end
end
