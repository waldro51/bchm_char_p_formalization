module

public import BCHM.Session1.BoundedSeparation
public import BCHM.Session1.BoundedApproximation
import BCHM.Session1.BoundedAmple
import BCHM.Session3.Frames
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import BCHM.Session1.BoundedMoving
import Mathlib.Analysis.SpecificLimits.Basic
public import BCHM.Session1.BoundedLoss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import BCHM.Session1.BoundedOperator
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Localization of the two function fields at the diagonal. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical TensorProduct
universe u
namespace BCHM.Bounded.Separation
open GraphChange GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {K : Divisor X} {p d r : ℕ}
attribute [local instance] Variety.scalars

theorem at_point [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hd : topologicalKrullDim X.S = d) (C : Diagonal K r) :
    let R := C.Y.S.presheaf.stalk C.x
    letI := stalkScalar C.Y C.x
    let β := algebraMap X.F R
    ∃ (t : Fin d → X.F) (α : X.F →+* R) (f : tensor k X.F X.F →+* R),
      BB.PowerCoordinates t p ∧
      C.Y.S.fromSpecStalk C.x ≫ C.π = Spec.map (CommRingCat.ofHom α) ≫
        X.S.fromSpecStalk (genericPoint X.S) ∧
      Function.Injective f ∧ f.Flat ∧
      (∀ x y, f (x ⊗ₜ[k] y) = β x * α y) ∧
      (ker (ident k X.F)).map f = maximalIdeal R := by
  let R := C.Y.S.presheaf.stalk C.x
  letI := stalkScalar C.Y C.x
  let β := algebraMap X.F R
  have hβ := scalar_map C.Y C.x
  obtain ⟨t,α,ρ,ht,hα,h₁,h₂,he⟩ := Moving.parameters hp hd C
  have h : CommRingCat.ofHom (algebraMap k X.F) ≫ CommRingCat.ofHom α =
        CommRingCat.ofHom (algebraMap k X.F) ≫ CommRingCat.ofHom β := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_comp,← generic_map X,← Category.assoc,← hα,
      Category.assoc,C.base.w,← Category.assoc,hβ,generic_map]
  obtain ⟨f,hf,hf'⟩ := ambient C C.x α β hα hβ
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h))
  let T := X.F ⊗[k] X.F
  let i := (Algebra.TensorProduct.includeRight : X.F →ₐ[k] T).toRingHom
  let j := algebraMap X.F T
  let e := Algebra.TensorProduct.comm k X.F X.F
  have hi : f.comp i = α := by ext a; simp [i,hf']
  have hj : f.comp j = β := by ext a; simp [j,T,hf']
  have hflat : f.Flat := flat_over_tensor C C.x f i j e.toRingEquiv.toRingHom
    (fun x y => by simp [i,j,e,T,Algebra.TensorProduct.tmul_mul_tmul])
    (fun a => ⟨e.symm a,1,by simp,by simp⟩) (by rw [hi]; exact hα) (by rw [hj]; exact hβ)
  refine ⟨t,α,f,ht,hα,hf,hflat,hf',?_⟩
  have hr : RingHom.ker ρ = maximalIdeal R := eq_maximalIdeal
    (RingHom.ker_isMaximal_of_surjective ρ (fun y => ⟨α y,h₁ y⟩))
  have hd' (a : X.F) : f (delta (ident k X.F) a) = α a - β a := by
    change f ((1:X.F) ⊗ₜ[k] a - a ⊗ₜ[k] (1:X.F)) = _
    rw [map_sub,hf',hf',map_one,map_one,one_mul,mul_one]
  refine le_antisymm ?_ ?_
  · rw [← hr]
    refine Ideal.map_le_iff_le_comap.mpr (near _ _ ?_)
    intro a
    rw [Ideal.mem_comap,hd',RingHom.mem_ker,map_sub,h₁,h₂,sub_self]
  · rw [← he]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change α (t i) - β (t i) ∈ _
    rw [← hd']
    exact Ideal.mem_map_of_mem _ (delta_mem _ _)

end BCHM.Bounded.Separation
end
end

/-! An isolated base point gives a primary ideal in the ambient tensor product,
modulo every power of the graph ideal. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical TensorProduct
universe u
namespace BCHM.Bounded.Separation
open GraphChange GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {K : Divisor X} {p d r j : ℕ}
attribute [local instance] Variety.scalars

theorem point_primary [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hd : topologicalKrullDim X.S = d) (C : Diagonal K r)
    (h : componentAt (stableBase C.L C.x j) C.x C.x) (w : X.F) (hw : w ≠ 0) :
    ∃ (t : Fin d → X.F) (m c : ℕ) (Z : Set (tensor k X.F X.F)),
      BB.PowerCoordinates t p ∧ 0 < m ∧
      (∀ z ∈ Z, z ∈ filt X.F (-K) r w m ∧ z ∈ ker (ident k X.F) ^ (m*j)) ∧
      ∀ l : ℕ, ker (ident k X.F) ^ c ≤ ker (ident k X.F) ^ l ⊔ Ideal.span Z := by
  obtain ⟨n,hn,hc,_⟩ := C.pull
  obtain ⟨m,hm,hstab⟩ := stable C.L C.x j hn hc
  rw [(hstab m hm (dvd_refl _)).2] at h
  let V := jets C.L C.x j m
  let S := Loss.germs C.x V 1
  have hg := genericFrame C C.x (Moving.generic_x C) m
  obtain ⟨c,hc⟩ := Loss.primary C.normal hg V (fun _ h => h.1) h
  let R := C.Y.S.presheaf.stalk C.x
  letI := stalkScalar C.Y C.x
  let β := algebraMap X.F R
  let ι := algebraMap R C.Y.S.functionField
  obtain ⟨t,α,f,ht,hα,hi,hf,hf',hker⟩ := at_point hp hd C
  let τ := ι.comp α
  have hι : Function.Injective ι := FaithfulSMul.algebraMap_injective _ _
  have hpure (a b) : (ι.comp f) (a ⊗ₜ[k] b) = algebraMap X.F C.Y.F a * τ b := by
    rw [RingHom.comp_apply,hf',map_mul]
    exact congrArg (· * τ b) ((stalkInclusion C.Y C.x).commutes a)
  have hmem : S ⊆ f '' (sp k X.F (complete (-K) (m*r)) : Set _) := by
    rintro z ⟨s,hs,he⟩
    rw [one_mul] at he
    by_cases hs₀ : s = 0
    · exact ⟨0,Submodule.zero_mem _,hι (by rw [map_zero,map_zero,he,hs₀])⟩
    obtain ⟨A,b,hb,hs'⟩ := full_sections C τ (fields C C.x α hα) (ι.comp f)
      hpure (hι.comp hi) m s hs.1 hs₀
    refine ⟨∑ a ∈ A,a ⊗ₜ[k] b a,Submodule.sum_mem _ (fun i hi => sp_left (hb _ hi) _),?_⟩
    apply hι
    change (ι.comp f) _ = _
    rw [map_sum,he,hs']
    exact Finset.sum_congr rfl fun i _ => hpure _ _
  have horder : S ⊆ (maximalIdeal R ^ (m*j) : Ideal R) := by
    rintro z ⟨s,hs,he⟩
    exact Loss.vanishing C.normal hg hs.2 z he
  obtain ⟨U,hU,hc⟩ := descending_system (ident k X.F) f hf hker
    (sp k X.F (complete (-K) (m*r))).toAddSubgroup _ _ S hmem horder hc
  let a := right k X.F (w^m)⁻¹
  let Z := (fun v => v*a) '' U
  refine ⟨t,m,c,Z,ht,hm,?_,fun l => (hc l).trans (sup_le_sup_left ?_ _)⟩
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨sp_mul (Z := {(w^m)⁻¹}) ?_ (hU _ hv).1 (sp_right rfl),
      Ideal.mul_mem_right _ _ (hU _ hv).2⟩
    intro x hx y hy
    rw [Set.mem_singleton_iff.mp hy]
    change x * (w^m)⁻¹ * w^m ∈ complete (-K) (m*r)
    rwa [mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hw),mul_one]
  · refine Ideal.span_le.mpr fun v hv => ?_
    have hz := (Ideal.span Z).mul_mem_right (right k X.F (w^m))
      (Ideal.subset_span (show v*a ∈ Z from ⟨v,hv,rfl⟩))
    unfold a at hz
    rwa [mul_assoc,← map_mul,inv_mul_cancel₀ (pow_ne_zero _ hw),map_one,mul_one] at hz

end BCHM.Bounded.Separation
end
end

/-! A primary point would separate growing jets at both generic points. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Filter
open scoped Classical TensorProduct
universe u
namespace BCHM.Bounded.Separation
open GraphChange GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {K : Divisor X} {p d r j : ℕ}
attribute [local instance] Variety.scalars

theorem large_jets [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hd : topologicalKrullDim X.S = d) (hd' : 0 < d) (hj : 2*d+1 < j) (C : Diagonal K r)
    (h : componentAt (stableBase C.L C.x j) C.x C.x)
    (hr : FirstDegree K r) (hr' : 1 < r)
    (hsec : ∀ᶠ j : ℕ in atTop, ∃ f ∈ complete (-K) j, f ≠ 0) :
    ∃ t : Fin d → X.F, BB.PowerCoordinates t p ∧
      ∀ᶠ q : ℕ in atTop, let W := complete (-K) (q*r-1)
        (∀ z, ∃ w ∈ sp k X.F W, z-w ∈ ker (ident k X.F)^(d*(q-1)+1+q)) ∧
        (∀ (E : Type u) [Field E] [Algebra k E] [IsAlgClosed E] (a b : X.F →ₐ[k] E),
          a ≠ b → ∀ u v, ∃ w ∈ sp k E W,
            u-w ∈ ker a ^ (d*(q-1)+1) ∧ v-w ∈ ker b ^ (d*(q-1)+1)) := by
  obtain ⟨w,hw,hw'⟩ : ∃ w ∈ complete (-K) r, w ≠ 0 := by
    by_contra! hx
    have he : ratios (complete (-K) r) ⊆ ratios (complete (-K) 1) := by
      rintro _ ⟨_,_,y,hy,hy',_⟩
      exact (hy' (hx y hy)).elim
    exact hr'.not_ge (hr.2 ⟨one_pos,
      top_unique (hr.1.2 ▸ IntermediateField.adjoin.mono k _ _ he)⟩)
  obtain ⟨t,m,c,S,ht,hm,hs,hc⟩ := point_primary hp hd C h w hw'
  obtain ⟨g,hg⟩ := finiteRationalGenerators X
  let V := filt X.F (-K) r w
  let I := ker (ident k X.F)
  have hrat := ratios_scaled hr.1.2 hw'
  have hprod : ∀ i l, ∀ x ∈ V i, ∀ y ∈ V l, x*y ∈ V (i+l) := by
    intro i l x hx y hy
    exact sp_mul (fun a ha b hb => scaled_mul ha hb) hx hy
  have hmono := increasing X.F hw
  obtain ⟨b,hb⟩ := cover (ident k X.F) hrat hmono
    (fun c => by
      have he := sp_left (k := k) (one_scaled hw 0) c
      exact he) hprod (fun _ hx => ⟨1,sp_right hx⟩) (ker_fg _ g hg) c
  have hjets := iterate hmono hprod hs hc hb
  obtain ⟨N,hN⟩ := eventually_atTop.1 hsec
  refine ⟨t,ht,?_⟩
  filter_upwards [budget d j m b N r hd' hj hm hr.1.1] with q hq
  obtain ⟨n,l,a,hl,ha,h₁,h₂,h₃,h₄⟩ := hq
  let M := b+n*m
  let L := b+(2*n)*m
  let W := complete (-K) (q*r-1)
  constructor
  · obtain ⟨s,hs,hs'⟩ := hN a ha
    refine remove_frame (W := scaled (-K) r w L) _ (w^L*s)
      (mul_ne_zero (pow_ne_zero _ hw') hs') ?_ ?_
    · intro z hz
      rw [← mul_assoc,← h₂]
      exact cmul hz hs
    intro z
    obtain ⟨v,hv,hv'⟩ := hjets (2*n) z
    exact ⟨v,hv,Ideal.pow_le_pow_right h₄ hv'⟩
  intro E _ _ _ φ ψ hne
  obtain ⟨s,hs,hs'⟩ := hN l hl
  refine remove_frame_two (W := scaled (-K) r w (2*M+1)) _ _ (w^(2*M+1)*s)
    (mul_ne_zero (pow_ne_zero _ hw') hs') ?_ ?_
  · intro z hz
    rw [← mul_assoc,← h₁]
    exact cmul hz hs
  let U := filt E (-K) r w
  have he (θ : X.F →ₐ[k] E) :
      ∀ z, ∃ v ∈ U M, z-v ∈ ker θ ^ (d*(q-1)+1) := by
    apply transfer (W := scaled (-K) r w M) θ
    intro z
    obtain ⟨v,hv,hv'⟩ := hjets n z
    exact ⟨v,hv,Ideal.pow_le_pow_right h₃ hv'⟩
  refine paired hne hrat (U 1) (U (2*M+1))
    (fun c => sp_left (k := k) (one_scaled hw 1) c) (fun _ hx => sp_right hx)
    (U M) (by change (1:tensor k E X.F) ∈ sp k E (scaled (-K) r w 1); simpa using (sp_right (k := k) (E := E) (one_scaled hw 1)))
    ?_ (he φ) (he ψ)
  intro z hz x hx y hy
  rw [show 2*M+1=1+M+M by omega]
  exact sp_mul (fun _ h₁ _ h₂ => scaled_mul h₁ h₂)
    (sp_mul (fun _ h₁ _ h₂ => scaled_mul h₁ h₂) hz hx) hy

end BCHM.Bounded.Separation
end
end

/-! Choosing a largest component through a prescribed point. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Separation
variable {k : Type u} [Field k] {X : Variety k} {d : ℕ} {Z : Set X.S} {x : X.S}
attribute [local instance] Variety.scalars

theorem cldim (hd : topologicalKrullDim X.S = d) (y : X.S) :
    ∃ f : ℕ, topologicalKrullDim (closure ({y} : Set X.S)) = f := by
  have := X.locallyFiniteType
  obtain ⟨n,hn⟩ : ∃ n : ℕ∞, topologicalKrullDim (closure ({y} : Set X.S)) = ↑n :=
    ⟨_,topologicalKrullDim_closure_singleton_eq_trdeg k X.S X.toSpec y⟩
  have hle := (topologicalKrullDim_subspace_le _ (closure ({y} : Set X.S))).trans hd.le
  rw [hn] at hle
  have hn' : n ≠ ⊤ := ne_of_lt ((WithBot.coe_le_coe.mp hle).trans_lt (ENat.coe_lt_top d))
  obtain ⟨f,hf⟩ := ENat.ne_top_iff_exists.mp hn'
  exact ⟨f,by rw [hn,← hf]; rfl⟩

theorem strict (hd : topologicalKrullDim X.S = d) {x y : X.S} {i j : ℕ}
    (hx : topologicalKrullDim (closure ({x} : Set X.S)) = i)
    (hy : topologicalKrullDim (closure ({y} : Set X.S)) = j)
    (h : x < y) : i < j := by
  obtain ⟨hi,hx'⟩ := Loss.codimension hd hx
  obtain ⟨hj,hy'⟩ := Loss.codimension hd hy
  rw [ringKrullDim_stalk_eq_coheight] at hx' hy'
  have hc := Order.coheight_add_one_le h
  rw [WithBot.coe_injective hx',WithBot.coe_injective hy',← Nat.cast_one (R := ℕ∞),
    ← Nat.cast_add,ENat.natCast_le_natCast] at hc
  omega

private theorem less {x y : X.S} (h : y ⤳ x) (hn : x ≠ y) : x < y :=
  lt_of_le_not_ge (Scheme.le_iff_specializes.mpr h)
    (fun h' => hn (((Scheme.le_iff_specializes.mp h').antisymm h).eq))

theorem maximal (hd : topologicalKrullDim X.S = d)
    (hl : closure ({x} : Set X.S) ⊆ Z) (hp : genericPoint X.S ∉ Z)
    (hne : ¬ componentAt Z x x) :
    ∃ (y : X.S) (f : ℕ), 0 < f ∧ f < d ∧ maximalThrough Z x y f := by
  let P (f : ℕ) := ∃ y, x ∈ closure ({y} : Set X.S) ∧ closure ({y} : Set X.S) ⊆ Z ∧
    topologicalKrullDim (closure ({y} : Set X.S)) = f
  obtain ⟨i,hi⟩ := cldim hd x
  let f := Nat.findGreatest P d
  obtain ⟨y,hxy,hy,hf⟩ : P f := Nat.findGreatest_spec (Loss.codimension hd hi).1
    (show P i from ⟨x,subset_closure rfl,hl,hi⟩)
  have hmax (z) (hxz : x ∈ closure ({z} : Set X.S)) (hz : closure ({z} : Set X.S) ⊆ Z)
      (j : ℕ) (hj : topologicalKrullDim (closure ({z} : Set X.S)) = j) : j ≤ f :=
    Nat.le_findGreatest (Loss.codimension hd hj).1 (show P j from ⟨z,hxz,hz,hj⟩)
  have hc : componentAt Z x y := by
    refine ⟨hxy,hy,fun z hzy hz => ?_⟩
    obtain ⟨j,hj⟩ := cldim hd z
    by_contra h
    have hlt : y < z := less (specializes_iff_mem_closure.mpr (hzy (subset_closure rfl))) h
    exact (strict hd hf hj hlt).not_ge (hmax z (hzy hxy) hz j hj)
  refine ⟨y,f,?_,?_,hc,hf,fun z hz => ?_⟩
  · have hne' : x ≠ y := fun e => hne (e.symm ▸ hc)
    exact Nat.zero_lt_of_lt (strict hd hi hf (less (specializes_iff_mem_closure.mpr hxy) hne'))
  · have hg : y ≠ genericPoint X.S := fun e => hp (hy (e ▸ subset_closure rfl))
    have hge : topologicalKrullDim (closure ({genericPoint X.S} : Set X.S)) = d := by
      rw [(genericPoint_spec X.S).def]
      exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph).trans hd
    exact strict hd hf hge (less (genericPoint_specializes _) hg)
  · obtain ⟨j,hj⟩ := cldim hd z
    rw [hj]; exact_mod_cast hmax z hz.1 hz.2.1 j hj

end BCHM.Bounded.Separation
end
end

/-! Properness and nonemptiness of the jet base. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.Bounded.Separation
open Loss GrowthBound Moving Module Submodule
variable {k : Type u} [Field k] {X : Variety k} {L : Divisor X} {x : X.S} {d j : ℕ} {v : ℝ}
attribute [local instance] Variety.scalars

theorem generically (m : ℕ) (s : X.F) (hs : s ≠ 0) :
    GeneratesAt L m s (genericPoint X.S) := by
  obtain ⟨D,hD,_⟩ := principalExists s hs
  let Z := support (D + m • L)
  have hZ : IsClosed Z := isClosed_biUnion_finset fun _ _ => isClosed_closure
  have hg : genericPoint X.S ∉ Z := by
    intro h
    obtain ⟨P,_,hP⟩ := Set.mem_iUnion₂.mp h
    have he : P.val = genericPoint X.S :=
      ((specializes_iff_mem_closure.mpr hP).antisymm (genericPoint_specializes _)).eq
    have ho := P.property
    have hf : Order.coheight (genericPoint X.S) = 0 := Order.coheight_top _
    rw [he,hf] at ho
    exact zero_ne_one ho
  refine ⟨hs, ⟨Zᶜ,hZ.isOpen_compl⟩, hg, fun Q hQ => ?_⟩
  by_contra h
  have hm : Q ∈ (D + m • L).support := Finsupp.mem_support_iff.mpr
    (by simpa only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,hD.2] using h)
  exact (show Q.val ∉ Z from hQ)
    (Set.mem_iUnion₂.mpr ⟨Q,hm,subset_closure (Set.mem_singleton Q.val)⟩)

theorem based (hn : IsNormal X.S) (L : Divisor X) (x : X.S) (hj : 0 < j) :
    x ∈ stableBase L x j := by
  intro m hm hc s hs hg
  obtain ⟨U,t,hU,ht,h⟩ := hc x
  have he : LocalEquation (m • L) x t := ⟨U,hU,ht,h⟩
  obtain ⟨z,hz,hz'⟩ := gen_unit hn he (gen_nat.mpr hg)
  exact notMem_maximalIdeal.mpr hz ((Ideal.pow_le_self (Nat.mul_pos hm hj).ne')
    (vanishing hn he hs.2 z hz'))

theorem proper [Infinite k] (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = d) (hd' : 0 < d)
    (hc : IsClosed ({x} : Set X.S)) (hs : IsRegularLocalRing (X.S.presheaf.stalk x))
    (hr : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x))
    (hL : QCartier L) (ha : AbsoluteAmple L) (hv : Volume L d v) (hj : (j:ℝ)^d < v) :
    genericPoint X.S ∉ stableBase L x j := by
  intro hbase
  obtain ⟨h,hh,hh'⟩ := hL
  obtain ⟨a,n,s,he,_⟩ := (ample_embedding hn hp (ample_nsmul ha h hh) hh').exists
  let R := X.S.presheaf.stalk x
  letI := stalkScalar X x
  have hdim := (codimension hd (y := x) (f := 0)
    (by rw [hc.closure_eq]; exact topologicalKrullDim_eq_zero_of_subsingleton)).2
  rw [Nat.sub_zero] at hdim
  have hb : Function.Bijective ((Ideal.Quotient.mk (maximalIdeal R)).comp (algebraMap k R)) :=
    (ConcreteCategory.isIso_iff_bijective _).mp hr
  obtain ⟨C⟩ := Pivot.chart hdim hb
  have hvol := growth_scale hv h hh
  have hinv : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun m : ℕ => (↑(m*h*j) + (d:ℝ))^d / (m:ℝ)^d)
      atTop (𝓝 (((h:ℝ)*j)^d)) := by
    have hl := ((tendsto_const_nhds (x := (h:ℝ)*j)).add (hinv.const_mul (d:ℝ))).pow d
    rw [mul_zero,add_zero] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [← div_pow,Nat.cast_mul,Nat.cast_mul]
    congr 1
    field_simp
  have hlt : ((h:ℝ)*j)^d < (h:ℝ)^d*v := by
    rw [mul_pow]; exact mul_lt_mul_of_pos_left hj (by positivity)
  refine hlt.not_ge (le_of_tendsto_of_tendsto (show Tendsto _ atTop _ from hvol) h₁ ?_)
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hc' : Cartier ((m*h) • L) := by rw [mul_smul]; exact Generation.cartier_nat hh' m
  obtain ⟨U,t,hU,ht,h₀⟩ := hc' x
  have ht' : LocalEquation ((m*h) • L) x t := ⟨U,hU,ht,h₀⟩
  let W := span k (germs x (complete ((m*h) • L) 1) t)
  have : Module.Finite k W := germs_finite hn ht' (finite_all hn hp he _)
  have hzero : W ⊓ Pivot.level k R (m*h*j) = ⊥ := by
    rw [show W ⊓ Pivot.level k R (m*h*j) = span k (germs x (jets L x j (m*h)) t)
      from (jets_space hn ht' j).symm]
    apply bot_unique
    refine span_le.mpr ?_
    rintro z ⟨u,hu,hz⟩
    have hu₀ : u = 0 := by
      by_contra h
      exact hbase _ (Nat.mul_pos hm hh) hc' u hu (generically _ _ h)
    change z = 0
    exact (FaithfulSMul.algebraMap_injective _ X.S.functionField)
      (by rw [hz,hu₀,mul_zero,map_zero])
  have cost := Pivot.cost C W (m*h*j)
  rw [hzero,finrank_bot,Nat.cast_zero,mul_zero,add_zero] at cost
  unfold W at cost
  rw [germs_finrank hn ht' Set.Subset.rfl,nsmul_complete] at cost
  exact div_le_div_of_nonneg_right cost (by positivity)

end BCHM.Bounded.Separation
end
end

/-! The anticanonical trace is surjective on the function field. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Separation
variable {k : Type u} [Field k] {X : Variety k} {K : Divisor X} {p r : ℕ}
attribute [local instance] Variety.scalars

theorem anticanonical_trace [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hn : IsNormal X.S) (hk : IsCanonical K) (e : ℕ) (he : 0 < e) (hr : 0 < r) :
    ∃ T : X.F →+ X.F, (∀ x y, T (x^(p^e)*y) = x*T y) ∧ Function.Surjective T ∧
      ∀ s ∈ complete (-K) (p^e*r-1), T s ∈ complete (-K) (r-1) := by
  have := X.locallyFiniteType
  obtain ⟨n,hd,ω,hω,hK⟩ := hk
  let D : Comparison.Frame X n := ⟨hd,ω,hω,K,hK⟩
  have hK' : IntegralDiv K := by
    intro P
    obtain ⟨m,hm,_⟩ := hK P
    exact ⟨m,hm⟩
  obtain ⟨x,_,hs,hc⟩ := Operator.closed_regular (X := X) (genericPoint X.S)
    (inferInstanceAs (IsRegularLocalRing X.F))
  obtain ⟨T,hT⟩ := BB.rationalOperator hp D e he x hs hc
  have hq := pow_pos hp.pos e
  refine ⟨T,hT.1,?_,?_⟩
  · obtain ⟨a,w,_,ha,_⟩ := BB.chartAtRegular hn hp D e he x hs hc
    let z := fun i => algebraMap _ X.S.functionField (w i)
    let s := a^(p^e-1) * monomial z (fun _ => p^e-1)
    have hs : T s = 1 := (Operator.extraction D T hT hq z a ha).2
      (fun _ => p^e-1) (fun _ => by omega) |>.trans (if_pos fun _ => rfl)
    intro y
    exact ⟨y^(p^e)*s,by rw [hT.1,hs,mul_one]⟩
  · have h := absoluteTraceAtPrimes K hK' _ hq hn T hT.1 (fun P f hf => by
      have := primeStalkDVR hn P
      exact (Operator.pairing hn hp D e he T hT P.val inferInstance f hf).1) (r-1)
    rw [Nat.sub_add_cancel hr] at h
    exact fun s hs => h ⟨s,hs,rfl⟩

end BCHM.Bounded.Separation
end
end
