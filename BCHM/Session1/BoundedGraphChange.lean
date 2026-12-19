module

import BCHM.Session1.BoundedGeneration
public import BCHM.Session1.BoundedLoss
public import BCHM.Types.Bounded
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Topology.NoetherianSpace
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Flatness of the extension of the parameter graph to the generic
component. The two projections are jointly monic on the localized tensor
ring. Thus it suffices to check flatness on the ambient fibre product. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open scoped Classical TensorProduct
universe u
namespace BCHM.Bounded.GraphChange
variable {k F L A R : Type u} [Field k] [Field F] [Field L] [CommRing A] [CommRing R]
    {X : Variety k} {K : Divisor X} {r : ℕ}
attribute [local instance] Variety.scalars

private theorem ring_ext [Algebra k F] [Algebra k L] (l : F →+* A) (u : L →+* A)
    (ι : F ⊗[k] L →+* A) (hp : ∀ x y, ι (x ⊗ₜ[k] y) = l x * u y)
    (hf : ∀ a : A, ∃ z s, IsUnit (ι s) ∧ a * ι s = ι z) {f g : A →+* R}
    (h : ∀ x, f (l x) = g (l x)) (h' : ∀ y, f (u y) = g (u y)) : f = g := by
  have h₀ (z : F ⊗[k] L) : f (ι z) = g (ι z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => rw [hp,map_mul,map_mul,h,h']
    | add z w hz hw => rw [map_add,map_add,map_add,hz,hw]
  apply RingHom.ext
  intro a
  obtain ⟨z,s,hs,ha⟩ := hf a
  apply (hs.map f).mul_right_cancel
  rw [← map_mul,ha,h₀,h₀,← map_mul,ha]

private theorem hom_ext [Algebra k F] [Algebra k L] (l : F →+* A) (u : L →+* A)
    (ι : F ⊗[k] L →+* A) (hp : ∀ x y, ι (x ⊗ₜ[k] y) = l x * u y)
    (hf : ∀ a : A, ∃ z s, IsUnit (ι s) ∧ a * ι s = ι z)
    {T : Scheme.{u}} {f g : T ⟶ Spec (.of A)}
    (h : f ≫ Spec.map (CommRingCat.ofHom l) = g ≫ Spec.map (CommRingCat.ofHom l))
    (h' : f ≫ Spec.map (CommRingCat.ofHom u) = g ≫ Spec.map (CommRingCat.ofHom u)) :
    f = g := by
  have congr {B : Type u} [CommRing B] (v : B →+* A)
      (hv : f ≫ Spec.map (CommRingCat.ofHom v) = g ≫ Spec.map (CommRingCat.ofHom v)) :
      ∀ x, ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop) (v x) =
        ((Scheme.ΓSpecIso (.of A)).inv ≫ g.appTop) (v x) := by
    have he := congrArg (fun t => (Scheme.ΓSpecIso (.of B)).inv ≫ Scheme.Hom.appTop t) hv
    simp only [Scheme.Hom.comp_appTop,← Scheme.ΓSpecIso_inv_naturality_assoc] at he
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he)
  apply ext_to_Spec
  exact CommRingCat.hom_ext (ring_ext l u ι hp hf (congr l h) (congr u h'))

theorem generic_map (X : Variety k) :
    X.S.fromSpecStalk (genericPoint X.S) ≫ X.toSpec =
      Spec.map (CommRingCat.ofHom (algebraMap k X.F)) := by
  rw [show X.toSpec = X.S.toSpecΓ ≫ Spec.map X.toSpec.appTop ≫
    Spec.map (Scheme.ΓSpecIso (.of k)).inv by
      rw [← Scheme.toSpecΓ_naturality_assoc]; simp]
  rw [← Category.assoc,Scheme.fromSpecStalk_toSpecΓ,← Spec.map_comp,← Spec.map_comp]
  rfl

theorem flat [Algebra k L] (φ : L →ₐ[k] X.F) (C : Diagonal K r)
    (l : X.F →+* A) (u : L →+* A)
    (ι : X.F ⊗[k] L →+* A) (hp : ∀ x y, ι (x ⊗ₜ[k] y) = l x * u y)
    (hf : ∀ a : A, ∃ z s, IsUnit (ι s) ∧ a * ι s = ι z)
    (y : C.Y.S) (a : A →+* C.Y.S.presheaf.stalk y)
    (h : C.Y.S.fromSpecStalk y ≫ C.π =
      Spec.map (CommRingCat.ofHom (a.comp l)) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (h' : C.Y.S.fromSpecStalk y ≫ C.Y.toSpec ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) =
      Spec.map (CommRingCat.ofHom (a.comp u))) : a.Flat := by
  let e := Spec.map (CommRingCat.ofHom φ.toRingHom)
  let v := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let i := Spec.map (CommRingCat.ofHom l)
  let j := Spec.map (CommRingCat.ofHom u)
  let b := X.S.fromSpecStalk (genericPoint X.S)
  have hb : (i ≫ b) ≫ X.toSpec = j ≫ v := by
    unfold b i j v
    rw [Category.assoc,generic_map,← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    have h₀ : (algebraMap k X.F c) ⊗ₜ[k] (1:L) = (1:X.F) ⊗ₜ[k] algebraMap k L c := by
      rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,TensorProduct.smul_tmul]
    have he := congrArg ι h₀
    rw [hp,hp,map_one,mul_one,map_one,one_mul] at he
    exact he
  have hc : IsPullback C.π C.Y.toSpec X.toSpec (e ≫ v) := by
    unfold e v
    rw [← Spec.map_comp]
    have he : CommRingCat.ofHom (algebraMap k L) ≫ CommRingCat.ofHom φ.toRingHom =
        CommRingCat.ofHom (algebraMap k X.F) :=
      CommRingCat.hom_ext (RingHom.ext φ.commutes)
    rw [he]
    exact C.base
  let T := pullback X.toSpec v
  let m : Spec (.of A) ⟶ T := pullback.lift (i ≫ b) j hb
  have hm : Mono m := by
    constructor
    intro U f g hfg
    apply hom_ext l u ι hp hf
    · rw [← cancel_mono b,Category.assoc,Category.assoc]
      have he := congrArg (· ≫ pullback.fst X.toSpec v) hfg
      simpa only [m,Category.assoc,pullback.lift_fst] using he
    · have he := congrArg (· ≫ pullback.snd X.toSpec v) hfg
      simpa only [m,Category.assoc,pullback.lift_snd] using he
  let d : C.Y.S ⟶ T := pullback.lift C.π (C.Y.toSpec ≫ e) (by rw [Category.assoc,hc.w])
  have hd : IsPullback d C.Y.toSpec (pullback.snd X.toSpec v) e := by
    apply IsPullback.of_right _ (show d ≫ pullback.snd X.toSpec v = _ from pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback _ _)
    rw [show d ≫ pullback.fst X.toSpec v = _ from pullback.lift_fst _ _ _]
    exact hc
  have : Flat d := MorphismProperty.of_isPullback hd.flip (inferInstance : Flat e)
  let f := Spec.map (CommRingCat.ofHom a)
  have he : f ≫ m = C.Y.S.fromSpecStalk y ≫ d := by
    apply pullback.hom_ext
    · simp only [m,d,Category.assoc,pullback.lift_fst]
      rw [h,← Category.assoc]
      unfold f i
      rw [← Spec.map_comp]
      rfl
    · simp only [m,d,Category.assoc,pullback.lift_snd]
      unfold e f j
      rw [h',← Spec.map_comp]
      rfl
  have := flat_fromSpecStalk C.Y.S y
  have hpb : IsPullback (𝟙 _) f (C.Y.S.fromSpecStalk y ≫ d) m :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp,he]⟩
  exact Flat.SpecMap_iff.mp (show Flat f from MorphismProperty.of_isPullback hpb inferInstance)

theorem descent [IsLocalRing A] [IsLocalRing R] (a : A →+* R)
    (hf : a.Flat) (hl : ∀ x, a x ∈ maximalIdeal R ↔ x ∈ maximalIdeal A) (I J : Ideal A)
    (h : I.map a ≤ J.map a) : I ≤ J := by
  letI : Algebra A R := a.toAlgebra
  have : Module.Flat A R := hf
  have : IsLocalHom (algebraMap A R) := ⟨fun x hx => notMem_maximalIdeal.mp
    ((hl x).not.mp (notMem_maximalIdeal.mpr hx))⟩
  have : Module.FaithfullyFlat A R := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have he : (J.map a).comap a = J := J.comap_map_eq_self_of_faithfullyFlat (B := R)
  exact (Ideal.map_le_iff_le_comap.mp h).trans he.le

end BCHM.Bounded.GraphChange
end
end

/-! A single divisible degree realizes the stable jet base locus.
Over the generic point of the first projection the diagonal
polarization has local equation one. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Filter
open scoped Classical
universe u
namespace BCHM.Bounded.GraphChange
open GrowthBound Loss
variable {k : Type u} [Field k] {X : Variety k} {D K : Divisor X} {x y : X.S}
    {m n r j t : ℕ} {s : X.F}
attribute [local instance] Variety.scalars

theorem jet_power (hs : s ∈ jets D x t m) (a : ℕ) :
    s^a ∈ jets D x t (a*m) := by
  obtain ⟨hs,u,hu,z,hz,he⟩ := hs
  have hs' : s ∈ complete (m • D) 1 := by rwa [nsmul_complete]
  refine ⟨by rw [← nsmul_complete,mul_smul]; exact power hs' a,u^a,?_,z^a,?_,?_⟩
  · obtain ⟨U,hU,h,h'⟩ := power_equation (from_eqn hu) a
    rw [mul_smul]
    exact ⟨h,U,hU,h'⟩
  · rw [Nat.mul_assoc,Nat.mul_comm a, pow_mul]
    exact Ideal.pow_mem_pow hz a
  rw [map_pow,he,mul_pow]

private theorem gen_power (hg : GeneratesAt D m s x) (a : ℕ) :
    GeneratesAt D (a*m) (s^a) x := by
  obtain ⟨hs,U,hU,h⟩ := hg
  refine ⟨pow_ne_zero _ hs,U,hU,fun P hP => ?_⟩
  rw [ord,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_assoc,
    ← mul_add,show (Scheme.ord s P.val:ℝ) + m*D P = 0 from h P hP,mul_zero]

private theorem gen_open (D : Divisor X) (m : ℕ) (s : X.F) :
    IsOpen {y | GeneratesAt D m s y} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro y ⟨h,U,hU,h'⟩
  exact ⟨U,fun z hz => ⟨h,U,hz,h'⟩,U.isOpen,hU⟩

theorem stable (D : Divisor X) (x : X.S) (t : ℕ) (h : 0 < j) (hc : Cartier (j • D)) :
    ∃ N : ℕ, 0 < N ∧ ∀ m : ℕ, 0 < m → N ∣ m →
      Cartier (m • D) ∧ stableBase D x t =
        {y | ∀ s ∈ jets D x t m, ¬ GeneratesAt D m s y} := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  let T := {p : ℕ × X.F // 0 < p.1 ∧ Cartier (p.1 • D) ∧ p.2 ∈ jets D x t p.1}
  let U (p : T) := {y | GeneratesAt D p.val.1 p.val.2 y}
  obtain ⟨S,hS⟩ := (NoetherianSpace.isCompact (⋃ p, U p)).elim_finite_subcover U
    (fun p => gen_open D _ _) Set.Subset.rfl
  let n (p : T) := p.val.1
  let a := ∏ p ∈ S, n p
  have ha : 0 < a := Finset.prod_pos fun p _ => p.property.1
  refine ⟨j*a,Nat.mul_pos h ha,fun m hm hd => ?_⟩
  have hD : Cartier (m • D) := by
    obtain ⟨r,he⟩ := dvd_trans (dvd_mul_right j a) hd
    rw [he,Nat.mul_comm,mul_smul]
    exact Generation.cartier_nat hc r
  refine ⟨hD,Set.ext fun y => ⟨fun hy => hy m hm hD,fun hy l hl hc z hz hg => ?_⟩⟩
  have hmem : y ∈ ⋃ p, U p := Set.mem_iUnion.mpr ⟨⟨(l,z),hl,hc,hz⟩,hg⟩
  obtain ⟨p,hp,hpy⟩ := Set.mem_iUnion₂.mp (hS hmem)
  have hp' : n p ∣ m := dvd_trans (Finset.dvd_prod_of_mem n hp) (dvd_trans (dvd_mul_left a j) hd)
  obtain ⟨r,hr⟩ := hp'
  rw [hr,Nat.mul_comm] at hy
  exact hy _ (jet_power p.property.2.2 r) (gen_power hpy r)

private theorem pull_unit {Y : Variety X.F} (π : Y.S ⟶ X.S) (P : Prime Y)
    (hp : π P.val = genericPoint X.S) (w : X.F) (hw : w ≠ 0)
    (z : X.S.presheaf.stalk (π (genericPoint Y.S)))
    (hz : algebraMap _ X.S.functionField z = w) :
    ord P (π.stalkMap (genericPoint Y.S) z) = 0 := by
  let η := genericPoint Y.S
  let h := genericPoint_specializes P.val
  let h' := h.map π.continuous
  let β := X.S.presheaf.stalkSpecializes h'
  have hβ : Function.Surjective β := by
    have h'' : π P.val ⤳ π η := by rw [hp]; exact genericPoint_specializes _
    intro a
    refine ⟨X.S.presheaf.stalkSpecializes h'' a,?_⟩
    have he := X.S.presheaf.stalkSpecializes_comp h' h''
    rw [X.S.presheaf.stalkSpecializes_refl] at he
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) a
  obtain ⟨v,hv⟩ := hβ z
  have hv0 : v ≠ 0 := by intro h; rw [h,map_zero] at hv; exact hw (by rw [← hz,← hv,map_zero])
  have hunit : IsUnit v := by
    have aux (x : X.S) (h : x = genericPoint X.S) (v : X.S.presheaf.stalk x)
        (hv : v ≠ 0) : IsUnit v := by
      subst x
      exact isUnit_iff_ne_zero.mpr hv
    exact aux _ hp v hv0
  have hz' := π.stalkSpecializes_stalkMap_apply η P.val h v
  change π.stalkMap η (β v) =
    algebraMap (Y.S.presheaf.stalk P.val) Y.S.functionField (π.stalkMap P.val v) at hz'
  rw [← hv,hz']
  exact Scheme.ord_algebraMap_eq_zero_of_isUnit (hunit.map (π.stalkMap P.val).hom)

theorem genericFrame (C : Diagonal K r) (y : C.Y.S) (hy : C.π y = genericPoint X.S) (m : ℕ) :
    LocalEquation (m • C.L) y 1 := by
  obtain ⟨n,hn,_,_,h⟩ := C.pull
  let S := C.L.support
  have hp (P : Prime C.Y) (hP : P ∈ S) : y ∉ P.locus := by
    intro hyP
    have h' := (specializes_iff_mem_closure.mpr hyP).map C.π.continuous
    have he : C.π P.val = genericPoint X.S :=
      (h'.antisymm (by rw [hy]; exact genericPoint_specializes _)).eq.trans hy
    obtain ⟨w,z,⟨_,_,hw,_⟩,⟨v,hv,hz⟩,_,h₀⟩ := h P
    rw [← hz,pull_unit C.π P he w hw v hv,Int.cast_zero,Finsupp.smul_apply,nsmul_eq_mul] at h₀
    exact Finsupp.mem_support_iff.mp hP ((mul_eq_zero.mp h₀).resolve_left (Nat.cast_ne_zero.mpr hn.ne'))
  have hclosed : IsClosed (support C.L) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨⟨(support C.L)ᶜ,hclosed.isOpen_compl⟩,?_,one_ne_zero,fun P hP => ?_⟩
  · intro h'
    obtain ⟨P,hP,h⟩ := Set.mem_iUnion₂.mp h'
    exact hp P hP h
  · have h : P ∉ C.L.support := fun h => (show P.val ∉ support C.L from hP)
      (Set.mem_iUnion₂.mpr ⟨P,h,subset_closure rfl⟩)
    simp [Finsupp.notMem_support_iff.mp h,ord]

end BCHM.Bounded.GraphChange
end
end
