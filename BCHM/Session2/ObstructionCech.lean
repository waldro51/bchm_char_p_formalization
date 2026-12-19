module
public import BCHM.Session2.ObstructionDual
public import BCHM.Session2.ObstructionCharts
import StacksFrontier.AlgebraicGeometry.NormalExtension.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! The two-term complex of rational cochains on the given affine
charts. Restrict scalars to a polynomial Noether normalization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Obstruction
variable {k : Type u} [Field k] {X : Variety k} {r : ℕ}

theorem addLocal (hn : IsNormal X.S) {x : X.S} {D : Divisor X} {s t : X.F}
    (h : Local D x s) (h' : Local D x t) : Local D x (s+t) := by
  have hm : Local D x (-t) := by simpa [Local,ord] using h'
  simpa only [sub_neg_eq_add] using localSub hn h hm

variable (S : Type u) [CommRing S] [IsDomain S]
  [Algebra S Γ(X.S,⊤)] [Algebra S X.F]
  (hs : ∀ a : S, algebraMap S X.F a = val X (algebraMap S Γ(X.S,⊤) a))
  (hn : IsNormal X.S) (U : BigOpen X r) (D : Divisor X)

include hs in
theorem scalar (a : S) (f : X.F) :
    a • f = val X (algebraMap S Γ(X.S,⊤) a) * f := by rw [Algebra.smul_def,hs]

def cochains : Submodule S (Fin r → X.F) where
  carrier := {b | ∀ i x, x ∈ (U.V i).1 → Local D x (b i)}
  zero_mem' := fun _ _ _ => .inl rfl
  add_mem' := fun {_ _} h h' i x hx => addLocal hn (h i x hx) (h' i x hx)
  smul_mem' := by
    intro a b hb i x hx
    rw [Pi.smul_apply,scalar S hs]
    exact ofLocal (hb i x hx) _

def diff : cochains S hs hn U D →ₗ[S] (Fin r → Fin r → X.F) where
  toFun b i j := b.val j - b.val i
  map_add' b b' := by ext i j; simp; abel
  map_smul' a b := by ext i j; simp [smul_sub]

def cycles : Submodule S (Fin r → Fin r → X.F) where
  carrier := {z | Cocycle U D z}
  zero_mem' := ⟨fun _ _ _ _ _ => .inl rfl,by simp⟩
  add_mem' := by
    rintro z w ⟨hz,he⟩ ⟨hw,hf⟩
    refine ⟨fun i j x h h' => addLocal hn (hz i j x h h') (hw i j x h h'),fun i j l => ?_⟩
    simp only [Pi.add_apply]
    rw [← he i j l,← hf i j l]
    abel
  smul_mem' := by
    rintro a z ⟨hz,he⟩
    refine ⟨fun i j x h h' => ?_,fun i j l => ?_⟩
    · rw [Pi.smul_apply,Pi.smul_apply,scalar S hs]
      exact ofLocal (hz i j x h h') _
    · simp only [Pi.smul_apply,← smul_add,he]

theorem range {z : Fin r → Fin r → X.F} :
    z ∈ LinearMap.range (diff S hs hn U D) ↔ Coboundary U D z := by
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b.val,b.property,fun _ _ => rfl⟩
  · rintro ⟨b,hb,he⟩
    exact ⟨⟨b,hb⟩,funext fun i => funext fun j => (he i j).symm⟩

variable [FaithfulSMul S Γ(X.S,⊤)]

include hs in
theorem nonzero {a : S} (ha : a ≠ 0) : algebraMap S X.F a ≠ 0 := by
  rw [hs]
  exact (map_ne_zero_iff _ (X.S.germToFunctionField_injective ⊤)).mpr
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective S Γ(X.S,⊤))).mpr ha)

theorem saturated [IsAffine X.S] [IsIntegrallyClosed S] [IsNoetherianRing S]
    [Module.Finite S Γ(X.S,⊤)] :
    Saturated S (cochains S hs hn U D) := by
  intro a ha x h
  let b := algebraMap S X.F a
  have hb : b ≠ 0 := nonzero S hs ha
  let y (l : Fin r) := x.val l / b
  have hy : y ∈ cochains S hs hn U D := by
    intro l t ht
    by_cases h0 : y l = 0
    · exact .inl h0
    refine .inr fun Q hQ => ?_
    have hU : Q.val ∈ (U.V l).1 := hQ.mem_open (U.V l).1.isOpen ht
    have hA := isAffineOpen_top X.S
    have : IsNoetherianRing Γ(X.S,⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤,hA⟩
    let P := (hA.primeIdealOf ⟨Q.val,trivial⟩).asIdeal
    have hP : (P.under S).height < 3 := by
      have h₁ : P.height = 1 := (Adjunction.affineHeight hA Q.val trivial).trans Q.property
      have h₂ : (P.under S).height ≤ P.height := by
        rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (P.under S) P]
        exact le_add_of_nonneg_right bot_le
      exact lt_of_le_of_lt h₂ (by rw [h₁];norm_num)
    obtain ⟨c,hc,w,hw⟩ := h ⟨P.under S,Ideal.IsPrime.comap (K := P) _⟩ hP
    have hqc : Q.val ∈ X.S.basicOpen (algebraMap S Γ(X.S,⊤) c) :=
      (hA.mem_basicOpen_iff_notMem_primeIdealOf ⟨Q.val,trivial⟩ _).mpr hc
    obtain ⟨h₁,h₂,_⟩ := boundary hn _ _ hqc
    have he : val X (algebraMap S Γ(X.S,⊤) c) * y l = w.val l := by
      have e : c • x.val l = a • w.val l := congrFun (congrArg Subtype.val hw) l
      rw [scalar S hs,Algebra.smul_def] at e
      rw [show y l = _ / b from rfl,← mul_div_assoc,e,mul_comm]
      exact mul_div_cancel_right₀ _ hb
    have ho := w.property l _ hU
    rw [← he] at ho
    have hval := ho.resolve_left (mul_ne_zero h₁ h0) Q (specializes_refl _)
    unfold ord at *
    rwa [Scheme.ord_mul h₁ h0,h₂ Q hqc,zero_add] at hval
  refine ⟨⟨y,hy⟩,Subtype.ext (funext fun l => ?_)⟩
  change x.val l = a • y l
  rw [Algebra.smul_def]
  exact (mul_div_cancel₀ _ hb).symm

abbrev Constants := LinearMap.ker (diff S hs hn U D)

theorem constant (b : Constants S hs hn U D) (l j : Fin r) : b.val.val l = b.val.val j :=
  sub_eq_zero.mp (congrFun (congrFun (LinearMap.mem_ker.mp b.property) j) l)

theorem onBase (b : Constants S hs hn U D) (l : Fin r) :
    b.val.val l ∈ Sections D := by
  intro x
  by_cases he : b.val.val l = 0
  · exact .inl he
  refine .inr fun Q _ => ?_
  obtain ⟨j,hj⟩ := U.large Q.val (by rw [Q.property];norm_num)
  have h := b.val.property j _ hj
  rw [constant S hs hn U D b j l] at h
  exact h.resolve_left he Q (specializes_refl _)

theorem multMap (l : Fin r) (t : X.F) (ht : t ∈ Sections (-D)) :
    ∃ φ : Constants S hs hn U D →ₗ[S] Γ(X.S,⊤),
      ∀ b, val X (φ b) = t * b.val.val l := by
  have h (b : Constants S hs hn U D) : ∃ v : Γ(X.S,⊤), val X v = t * b.val.val l := by
    apply exists_germToFunctionField_eq_of_forall_mem_range
    intro x
    exact regOfLocal hn (by simpa using localMul (ht x.val) (onBase S hs hn U D b l x.val))
  choose φ he using h
  refine ⟨⟨⟨φ,?_⟩,?_⟩,he⟩
  · intro x y
    apply X.S.germToFunctionField_injective ⊤
    change val X _ = val X _
    rw [map_add,he,he,he]
    exact mul_add _ _ _
  · intro c x
    apply X.S.germToFunctionField_injective ⊤
    change val X (φ (c • x)) = val X (c • φ x)
    rw [he,Algebra.smul_def c (φ x),map_mul,he]
    change t * (c • x.val.val l) = _
    rw [scalar S hs,mul_left_comm]

theorem divisible [IsAffine X.S] (hd : IntegralDiv D) (l : Fin r) (a : S)
    (ha : a ≠ 0) (x : Constants S hs hn U D)
    (ht : ∀ φ : Constants S hs hn U D →ₗ[S] Γ(X.S,⊤), ∃ b, φ x = a • b) :
    ∃ y, x = a • y := by
  let b := algebraMap S X.F a
  have hb : b ≠ 0 := nonzero S hs ha
  let f := x.val.val l / b
  have hf : f ∈ Sections D := by
    intro y
    by_cases h0 : f = 0
    · exact .inl h0
    refine .inr fun Q _ => ?_
    obtain ⟨t,ht',ht0,hQ⟩ := testAt hn hd Q
    obtain ⟨φ,hφ⟩ := multMap S hs hn U D l t ht'
    obtain ⟨u,hu⟩ := ht φ
    have he : t * f = val X u := by
      change t * (x.val.val l / b) = _
      rw [← mul_div_assoc,← hφ,hu,Algebra.smul_def,map_mul,← hs,mul_comm]
      exact mul_div_cancel_right₀ _ hb
    have h := regular u Q.val
    rw [← he] at h
    have h' := h.resolve_left (mul_ne_zero ht0 h0) Q (specializes_refl _)
    unfold ord at hQ h' ⊢
    rw [Scheme.ord_mul ht0 h0,Int.cast_add,Finsupp.zero_apply,add_zero,hQ,add_comm] at h'
    exact h'
  let y : cochains S hs hn U D := ⟨fun _ => f,fun _ u _ => hf u⟩
  have hy : y ∈ LinearMap.ker (diff S hs hn U D) := LinearMap.mem_ker.mpr
    (funext fun _ => funext fun _ => sub_self f)
  refine ⟨⟨y,hy⟩,Subtype.ext (Subtype.ext (funext fun j => ?_))⟩
  change x.val.val j = a • f
  rw [constant S hs hn U D x j l,Algebra.smul_def]
  exact (mul_div_cancel₀ _ hb).symm

theorem constReflexive [IsAffine X.S] [IsNoetherianRing S]
    [Module.Finite S Γ(X.S,⊤)] [Module.IsReflexive S Γ(X.S,⊤)]
    (hd : IntegralDiv D) (l : Fin r) :
    Module.IsReflexive S (Constants S hs hn U D) ∧
      Module.Finite S (Constants S hs hn U D) := by
  obtain ⟨t,ht,ht0⟩ := testSome hn D
  obtain ⟨φ,hφ⟩ := multMap S hs hn U D l t ht
  apply byMultiplication φ _ (divisible S hs hn U D hd l)
  intro x y h
  have he : x.val.val l = y.val.val l := mul_left_cancel₀ ht0
    (by rw [← hφ,← hφ,h])
  apply Subtype.ext
  apply Subtype.ext
  exact funext fun j => (constant S hs hn U D x j l).trans
    (he.trans (constant S hs hn U D y l j))

theorem genericLow (X : Variety k) : Order.coheight (genericPoint X.S) < 3 := by
  have h : IsMax (genericPoint X.S) := fun y _ =>
    Scheme.le_iff_specializes.mpr (genericPoint_specializes y)
  rw [Order.coheight_eq_zero.mpr h]
  norm_num

include hs hn in
theorem generate [IsAffine X.S] [IsRegularRing S] [IsIntegrallyClosed S]
    [Module.Finite S Γ(X.S,⊤)] [Module.IsReflexive S Γ(X.S,⊤)] [FaithfulSMul S X.F]
    (hd : IntegralDiv D) :
    ∃ (s : ℕ) (w : Fin s → Fin r → Fin r → X.F), (∀ i, Cocycle U D (w i)) ∧
      ∀ z, Cocycle U D z → ∃ c : Fin s → X.F, (∀ i x, Reg x (c i)) ∧
        Coboundary U D (fun i j => z i j - ∑ l, c l * w l i j) := by
  obtain ⟨l,_⟩ := U.large _ (genericLow X)
  obtain ⟨h₁,h₂⟩ := constReflexive S hs hn U D hd l
  let d := diff S hs hn U D
  let L := cycles S hs hn U D
  have clear (z) (hz : z ∈ L) : ∃ J : Ideal S,
      (∀ P : PrimeSpectrum S, J ≤ P.asIdeal → 3 ≤ P.asIdeal.height) ∧
      ∀ a ∈ J, a • z ∈ LinearMap.range d := by
    refine ⟨_,height S hn (show Cocycle U D z from hz),fun a ha => ?_⟩
    apply (range S hs hn U D).mpr
    change Coboundary U D (fun l j => a • z l j)
    simp only [scalar S hs]
    exact ha
  obtain ⟨s,w,hw,hw'⟩ := ofReflexive d (saturated S hs hn U D) L clear
  refine ⟨s,w,hw,fun z hz => ?_⟩
  obtain ⟨c,hc⟩ := hw' z hz
  refine ⟨fun j => val X (algebraMap S Γ(X.S,⊤) (c j)),fun j y => atPoint _ y,?_⟩
  have he : z - ∑ j, c j • w j =
      (fun l i => z l i - ∑ j, val X (algebraMap S Γ(X.S,⊤) (c j)) * w j l i) := by
    ext l i
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,scalar S hs]
  rw [he] at hc
  exact (range S hs hn U D).mp hc

omit [FaithfulSMul S Γ(X.S,⊤)] in
theorem finite (hx : IsNormal X.S) (ha : IsAffine X.S)
    (U : BigOpen X r) (P : Divisor X) (hp : IntegralDiv P) :
    ∃ (s : ℕ) (w : Fin s → Fin r → Fin r → X.F), (∀ i, Cocycle U P (w i)) ∧
      ∀ z, Cocycle U P z → ∃ c : Fin s → X.F, (∀ i x, Reg x (c i)) ∧
        Coboundary U P (fun i j => z i j - ∑ l, c l * w l i j) := by
  have := X.locallyFiniteType
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let a := X.toSpec.appLE ⊤ ⊤ (by simp)
  let : Algebra k Γ(X.S,⊤) := (a.hom.comp e.hom).toAlgebra
  have he : e.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso e).2
  have : Algebra.FiniteType k Γ(X.S,⊤) :=
    (X.toSpec.finiteType_appLE (isAffineOpen_top _) (isAffineOpen_top _) _).comp he
  have : IsNoetherianRing Γ(X.S,⊤) := Algebra.FiniteType.isNoetherianRing k _
  have : IsIntegrallyClosed Γ(X.S,⊤) :=
    (isNormal_iff_forall_affineOpen_normal _).mp hx ⟨⊤,isAffineOpen_top _⟩
      (inferInstance : Nonempty (⊤ : X.S.Opens))
  obtain ⟨m,g,hg,hg'⟩ := exists_finite_inj_algHom_of_fg k Γ(X.S,⊤)
  let R := MvPolynomial (Fin m) k
  let := g.toRingHom.toAlgebra
  have : Module.Finite R Γ(X.S,⊤) := hg'
  have : FaithfulSMul R Γ(X.S,⊤) := (faithfulSMul_iff_algebraMap_injective R _).mpr hg
  have := Adjunction.Patch.reflexive R Γ(X.S,⊤)
  let : Algebra R X.F := ((val X).comp g.toRingHom).toAlgebra
  have : FaithfulSMul R X.F := (faithfulSMul_iff_algebraMap_injective R _).mpr
    ((X.S.germToFunctionField_injective ⊤).comp hg)
  exact generate R (fun _ => rfl) hx U P hp

end BCHM.Comparison.Obstruction
end
