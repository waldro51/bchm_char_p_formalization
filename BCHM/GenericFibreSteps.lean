module

public import BCHM.Types.GenericFibre
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.KrullDimension.LocalRing
import BCHM.Session1.IntegralChange
public import BCHM.Session1.DualComparison
import BCHM.Session1.Ordinary
import BCHM.Session1.PrimeExtension
import BCHM.Session1.Tower
import StacksFrontier.AlgebraicGeometry.Variety.Geometric.ReducedReduction
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# Canonical comparison on normalized geometric generic fibres

For the intermediate imperfect constant fields the canonical lattice is
specified by finite duality over a smooth projection. Only the **total**
adjoint needs a Cartier multiple. The two Weil summands are transported
by ramification indices in codimension one.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical TensorProduct
universe u
namespace BCHM.Generic

variable {k L M Ω : Type u} [Field k] [Field L] [Field M] [Field Ω]
variable {X U : Variety k} {Y : Variety L} {Z : Variety M} {T : Variety Ω}
variable {π : X.S ⟶ U.S}
attribute [local instance] Variety.scalars

/-- Duality against sections over the inverse image of each nonempty open.
Testing the entire target as well as affine charts is a strong condition.
On a normal projective variety over an algebraically closed field, it
characterizes canonical divisors on smooth varieties. -/
def DualCanonical (D : Divisor Y) : Prop :=
  IntegralDiv D ∧ ∃ (P : Variety L) (f : Y.S ⟶ P.S) (K : Divisor P)
    (i : P.F →+* Y.F) (τ : Y.F →+ P.F),
    Smooth P.toSpec ∧ IsCanonical K ∧ AlgebraicGeometry.IsFinite f ∧
    f ≫ P.toSpec = Y.toSpec ∧ Function.Surjective f ∧
    Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
      Spec.map (CommRingCat.ofHom i) ≫ P.S.fromSpecStalk (genericPoint P.S) ∧
    τ ≠ 0 ∧ (∀ a x, τ (i a * x) = a * τ x) ∧
    ∀ V : P.S.Opens, Nonempty V → ∀ z : Y.F,
      IsSection D (f ⁻¹ᵁ V) 1 z ↔
        ∀ t, IsSection (0 : Divisor Y) (f ⁻¹ᵁ V) 1 t → IsSection K V 1 (τ (z*t))

/-- A dominant map with the induced inclusion of function fields.
The base and source may have different constant fields. -/
structure FieldMap (Y : Variety L) (X : Variety k) where
  f : Y.S ⟶ X.S
  i : X.F →+* Y.F
  generic : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
    Spec.map (CommRingCat.ofHom i) ≫ X.S.fromSpecStalk (genericPoint X.S)

def FieldMap.Index (a : FieldMap Y X) (Q : Prime Y) (P : Prime X) (e : ℕ) : Prop :=
  0 < e ∧ a.f Q.val = P.val ∧ ∀ z : X.F, z ≠ 0 →
    ord Q (a.i z) = (e : ℤ) * ord P z

def FieldMap.PreservesPrimes (a : FieldMap Y X) : Prop :=
  ∀ Q : Prime Y, ∃ (P : Prime X) (e : ℕ), a.Index Q P e

def FieldMap.Weil (a : FieldMap Y X) (D : Divisor X) (G : Divisor Y) : Prop :=
  ∀ Q : Prime Y, ∃ (P : Prime X) (e : ℕ), a.Index Q P e ∧ G Q = (e : ℝ) * D P

def CanonicalChange (a : FieldMap Y X) : Prop :=
  ∀ K : Divisor X, DualCanonical K →
    ∃ J E : Divisor Y, DualCanonical J ∧ IntegralDiv E ∧ 0 ≤ E ∧ a.Weil K (J+E)

/-- Normalization after algebraic extension of constants and reduction. -/
structure ConstantChange (X : Variety k) (Y : Variety L) extends FieldMap Y X where
  i₀ : k →+* L
  algebraic : letI := i₀.toAlgebra
              Algebra.IsAlgebraic k L
  Z : Scheme.{u}
  b : Z ⟶ X.S
  c : Z ⟶ Spec (CommRingCat.of L)
  square : IsPullback b c X.toSpec (Spec.map (CommRingCat.ofHom i₀))
  j : Y.S ⟶ Z
  finite : AlgebraicGeometry.IsFinite j
  surj : Function.Surjective j
  bir : IsIso (j.residueFieldMap (genericPoint Y.S))
  proj : j ≫ b = f
  «over» : j ≫ c = Y.toSpec
  normal : IsNormal Y.S
  projective : IsHProjective Y.toSpec


/-- Projectivity and the test on the entire target force generation
of the extension of function fields by algebraic constants. The remaining
tests then determine the divisor coefficient by coefficient. -/
theorem DualCanonical.presentation (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    {D : Divisor X} (hd : DualCanonical D) :
    ∃ (P : Variety k) (r : Session1.Duality.Projection X P) (K : Divisor P) (b : X.F),
      r.Generated ∧ IsCanonical K ∧ r.Relates K D b := by
  obtain ⟨hD,P,f,K,i,τ,hs,hK,hf,ho,hj,hi,ht,hl,h⟩ := hd
  let r : Session1.Duality.Projection X P := ⟨f,i,hf,hj,ho,hi,hs,hx⟩
  have hg := r.generated_by_test hp D K τ ht hl h
  obtain ⟨b,hb⟩ := r.extract (Session1.Duality.integral_of_canonical hK) hD hg ht hl h
  exact ⟨P,r,K,b,hg,hK,hb⟩

/-- The valid direction of the comparison. It does not use the converse
for singular normal varieties. -/
theorem DualCanonical.differential [IsAlgClosed k] (hx : IsNormal X.S)
    (hp : IsHProjective X.toSpec) {D : Divisor X} (hd : DualCanonical D) :
    IsCanonical D := by
  obtain ⟨P,r,K,b,hg,hK,hb⟩ := hd.presentation hx hp
  exact r.differential hp hg hK hb

/-- The all-opens condition in fact forces smoothness in this case. -/
theorem DualCanonical.smooth [IsAlgClosed k] (hx : IsNormal X.S)
    (hp : IsHProjective X.toSpec) {D : Divisor X} (hd : DualCanonical D) :
    Smooth X.toSpec := by
  obtain ⟨P,r,_,_,hg,_,_⟩ := hd.presentation hx hp
  have := r.iso hg
  have := r.smooth
  rw [← r.over]
  infer_instance


/-- Exact scope of the all-opens duality test on a normal projective variety.
For the converse, use the identity projection and test the section against 1. -/
theorem dualCanonical_iff_smooth_canonical [IsAlgClosed k] (hx : IsNormal X.S)
    (hp : IsHProjective X.toSpec) (D : Divisor X) :
    DualCanonical D ↔ Smooth X.toSpec ∧ IsCanonical D := by
  refine ⟨fun h => ⟨h.smooth hx hp,h.differential hx hp⟩,?_⟩
  rintro ⟨hs,hD⟩
  let τ := AddMonoidHom.id X.F
  have ht : τ ≠ 0 := fun h => one_ne_zero (show (1 : X.F) = 0 from DFunLike.congr_fun h 1)
  refine ⟨Session1.Duality.integral_of_canonical hD,X,𝟙 X.S,D,RingHom.id X.F,τ,hs,hD,
    inferInstance,Category.id_comp _,fun x => ⟨x,rfl⟩,?_,ht,fun _ _ => rfl,?_⟩
  · rw [Category.comp_id,show CommRingCat.ofHom (RingHom.id X.F) = 𝟙 _ from rfl,
      Spec.map_id,Category.id_comp]
  intro V _ z
  change IsSection D V 1 z ↔ ∀ t, IsSection 0 V 1 t → IsSection D V 1 (z*t)
  refine ⟨fun h t h' => ?_,fun h => by simpa using h 1 (.inr fun P _ => by simp [ord])⟩
  by_cases hz : z = 0
  · exact .inl (by simp [hz])
  by_cases ht : t = 0
  · exact .inl (by simp [ht])
  refine .inr fun P hP => ?_
  have hz' := h.resolve_left hz P hP
  have ht' : 0 ≤ ord P t := by simpa using h'.resolve_left ht P hP
  rw [ord,Scheme.ord_mul hz ht]
  unfold ord at hz' ht'
  omega

-- @supports TanI
-- @proof tani:perfect | 8822 | research
/-- Over an algebraically closed field, the all-opens test gives a divisor
of a rational top form and forces smoothness. Both are needed for the
converse. -/
theorem dualToDifferential [IsAlgClosed k] (hx : IsNormal X.S)
    (hp : IsHProjective X.toSpec) (D : Divisor X) :
    DualCanonical D ↔ Smooth X.toSpec ∧ IsCanonical D :=
  dualCanonical_iff_smooth_canonical hx hp D

-- @supports TanI
-- @proof tani:primeTransport | 8822 | hard
/-- Under algebraic field extension and finite normalization every height-one
point contracts to a height-one point. Its normalized order restricts to a
positive integral multiple of the original normalized order. -/
theorem preservePrimes (hx : IsNormal X.S) (a : ConstantChange X Y) :
    a.toFieldMap.PreservesPrimes := by
  have hf : IsIntegralHom a.f := by
    rw [← a.proj]
    exact Session1.integral_constant_change a.b a.c a.j a.i₀ a.algebraic a.square a.finite
  intro Q
  have hq := Session1.integral_coheight_one hx a.normal hf
    (Session1.generic_image (i := a.i) a.generic) Q
  obtain ⟨e,he,h⟩ := Session1.ramification_index hx a.normal (i := a.i) a.generic Q hq
  exact ⟨⟨a.f Q.val,hq⟩,e,he,rfl,h⟩


/-- In the presence of the all-opens test, there is no correction term.
Pull back the smooth target and transport a rational scaling of its
canonical frame. The generic residue field isomorphism supplies the
generation by constants on the new variety. -/
theorem constantCanonical (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (a : ConstantChange X Y) (D : Divisor X) (hd : DualCanonical D) :
    ∃ E : Divisor Y, DualCanonical E ∧ a.toFieldMap.Weil D E := by
  letI := a.i₀.toAlgebra
  let c : Session1.Duality.Change X Y :=
    ⟨a.f,a.i,a.generic,a.Z,a.b,a.c,a.square,a.j,a.finite,a.surj,a.bir,a.proj,a.over,a.normal⟩
  obtain ⟨P,r,K,b,hg,hK,hb⟩ := hd.presentation hx hp
  obtain ⟨T,C,s,h⟩ := c.target r hp
  obtain ⟨J,hJ,hfr⟩ := Session1.Duality.smooth_pull C r.smooth s.smooth hK
  have hi := Session1.Duality.integral_of_canonical hJ
  obtain ⟨E,hE,he⟩ := s.make hi ((map_ne_zero c.i).mpr hb.1)
  obtain ⟨τ,ht,hl,hτ⟩ := s.realizes hi (c.new_span r C s h hg) he
  refine ⟨E,⟨hE,T,s.f,J,s.i,τ,s.smooth,hJ,s.finite,s.over,s.surj,s.generic,ht,hl,hτ⟩,?_⟩
  intro Q
  obtain ⟨W,e,hw⟩ := preservePrimes hx a Q
  exact ⟨W,e,hw,c.orders r C s h (Session1.Duality.integral_of_canonical hK)
    hfr hb he Q W e hw.2.1 hw.2.2⟩

-- @supports TanI
-- @proof tani:integralChange | 8822 | research
/-- When the base change is integral, finite duality for normalization
multiplies the pulled-back canonical lattice by a conductor ideal. Hence
the old canonical divisor pulls back to the new one plus an effective
integral divisor, as an identity on height-one points. -/
theorem integralCanonical (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (a : ConstantChange X Y) (hi : IsIntegral a.Z) :
    CanonicalChange a.toFieldMap := by
  intro D hd
  obtain ⟨E,hE,hw⟩ := constantCanonical hx hp a D hd
  exact ⟨E,0,hE,fun Q => ⟨0,by simp⟩,le_rfl,by simpa using hw⟩

-- @supports TanI
-- @proof tani:unchanged | 8822 | hard
/-- If the constant extension changes only the field of definition, finite
field duality identifies the canonical lattices without a conductor error. -/
theorem unchangedCanonical (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (a : ConstantChange X Y) (hi : IsIso a.f)
    (hf : letI := a.i₀.toAlgebra; Module.Finite k L)
    (D : Divisor X) (hd : DualCanonical D) :
    ∃ E : Divisor Y, DualCanonical E ∧ a.toFieldMap.Weil D E := by
  exact constantCanonical hx hp a D hd

-- @supports TanI
-- @proof tani:primeStep | 8822 | hard
/-- For a purely inseparable constant extension of degree p either the
base change is integral or the normalization of its reduction is isomorphic
to the old scheme. This handles the nonreduced case separately. -/
theorem primeExtension {p : ℕ} [CharP k p] (hp : p.Prime) (hx : IsNormal X.S)
    (a : ConstantChange X Y)
    (hd : letI := a.i₀.toAlgebra; Module.Finite k L ∧ Module.finrank k L = p)
    (hi : ∀ z : L, z^p ∈ Set.range a.i₀) :
    IsIntegral a.Z ∨ IsIso a.f := by
  rw [← a.proj]
  refine Session1.prime_dichotomy hp hx a.b a.c a.j a.i₀ a.square a.finite a.surj a.bir a.i ?_ hd hi
  rw [a.proj]
  exact a.generic

/-- Even without normality the order at a prime is a nonzero
homomorphism. A nonzero element of the maximal ideal has positive colength. -/
private theorem exists_order_ne_zero (P : Prime X) : ∃ z : X.F, z ≠ 0 ∧ ord P z ≠ 0 := by
  let R := X.S.presheaf.stalk P.val
  have hd : ringKrullDim R = 1 := by
    rw [show ringKrullDim R = _ from ringKrullDim_stalk_eq_coheight P.val, P.property]
    rfl
  have : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le P.property.le
  have hn : IsLocalRing.maximalIdeal R ≠ ⊥ :=
    mt IsLocalRing.isField_iff_maximalIdeal_eq.mpr
      (ringKrullDim_eq_one_iff_of_isLocalRing_isDomain.mp hd).1
  obtain ⟨a, ha, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hne := Scheme.algebraMap_functionField_ne_zero h0
  refine ⟨algebraMap R X.S.functionField a, hne, fun he => ?_⟩
  have hf := (Scheme.ord_eq_iff P.property hne).mp he
  change Ring.ordFrac R (algebraMap R X.S.functionField a) = _ at hf
  rw [Ring.ordFrac_eq_ord] at hf
  have hle : Ring.ord R a ≤ Ring.ord R 1 := by
    rw [Ring.ord_le_iff (mem_nonZeroDivisors_of_ne_zero h0) (one_mem _), hf, map_one]
    exact le_rfl
  rw [Ring.ord_one] at hle
  have heq : Ring.ord R a = 0 := le_antisymm hle bot_le
  rw [Ring.ord, Module.length_eq_zero_iff, Ideal.Quotient.subsingleton_iff,
    Ideal.span_singleton_eq_top] at heq
  exact (show ¬ IsUnit a from ha) heq

theorem FieldMap.Index.unique {a : FieldMap Y X} {Q : Prime Y} {P P' : Prime X}
    {e e' : ℕ} (h : a.Index Q P e) (h' : a.Index Q P' e') : P = P' ∧ e = e' := by
  have he : P = P' := Subtype.ext (h.2.1.symm.trans h'.2.1)
  subst P'
  obtain ⟨z, hz, h0⟩ := exists_order_ne_zero P
  exact ⟨rfl, Int.ofNat_inj.mp (mul_right_cancel₀ h0 ((h.2.2 z hz).symm.trans (h'.2.2 z hz)))⟩

theorem FieldMap.Weil.add {a : FieldMap Y X} {D E : Divisor X} {G H : Divisor Y}
    (h : a.Weil D G) (g : a.Weil E H) : a.Weil (D+E) (G+H) := by
  intro Q
  obtain ⟨P, e, hp, he⟩ := h Q
  obtain ⟨P', e', hp', he'⟩ := g Q
  obtain ⟨rfl, rfl⟩ := hp.unique hp'
  exact ⟨_, _, hp, by rw [Finsupp.add_apply, Finsupp.add_apply, he, he', mul_add]⟩

theorem FieldMap.Weil.comp {a : FieldMap Y X} {b : FieldMap Z Y} {c : FieldMap Z X}
    (hc : b.f ≫ a.f = c.f) (hi : b.i.comp a.i = c.i)
    {D : Divisor X} {G : Divisor Y} {H : Divisor Z} (h : a.Weil D G) (g : b.Weil G H) :
    c.Weil D H := by
  intro R
  obtain ⟨Q, d, hq, hg⟩ := g R
  obtain ⟨P, e, hp, hh⟩ := h Q
  refine ⟨P, d * e, ⟨Nat.mul_pos hq.1 hp.1, ?_, ?_⟩, ?_⟩
  · rw [← hc, Scheme.Hom.comp_apply, hq.2.1, hp.2.1]
  · intro z hz
    rw [← hi, RingHom.comp_apply, hq.2.2 _ ((map_ne_zero_iff a.i a.i.injective).mpr hz), hp.2.2 z hz, Nat.cast_mul, mul_assoc]
  · rw [hg, hh, Nat.cast_mul, mul_assoc]

-- @supports TanI
-- @proof tani:compose | 8822 | standard
/-- Two codimension-one canonical comparisons compose by multiplication of
ramification indices. The older error remains effective after transport. -/
theorem composeCorrection (a : FieldMap Y X) (b : FieldMap Z Y) (c : FieldMap Z X)
    (hc : b.f ≫ a.f = c.f) (hi : b.i.comp a.i = c.i)
    (ha : CanonicalChange a) (hb : CanonicalChange b)
    (hw : ∀ E : Divisor Y, IntegralDiv E → 0 ≤ E →
      ∃ G : Divisor Z, IntegralDiv G ∧ 0 ≤ G ∧ b.Weil E G) :
    CanonicalChange c := by
  intro K hk
  obtain ⟨J, E, hj, he, h0, hK⟩ := ha K hk
  obtain ⟨I, M, hi', hm, hm0, hJ⟩ := hb J hj
  obtain ⟨G, hg, hg0, hG⟩ := hw E he h0
  refine ⟨I, M + G, hi', ?_, add_nonneg hm0 hg0, ?_⟩
  · intro R
    obtain ⟨m, em⟩ := hm R
    obtain ⟨n, en⟩ := hg R
    exact ⟨m+n, by rw [Finsupp.add_apply, em, en, Int.cast_add]⟩
  · rw [← add_assoc]
    exact FieldMap.Weil.comp hc hi hK (hJ.add hG)

-- @supports TanI
-- @proof tani:effectiveTransport | 8822 | hard
/-- An effective rational Weil divisor has a finite effective rational
transport under normalized algebraic base change. Integral coefficients
stay integral, with no Cartier hypothesis on the individual divisor. -/
theorem effectiveTransport (hx : IsNormal X.S) (a : ConstantChange X Y)
    (B : Divisor X) (hb : 0 ≤ B) (hr : RationalDiv B) :
    ∃ G : Divisor Y, a.toFieldMap.Weil B G ∧ 0 ≤ G ∧ RationalDiv G ∧
      (IntegralDiv B → IntegralDiv G) := by
  choose P e h using preservePrimes hx a
  choose z hz hz' using (fun R : Prime X => exists_order_ne_zero R)
  let g : Prime Y → ℝ := fun Q => (e Q : ℝ) * B (P Q)
  have hfin : (Function.support g).Finite := by
    refine (B.support.finite_toSet.biUnion (fun R _ =>
      finiteOrderSupport (X := Y) (a.i (z R)))).subset ?_
    intro Q hQ
    have hm : P Q ∈ B.support := Finsupp.mem_support_iff.mpr fun h0 =>
      hQ (by simp [g, h0])
    refine Set.mem_iUnion₂.mpr ⟨P Q, hm, ?_⟩
    change ord Q (a.i (z (P Q))) ≠ 0
    rw [(h Q).2.2 _ (hz _)]
    exact mul_ne_zero (by exact_mod_cast (h Q).1.ne') (hz' _)
  refine ⟨Finsupp.ofSupportFinite g hfin, fun Q => ⟨P Q, e Q, h Q, rfl⟩, ?_, ?_, ?_⟩
  · exact fun Q => mul_nonneg (Nat.cast_nonneg _) (hb (P Q))
  · intro Q
    obtain ⟨r, he⟩ := hr (P Q)
    exact ⟨e Q * r, by change g Q = _; simp [g, he]⟩
  · intro hi Q
    obtain ⟨m, he⟩ := hi (P Q)
    exact ⟨e Q * m, by change g Q = _; simp [g, he]⟩

/-- A normalization after extension of constants factors through the
normalization over any algebraic intermediate field. -/
theorem constantFactor (hpr : IsHProjective X.toSpec) (a : ConstantChange X T)
    (l : k →+* L) (e : L →+* Ω) (h₀ : e.comp l = a.i₀)
    (hl : letI := l.toAlgebra; Algebra.IsAlgebraic k L)
    (he : letI := e.toAlgebra; Algebra.IsAlgebraic L Ω) :
    ∃ (Y : Variety L) (b : ConstantChange X Y) (c : ConstantChange Y T),
      b.i₀ = l ∧ c.i₀ = e ∧ c.f ≫ b.f = a.f ∧ c.i.comp b.i = a.i ∧
      (GeometricallyReduced ((Scheme.IdealSheafData.vanishingIdeal
        (⊤ : Closeds (pullback X.toSpec (Spec.map (CommRingCat.ofHom l)) : Scheme.{u}))).subschemeι ≫
          pullback.snd X.toSpec (Spec.map (CommRingCat.ofHom l))) → IsIntegral c.Z) := by
  let α := Spec.map (CommRingCat.ofHom l)
  let β := Spec.map (CommRingCat.ofHom e)
  let p := pullback.fst X.toSpec α
  let q := pullback.snd X.toSpec α
  have hsq : IsPullback p q X.toSpec α := IsPullback.of_hasPullback _ _
  have ha : IsPullback a.b a.c X.toSpec (β ≫ α) := by
    have h : CommRingCat.ofHom l ≫ CommRingCat.ofHom e = CommRingCat.ofHom a.i₀ :=
      CommRingCat.hom_ext h₀
    unfold β α
    rw [← Spec.map_comp,h]
    exact a.square
  obtain ⟨r,hr,hrp⟩ : ∃ r : a.Z ⟶ pullback X.toSpec α, IsPullback r a.c q β ∧ r ≫ p = a.b :=
    ⟨_,ha.of_right' hsq,hsq.lift_fst _ _ _⟩
  have hβ : Flat β := inferInstance
  have : Flat r := MorphismProperty.of_isPullback hr.flip hβ
  have : Surjective r := MorphismProperty.of_isPullback hr.flip (inferInstance : Surjective β)
  have : Surjective a.j := ⟨a.surj⟩
  have : IsNormal T.S := a.normal
  obtain ⟨R,Y,i,m,g,hi,hsi,hq,hn,hp,hm,hg,hred⟩ := Session1.normalize_with_lift
    q (IsProjectiveMorphism.baseChange hpr α) (a.j ≫ r)
  let n := m.f ≫ i
  let W := pullback n r
  let d := pullback.snd n r
  let y := pullback.fst n r
  let j := pullback.lift g a.j (show g ≫ n = a.j ≫ r from hg)
  have hj : j ≫ d = a.j := pullback.lift_snd _ _ _
  have hjy : j ≫ y = g := pullback.lift_fst _ _ _
  have hs : IsPullback y d n r := IsPullback.of_hasPullback _ _
  have hc : IsPullback y (d ≫ a.c) Y.toSpec β := by
    have h' := hs.paste_vert hr
    rwa [show n ≫ q = Y.toSpec by unfold n; rw [Category.assoc,hq,m.projective.2]] at h'
  have : AlgebraicGeometry.IsFinite n := inferInstance
  have : AlgebraicGeometry.IsFinite d := MorphismProperty.of_isPullback hs
    (inferInstance : AlgebraicGeometry.IsFinite n)
  have : AlgebraicGeometry.IsFinite (j ≫ d) := hj.symm ▸ a.finite
  have hjf : AlgebraicGeometry.IsFinite j := AlgebraicGeometry.IsFinite.of_comp j d
  have : Flat y := MorphismProperty.of_isPullback hc.flip hβ
  have hjs : Function.Surjective j :=
    Session1.onto_after_normalization m i y d r hs j (hj.symm ▸ a.surj)
  have hjb := Session1.iso_after_factor j d a.j hj a.bir
  have hn' : Function.Surjective n := hsi.comp (Resolution.surjective m)
  have hnb : IsIso (n.residueFieldMap (genericPoint Y.S)) := by
    apply Session1.residue_iso_of_surjective
    unfold n
    rw [Scheme.Hom.stalkMap_comp]
    have h1 := m.birational.isIso_stalkMap (genericPoint Y.S)
      (by rw [genericPoints_eq_singleton]; exact rfl)
    exact (ConcreteCategory.bijective_of_isIso (m.f.stalkMap (genericPoint Y.S))).surjective.comp
      (i.stalkMap_surjective _)
  have : Surjective y := MorphismProperty.of_isPullback hc.flip (inferInstance : Surjective β)
  have : Surjective j := ⟨hjs⟩
  have : Surjective g := hjy ▸ (inferInstance : Surjective (j ≫ y))
  have : Surjective n := ⟨hn'⟩
  have : Surjective p := MorphismProperty.of_isPullback hsq.flip (inferInstance : Surjective α)
  obtain ⟨b₁,hb₁⟩ := Session1.field_map_of_generic (X := X) (Y := Y)
    (n ≫ p) (map_genericPoint_of_isDominant _)
  obtain ⟨c₁,hc₁⟩ := Session1.field_map_of_generic g (map_genericPoint_of_isDominant _)
  let b : ConstantChange X Y :=
    { f := n ≫ p
      i := b₁
      generic := hb₁
      i₀ := l
      algebraic := hl
      Z := pullback X.toSpec α
      b := p
      c := q
      square := hsq
      j := n
      finite := inferInstance
      surj := hn'
      bir := hnb
      proj := rfl
      «over» := by unfold n; rw [Category.assoc,hq,m.projective.2]
      normal := hn
      projective := hp }
  let c : ConstantChange Y T :=
    { f := g
      i := c₁
      generic := hc₁
      i₀ := e
      algebraic := he
      Z := W
      b := y
      c := d ≫ a.c
      square := hc
      j := j
      finite := hjf
      surj := hjs
      bir := hjb
      proj := hjy
      «over» := by rw [← Category.assoc,hj,a.over]
      normal := a.normal
      projective := a.projective }
  have hf : g ≫ n ≫ p = a.f := by
    rw [← Category.assoc, show g ≫ n = _ from hg, Category.assoc,hrp,a.proj]
  have hcmp : CommRingCat.ofHom b₁ ≫ CommRingCat.ofHom c₁ = CommRingCat.ofHom a.i := by
    apply Spec.map_injective
    apply (cancel_mono (X.S.fromSpecStalk (genericPoint X.S))).mp
    rw [Spec.map_comp,Category.assoc,← hb₁,← Category.assoc,← hc₁,Category.assoc,hf,a.generic]
  refine ⟨Y,b,c,rfl,rfl,hf,congrArg CommRingCat.Hom.hom hcmp,fun h => ?_⟩
  have hir := (IrreducibleSpace.isIrreducible_univ T.S).image j j.continuous.continuousOn
  rw [Set.image_univ,hjs.range_eq] at hir
  have : IrreducibleSpace W := (irreducibleSpace_def _).mpr hir
  have : IsReduced W := Session1.reduced_after_normalization m (hred h) y _ β hc
  exact isIntegral_of_irreducibleSpace_of_isReduced W
private theorem finiteInseparable_aux {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∀ {k : Type u} [Field k] [CharP k p] {X : Variety k},
      IsNormal X.S → IsHProjective X.toSpec → ∀ (a : ConstantChange X Y),
      (letI := a.i₀.toAlgebra; Module.Finite k L ∧ Module.finrank k L = n) →
      (∀ z : L, ∃ e : ℕ, z^(p^e) ∈ Set.range a.i₀) →
      CanonicalChange a.toFieldMap := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k _ _ X hx hpX a hd hi
    letI := a.i₀.toAlgebra
    letI : Fact p.Prime := ⟨hp⟩
    have : Module.Finite k L := hd.1
    have : IsPurelyInseparable k L := (isPurelyInseparable_iff_pow_mem k p).mpr hi
    by_cases h : Function.Surjective (algebraMap k L)
    · have : IsIso (CommRingCat.ofHom a.i₀) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr ⟨a.i₀.injective,h⟩
      have : IsIso a.b := MorphismProperty.of_isPullback a.square.flip
        (inferInstance : IsIso (Spec.map (CommRingCat.ofHom a.i₀)))
      have : Nonempty a.Z := ⟨a.j (genericPoint Y.S)⟩
      have : IsIntegral a.Z := isIntegral_of_isOpenImmersion a.b
      exact integralCanonical hx hpX a this
    obtain ⟨M,hm,hpow,hlt⟩ := Session1.first_step (L := L) hp h
    obtain ⟨V,b,c,hb,hc,hf,hi',_⟩ := constantFactor hpX a (algebraMap k M) (algebraMap M L)
      (RingHom.ext fun x => by rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply k M L]; rfl)
      (by rw [toAlgebra_algebraMap]; infer_instance) (by rw [toAlgebra_algebraMap]; infer_instance)
    have hfM : Module.Finite k M := inferInstance
    have hfL : Module.Finite M L := inferInstance
    have hstep : CanonicalChange b.toFieldMap := by
      rcases primeExtension hp hx b (by rw [hb,toAlgebra_algebraMap]; exact ⟨hfM,hm⟩) (by rw [hb]; exact hpow) with hint|hiso
      · exact integralCanonical hx hpX b hint
      intro D hD
      obtain ⟨E,hE,hDE⟩ := unchangedCanonical hx hpX b hiso (by rw [hb,toAlgebra_algebraMap]; exact hfM) D hD
      exact ⟨E,0,hE,fun P => ⟨0,by simp⟩,le_rfl,by simpa using hDE⟩
    have : CharP M p := charP_of_injective_ringHom (algebraMap k M).injective p
    have hlt' : Module.finrank M L < n := hlt.trans_eq hd.2
    have hrem := ih _ hlt' b.normal b.projective c
      (by rw [hc,toAlgebra_algebraMap]; exact ⟨hfL,rfl⟩)
      (by rw [hc]; exact fun z => IsPurelyInseparable.pow_mem M p z)
    apply composeCorrection b.toFieldMap c.toFieldMap a.toFieldMap hf hi' hstep hrem
    intro D hint h0
    have hrat : RationalDiv D := by
      intro P
      obtain ⟨m,hm⟩ := hint P
      exact ⟨m,by simpa using hm⟩
    obtain ⟨G,hw,hg,_,hgi⟩ := effectiveTransport b.normal c D h0 hrat
    exact ⟨G,hgi hint,hg,hw⟩
-- @supports TanI
-- @proof tani:finiteTower | 8822 | research
/-- Factoring a finite purely inseparable extension into steps of degree p
gives the effective comparison on the normalization of the reduction. -/
theorem finiteInseparable {p : ℕ} [CharP k p] (hp : p.Prime) (hx : IsNormal X.S)
    (hpr : IsHProjective X.toSpec) (a : ConstantChange X Y)
    (hf : letI := a.i₀.toAlgebra; Module.Finite k L)
    (hi : ∀ z : L, ∃ e : ℕ, z^(p^e) ∈ Set.range a.i₀) :
    CanonicalChange a.toFieldMap := by
  letI := a.i₀.toAlgebra
  exact finiteInseparable_aux hp (Module.finrank k L) hx hpr a ⟨hf,rfl⟩ hi

-- @supports TanI
-- @proof tani:finiteStage | 8822 | research
/-- For a geometrically irreducible fibre, some finite purely inseparable
constant extension suffices to make the normalized reduction geometrically
integral. The given normalization over the algebraic closure factors through
this intermediate normal model. -/
theorem finiteStage {p : ℕ} [CharP k p] [IsAlgClosed Ω] (hp : p.Prime)
    (hx : IsNormal X.S) (hpr : IsHProjective X.toSpec) (a : ConstantChange X T) :
    ∃ (L : Type u) (_ : Field L) (Y : Variety L) (b : ConstantChange X Y)
      (c : ConstantChange Y T),
      (letI := b.i₀.toAlgebra; Module.Finite k L) ∧
      (∀ z : L, ∃ e : ℕ, z^(p^e) ∈ Set.range b.i₀) ∧ IsIntegral c.Z ∧
      c.f ≫ b.f = a.f ∧ c.i.comp b.i = a.i ∧ c.i₀.comp b.i₀ = a.i₀ := by
  letI : Fact p.Prime := ⟨hp⟩
  letI := a.i₀.toAlgebra
  have : Algebra.IsAlgebraic k Ω := a.algebraic
  have := isProper_of_isProjectiveMorphism _ hpr
  obtain ⟨L,hL,al,hf,hpi,hred⟩ :=
    exists_finite_purelyInseparable_extension_geometricallyReduced_reduction k X.toSpec
      (by rw [irreducibleComponents_eq_singleton]; exact Set.finite_singleton _)
  let e : L →ₐ[k] Ω := IsAlgClosed.lift
  letI := e.toRingHom.toAlgebra
  have : IsScalarTower k L Ω := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  have he : Algebra.IsAlgebraic L Ω := Algebra.IsAlgebraic.tower_top (K := k) (L := L)
  have h₀ : e.toRingHom.comp (algebraMap k L) = a.i₀ := RingHom.ext fun x => e.commutes x
  obtain ⟨Y,b,c,hb,hc,hf',hi,hint⟩ := constantFactor hpr a (algebraMap k L) e.toRingHom
    h₀ (by rw [toAlgebra_algebraMap]; infer_instance) he
  refine ⟨L,hL,Y,b,c,?_,?_,hint hred,hf',hi,by rw [hb,hc,h₀]⟩
  · rw [hb,toAlgebra_algebraMap]; exact hf
  · rw [hb]
    exact fun z => IsPurelyInseparable.pow_mem k p z


-- @supports TanI
-- @proof tani:geometric | 8822 | hard
/-- Combining the finite purely inseparable stage and the final integral
base change compares the dualizing divisor with the canonical divisor on
the geometric normalization, with effective integral correction. -/
theorem geometricCanonical {p : ℕ} [CharP k p] [IsAlgClosed Ω] (hp : p.Prime)
    (hx : IsNormal X.S) (hpr : IsHProjective X.toSpec) (a : ConstantChange X T)
    (D : Divisor X) (hd : DualCanonical D) :
    ∃ J E : Divisor T, IsCanonical J ∧ IntegralDiv E ∧ 0 ≤ E ∧
      a.toFieldMap.Weil D (J+E) := by
  obtain ⟨J,hJ,hw⟩ := constantCanonical hx hpr a D hd
  exact ⟨J,0,((dualToDifferential a.normal a.projective J).mp hJ).2,
    fun Q => ⟨0,by simp⟩,le_rfl,by simpa using hw⟩

/-- The ordinary generic fibre and the normalized geometric fibre in one
factorization. No assumption that the ordinary generic fibre is smooth. -/
structure GenericStage (F : Normalized π T) where
  Y : Variety U.F
  normal : IsNormal Y.S
  projective : IsHProjective Y.toSpec
  a : FieldMap Y X
  square : IsPullback a.f Y.toSpec π (U.S.fromSpecStalk (genericPoint U.S))
  b : ConstantChange Y T
  constants : b.i₀ = F.i
  «over» : b.f ≫ a.f = F.j ≫ pullback.fst π (point U F.i)
  functionField : b.i.comp a.i = F.incl

def Normalized.totalMap (F : Normalized π T) : FieldMap T X where
  f := F.j ≫ pullback.fst π (point U F.i)
  i := F.incl
  generic := F.generic

-- @supports TanI
-- @proof tani:factor | 8812 | hard
/-- Factoring the normalized geometric fibre through the ordinary generic
fibre gives a normal projective model over the base function field. -/
theorem factorGeneric (hx : IsNormal X.S) (hc : Contraction π)
    (F : Normalized π T) : Nonempty (GenericStage F) := by
  obtain ⟨Y,p,hn,hp,hs,hinj,hgen⟩ := Session1.ordinary_fibre hx hc
  obtain ⟨b,hb,he⟩ := Session1.geometric_square hs F.i
  obtain ⟨e,ha⟩ := Session1.field_map_of_generic p hgen
  have ho : (F.j ≫ b) ≫ p = F.totalMap.f := by rw [Category.assoc,he]; rfl
  have ht : (F.j ≫ b) (genericPoint T.S) = genericPoint Y.S := by
    apply hinj
    rw [← Scheme.Hom.comp_apply,ho,hgen]
    exact Session1.generic_image (i := F.totalMap.i) F.totalMap.generic
  obtain ⟨d,hd⟩ := Session1.field_map_of_generic (F.j ≫ b) ht
  have heq : CommRingCat.ofHom e ≫ CommRingCat.ofHom d = CommRingCat.ofHom F.incl := by
    apply Spec.map_injective
    apply (cancel_mono (X.S.fromSpecStalk (genericPoint X.S))).mp
    rw [Spec.map_comp, Category.assoc, ← ha, ← Category.assoc, ← hd, Category.assoc, ho]
    exact F.totalMap.generic
  let c : ConstantChange Y T :=
    { f := F.j ≫ b
      i := d
      generic := hd
      i₀ := F.i
      algebraic := F.algebraic
      Z := pullback π (point U F.i)
      b := b
      c := pullback.snd π (point U F.i)
      square := hb
      j := F.j
      finite := F.finite
      surj := F.surj
      bir := F.bir
      proj := rfl
      «over» := F.over
      normal := F.normal
      projective := F.proj }
  exact ⟨⟨Y,hn,hp,⟨p,e,ha⟩,hs,c,rfl,ho,congrArg CommRingCat.Hom.hom heq⟩⟩

-- The localization theorem uses the Cartier operator on a GenericStage.
-- It lives in BCHM.Session1.FibreLocalization, imported by BCHM.GenericFibre.

-- @supports TanI
-- @proof tani:sum | 8822 | standard
/-- Ramification-index formulas for the canonical and boundary summands
on both stages combine into one formula for the full adjoint. -/
theorem combineSummands (F : Normalized π T) (S : GenericStage F)
    (K B : Divisor X) (J G : Divisor S.Y) (M N : Divisor T)
    (hk : S.a.Weil K J) (hb : S.a.Weil B G)
    (hm : S.b.toFieldMap.Weil J M) (hn : S.b.toFieldMap.Weil G N) :
    F.totalMap.Weil (K+B) (M+N) := by
  exact FieldMap.Weil.comp S.over S.functionField (hk.add hb) (hm.add hn)

-- @supports TanI
-- @proof tani:cartierAdjoint | 8822 | hard
/-- For a Weil sum which has a Cartier multiple, its codimension-one
transport is the pullback by actual local equations of that multiple.
The transported sum is rational Cartier, regardless of its summands. -/
theorem pullTotalAdjoint (hx : IsNormal X.S) (hc : Contraction π)
    (F : Normalized π T) (D : Divisor X) (G : Divisor T)
    (hd : QCartier D) (h : F.totalMap.Weil D G) :
    Pull F D G ∧ QCartier G := by
  obtain ⟨m, hm, hcD⟩ := hd
  have ht (Q : Prime T) (t : X.F) (hl : LocalEquation (m • D) (F.totalMap.f Q.val) t) :
      (m • G) Q = (ord Q (F.incl t) : ℝ) := by
    obtain ⟨P, e, hi, he⟩ := h Q
    obtain ⟨V, hxV, hne, heq⟩ := hl
    have hpV : P.val ∈ V := hi.2.1 ▸ hxV
    have ho : (ord Q (F.incl t) : ℝ) = (e : ℝ) * (ord P t : ℝ) := by
      exact_mod_cast hi.2.2 t hne
    rw [ho, ← heq P hpV, Finsupp.smul_apply, Finsupp.smul_apply, he,
      nsmul_eq_mul, nsmul_eq_mul, mul_left_comm]
  have hpos : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  constructor
  · refine ⟨1, fun _ => m • D, fun _ => (m : ℝ)⁻¹, fun _ => hcD, ?_, ?_⟩
    · simp [← Nat.cast_smul_eq_nsmul ℝ m D, inv_smul_smul₀ hpos]
    · intro Q
      obtain ⟨V, t, hv, hne, he⟩ := hcD (F.totalMap.f Q.val)
      have heq := ht Q t ⟨V, hv, hne, he⟩
      refine ⟨fun _ => t, fun _ => ⟨V, hv, hne, he⟩, ?_⟩
      simp [← heq, Finsupp.smul_apply, nsmul_eq_mul, inv_mul_cancel_left₀ hpos]
  · refine ⟨m, hm, fun x => ?_⟩
    obtain ⟨V, t, hv, hne, he⟩ := hcD (F.totalMap.f x)
    exact ⟨F.totalMap.f ⁻¹ᵁ V, F.incl t, hv, (map_ne_zero_iff F.incl F.incl.injective).mpr hne,
      fun Q hQ => ht Q t ⟨V, hQ, hne, he⟩⟩

end BCHM.Generic
end
end

