module

public import BCHM.Session5.FieldParameters
public import BCHM.Session5.FieldRational
public import BCHM.Session5.FieldGeometry
import BCHM.Session2.DilutionRegular
import BCHM.Session2.Sections
import Mathlib.AlgebraicGeometry.PullbackCarrier
import BCHM.Session1.Restriction
import BCHM.Session1.ProjectiveAmple
import BCHM.Session2.ResolutionPolar
import BCHM.Session5.Ample
import BCHM.Session5.Box
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Real.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing
import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization
import StacksFrontier.AlgebraicGeometry.Properties.Regular
import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic

/-! Over an algebraically closed field a prime stays geometrically
irreducible. In particular two branches upstairs cannot lie over the
same prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical TensorProduct
universe u
namespace BCHM.NV.ScalarExtension
variable {k L : Type u} [Field k] [Field L]
variable {X : Variety k} {Y : Variety L} {p : Y.S ⟶ X.S}

theorem regularFactorial (hx : IsNormal X.S) (hr : Regular X) : QFactorial X := by
  intro D hD
  choose c hc using hD
  have h : D = ∑ P ∈ D.support, c P • P.divisor := by
    ext P
    rw [Finset.sum_apply',Finset.sum_eq_single P]
    · simp [Prime.divisor,hc P,zsmul_eq_mul]
    · intro Q _ hne
      simp [Prime.divisor,hne]
    · intro hp
      simp [Finsupp.notMem_support_iff.mp hp,← hc]
  refine ⟨1,one_pos,?_⟩
  rw [one_smul,h]
  exact Comparison.cartierSum _ _ (fun i =>
    Comparison.cartierInt (Dilution.primeCartierOnRegular hx hr i) _)

theorem fibreGeneric [Algebra k L] [IsAlgClosed k]
    (h : IsPullback p Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (x : X.S) : ∃ y : Y.S, p y = x ∧ ∀ z : Y.S, p z = x → y ⤳ z := by
  let u := X.S.fromSpecResidueField x
  obtain ⟨a,ha⟩ := Spec.map_surjective (u ≫ X.toSpec)
  let F : Type u := X.S.residueField x
  let : Algebra k F := a.hom.toAlgebra
  let R := L ⊗[k] F
  have : IsDomain R := Bounded.tensorDomain k L F
  let d : CommRingCat.of L ⟶ CommRingCat.of R := CommRingCat.ofHom (algebraMap L R)
  let e : CommRingCat.of F ⟶ CommRingCat.of R := CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  have sq : IsPullback (Spec.map e) (Spec.map d) (u ≫ X.toSpec)
      (Spec.map (CommRingCat.ofHom (algebraMap k L))) := by
    rw [← ha]
    exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k L F).flip
  let b := h.lift (Spec.map e ≫ u) (Spec.map d) (by rw [Category.assoc,sq.w])
  have hb : IsPullback (Spec.map e) b u p := sq.of_bot' h
  have him : Set.range b = p ⁻¹' {x} := by
    rw [← hb.isoPullback_hom_snd]
    change Set.range ((pullback.snd u p) ∘ hb.isoPullback.hom) = _
    have hs : Function.Surjective hb.isoPullback.hom := hb.isoPullback.hom.homeomorph.surjective
    rw [hs.range_comp,Scheme.Pullback.range_snd,Scheme.range_fromSpecResidueField]
  let y := genericPoint (Spec (.of R))
  refine ⟨b y,show b y ∈ p ⁻¹' {x} by rw [← him]; exact Set.mem_range_self y,?_⟩
  intro z hz
  obtain ⟨w,rfl⟩ := (show z ∈ Set.range b from him.symm ▸ (show z ∈ p ⁻¹' {x} from hz))
  exact (genericPoint_specializes w).map b.continuous

theorem primeUnique [Algebra k L] [IsAlgClosed k] [IsDominant p]
    (h : IsPullback p Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (P : Prime X) (Q Q' : Prime Y) (hq : p Q.val = P.val) (hq' : p Q'.val = P.val) :
    Q = Q' := by
  obtain ⟨y,hy,hs⟩ := fibreGeneric h P.val
  have hu (A : Prime Y) (ha : p A.val = P.val) : A.val = y := by
    by_contra hn
    have hlt : A.val < y := ⟨Scheme.le_iff_specializes.mpr (hs _ ha),
      fun hle => hn ((Scheme.le_iff_specializes.mp hle).antisymm (hs _ ha)).eq⟩
    have hz := Order.coheight_strictAnti hlt
      ((Order.coheight_anti hlt.le).trans_lt (by simp [A.property]))
    rw [A.property] at hz
    refine hz.not_ge (oneLe _ fun he => ?_)
    have hp := P.property
    rw [← hy,he,map_genericPoint_of_isDominant,
      show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at hp
    contradiction
  exact Subtype.ext ((hu Q hq).trans (hu Q' hq').symm)

variable {T : Divisor X →ₗ[ℝ] Divisor Y}

theorem ExtendsDivisor.nonneg [Flat p] [IsDominant p] (ht : ExtendsDivisor p T)
    {D : Divisor X} (hd : 0 ≤ D) : 0 ≤ T D := by
  intro Q
  by_cases h : p Q.val = genericPoint X.S
  · exact (ht.generic D Q h).ge
  rw [ht.prime D Q ⟨_,imagePrime p Q h⟩ rfl]
  exact hd _

theorem ExtendsDivisor.ltOne [Flat p] [IsDominant p] (ht : ExtendsDivisor p T)
    {D : Divisor X} (hd : ∀ P, D P < 1) (Q : Prime Y) : T D Q < 1 := by
  by_cases h : p Q.val = genericPoint X.S
  · rw [ht.generic D Q h]; exact zero_lt_one
  rw [ht.prime D Q ⟨_,imagePrime p Q h⟩ rfl]
  exact hd _

theorem ExtendsDivisor.branch [Algebra k L] [IsAlgClosed k] [Flat p] [IsDominant p]
    (ht : ExtendsDivisor p T)
    (h : IsPullback p Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (P : Prime X) (Q : Prime Y) (hq : p Q.val = P.val) :
    T P.divisor = Q.divisor := by
  ext Q'
  by_cases he : Q = Q'
  · subst Q'
    rw [ht.prime _ Q P hq]
    simp [Prime.divisor]
  have hz : Q.divisor Q' = 0 := by simp [Prime.divisor,he]
  rw [hz]
  by_cases hg : p Q'.val = genericPoint X.S
  · exact ht.generic _ _ hg
  let A : Prime X := ⟨_,imagePrime p Q' hg⟩
  have ha : P ≠ A := fun e => he (primeUnique h P Q Q' hq (congrArg Subtype.val e.symm))
  rw [ht.prime _ Q' A rfl]
  simp [Prime.divisor,ha]

theorem equation {τ : X.F →+* Y.F} {D : Divisor X} {E : Divisor Y}
    (he : ExtendsEquation p τ D E) {y : Y.S} {f : X.F}
    (hf : LocalEquation D (p y) f) : LocalEquation E y (τ f) := by
  obtain ⟨O,ho,hf,hd⟩ := hf
  exact ⟨p ⁻¹ᵁ O,ho,(map_ne_zero_iff _ τ.injective).mpr hf,
    fun Q hQ => he Q f ⟨O,hQ,hf,hd⟩⟩

theorem cartier {τ : X.F →+* Y.F} {D : Divisor X} {E : Divisor Y}
    (he : ExtendsEquation p τ D E) (hd : Cartier D) : Cartier E := by
  intro y
  obtain ⟨O,f,ho,hf,h⟩ := hd (p y)
  obtain ⟨A,ha,hne,h'⟩ := equation (y:=y) (f:=f) he ⟨O,ho,hf,h⟩
  exact ⟨A,τ f,ha,hne,h'⟩

attribute [local instance] Variety.scalars

theorem crossings [Algebra k L] [IsAlgClosed k] [PerfectField L] [Flat p] [IsDominant p]
    (ht : ExtendsDivisor p T)
    (hx : IsNormal X.S) (hr : Regular X) (hy : Regular Y) {τ : X.F →+* Y.F}
    (h : IsPullback p Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (hτ : Y.S.fromSpecStalk (genericPoint Y.S) ≫ p =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (hc : ∀ x, τ (algebraMap k X.F x) = algebraMap L Y.F (algebraMap k L x))
    (he : ∀ D, Cartier D → ExtendsEquation p τ D (T D))
    {n : ℕ} (hn : topologicalKrullDim X.S = n) (hn' : topologicalKrullDim Y.S = n)
    {B : Divisor X} (hb : ∀ x, SNCAt B x) (y : Y.S) : SNCAt (T B) y := by
  obtain ⟨_,r,t,hr',ht',j,hj,hj'⟩ := hb (p y)
  obtain ⟨m,s,k',hm,hs,hk⟩ := parameters hy h hτ hc hn hn' y t hr' ht'
  let S := {Q : Prime Y // T B Q ≠ 0 ∧ y ∈ Q.locus}
  let A := {P : Prime X // B P ≠ 0 ∧ p y ∈ P.locus}
  have hP (Q : S) : ∃ P : A, p Q.val.val = P.val.val := by
    have hu : p Q.val.val ≠ genericPoint X.S :=
      fun hu => Q.property.1 (ht.generic _ _ hu)
    let P : Prime X := ⟨_,imagePrime p _ hu⟩
    exact ⟨⟨P,(ht.prime B Q.val P rfl).symm.trans_ne Q.property.1,
      specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr Q.property.2).map
        p.continuous)⟩,rfl⟩
  choose f hf using hP
  have hinj : Function.Injective f := by
    intro Q Q' hq
    exact Subtype.ext (primeUnique h (f Q).val Q.val Q'.val (hf Q) (hq.symm ▸ hf Q'))
  refine ⟨hy y,m,s,hm,hs,k' ∘ j ∘ f,k'.injective.comp (hj.comp hinj),fun Q => ?_⟩
  change LocalEquation Q.val.divisor y (algebraMap _ Y.S.functionField (s (k' (j (f Q)))))
  rw [hk,compatible_stalk hτ,← ht.branch h (f Q).val Q.val (hf Q)]
  exact equation (he _ (Dilution.primeCartierOnRegular hx hr _)) (hj' (f Q))

end BCHM.NV.ScalarExtension
end

/-! Pull the affine generating opens through an affine morphism, then
clear poles on the new base chart without enlarging the generating locus. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.ScalarExtension
open Session1
variable {k L : Type u} [Field k] [Field L]
variable {X U : Variety k} {Y V : Variety L}
variable {π : X.S ⟶ U.S} {q : Y.S ⟶ V.S} {p : Y.S ⟶ X.S} {τ : X.F →+* Y.F}
variable {T : Divisor X →ₗ[ℝ] Divisor Y} {D : Divisor X}

/-- The local frame calculation of Session1.FibreAmple. -/
private theorem sectionFramePower {m : ℕ} (hx : IsNormal X.S) {U : X.S.Opens} {x : X.S} (hxU : x ∈ U)
    {s a : X.F} (hs : s ≠ 0) (hs' : IsSection D U m s) (ha : LocalEquation D x a) :
    ∃ v : X.S.presheaf.stalk x, algebraMap _ X.S.functionField v = s*a^m ∧
      (IsUnit v ↔ GeneratesAt D m s x) := by
  obtain ⟨V, hv, ha, he⟩ := ha
  let W := U ⊓ V
  have hW : x ∈ W := ⟨hxU,hv⟩
  have : Nonempty W := ⟨⟨x,hW⟩⟩
  have eqn (P : Prime X) (hP : P.val ∈ W) :
      (ord P s : ℝ) + (↑m : ℝ)*D P = (ord P (s*a^m) : ℝ) := by
    rw [he P hP.2, ord, ord, ord, Scheme.ord_mul hs (pow_ne_zero _ ha),
      Scheme.ord_pow,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  obtain ⟨z, hz, _⟩ := regularInCodimensionOne hx W (s*a^m) (fun P hP => by
    have hh := (unroundedSectionTest D U _ _ hs).mp hs' P hP.1
    rw [eqn P hP] at hh
    exact_mod_cast hh)
  have hh := (X.S.algebraMap_germ_eq_germToFunctionField hW z).trans hz
  refine ⟨_, hh, ?_, ?_⟩
  · intro hu
    refine ⟨hs, X.S.basicOpen z, (X.S.mem_basicOpen z x hW).mpr hu, fun P hP => ?_⟩
    have hw := X.S.basicOpen_le z hP
    rw [eqn P hw, ← hz, ord]
    exact_mod_cast Scheme.ord_eq_zero_of_mem_basicOpen (⟨P.val,hw⟩ : W) hP
  · rintro ⟨_, B, hb, hg⟩
    obtain ⟨v, hu, h'⟩ := germ_unit_of_order_zero hx (V := W ⊓ B) ⟨hW,hb⟩ _
      (mul_ne_zero hs (pow_ne_zero _ ha)) (fun P hP => by
        have h := hg P hP.2
        rw [eqn P hP.1] at h
        exact_mod_cast h)
    rwa [FaithfulSMul.algebraMap_injective _ _ (hh.trans h'.symm)]


theorem ampleLocal (hy : IsNormal Y.S) {H : Divisor Y} (hh : Cartier H)
    (h : ∀ y : Y.S, ∃ (O : V.S.Opens) (m : ℕ) (s : Y.F) (A : Y.S.Opens),
      0 < m ∧ IsSection H (q ⁻¹ᵁ O) m s ∧ y ∈ A ∧ IsAffineOpen A ∧
      ∀ z : Y.S, z ∈ A ↔ q z ∈ O ∧ GeneratesAt H m s z) :
    AmpleCartier q H := by
  refine ⟨hh,fun W y hyW => ?_⟩
  obtain ⟨O,m,s,A,hm,hs,hyA,hA,hgen⟩ := h y
  obtain ⟨hyO,hs0,_⟩ := (hgen _).mp hyA
  obtain ⟨b,hb,hyb⟩ := W.property.exists_basicOpen_le (V:=O) ⟨q y,hyO⟩ hyW
  let r := q.app W.val b
  have hr : Y.S.basicOpen r = q ⁻¹ᵁ V.S.basicOpen b := (Scheme.preimage_basicOpen q b).symm
  have hyr : y ∈ Y.S.basicOpen r := by rw [hr]; exact hyb
  have hr0 : r ≠ 0 := by
    intro he
    rw [he,Scheme.basicOpen_zero] at hyr
    exact hyr.elim
  have : Nonempty (q ⁻¹ᵁ W.val) := ⟨⟨y,hyW⟩⟩
  have hrO : Y.S.basicOpen r ≤ q ⁻¹ᵁ O := by
    rw [hr]
    exact fun z hz => hb hz
  have hsec : IsSection H (Y.S.basicOpen r) m s :=
    (unroundedSectionTest _ _ _ _ hs0).mpr fun P hp =>
      (unroundedSectionTest _ _ _ _ hs0).mp hs P (hrO hp)
  obtain ⟨t,ht,hg⟩ := Resolution.extend_basic hy H H _ r hr0 m s s hs0 hs0 hsec
    (fun _ _ => rfl)
  refine ⟨m,t,A ⊓ Y.S.basicOpen r,hm,ht,⟨hyA,hyr⟩,?_,fun z => ?_⟩
  · have : IsAffine A := hA
    have := V.quasiProjective.isSeparated
    have : IsAffineHom (A.ι ≫ q) := IsAffineHom.of_comp _ V.toSpec
    have hu : IsAffineOpen (A.ι ⁻¹ᵁ q ⁻¹ᵁ V.S.basicOpen b) :=
      (W.property.basicOpen b).preimage (A.ι ≫ q)
    rw [← A.ι.isAffineOpen_iff_of_isOpenImmersion,A.ι.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι] at hu
    rw [hr]
    exact hu
  · constructor
    · rintro ⟨hz,hz'⟩
      have hw := Y.S.basicOpen_le r hz'
      exact ⟨hw,(hg z hw).mpr ⟨hz',((hgen z).mp hz).2⟩⟩
    rintro ⟨hw,hz⟩
    obtain ⟨hz',hz⟩ := (hg z hw).mp hz
    exact ⟨(hgen z).mpr ⟨hrO hz',hz⟩,hz'⟩

variable [Flat p] [IsDominant p]

theorem amplePull [IsAffineHom p] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hτ : Y.S.fromSpecStalk (genericPoint Y.S) ≫ p =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (ht : ExtendsDivisor p T) (he : ExtendsEquation p τ D (T D))
    (hu : UnramifiedPrime p) {j : V.S ⟶ U.S} (hπ : p ≫ π = q ≫ j)
    (ha : AmpleCartier π D) : AmpleCartier q (T D) := by
  refine ampleLocal hy (cartier he ha.1) (fun y => ?_)
  obtain ⟨O,ho,hyo,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (π (p y)))
  obtain ⟨m,s,A,hm,hs,hyA,hA,hgen⟩ := ha.2 ⟨O,ho⟩ (p y) hyo
  have hs0 := ((hgen _).mp hyA).2.1
  have hs' : τ s ≠ 0 := (map_ne_zero_iff _ τ.injective).mpr hs0
  have hcomp (z : Y.S) : π (p z) = j (q z) := congrArg (fun u : Y.S ⟶ U.S => u z) hπ
  have hsec : IsSection (T D) (p ⁻¹ᵁ π ⁻¹ᵁ O) m (τ s) := by
    refine (unroundedSectionTest _ _ _ _ hs').mpr fun Q hQ => ?_
    by_cases hg : p Q.val = genericPoint X.S
    · rw [ht.generic _ _ hg,genericOrder hτ _ hg _ hs0]
      simp
    let P : Prime X := ⟨_,imagePrime p Q hg⟩
    rw [ht.prime _ _ P rfl,primeOrder hx hy hτ hu Q P.property _ hs0]
    exact (unroundedSectionTest _ _ _ _ hs0).mp hs P hQ
  refine ⟨j ⁻¹ᵁ O,m,τ s,p ⁻¹ᵁ A,hm,?_,hyA,hA.preimage p,fun z => ?_⟩
  · rw [show q ⁻¹ᵁ j ⁻¹ᵁ O = p ⁻¹ᵁ π ⁻¹ᵁ O by
      change (q ≫ j) ⁻¹ᵁ O = (p ≫ π) ⁻¹ᵁ O
      rw [hπ]]
    exact hsec
  change p z ∈ A ↔ j (q z) ∈ O ∧ _
  rw [hgen,← hcomp]
  refine and_congr_right fun hz => ?_
  obtain ⟨W,a,hw,ha0,ha'⟩ := ha.1 (p z)
  have hf : LocalEquation D (p z) a := ⟨W,hw,ha0,ha'⟩
  obtain ⟨u,hu,eu⟩ := sectionFramePower hx (x:=p z) hz hs0 hs hf
  obtain ⟨v,hv,ev⟩ := sectionFramePower hy (x:=z) hz hs' hsec (equation he hf)
  have heq : p.stalkMap z u = v := by
    apply IsFractionRing.injective (Y.S.presheaf.stalk z) Y.S.functionField
    rw [compatible_stalk hτ,hu,map_mul,map_pow,hv]
  rw [← eu,← ev,← heq]
  exact (isUnit_map_iff (p.stalkMap z).hom _).symm

theorem bigPull [IsAffineHom p] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hτ : Y.S.fromSpecStalk (genericPoint Y.S) ≫ p =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (ht : ExtendsDivisor p T) (he : ∀ D, Cartier D → ExtendsEquation p τ D (T D))
    (hu : UnramifiedPrime p) {j : V.S ⟶ U.S} (hπ : p ≫ π = q ≫ j)
    (hb : Big π D) : Big q (T D) := by
  obtain ⟨A,⟨r,c,H,hh,hA⟩,hle⟩ := hb
  refine ⟨T A,⟨r,c,T ∘ H,fun i => ⟨(hh i).1,amplePull hx hy hτ ht
    (he _ (hh i).2.1) hu hπ (hh i).2⟩,?_⟩,?_⟩
  · rw [hA,map_sum]
    simp only [map_smul,Function.comp_apply]
  · have h := ht.nonneg (sub_nonneg.mpr hle)
    rwa [map_sub,sub_nonneg] at h

theorem pseudoPull [IsAlgClosed k] [IsAlgClosed L]
    (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hπ : ProjectiveOver π) (hq : ProjectiveOver q)
    (ht : ∀ E, Cartier E → Cartier (T E)) (hb : ∀ E, Big π E → Big q (T E))
    (hd : PseudoEffective π D) :
    PseudoEffective q (T D) := by
  have hc {A : Divisor X} (ha : RCartier A) : RCartier (T A) := by
    obtain ⟨n,c,G,hG,rfl⟩ := ha
    exact ⟨n,c,T ∘ G,fun i => ht _ (hG i),by simp⟩
  refine ⟨hc hd.1,fun H hH ε hε => ?_⟩
  obtain ⟨A,hA,_⟩ := effectiveAmple hx hπ
  obtain ⟨δ,hδ,ho⟩ := ampleOpen q hq hy _ _ (Session5.scaleAmple hH hε) (hc (realCartier hA.1))
  obtain ⟨t,ht,ht'⟩ := exists_between hδ
  obtain ⟨M,hM,hle⟩ := hb _ (hd.2 _ (ampleOfCartier hA) t ht)
  rw [map_add,map_smul] at hle
  have h := (Session5.nefOfAmple hM).2 _ (ho (-t) (by rwa [abs_neg,abs_of_pos ht])) 1 one_pos
  rw [one_smul,neg_smul] at h
  refine ⟨_,h,?_⟩
  have h' := add_le_add hle (le_refl (ε • H + -(t • T A)))
  rwa [show T D + t • T A + (ε • H + -(t • T A)) = T D + ε • H by abel] at h'

end BCHM.NV.ScalarExtension
end

/-! Field reduction for nonvanishing, after passage to a log resolution. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical TensorProduct
universe u
namespace BCHM.NV.ScalarExtension

/-- Adjoin independent variables indexed by the real numbers before
taking the algebraic closure, as in Session1.BBGround. -/
theorem largeField (k : Type u) [Field k] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L), IsAlgClosed L ∧ Uncountable L := by
  let R := MvPolynomial ℝ k
  let F := FractionRing R
  let L := AlgebraicClosure F
  let : Algebra k L := ((algebraMap F L).comp (algebraMap k F)).toAlgebra
  have hi : Function.Injective (fun x : ℝ => algebraMap F L (algebraMap R F (MvPolynomial.X x))) :=
    (algebraMap F L).injective.comp ((IsFractionRing.injective R F).comp MvPolynomial.X_injective)
  exact ⟨L,inferInstance,inferInstance,inferInstance,hi.uncountable⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}

theorem kltBound {K B : Divisor X} (h : SubPair K B) (hb : ∀ x, SNCAt B x) :
    Klt K B ↔ ∀ P, B P < 1 := by
  obtain ⟨D,hD,_,he⟩ := pullbackExists h.1 h.1 (Modification.identity X) _ h.2.2
  rw [show D = K+B from Finsupp.ext fun P => he P P rfl] at hD
  exact kltOnResolution _ _ h _ h.1 K B h.2.1
    (fun _ _ h => congrArg K (Subtype.ext h)) hD hb

set_option maxHeartbeats 1600000 in
theorem effective (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L]
    {p : ℕ} (hr : InRange p X) (hπ : ProjectiveOver π) (hs : Function.Surjective π)
    (hreg : Regular X) (K B : Divisor X) (hB : ∀ x, SNCAt B x)
    (hk : KltPair K B) (hb : Big π B) (hd : PseudoEffective π (K+B))
    (ih : ∀ (T V : Variety L) (f : T.S ⟶ V.S), InRange p T →
      topologicalKrullDim T.S = topologicalKrullDim X.S → ProjectiveOver f →
      Function.Surjective f → QFactorial T → ∀ A G : Divisor T,
      KltPair A G → Big f G → PseudoEffective f (A+G) → EffectiveOver f (A+G)) :
    EffectiveOver π (K+B) := by
  let Y := extend L X
  let V := extend L U
  let i := proj L X
  let j := proj L U
  have h := square L X
  have hi : Function.Surjective i := fun x =>
    (fibreGeneric h x).imp fun _ hz => hz.1
  have : Surjective i := ⟨hi⟩
  have : Flat i := MorphismProperty.of_isPullback h.flip inferInstance
  have : IsAffineHom i := MorphismProperty.of_isPullback h.flip inferInstance
  have hdim : topologicalKrullDim Y.S = topologicalKrullDim X.S := dimExtend L X
  have hrY : Regular Y := regularExtend L hreg
  have hx := hk.1.1
  have hy : IsNormal Y.S := isNormal_of_isRegular _ (((isRegular_tfae Y.S).out 1 2 rfl rfl).mpr
    ⟨inferInstance,hrY⟩)
  obtain ⟨q,hq,hsq,hq'⟩ := projectiveExtend L π hπ hs
  obtain ⟨τ,φ,hτ,hφ,hpure⟩ := tensorMap i h
  have hc := constants hpure
  obtain ⟨n,hn,_⟩ := hk.1.2.1
  have hu := unramified hx hrY h hτ hc hn (hdim.trans hn)
  obtain ⟨T,ht,hEq⟩ := divisorMap hx hy hτ hu
  have he (E) (_ : Cartier E) := hEq E
  have hcar (E) (hE : Cartier E) : Cartier (T E) := cartier (he E hE) hE
  have hbig (E) (hE : Big π E) : Big q (T E) := bigPull hx hy hτ ht he hu hq'.w hE
  have hsub : SubPair (T K) (T B) :=
    ⟨hy,canonical hx hy h hτ hc hdim hB hk.1.2.1 (hEq K),
      Dilution.realCartierOnRegular hy hrY _⟩
  have hsnc := crossings ht hx hreg hrY h hτ hc he hn (hdim.trans hn) hB
  have hk' : KltPair (T K) (T B) := ⟨hsub,ht.nonneg hk.2.1,(kltBound hsub hsnc).mpr
    (ht.ltOne ((kltBound hk.1 hB).mp hk.2.2))⟩
  have hd' := pseudoPull hx hy hπ hq hcar hbig hd
  have hdesc := descends hx hy h hi j (square L U) hq'.w hτ hφ hpure T he
  refine hdesc.real hcar hd.1 ?_
  rw [map_add] at hd' ⊢
  exact ih Y V q ⟨hr.1,hdim.trans_lt hr.2⟩ hdim hq hsq (regularFactorial hy hrY)
    _ _ hk' (hbig _ hb) hd'

end BCHM.NV.ScalarExtension
end
