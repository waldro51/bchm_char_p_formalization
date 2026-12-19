module
public import BCHM.Session2.AdjunctionRatio
public import Mathlib.RingTheory.Kaehler.Polynomial
public import BCHM.Session2.AdjunctionTameFibre
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import BCHM.Session3.ParameterForms
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Tame logarithmic ramification in codimension one.
Replacing a parameter by a function of order e multiplies the
logarithmic differential by a unit reducing to e. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
variable {k : Type u} [Field k] {X : Variety k} {d : ℕ}
attribute [local instance] Variety.scalars

theorem powerWedge (e : ℕ) (u t : X.F) (a : Fin d → X.F) :
    wedge X (Fin.cons (u*t^e) a) =
      (u*e*t^(e-1)) • wedge X (Fin.cons t a) + t^e • wedge X (Fin.cons u a) := by
  let A := exteriorPower.ιMulti X.F (d+1) (M := KaehlerDifferential k X.F)
  let v := fun i => D k X.F (a i)
  have h (x : X.F) : wedge X (Fin.cons x a) = A.curryLeft (D k X.F x) v := by
    have h₀ : (fun i => D k X.F (Fin.cons (α := fun _ => X.F) x a i)) = Fin.cons (D k X.F x) v := by
      funext i
      cases i using Fin.cases <;> simp [v]
    unfold wedge
    rw [h₀]
    rfl
  rw [h,h,h,Derivation.leibniz,Derivation.leibniz_pow,
    ← Nat.cast_smul_eq_nsmul X.F,← mul_smul,← mul_smul,
    map_add,map_smul,map_smul]
  rfl

theorem tameUnit {R : Type u} [CommRing R] [IsLocalRing R] [Algebra k R] [CharZero k]
    (e : ℕ) (he : e ≠ 0) {w : R} (h : w-e ∈ IsLocalRing.maximalIdeal R) :
    IsUnit w := by
  by_contra hn
  have hu : IsUnit (e : R) := by
    simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero (R := k) |>.mpr he)).map (algebraMap k R)
  have hm := (IsLocalRing.maximalIdeal R).sub_mem (show w ∈ IsLocalRing.maximalIdeal R from hn) h
  rw [sub_sub_cancel] at hm
  exact hm hu

theorem logFactor [CharZero k] (hx : IsNormal X.S) (P : Prime X)
    (b : X.S.presheaf.stalk P.val) (hb : Ideal.span {b} = IsLocalRing.maximalIdeal _)
    (a : Fin d → X.S.presheaf.stalk P.val)
    (h : letI := X.stalkScalars P.val
         Submodule.span (X.S.presheaf.stalk P.val) (Set.range fun i =>
           D k (X.S.presheaf.stalk P.val)
             (Fin.cons (α := fun _ => X.S.presheaf.stalk P.val) b a i)) = ⊤)
    (q : X.F) (hq : 1 ≤ ord P q) :
    let ι := algebraMap (X.S.presheaf.stalk P.val) X.S.functionField
    ∃ (e : ℕ) (w : X.S.presheaf.stalk P.val), e ≠ 0 ∧ ord P q = e ∧
      IsUnit w ∧ w - e ∈ IsLocalRing.maximalIdeal _ ∧
      wedge X (Fin.cons q (ι ∘ a)) =
        (q/ι b * ι w) • wedge X (Fin.cons (ι b) (ι ∘ a)) := by
  let R := X.S.presheaf.stalk P.val
  let ι := algebraMap R X.S.functionField
  have := primeStalkDVR hx P
  have hb' : Irreducible b := (IsDiscreteValuationRing.irreducible_iff_uniformizer b).mpr hb.symm
  have hb₀ : ι b ≠ 0 := Scheme.algebraMap_functionField_ne_zero hb'.ne_zero
  have hq₀ : q ≠ 0 := fun h => by simp [ord,h] at hq
  obtain ⟨r,hr⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := P.val) q).mpr
    (zero_le_one.trans hq)
  have hr₀ : r ≠ 0 := fun h => hq₀ (by rw [← hr,h,map_zero])
  obtain ⟨e,u,he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr₀ hb'
  have h₀ : ord P q = e := by
    rw [ord,← hr,Scheme.ord_algebraMap_eq_of_eq_unit_mul_pow r u hb' e he]
  have he₀ : e ≠ 0 := by omega
  obtain ⟨c,hc⟩ := stalk_frame_unit P.val (Fin.cons b a) h P (specializes_refl _) (Fin.cons u.val a)
  have hcons (x : R) : (fun i => ι (Fin.cons (α := fun _ => R) x a i)) =
      Fin.cons (ι x) (ι ∘ a) := by
    ext i
    cases i using Fin.cases <;> simp
  change wedge X (fun i => ι (Fin.cons (α := fun _ => R) u.val a i)) =
    ι c • wedge X (fun i => ι (Fin.cons (α := fun _ => R) b a i)) at hc
  rw [hcons,hcons] at hc
  let w : R := e+b*c*(u⁻¹).val
  have hw : w-e ∈ IsLocalRing.maximalIdeal R := by
    unfold w
    rw [add_sub_cancel_left,← hb]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  let := X.stalkScalars P.val
  refine ⟨e,w,he₀,h₀,tameUnit (k := k) e he₀ hw,hw,?_⟩
  have ht : q = ι u.val * (ι b)^e := by rw [← hr,he,map_mul,map_pow]
  rw [ht,powerWedge,hc,smul_smul,← add_smul]
  congr 1
  unfold w
  rw [map_add,map_natCast,map_mul,map_mul]
  have hu : ι u.val * ι (u⁻¹).val = 1 := by rw [← map_mul,Units.mul_inv,map_one]
  rw [← pow_sub_one_mul he₀,← mul_assoc (ι u.val),mul_div_cancel_right₀ _ hb₀]
  linear_combination -(ι b * (ι b)^(e-1)*ι c) * hu

end BCHM.Adjunction.Tame
end

/-! Spanning differentials ascend through a localization or a
separable field extension. -/
@[expose] public noncomputable section
open Module KaehlerDifferential IsLocalRing
open scoped Classical TensorProduct
universe u
namespace BCHM.Adjunction.Tame
variable {k S T A F L : Type u} [Field k] [CommRing S] [CommRing T] [CommRing A]
  [Field F] [Field L] {n : ℕ}

theorem charZeroField (k F : Type u) [Field k] [CharZero k] [Field F] [Algebra k F] :
    CharZero F := by
  constructor
  intro a b h
  apply Nat.cast_injective (R := k)
  apply (algebraMap k F).injective
  simpa using h

theorem finiteExtension [Algebra S F] [Algebra S A] [Module.Finite S A] [Algebra F L]
    (ρ : A →+* L) (hρ : ∀ s, ρ (algebraMap S A s) = algebraMap F L (algebraMap S F s))
    (hh : ∀ x : L, ∃ a b : A, ρ b ≠ 0 ∧ ρ b*x = ρ a) :
    Module.Finite F L := by
  let : Algebra S L := ((algebraMap F L).comp (algebraMap S F)).toAlgebra
  have : IsScalarTower S F L := IsScalarTower.of_algebraMap_eq' rfl
  let r : A →ₐ[S] L := { ρ with commutes' := hρ }
  let p : F ⊗[S] A →ₐ[F] L := AlgHom.liftEquiv S F A L r
  have hp (a : A) : p (1 ⊗ₜ[S] a) = ρ a := (AlgHom.liftEquiv_tmul _ _ _).trans (one_smul _ _)
  have : Module.Finite F p.range :=
    Module.Finite.of_surjective p.rangeRestrict.toLinearMap p.rangeRestrict_surjective
  have : IsArtinianRing p.range := isArtinian_of_tower F inferInstance
  refine Module.Finite.of_surjective p.toLinearMap (fun x => ?_)
  obtain ⟨a,b,hb,h⟩ := hh x
  let t : p.range := ⟨ρ b,_,hp b⟩
  have ht : t ≠ 0 := fun h => hb (congrArg Subtype.val h)
  obtain ⟨⟨_,c,rfl⟩,hw⟩ := (IsArtinianRing.isField_of_isDomain p.range).mul_inv_cancel ht
  have hbc : ρ b*p c = 1 := congrArg Subtype.val hw
  refine ⟨(1 ⊗ₜ[S] a)*c,?_⟩
  change p _ = _
  rw [map_mul,hp,← h,mul_right_comm,hbc,one_mul]

def spans (k : Type u) [Field k] [Algebra k S] (a : Fin n → S) : Prop :=
  Submodule.span S (Set.range fun i => D k S (a i)) = ⊤

theorem variableSpan (k : Type u) [Field k] (n : ℕ) :
    spans k (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) := by
  have h := (KaehlerDifferential.mvPolynomialBasis k (Fin n)).span_eq
  rw [show (KaehlerDifferential.mvPolynomialBasis k (Fin n) : Fin n → _) =
    (fun i => D k (MvPolynomial (Fin n) k) (MvPolynomial.X i)) from
      funext (KaehlerDifferential.mvPolynomialBasis_apply _ _)] at h
  exact h

theorem spans.extend [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
    [Algebra.FormallyUnramified S T] {a : Fin n → S} (h : spans k a) :
    spans k (algebraMap S T ∘ a) := by
  let V := Submodule.span T (Set.range fun i => D k T (algebraMap S T (a i)))
  have h₀ : ∀ x, KaehlerDifferential.map k k S T x ∈ V := by
    intro x
    have hx : x ∈ Submodule.span S (Set.range fun i => D k S (a i)) := by
      rw [show Submodule.span _ _ = ⊤ from h];trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      rw [KaehlerDifferential.map_D]
      exact Submodule.subset_span ⟨i,rfl⟩
    | zero => rw [map_zero]; exact V.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact V.add_mem ha hb
    | smul r x _ hx =>
      rw [map_smul,← algebraMap_smul T]
      exact V.smul_mem _ hx
  have : Subsingleton (KaehlerDifferential S T) :=
    (Algebra.formallyUnramified_iff ..).mp inferInstance
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨y,rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map k S T x).mp
    (Subsingleton.elim _ _)
  change KaehlerDifferential.mapBaseChange k S T y ∈ V
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact V.zero_mem
  | tmul a b => rw [KaehlerDifferential.mapBaseChange_tmul]; exact V.smul_mem _ (h₀ _)
  | add x y hx hy => rw [map_add]; exact V.add_mem hx hy

theorem spans.throughField [Algebra k S] [Algebra k F] [Algebra S F] [IsFractionRing S F]
    [Algebra k L] [Algebra F L] [Algebra S L] [IsScalarTower k S F]
    [IsScalarTower S F L] [IsScalarTower k F L] [CharZero k] [Module.Finite F L]
    {a : Fin n → S} (h : spans k a) : spans k (algebraMap S L ∘ a) := by
  have : CharZero F := charZeroField k F
  have : Algebra.FormallyUnramified S F :=
    Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors S)
  have : Algebra.FormallyUnramified F L := Algebra.FormallyUnramified.of_isSeparable F L
  have h₀ : spans k (algebraMap S F ∘ a) := h.extend
  rw [IsScalarTower.algebraMap_eq S F L,RingHom.coe_comp,Function.comp_assoc]
  exact h₀.extend

theorem spans.stalk [Algebra k S] [IsLocalRing S] [Algebra k (ResidueField S)]
    [IsScalarTower k S (ResidueField S)] [Module.Finite S (KaehlerDifferential k S)]
    (b : S) (hb : Ideal.span {b} = maximalIdeal S) {a : Fin n → S}
    (h : spans k (residue S ∘ a)) : spans k (Fin.cons b a) := by
  have ht : Ideal.span (Set.range fun _ : Unit => b) = maximalIdeal S := by simpa using hb
  have he := local_spanning_differentials (k := k) (fun _ : Unit => b) ht a h
  apply top_unique
  rw [← he]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  cases i with
  | inl => exact ⟨0,by simp⟩
  | inr i => exact ⟨i.succ,by simp⟩

end BCHM.Adjunction.Tame
end

/-! At a height-one point of a finite projection, choose parameters
of the base whose nonvanishing residue differentials still generate
on the source. -/
@[expose] public noncomputable section
open Module KaehlerDifferential IsLocalRing
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
variable {k S A R : Type u} [Field k] [CharZero k] [CommRing S] [CommRing A] [CommRing R]
  [IsLocalRing R] [Algebra S A] [Module.Finite S A] [Algebra A R]
  [Algebra S R] [IsScalarTower S A R] [Algebra k R] [Algebra k S]
  [IsScalarTower k S R] [Algebra.FiniteType k S]
  [Algebra k (ResidueField R)] [IsScalarTower k R (ResidueField R)]

theorem projectedParameters (J : Ideal A) [J.IsPrime] [IsLocalization.AtPrime R J]
    (I : Ideal S) [I.IsPrime] (hi : J.under S = I) (q : S) (hq : I = Ideal.span {q})
    (d : ℕ) (hd : (Cardinal.toENat (Algebra.trdeg k (ResidueField R)) : WithBot ℕ∞) = d) :
    let T := Localization.AtPrime I
    ∃ (f : T →+* R) (a : Fin d → T),
      (∀ s : S, f (algebraMap _ _ s) = algebraMap S R s) ∧
      spans k (Fin.cons (algebraMap S T q) a) ∧
      spans k (residue R ∘ f ∘ a) := by
  let T := Localization.AtPrime I
  let F := ResidueField T
  let L := ResidueField R
  let e := IsLocalization.algEquiv J.primeCompl (Localization.AtPrime J) R
  let g := Localization.localRingHom I J (algebraMap S A) hi.symm
  let f : T →+* R := e.toRingEquiv.toRingHom.comp g
  have hf (s : S) : f (algebraMap S T s) = algebraMap S R s := by
    unfold f g
    rw [RingHom.comp_apply, Localization.localRingHom_to_map, IsScalarTower.algebraMap_apply S A R]
    exact e.commutes _
  have : IsLocalHom g := Localization.isLocalHom_localRingHom I J _ _
  have : IsLocalHom f := ⟨fun x hx => isUnit_of_map_unit g x
    (by simpa only [AlgEquiv.symm_apply_apply] using (show IsUnit (e (g x)) from hx).map e.symm)⟩
  have hfc (x : k) : f (algebraMap k T x) = algebraMap k R x := by
    rw [IsScalarTower.algebraMap_apply k S T,hf,← IsScalarTower.algebraMap_apply]
  let : Algebra F L := (ResidueField.map f).toAlgebra
  have : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k R L,IsScalarTower.algebraMap_apply k T F]
    change residue R (algebraMap k R x) = ResidueField.map f (residue T (algebraMap k T x))
    rw [ResidueField.map_residue,hfc]
  let ρ := (residue R).comp (algebraMap A R)
  have hρ (s : S) : ρ (algebraMap S A s) = algebraMap F L (algebraMap S F s) := by
    rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply,← hf,IsScalarTower.algebraMap_apply S T F]
    rfl
  have hh (x : L) : ∃ a b : A, ρ b ≠ 0 ∧ ρ b*x = ρ a := by
    obtain ⟨v,rfl⟩ := residue_surjective x
    obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj J.primeCompl v
    refine ⟨a,b.val,((IsLocalization.map_units R b).map (residue R)).ne_zero,?_⟩
    change residue R (algebraMap A R b.val) * residue R v = residue R (algebraMap A R a)
    rw [mul_comm,← map_mul,h]
  have : Module.Finite F L := finiteExtension ρ hρ hh
  have : CharZero F := charZeroField k F
  have : Algebra.FormallyUnramified F L := Algebra.FormallyUnramified.of_isSeparable F L
  have : Algebra.EssFiniteType k T := .comp k S T
  have : Algebra.EssFiniteType k F := .comp k T F
  obtain ⟨n,y,hn,hy⟩ := differential_coordinates (k := k) (K := F)
  have he : Algebra.trdeg k F = Algebra.trdeg k L := by
    have hzero : Algebra.trdeg F L = 0 := trdeg_eq_zero
    simpa only [hzero,add_zero] using trdeg_add_eq k F (A := L)
  have heq : n = d := by
    rw [he] at hn
    exact_mod_cast hn.symm.trans hd
  subst n
  choose a ha using fun i => residue_surjective (y i)
  have h₀ : spans k (residue T ∘ a) := (show residue T ∘ a = y from funext ha).symm ▸ hy
  have ht : Ideal.span {algebraMap S T q} = maximalIdeal T := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal I T]
    rw [congrArg (Ideal.map (algebraMap S T)) hq,Ideal.map_span,Set.image_singleton]
  refine ⟨f,a,hf,h₀.stalk _ ht,?_⟩
  exact (show spans k (algebraMap F L ∘ (residue T ∘ a)) from h₀.extend)

end BCHM.Adjunction.Tame
end

/-! Computing a canonical order in an integral parameter frame. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
open Comparison
variable {k : Type u} [Field k] [CharZero k] {n d : ℕ} {X : Variety k}
attribute [local instance] Variety.scalars

theorem chartDimension (K : Frame X n) (P : Prime X) :
    letI : Algebra k (X.S.residueField P.val) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation P.val).hom.toAlgebra
    ∃ d : ℕ, n = d+1 ∧
      (Cardinal.toENat (Algebra.trdeg k (X.S.residueField P.val)) : WithBot ℕ∞) = d := by
  let x := P.val
  let L := IsLocalRing.ResidueField (X.S.presheaf.stalk x)
  let : Algebra k L :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra
  have := X.locallyFiniteType
  let := X.stalkScalars x
  have := X.stalk_essFinite x
  have : IsScalarTower k (X.S.presheaf.stalk x) L := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.EssFiniteType k L := .comp k (X.S.presheaf.stalk x) L
  obtain ⟨d,_,hd,_⟩ := differential_coordinates (k := k) (K := L)
  refine ⟨d,?_,hd⟩
  have hdim : topologicalKrullDim X.S = ((d+1 : ℕ) : WithBot ℕ∞) := by
    rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X.S X.toSpec x,
      topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X.S X.toSpec x,
      ringKrullDim_stalk_eq_coheight, show Order.coheight x = 1 from P.property]
    change (Cardinal.toENat (Algebra.trdeg k L) : WithBot ℕ∞) + ↑(1:ℕ∞) = _
    rw [hd]
    norm_num
  exact_mod_cast K.dim.symm.trans hdim

theorem parameterOrder (hx : IsNormal X.S) (K : Frame X n) (P : Prime X)
    (x : Fin n → X.S.presheaf.stalk P.val) (h : letI := X.stalkScalars P.val; spans k x)
    {z : X.F} (he : K.ω = z • wedge X (algebraMap _ X.F ∘ x)) : K.K P = ord P z := by
  have hz : z ≠ 0 := fun h => K.nz (by rw [he,h,zero_smul])
  have hm := parameter_frame_order hx P.val x h K.ω K.nz (inv_ne_zero hz)
    (by rw [he,inv_smul_smul₀ hz];rfl) P (specializes_refl _)
  obtain ⟨i,hi,hi'⟩ := K.coeff P
  have h₀ : -i = ord P z⁻¹ := hi'.unique hm
  unfold ord at *
  rw [Scheme.ord_inv,neg_inj] at h₀
  rw [hi,h₀]

theorem frameRatio {T : Type u} [CommRing T] [Algebra k T] [Algebra T X.F]
    [IsScalarTower k T X.F] {x y : Fin n → T} (hx : spans k x) (hy : spans k y)
    (P : Prime X) (f : T →+* X.S.presheaf.stalk P.val)
    (hf : ∀ t, algebraMap T X.F t = algebraMap _ X.F (f t))
    (hn : wedge X (algebraMap T X.F ∘ x) ≠ 0) :
    ∃ c : X.S.presheaf.stalk P.val, IsUnit c ∧
      wedge X (algebraMap T X.F ∘ x) =
        algebraMap _ X.F c • wedge X (algebraMap T X.F ∘ y) := by
  have : IsLocalization (⊥ : Submonoid T) T := IsLocalization.self bot_le
  obtain ⟨c,hc⟩ := generator_integral (k := k) (K := X.F) (⊥ : Submonoid T) y hy x
  obtain ⟨b,hb⟩ := generator_integral (k := k) (K := X.F) (⊥ : Submonoid T) x hx y
  change wedge X (algebraMap T X.F ∘ x) = algebraMap T X.F c •
    wedge X (algebraMap T X.F ∘ y) at hc
  change wedge X (algebraMap T X.F ∘ y) = algebraMap T X.F b •
    wedge X (algebraMap T X.F ∘ x) at hb
  rw [hf] at hc hb
  refine ⟨f c,?_,hc⟩
  rw [hb,smul_smul,← map_mul] at hc
  have hcb : f c * f b = 1 := by
    apply IsFractionRing.injective _ X.F
    rw [map_one]
    exact smul_left_injective X.F hn (hc.symm.trans (one_smul _ _).symm)
  exact ⟨⟨f c,f b,hcb,(mul_comm _ _).trans hcb⟩,rfl⟩

theorem combinedOrder (hx : IsNormal X.S) (K : Frame X (d+1)) (P : Prime X)
    (b : X.S.presheaf.stalk P.val) (hb : Ideal.span {b} = IsLocalRing.maximalIdeal _)
    (a : Fin d → X.S.presheaf.stalk P.val)
    (h : letI := X.stalkScalars P.val; spans k (Fin.cons b a))
    {q : X.F} (hq : 1 ≤ ord P q)
    (c : X.S.presheaf.stalk P.val) (hc : IsUnit c)
    (γ : X.F) (hγ : γ ≠ 0)
    (he : K.ω = γ • algebraMap _ X.F c • wedge X (Fin.cons q (algebraMap _ X.F ∘ a))) :
    (ord P q:ℝ) + ord P γ = K.K P + 1 := by
  let ι := algebraMap (X.S.presheaf.stalk P.val) X.F
  obtain ⟨e,w,_,_,hw,_,h₀⟩ := logFactor hx P b hb a h q hq
  have hcons : Fin.cons (ι b) (ι ∘ a) = ι ∘ (Fin.cons b a) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [h₀,hcons,smul_smul (ι c),smul_smul] at he
  have hu := parameterOrder hx K P (Fin.cons b a) h he
  have := primeStalkDVR hx P
  have hb' := (IsDiscreteValuationRing.irreducible_iff_uniformizer b).mpr hb.symm
  have hb₀ : ι b ≠ 0 := Scheme.algebraMap_functionField_ne_zero hb'.ne_zero
  have hq₀ : q ≠ 0 := fun h => by simp [ord,h] at hq
  have hc₀ := (hc.map ι).ne_zero
  have hw₀ := (hw.map ι).ne_zero
  rw [hu]
  unfold ord
  rw [Scheme.ord_mul hγ (mul_ne_zero hc₀ (mul_ne_zero (div_ne_zero hq₀ hb₀) hw₀)),
    Scheme.ord_mul hc₀ (mul_ne_zero (div_ne_zero hq₀ hb₀) hw₀),
    Scheme.ord_mul (div_ne_zero hq₀ hb₀) hw₀,Scheme.ord_div _ hq₀ hb₀,
    Scheme.ord_algebraMap_eq_zero_of_isUnit hw,Scheme.ord_algebraMap_eq_zero_of_isUnit hc,
    Scheme.ord_algebraMap_irreducible hb']
  push_cast
  ring

end BCHM.Adjunction.Tame
end

/-! Canonical divisor of the pullback of a coordinate volume form.
The local parameter change contributes exactly the tame ramification
index minus one. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
open Comparison
variable {k : Type u} [Field k] [CharZero k] {n : ℕ} {X : Variety k} {U : X.S.Opens}
  [Nonempty U] {S : Type u} [CommRing S] [IsDomain S] [IsRegularRing S] [IsIntegrallyClosed S]
  [UniqueFactorizationMonoid S] [Algebra k S] [Algebra.FiniteType k S]
  [Algebra S Γ(X.S,U)] [Module.Finite S Γ(X.S,U)] [Module.IsTorsionFree S Γ(X.S,U)]
  [Algebra S X.F] [IsScalarTower S Γ(X.S,U) X.F]
attribute [local instance] Variety.scalars

theorem volumeScalar (K : Frame X n) (v : Fin n → X.F) (hv : spans k v) :
    ∃ γ : X.F, γ ≠ 0 ∧ K.ω = γ • wedge X v := by
  have h : wedge X v ≠ 0 := generator_nonzero v hv (X.topLine _ K.dim)
  obtain ⟨γ,hγ⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine _ K.dim) h K.ω
  exact ⟨γ,fun he => K.nz (by rw [← hγ,he,zero_smul]),hγ.symm⟩

theorem projectionPositive (H : Type u) [Field H] [Algebra S H] [IsFractionRing S H]
    [Algebra H X.F] [IsScalarTower S H X.F]
    (hx : IsNormal X.S) (hu : IsAffineOpen U) (P : Prime X)
    (hp : P.val ∈ U) (q : S)
    (hq : (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal.under S = Ideal.span {q}) :
    1 ≤ ord P (algebraMap S X.F q) := by
  have h : algebraMap S X.F q ≠ 0 := projectionNonzero H hu P hp q hq
  rw [IsScalarTower.algebraMap_apply S Γ(X.S,U) X.F] at *
  apply (sectionPositive hx hu P hp _ h).mp
  change q ∈ (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal.under S
  rw [hq]
  exact Ideal.subset_span rfl

set_option maxHeartbeats 850000 in
theorem volumeLaw [IsScalarTower k S X.F] (H : Type u) [Field H]
    [Algebra S H] [IsFractionRing S H] [Algebra H X.F] [IsScalarTower S H X.F]
    (hx : IsNormal X.S) (hu : IsAffineOpen U) (K : Frame X n)
    {s : Fin n → S} (hs : spans k s) (γ : X.F) (hγ : γ ≠ 0)
    (he : K.ω = γ • wedge X (algebraMap S X.F ∘ s)) :
    volumeOrder S hu K.K γ := by
  intro P hp q hq
  obtain ⟨d,rfl,hd⟩ := chartDimension K P
  have hq' := projectionPositive H hx hu P hp q hq
  let J := (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal
  let I := J.under S
  let T := Localization.AtPrime I
  let R := X.S.presheaf.stalk P.val
  let ι := algebraMap R X.F
  let : Algebra Γ(X.S,U) R := X.S.presheaf.algebra_section_stalk ⟨P.val,hp⟩
  have : IsLocalization.AtPrime R J := hu.isLocalization_stalk ⟨P.val,hp⟩
  let : Algebra S R :=
    ((algebraMap Γ(X.S,U) R).comp (algebraMap S Γ(X.S,U))).toAlgebra
  have : IsScalarTower S Γ(X.S,U) R := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(X.S,U) R X.F :=
    IsScalarTower.of_algebraMap_eq fun x => (X.S.algebraMap_germ_eq_germToFunctionField hp x).symm
  have : IsScalarTower S R X.F := IsScalarTower.of_algebraMap_eq fun s => by
    rw [IsScalarTower.algebraMap_apply S Γ(X.S,U) R,← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  let := X.stalkScalars P.val
  have : IsScalarTower k R X.F := IsScalarTower.of_algebraMap_eq fun _ =>
    (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top P.val) _).symm
  have : IsScalarTower k S R := IsScalarTower.of_algebraMap_eq fun z => by
    apply IsFractionRing.injective R X.F
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  let : Algebra k (IsLocalRing.ResidueField R) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation P.val).hom.toAlgebra
  have : IsScalarTower k R (IsLocalRing.ResidueField R) := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨f,a,hf,ht,ha⟩ := projectedParameters (k := k) (R := R) J I rfl q hq d hd
  let : Algebra T X.F := (ι.comp f).toAlgebra
  have : IsScalarTower S T X.F := IsScalarTower.of_algebraMap_eq fun z => by
    change algebraMap S X.F z = ι (f (algebraMap S T z))
    rw [hf,IsScalarTower.algebraMap_apply S R X.F]
  have : IsScalarTower k T X.F := IsScalarTower.of_algebraMap_eq fun z => by
    rw [IsScalarTower.algebraMap_apply k S T,← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have : Algebra.FormallyUnramified S T := Algebra.FormallyUnramified.of_isLocalization I.primeCompl
  have hbase : spans k (algebraMap S T ∘ s) := hs.extend
  have he' : algebraMap S X.F ∘ s = algebraMap T X.F ∘ (algebraMap S T ∘ s) :=
    funext fun _ => IsScalarTower.algebraMap_apply S T X.F _
  rw [he'] at he
  obtain ⟨c,hc,hr⟩ := frameRatio hbase ht P f (fun _ => rfl)
    (fun h => K.nz (by rw [he,h,smul_zero]))
  have hv : algebraMap T X.F ∘ (Fin.cons (α := fun _ => T) (algebraMap S T q) a) =
      Fin.cons (algebraMap S X.F q) (ι ∘ (f ∘ a)) := by
    funext i
    cases i using Fin.cases
    · simp only [Function.comp_apply,Fin.cons_zero]
      exact (IsScalarTower.algebraMap_apply S T X.F q).symm
    simp only [Function.comp_apply,Fin.cons_succ]
    rfl
  rw [hr,hv] at he
  have := primeStalkDVR hx P
  obtain ⟨b,hb⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hb' := ((IsDiscreteValuationRing.irreducible_iff_uniformizer b).mp hb).symm
  exact combinedOrder hx K P b hb' (f ∘ a) (integralFrame (X := X) P.val b hb' (f ∘ a) ha)
    hq' c hc γ hγ he

end BCHM.Adjunction.Tame
end

/-! Residue of the pullback of a logarithmic parameter in characteristic
zero. The ramification factor is a nonzero constant in the ground field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
open Comparison hiding wedge
variable {k : Type u} [Field k] [CharZero k] {d : ℕ} {X Y : Variety k} {P : Prime X}
  {U : X.S.Opens} [Nonempty U] {S : Type u} [CommRing S] [Algebra S Γ(X.S,U)] [Algebra S X.F]
attribute [local instance] Variety.scalars

theorem logResidue (hx : IsNormal X.S) (ν : Normalization P Y) (R : Frame Y d)
    (q π : X.F) (hq : 1 ≤ ord P q) (hπ : ord P π = 1)
    (t : Fin d → X.F) (u : Fin d → Y.F)
    (ht : ∀ i, RestrictsFunction ν.ι (t i) (u i)) (hu : wedge Y u ≠ 0) :
    ∃ (e : ℕ) (r : X.F), e ≠ 0 ∧ RestrictsFunction ν.ι r (e : Y.F) ∧
      wedge X (Fin.cons q t) = (q/π*r) • wedge X (Fin.cons π t) := by
  let y := genericPoint Y.S
  let x := ν.ι y
  let Q : Prime X := ⟨x, (congrArg Order.coheight ν.generic).trans P.property⟩
  have heq : Q = P := Subtype.ext ν.generic
  rw [← heq] at hq hπ
  have : IsDiscreteValuationRing (X.S.presheaf.stalk x) := primeStalkDVR hx Q
  obtain ⟨b,hb,hb'⟩ := uniformizer (X := X) x hπ
  have hs : Function.Surjective (ν.ι.stalkMap y) := by
    intro w
    obtain ⟨_,a,_,ha⟩ := ν.birational w
    exact ⟨a,ha⟩
  choose a ha ha' using ht
  let : Algebra k (X.S.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra
  obtain ⟨g,hg⟩ := residueEquiv ν.ι ν.overK hs
  have hspan : Submodule.span (X.S.residueField x)
      (Set.range fun i => D k (X.S.residueField x) (X.S.residue x (a i))) = ⊤ := by
    apply residueSpan g
    have hgs (i) : g (X.S.residue x (a i)) = u i := (hg _).trans (ha' i)
    simp only [hgs]
    exact spanOfWedge Y u R.dim hu
  have hframe := integralFrame (X := X) x b hb' a hspan
  obtain ⟨e,w,he,_,_,hw,h⟩ := logFactor hx Q b hb' a hframe q hq
  let ι := algebraMap (X.S.presheaf.stalk x) X.F
  have hh : ι ∘ a = t := funext ha
  change wedge X (Fin.cons q (ι ∘ a)) = (q/ι b*ι w) • wedge X (Fin.cons (ι b) (ι ∘ a)) at h
  rw [hh,show ι b = π from hb] at h
  refine ⟨e,ι w,he,⟨w,rfl,?_⟩,h⟩
  let φ := (ν.ι.stalkMap y).hom
  have hz : φ (w-e) = (0 : Y.F) := by
    by_contra hn
    exact hw (isUnit_of_map_unit φ _ (isUnit_iff_ne_zero.mpr hn))
  rw [map_sub,map_natCast,sub_eq_zero] at hz
  exact hz

theorem scaleVolume (hx : IsNormal X.S) (hu : IsAffineOpen U) (C : Divisor X)
    {γ : X.F} (ho : volumeOrder S hu C γ) (hγ : γ ≠ 0) {e : ℕ} (he : e ≠ 0) :
    volumeOrder S hu C (γ*e) := by
  intro R hR q hq
  have := primeStalkDVR hx R
  let := X.stalkScalars R.val
  let ι := algebraMap (X.S.presheaf.stalk R.val) X.F
  have ht : IsUnit (e : X.S.presheaf.stalk R.val) :=
    tameUnit (k := k) e he (by rw [sub_self];exact Ideal.zero_mem _)
  have he' : (e : X.F) ≠ 0 := by simpa using (ht.map ι).ne_zero
  have he₀ : ord R e = 0 := by
    rw [ord,← map_natCast ι,Scheme.ord_algebraMap_eq_zero_of_isUnit ht]
  have h := ho R hR q hq
  unfold ord at *
  rwa [Scheme.ord_mul hγ he',he₀,add_zero]

set_option maxHeartbeats 600000 in
theorem compatibleVolume (hx : IsNormal X.S) (hu : IsAffineOpen U) (hp : P.val ∈ U)
    (ν : Normalization P Y) (K : Frame X (d+1)) (R : Frame Y d) (hr : Residue ν K R)
    (q : S) (hq : (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal.under S = Ideal.span {q})
    (hq' : 1 ≤ ord P (algebraMap S X.F q))
    (t : Fin d → X.F) (u : Fin d → Y.F)
    (ht : ∀ i, RestrictsFunction ν.ι (t i) (u i))
    (γ : X.F) (hγ : γ ≠ 0) (ho : volumeOrder S hu K.K γ)
    (hK : K.ω = γ • wedge X (Fin.cons (algebraMap S X.F q) t))
    (η : Y.F) (hR : R.ω = η • wedge Y u) :
    ∃ δ : X.F, δ ≠ 0 ∧ volumeOrder S hu K.K δ ∧
      RestrictsFunction ν.ι (algebraMap S X.F q*δ) η := by
  let a := algebraMap S X.F q
  obtain ⟨hKP,π,c,x,b,y,hπ,hπ',hc,hx',hK',hR'⟩ := hr
  change K.ω = (c/π) • wedge X (Fin.cons π x) at hK'
  change R.ω = b • wedge Y y at hR'
  have hy : wedge Y y ≠ 0 := fun h => R.nz (by rw [hR',h,smul_zero])
  have hu' : wedge Y u ≠ 0 := fun h => R.nz (by rw [hR,h,smul_zero])
  have hx₀ : wedge X (Fin.cons π x) ≠ 0 := fun h => K.nz (by rw [hK',h,smul_zero])
  have hs : Function.Surjective (ν.ι.stalkMap (genericPoint Y.S)) := by
    intro w
    obtain ⟨_,r,_,hw⟩ := ν.birational w
    exact ⟨r,hw⟩
  obtain ⟨r,s,hrs,hx₁,hy₁⟩ :=
    changeRatio ν.ι ν.overK hs P ν.generic hx y R.dim hy π hπ' x hx' u π hπ' t ht
  obtain ⟨e,w,he,hw,h₀⟩ := logResidue hx ν R a π hq' hπ' t u ht hu'
  have he₀ : (e:X.F) ≠ 0 := by
    have : CharZero X.F := charZeroField k X.F
    exact Nat.cast_ne_zero.mpr he
  refine ⟨γ*e,mul_ne_zero hγ he₀,scaleVolume hx hu K.K ho hγ he,?_⟩
  rw [div_self hπ,mul_one] at hx₁
  change K.ω = γ • wedge X (Fin.cons a t) at hK
  rw [h₀,hx₁,smul_smul (a/π*w),smul_smul] at hK
  have hc' := smul_left_injective X.F hx₀ (hK'.symm.trans hK)
  have hc₀ : c = (a*γ)*w*r := by
    calc
      c = (c/π)*π := (div_mul_cancel₀ _ hπ).symm
      _ = _ := by rw [hc']; field_simp
  rw [hy₁,smul_smul] at hR
  have hb := smul_left_injective Y.F hy (hR'.symm.trans hR)
  have hs' : s ≠ 0 := fun h => hu' (by rw [hy₁,h,zero_smul])
  have ha : a ≠ 0 := fun h => by change 1 ≤ ord P a at hq';simp [ord,h] at hq'
  have hz := ho P hp q hq
  rw [hKP] at hz
  have hh : ord P (a*γ) = 0 := by
    unfold ord at *
    rw [Scheme.ord_mul ha hγ]
    exact_mod_cast (show (Scheme.ord a P.val:ℝ)+Scheme.ord γ P.val=0 by
      unfold a
      linarith only [hz])
  obtain ⟨v,hv,_⟩ := restrictionOfOrder hx ν.generic (mul_ne_zero ha hγ) hh
  rw [hc₀] at hc
  have hv' := restrictUnique hc (restrictMul (restrictMul hv hw) hrs)
  have hη : η = v*e := mul_right_cancel₀ hs' (hb.symm.trans hv')
  rw [hη,← mul_assoc]
  exact restrictMul hv ⟨e,map_natCast _ _,map_natCast (ν.ι.stalkMap _).hom _⟩

end BCHM.Adjunction.Tame
end
