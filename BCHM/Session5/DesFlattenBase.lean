module

import BCHM.Session2.ResolutionStalk
import BCHM.Session5.DesProper
import Mathlib.Tactic.Positivity
public import BCHM.Session5.DesBaseIdeal
import BCHM.Session2.Sections
import BCHM.Session2.DilutionRegular
public import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.Linarith
public import BCHM.Session5.DesDominant
public import BCHM.Session5.DesFibreTransport
import BCHM.Session5.DesTwist
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.TensorProduct.Maps
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.FieldTheory.FinTrdeg
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

/-! Simultaneous normalization of finite lists of rational functions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.Flatten
variable {k : Type u} [Field k] {Z V W : Variety k}

lemma clearPoles (hz : Regular Z) {ι : Type*} [Fintype ι] (t : ι → Z.F)
    (ht : ∀ i, t i ≠ 0) :
    ∃ D : Divisor Z, Cartier D ∧ ∀ i, IsSection D ⊤ 1 (t i) := by
  choose J hj _ using fun i => principalExists (X:=Z) (t i) (ht i)
  let A (i : ι) := ∑ Q ∈ (J i).support, |ord Q (t i)| • Q.divisor
  have ha (i) : Cartier (A i) :=
    Comparison.cartierSum _ _ fun Q => Comparison.cartierInt
      (Dilution.primeCartierOnRegular (normalOfRegular hz) hz Q) _
  have he (i : ι) (P : Prime Z) : A i P = (|ord P (t i)| : ℤ) := by
    unfold A
    rw [Finset.sum_apply',Finset.sum_eq_single P]
    · simp [Prime.divisor]
    · intro Q _ hn
      simp [Prime.divisor,hn]
    · intro hn
      have hz : ord P (t i) = 0 := by exact_mod_cast
        (((hj i).2 P).symm.trans (Finsupp.notMem_support_iff.mp hn))
      simp [hz]
  refine ⟨_,Comparison.cartierSum Finset.univ A ha,fun i => ?_⟩
  apply (unroundedSectionTest _ _ _ _ (ht i)).mpr
  intro P _
  rw [Finset.sum_apply',Nat.cast_one,one_mul]
  have hle := Finset.single_le_sum (f:=fun j => A j P)
    (fun j _ => by rw [he]; positivity) (Finset.mem_univ i)
  rw [he] at hle
  have hl : -(ord P (t i) : ℝ) ≤ (|ord P (t i)| : ℤ) := by
    exact_mod_cast neg_le_abs (ord P (t i))
  linarith

def Primitive (a : Modification V Z) {ι : Type*} (c : ι → Z.F) : Prop :=
  ∀ v : V.S, ∃ d : ι → V.S.presheaf.stalk v,
    (∃ i, d i = 1) ∧ ∃ L : V.F, L ≠ 0 ∧
      ∀ i, algebraMap (V.S.presheaf.stalk v) V.S.functionField (d i) * L = a.pull (c i)

lemma makePrimitive (hz : Regular Z) {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : ι → Z.F) (hc : ∀ i, c i ≠ 0) :
    ∃ (V : Variety k) (a : Modification V Z), IsNormal V.S ∧ Primitive a c := by
  obtain ⟨D,hd,hs⟩ := clearPoles hz c hc
  let t : ι → SystemSection D 1 := fun i => ⟨_,hc i,hs i⟩
  obtain ⟨V,a,hn,h⟩ := dominatingIndexed (normalOfRegular hz) D 1 (by simpa) t
  refine ⟨V,a,hn,fun v => ?_⟩
  obtain ⟨i,hi⟩ := h v
  choose d he using hi
  have hi : a.pull (c i) ≠ 0 := (map_ne_zero a.pull).mpr (hc i)
  refine ⟨d,⟨i,?_⟩,_,hi,fun j => (eq_div_iff hi).mp (he j)⟩
  apply FaithfulSMul.algebraMap_injective (V.S.presheaf.stalk v) V.S.functionField
  rw [he,map_one]
  exact div_self hi

lemma Primitive.lift {ι : Type*} {c : ι → Z.F} {a : Modification V Z}
    (hp : Primitive a c) (b : Modification W V) (e : Modification W Z)
    (he : b.f ≫ a.f = e.f) : Primitive e c := by
  intro w
  obtain ⟨d,⟨i,hi⟩,L,hL,H⟩ := hp (b.f w)
  refine ⟨fun i => b.f.stalkMap w (d i),⟨i,by simp only [hi,map_one]⟩,b.pull L,
    (map_ne_zero b.pull).mpr hL,fun i => ?_⟩
  rw [b.pull_stalk,← map_mul,H,Resolution.pull_comp a b e he]

lemma simultaneously (hz : Regular Z) {ι : Type*} [Fintype ι] {J : ι → Type*}
    [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
    (c : ∀ i, J i → Z.F) (hc : ∀ i j, c i j ≠ 0) :
    ∃ (V : Variety k) (a : Modification V Z), IsNormal V.S ∧ ∀ i, Primitive a (c i) := by
  suffices ∀ s : Finset ι, ∃ (V : Variety k) (a : Modification V Z),
      IsNormal V.S ∧ ∀ i ∈ s, Primitive a (c i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Z,Modification.identity Z,normalOfRegular hz,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨V,a,_,H⟩ := ih
    obtain ⟨W,b,_,h⟩ := makePrimitive hz (c i) (hc i)
    obtain ⟨T,u,v,hn,he⟩ := commonModel (normalOfRegular hz) a b
    refine ⟨T,chainMod u a,hn,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact h.lift v _ he.symm
    exact (H j hj).lift u _ rfl

end BCHM.NV.Flatten
end

/-! Polynomial relations after a base modification. Dividing
all coefficients by a local factor leaves a nonzero relation on each fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.Flatten
open MvPolynomial
variable {σ : Type*}

/-- The distinguished coefficient ensures the equation does not vanish
identically upon passing to the residue field. -/
lemma dependent {K L : Type u} [Field K] [Field L] [Algebra K L]
    (s : Finset (σ →₀ ℕ)) (c : s → K) (x : σ → L) (hc : ∃ i, c i = 1)
    (h : ∑ d : s, algebraMap K L (c d) * ∏ j ∈ d.val.support, x j ^ d.val j = 0) :
    ¬ AlgebraicIndependent K x := by
  intro hi
  let p := ∑ d : s, monomial d.val (c d)
  have he : aeval x p = 0 := by
    simp only [p,map_sum,aeval_monomial,Finsupp.prod]
    exact h
  obtain ⟨i,hi'⟩ := hc
  have h' := congrArg (fun q : MvPolynomial σ K => q.coeff i.val)
    (algebraicIndependent_iff.mp hi p he)
  change p.coeff i.val = (0 : MvPolynomial σ K).coeff i.val at h'
  rw [MvPolynomial.coeff_zero,Finsupp.zero_apply] at h'
  unfold p at h'
  rw [coeff_sum,Finset.sum_eq_single i] at h'
  · simp [hi'] at h'
  · intro d _ hn
    rw [coeff_monomial,if_neg (mt Subtype.ext hn)]
  · simp

lemma evalRelation {K L : Type u} [Field K] [Field L] (φ : K →+* L)
    (p : MvPolynomial σ K) (x : σ → L) (h : p.eval₂ φ x = 0) :
    ∑ d : p.support, φ (p.coeff d.val) * ∏ j ∈ d.val.support, x j ^ d.val j = 0 := by
  rw [eval₂_eq] at h
  exact (Finset.sum_attach p.support
    (fun d => φ (p.coeff d) * ∏ j ∈ d.support, x j ^ d j)).trans h

variable {k : Type u} [Field k] {X Z G V W : Variety k}
attribute [local instance] Variety.scalars

lemma genericMap {f : X.S ⟶ Z.S} (hf : Function.Surjective f) (hk : f ≫ Z.toSpec = X.toSpec) :
    ∃ φ : Z.F →ₐ[k] X.F, ∀ t s, RestrictsFunction f t s ↔ φ t = s := by
  obtain ⟨φ,hφ,hh⟩ := surjectiveFieldMap hf
  letI := φ.toAlgebra
  have hi : Standard.Compat f := hh
  have he (a : k) : φ (algebraMap k Z.F a) = algebraMap k X.F a := hi.scalar hk a
  exact ⟨{toRingHom:=φ,commutes':=he},hφ⟩

lemma squareMap {f : X.S ⟶ Z.S} {g : G.S ⟶ V.S}
    {φ : Z.F →+* X.F} {ψ : V.F →+* G.F}
    (hφ : ∀ t s, RestrictsFunction f t s ↔ φ t = s)
    (hψ : ∀ t s, RestrictsFunction g t s ↔ ψ t = s)
    (a : Modification G X) (b : Modification V Z)
    (h : g ≫ b.f = a.f ≫ f) (x : Z.F) : ψ (b.pull x) = a.pull (φ x) := by
  apply (hψ _ _).mp
  apply GeneralFibre.beforeMod
  rw [h]
  exact GeneralFibre.afterMod a f ((hφ x _).mpr rfl)

set_option maxHeartbeats 1000000 in
lemma fibreDependent {f : X.S ⟶ Z.S} {g : G.S ⟶ V.S}
    {φ : Z.F →+* X.F} (hφ : ∀ t s, RestrictsFunction f t s ↔ φ t = s)
    (hs : Function.Surjective g) (a : Modification G X) (b : Modification V Z)
    (h : g ≫ b.f = a.f ≫ f) (p : MvPolynomial σ Z.F)
    (hp : Primitive b (fun i : p.support => p.coeff i.val))
    (y : G.S) (t : σ → X.S.presheaf.stalk (a.f y)) (w : σ → X.F)
    (hw : ∀ j, algebraMap (X.S.presheaf.stalk (a.f y)) X.S.functionField (t j) = w j)
    (he : p.eval₂ φ w = 0) :
    letI := (g.residueFieldMap y).hom.toAlgebra
    ¬ AlgebraicIndependent (V.S.residueField (g y))
      (fun j => G.S.residue y (a.f.stalkMap y (t j))) := by
  obtain ⟨ψ,hψ,hψ'⟩ := surjectiveFieldMap hs
  obtain ⟨d,⟨i,hi⟩,L,hL,hc⟩ := hp (g y)
  let q := g.stalkMap y
  let u (j : σ) := a.f.stalkMap y (t j)
  let β := algebraMap (G.S.presheaf.stalk y) G.S.functionField
  have ht : ∀ j, β (u j) = a.pull (w j) := by
    intro j
    unfold β u
    rw [a.pull_stalk,hw]
  have hq (j : p.support) : β (q (d j)) * ψ L = a.pull (φ (p.coeff j.val)) := by
    unfold β q
    rw [← hψ',← map_mul,hc,squareMap hφ hψ a b h]
  have hz : ∑ j : p.support, q (d j) * ∏ l ∈ j.val.support, u l ^ j.val l = 0 := by
    apply FaithfulSMul.algebraMap_injective (G.S.presheaf.stalk y) G.S.functionField
    apply mul_right_cancel₀ ((map_ne_zero ψ).mpr hL)
    have h₀ := congrArg a.pull (evalRelation φ p w he)
    simp only [map_sum,map_mul,map_prod,map_pow,map_zero] at h₀
    simp only [map_sum,map_mul,map_prod,map_pow,map_zero,zero_mul,Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) h₀
    change β (q (d j)) * (∏ l ∈ j.val.support, β (u l) ^ j.val l) * ψ L = _
    rw [mul_right_comm,hq]
    simp only [ht]
  letI := (g.residueFieldMap y).hom.toAlgebra
  let c (j : p.support) := V.S.residue (g y) (d j)
  apply dependent p.support c _ ⟨i,by unfold c; rw [hi,map_one]⟩
  have hres (j : p.support) :
      algebraMap (V.S.residueField (g y)) (G.S.residueField y) (c j) = G.S.residue y (q (d j)) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.residue_residueFieldMap g y)) _
  have h₁ := congrArg (G.S.residue y) hz
  simp only [map_sum,map_mul,map_prod,map_pow,map_zero] at h₁
  simp only [hres]
  exact h₁

end BCHM.NV.Flatten
end

/-! The residue field of a point of a graph is generated over the
base residue field by affine coordinates on the source. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical TensorProduct
universe u
namespace BCHM.NV.Flatten
variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- Test field generation by the two homomorphisms to the tensor square. -/
lemma generated {ι : Type*} (x : ι → L)
    (h : ∀ (R : Type u) [CommRing R] (u v : L →+* R),
      (∀ a : K, u (algebraMap K L a) = v (algebraMap K L a)) →
      (∀ i, u (x i) = v (x i)) → u = v) :
    IntermediateField.adjoin K (Set.range x) = ⊤ := by
  let B := IntermediateField.adjoin K (Set.range x)
  let f : L →+* L ⊗[B] L := Algebra.TensorProduct.includeLeftRingHom
  let g : L →+* L ⊗[B] L := Algebra.TensorProduct.includeRight.toRingHom
  have eq (a : L) (ha : a ∈ B) : f a = g a :=
    Algebra.TensorProduct.tmul_one_eq_one_tmul (A:=L) (B:=L) (⟨a,ha⟩ : B)
  have e : f = g := h _ f g (fun a => eq _ (B.algebraMap_mem a))
    (fun i => eq _ (IntermediateField.subset_adjoin K _ (Set.mem_range_self i)))
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one B (one_ne_zero : (1:L) ≠ 0)
  apply top_unique
  intro a _
  have et : a ⊗ₜ[B] (1:L) = (1:L) ⊗ₜ[B] a := DFunLike.congr_fun e a
  have hp' := congrArg (fun t => TensorProduct.lid B L (p.rTensor L t)) et
  change p a • (1:L) = p 1 • a at hp'
  rw [hp,one_smul,Algebra.smul_def,mul_one] at hp'
  exact hp' ▸ (p a).property

lemma trdegBound {ι : Type*} [Finite ι] (x : ι → L) {r : ℕ}
    (h : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hd : ∀ f : Fin (r+1) → ι, ¬ AlgebraicIndependent K (x ∘ f)) :
    Algebra.trdeg K L ≤ r := by
  let A := Algebra.adjoin K (Set.range x)
  have ha : Algebra.IsAlgebraic A L := by
    constructor
    intro a
    have h' : a ∈ IntermediateField.adjoin K (Set.range x) := by rw [h]; trivial
    obtain ⟨b,hb,c,hc,e⟩ := IntermediateField.mem_adjoin_iff_div.mp h'
    rw [e,div_eq_mul_inv]
    exact (isAlgebraic_algebraMap (A:=L) (⟨b,hb⟩ : A)).mul
      (IsAlgebraic.inv_iff.mpr (isAlgebraic_algebraMap (A:=L) (⟨c,hc⟩ : A)))
  obtain ⟨s,hs,hb⟩ := exists_isTranscendenceBasis_subset (R:=K) (Set.range x)
  letI := ((Set.finite_range x).subset hs).fintype
  rw [← hb.cardinalMk_eq_trdeg,Cardinal.mk_fintype,Nat.cast_le]
  by_contra! hn
  let f : Fin (r+1) ↪ s := (Fin.castLEEmb hn).trans (Fintype.equivFin s).symm.toEmbedding
  choose t ht using fun i => hs (f i).property
  exact hd t (by
    rw [show x ∘ t = (Subtype.val : s → L) ∘ f from funext ht]
    exact hb.1.comp f f.injective)

variable {k : Type u} [Field k] {X V G : Variety k}

def Joint (a : G.S ⟶ X.S) (g : G.S ⟶ V.S) : Prop :=
  ∀ {W : Scheme.{u}} (u v : W ⟶ G.S), u ≫ a = v ≫ a → u ≫ g = v ≫ g → u = v

lemma Joint.residue {a : G.S ⟶ X.S} {g : G.S ⟶ V.S} (hj : Joint a g)
    (y : G.S) {R : Type u} [CommRing R] (u v : G.S.residueField y →+* R)
    (ha : ∀ t, u (a.residueFieldMap y t) = v (a.residueFieldMap y t))
    (hg : ∀ t, u (g.residueFieldMap y t) = v (g.residueFieldMap y t)) : u = v := by
  let p := CommRingCat.ofHom u
  let q := CommRingCat.ofHom v
  suffices p = q from congrArg CommRingCat.Hom.hom this
  apply Spec.map_injective
  apply (cancel_mono (G.S.fromSpecResidueField y)).mp
  apply hj
  · have he : a.residueFieldMap y ≫ p = a.residueFieldMap y ≫ q :=
      CommRingCat.hom_ext (RingHom.ext ha)
    rw [Category.assoc,Category.assoc,← a.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Spec.map_comp_assoc,← Spec.map_comp_assoc,he]
  have he : g.residueFieldMap y ≫ p = g.residueFieldMap y ≫ q :=
    CommRingCat.hom_ext (RingHom.ext hg)
  rw [Category.assoc,Category.assoc,← g.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Spec.map_comp_assoc,← Spec.map_comp_assoc,he]

abbrev residueScalar (X : Variety k) (x : X.S) : Algebra k (X.S.residueField x) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra

lemma residueComm {g : G.S ⟶ V.S} (h : g ≫ V.toSpec = G.toSpec)
    (y : G.S) (c : k) :
    letI := residueScalar V (g y)
    letI := residueScalar G y
    g.residueFieldMap y (algebraMap k (V.S.residueField (g y)) c) =
      algebraMap k (G.S.residueField y) c := by
  let t := (Scheme.ΓSpecIso (.of k)).inv c
  change g.residueFieldMap y (V.S.Γevaluation (g y) (V.toSpec.appTop t)) =
    G.S.Γevaluation y (G.toSpec.appTop t)
  rw [Scheme.Γevaluation_naturality_apply,← h]
  rfl

end BCHM.NV.Flatten
end

/-! Affine generators viewed at both the generic point and the given point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Flatten
variable {k : Type u} [Field k] {X V G : Variety k}

structure Chart (X : Variety k) where
  U : X.S.Opens
  affine : IsAffineOpen U
  [nonempty : Nonempty U]
  S : Finset Γ(X.S,U)
  determines : ∀ x : U, ∀ (R : Type u) [CommRing R] (u v : X.S.residueField x.val →+* R),
    (letI := residueScalar X x.val
     ∀ c : k, u (algebraMap k _ c) = v (algebraMap k _ c)) →
    (∀ t : S, u (X.S.evaluation U x.val x.property t.val) =
      v (X.S.evaluation U x.val x.property t.val)) → u = v

attribute [instance] Chart.nonempty

lemma chartExists (hp : IsHProjective X.toSpec) (y : X.S) : ∃ C : Chart X, y ∈ C.U := by
  obtain ⟨U,hu,hy,-⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ (⊤ : X.S.Opens) from trivial)
  have : Nonempty U := ⟨⟨y,hy⟩⟩
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let a := X.toSpec.appLE ⊤ U (by simp)
  let g := a.hom.comp e.hom
  let : Algebra k Γ(X.S,U) := g.toAlgebra
  have he : e.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso e).2
  have hf : Algebra.FiniteType k Γ(X.S,U) :=
    (X.toSpec.finiteType_appLE (isAffineOpen_top _) hu _).comp he
  obtain ⟨S,hS⟩ := hf.1
  refine ⟨⟨U,hu,S,?_⟩,hy⟩
  intro x R hR u v hk h
  letI := residueScalar X x.val
  let ψ := (X.S.residue x.val).hom
  let M := (hu.primeIdealOf x).asIdeal.primeCompl
  have : IsLocalization M (X.S.presheaf.stalk x.val) := hu.isLocalization_stalk x
  have hc (c : k) : X.S.evaluation U x.val x.property (algebraMap k Γ(X.S,U) c) =
      algebraMap k (X.S.residueField x.val) c :=
    congrArg (X.S.residue x.val) (X.S.presheaf.germ_res_apply
      (homOfLE (show U ≤ ⊤ from le_top)) x.val x.property (X.toSpec.appTop (e c)))
  have heq : u.comp ψ = v.comp ψ := by
    refine IsLocalization.ringHom_ext M (RingHom.ext fun t => ?_)
    change u (X.S.evaluation U x.val x.property t) = v (X.S.evaluation U x.val x.property t)
    have ht : t ∈ Algebra.adjoin k (S : Set Γ(X.S,U)) := by rw [hS]; trivial
    induction ht using Algebra.adjoin_induction with
    | mem t ht => exact h ⟨t,ht⟩
    | algebraMap c => rw [hc,hk]
    | add t t' _ _ ht ht' => rw [map_add,map_add,map_add,ht,ht']
    | mul t t' _ _ ht ht' => rw [map_mul,map_mul,map_mul,ht,ht']
  ext t
  obtain ⟨b,rfl⟩ := X.S.residue_surjective x.val t
  exact DFunLike.congr_fun heq b

lemma coverCharts (hp : IsHProjective X.toSpec) :
    ∃ (ι : Type u) (_ : Fintype ι) (C : ι → Chart X), ∀ x : X.S, ∃ i, x ∈ (C i).U := by
  choose C hC using fun x : X.S => chartExists hp x
  have := X.compact
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => ((C x).U : Set X.S))
    (fun i => (C i).U.isOpen) fun x _ => Set.mem_iUnion.mpr ⟨x,hC x⟩
  refine ⟨s,inferInstance,fun i => C i.val,fun x => ?_⟩
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨⟨i,hi⟩,hx⟩

def Chart.coordinates (C : Chart X) (i : C.S) : X.F :=
  X.S.germToFunctionField C.U i.val

def Chart.values (C : Chart X) (x : X.S) (hx : x ∈ C.U) (i : C.S) : X.S.presheaf.stalk x :=
  X.S.presheaf.germ C.U x hx i.val

lemma Chart.generate (C : Chart X) (a : Modification G X) {g : G.S ⟶ V.S}
    (hg : g ≫ V.toSpec = G.toSpec) (hj : Joint a.f g) (y : G.S) (hy : a.f y ∈ C.U) :
    letI := (g.residueFieldMap y).hom.toAlgebra
    IntermediateField.adjoin (V.S.residueField (g y)) (Set.range fun i : C.S =>
      G.S.residue y (a.f.stalkMap y (C.values (a.f y) hy i))) = ⊤ := by
  letI := (g.residueFieldMap y).hom.toAlgebra
  refine generated _ (fun R hR u v hv ht => hj.residue y u v ?_ hv)
  letI := residueScalar X (a.f y)
  letI := residueScalar V (g y)
  letI := residueScalar G y
  have hs : u.comp (a.f.residueFieldMap y).hom = v.comp (a.f.residueFieldMap y).hom := by
    apply C.determines ⟨_,hy⟩
    · intro c
      change u (a.f.residueFieldMap y (algebraMap k (X.S.residueField (a.f y)) c)) = v _
      rw [residueComm a.projective.2 y c,← residueComm hg y c]
      exact hv _
    intro i
    exact ht i
  exact DFunLike.congr_fun hs

end BCHM.NV.Flatten
end

/-! Control fibre dimensions of the main transform by preserving a
finite list of polynomial dependencies. No smoothness or separability
of the generic fibre is needed. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Flatten
variable {k : Type u} [Field k] {X Z V G : Variety k}
attribute [local instance] Variety.scalars

lemma dimensionField (X : Variety k) :
    topologicalKrullDim X.S = (Cardinal.toENat (Algebra.trdeg k X.F) : WithBot ℕ∞) := by
  have := NR.varietyFiniteType X
  let η := genericPoint X.S
  letI := residueScalar X η
  let r : X.F →ₐ[k] X.S.residueField η :=
    { toRingHom := (X.S.residue η).hom, commutes' := fun _ => rfl }
  let e := AlgEquiv.ofBijective r ⟨r.injective,X.S.residue_surjective η⟩
  rw [e.trdeg_eq]
  exact topologicalKrullDim_eq_trdeg_residueField k X.S X.toSpec η (genericPoint_spec _)

lemma relativeDimension [Algebra Z.F X.F] [IsScalarTower k Z.F X.F] :
    ∃ r : ℕ, Algebra.trdeg Z.F X.F = r ∧
      topologicalKrullDim X.S = topologicalKrullDim Z.S + r := by
  have he : topologicalKrullDim X.S = topologicalKrullDim Z.S +
      (Cardinal.toENat (Algebra.trdeg Z.F X.F) : WithBot ℕ∞) := by
    rw [dimensionField,dimensionField,← trdeg_add_eq k Z.F (A:=X.F),map_add]
    rfl
  have hf : Cardinal.toENat (Algebra.trdeg Z.F X.F) ≠ ⊤ := by
    intro h
    rw [h,dimensionNat X,dimensionNat Z] at he
    have hh : (((topologicalKrullDim X.S).unbotD 0).toNat : ℕ∞) =
        (((topologicalKrullDim Z.S).unbotD 0).toNat : ℕ∞) + ⊤ := WithBot.coe_injective he
    simp at hh
  obtain ⟨r,h⟩ := Cardinal.lt_aleph0.mp (Cardinal.toENat_ne_top.mp hf)
  refine ⟨r,h,?_⟩
  simpa [h] using he

lemma relation {r : ℕ} [Algebra Z.F X.F] (h : Algebra.trdeg Z.F X.F = r)
    (x : Fin (r+1) → X.F) :
    ∃ p : MvPolynomial (Fin (r+1)) Z.F, p ≠ 0 ∧ p.eval₂ (algebraMap Z.F X.F) x = 0 := by
  by_contra! h'
  have hi : AlgebraicIndependent Z.F x :=
    algebraicIndependent_iff.mpr fun p hp => by_contra fun hn => h' p hn hp
  have hl := hi.lift_cardinalMk_le_trdeg
  rw [h] at hl
  simp at hl

lemma pointDimension {g : G.S ⟶ V.S} (h : g ≫ V.toSpec = G.toSpec) (y : G.S)
    {r : ℕ} (hd : letI := (g.residueFieldMap y).hom.toAlgebra
       Algebra.trdeg (V.S.residueField (g y)) (G.S.residueField y) ≤ r) :
    topologicalKrullDim (closure ({y} : Set G.S)) ≤
      topologicalKrullDim (closure ({g y} : Set V.S)) + r := by
  have := NR.varietyFiniteType G
  have := NR.varietyFiniteType V
  letI := residueScalar V (g y)
  letI := residueScalar G y
  letI := (g.residueFieldMap y).hom.toAlgebra
  have : IsScalarTower k (V.S.residueField (g y)) (G.S.residueField y) :=
    IsScalarTower.of_algebraMap_eq fun c => (residueComm h y c).symm
  rw [topologicalKrullDim_closure_singleton_eq_trdeg k G.S G.toSpec y,
    topologicalKrullDim_closure_singleton_eq_trdeg k V.S V.toSpec (g y),
    ← trdeg_add_eq k (V.S.residueField (g y)) (A:=G.S.residueField y),map_add]
  have hl : Cardinal.toENat (Algebra.trdeg (V.S.residueField (g y))
      (G.S.residueField y)) ≤ r := by simpa using Cardinal.enat_gc.monotone_u hd
  exact WithBot.coe_le_coe.mpr (add_le_add le_rfl hl)

variable {p : ℕ} [Fact p.Prime] [CharP k p]

set_option maxHeartbeats 1300000 in
lemma modifiedBase (hr : (frobenius k p).Finite) (f : X.S ⟶ Z.S) (hc : Contraction f)
    (hz : Regular Z) (hp : IsHProjective X.toSpec) :
    ∃ (V : Variety k) (b : Modification V Z) (r : ℕ), Regular V ∧
      topologicalKrullDim X.S = topologicalKrullDim Z.S + r ∧
      ∀ (G : Variety k) (a : Modification G X) (g : G.S ⟶ V.S), ProjectiveOver g →
      Function.Surjective g → Joint a.f g → g ≫ b.f = a.f ≫ f → ∀ y : G.S,
        topologicalKrullDim (closure ({y} : Set G.S)) ≤
          topologicalKrullDim (closure ({g y} : Set V.S)) + r := by
  obtain ⟨φ,hφ⟩ := genericMap hc.2.2.1 hc.1.2
  letI := φ.toRingHom.toAlgebra
  have : IsScalarTower k Z.F X.F := IsScalarTower.of_algebraMap_eq
    fun c => (φ.commutes c).symm
  obtain ⟨r,hr',hd⟩ := relativeDimension (Z:=Z) (X:=X)
  obtain ⟨ι,hi,C,hC⟩ := coverCharts hp
  let I := Σ i, Fin (r+1) → (C i).S
  let w (j : I) := (C j.1).coordinates ∘ j.2
  choose P hP hP' using fun j => relation hr' (w j)
  let c (j : I) (d : (P j).support) := (P j).coeff d.val
  have : ∀ j : I, Nonempty ↥(P j).support := fun j =>
    Finset.nonempty_coe_sort.mpr (MvPolynomial.support_nonempty.mpr (hP j))
  obtain ⟨B,u,hn,hu⟩ := simultaneously hz c (fun j d => MvPolynomial.mem_support_iff.mp d.property)
  obtain ⟨V,v,_,hv,_⟩ := initialResolution hr hn
  let b := chainMod v u
  refine ⟨V,b,r,hv,hd,fun G a g hg hs hj he y => ?_⟩
  obtain ⟨i,hy⟩ := hC (a.f y)
  apply pointDimension hg.2 y
  letI := (g.residueFieldMap y).hom.toAlgebra
  refine trdegBound _ ((C i).generate a hg.2 hj y hy) (fun t => ?_)
  let j : I := ⟨i,t⟩
  exact fibreDependent (φ:=φ.toRingHom) hφ hs a b he (P j) ((hu j).lift v b rfl) y
    ((C i).values (a.f y) hy ∘ t) (w j) (fun l =>
      X.S.algebraMap_germ_eq_germToFunctionField hy (t l).val) (hP' j)

end BCHM.NV.Flatten
end
