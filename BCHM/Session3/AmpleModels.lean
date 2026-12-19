module

public import BCHM.Resolution
public import BCHM.Session3.Projective
import BCHM.Session3.Rational
import BCHM.Session2.ResolutionStalk
import BCHM.Session2.ResolutionProduct
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IsoOverDenseOpen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniqueness of small models carrying a common ample divisor.

Clear the coefficients of a rational ample polarization. Local generating
sections on two models give inverse ratios on their common graph. Those
ratios are units, so nonvanishing opens of the sections agree on the graph.
No factoriality assumption on the two models is needed.

The auxiliary sums, contraction and descent calculations are adapted from
Session5.AmpleSums, Session5.MovContractions and Session4.DirMarked. All
three depend on Divisors, which uses this result. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session3.Models

section
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
variable {D E : Divisor X}

private theorem cartier_add (hd : Cartier D) (he : Cartier E) : Cartier (D+E) := by
  intro x
  obtain ⟨V,t,hv,ht,h⟩ := hd x
  obtain ⟨W,u,hw,hu,h'⟩ := he x
  refine ⟨V ⊓ W,t*u,⟨hv,hw⟩,mul_ne_zero ht hu,fun P hp => ?_⟩
  rw [Finsupp.add_apply,h P hp.1,h' P hp.2]
  simp only [ord,Scheme.ord_mul ht hu,Int.cast_add] <;> rfl

private theorem unroundedSectionTest (D : Divisor X) (V : X.S.Opens) (m : ℕ) (a : X.F)
    (ha : a ≠ 0) : IsSection D V m a ↔
    ∀ P : Prime X, P.val ∈ V → 0 ≤ (ord P a : ℝ) + m * D P := by
  simp only [IsSection, ha, false_or, ← neg_le_iff_add_nonneg', Int.le_floor, Int.cast_neg]


theorem addAmpleCartier (hd : AmpleCartier π D) (he : AmpleCartier π E) :
    AmpleCartier π (D+E) := by
  have hsep : X.S.IsSeparated := by
    have := X.quasiProjective.isSeparated
    rw [Scheme.isSeparated_iff, ← CategoryTheory.Limits.terminal.comp_from X.toSpec]
    infer_instance
  refine ⟨cartier_add hd.1 he.1,fun V x hx => ?_⟩
  obtain ⟨m,f,A,hm,hf,hxA,ha,hA⟩ := hd.2 V x hx
  obtain ⟨n,g,B,hn,hg,hxB,hb,hB⟩ := he.2 V x hx
  have hf0 := ((hA x).mp hxA).2.1
  have hg0 := ((hB x).mp hxB).2.1
  have ht0 := mul_ne_zero (pow_ne_zero n hf0) (pow_ne_zero m hg0)
  have heq (P : Prime X) :
      (ord P (f^n*g^m) : ℝ) + ((m*n : ℕ) : ℝ)*(D+E) P =
        n * ((ord P f : ℝ) + m*D P) + m * ((ord P g : ℝ) + n*E P) := by
    simp only [ord, Scheme.ord_mul (pow_ne_zero n hf0) (pow_ne_zero m hg0),
      Scheme.ord_pow, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Nat.cast_mul, Finsupp.add_apply]
    ring
  have h₁ := (unroundedSectionTest D _ _ _ hf0).mp hf
  have h₂ := (unroundedSectionTest E _ _ _ hg0).mp hg
  refine ⟨m*n,f^n*g^m,A ⊓ B,mul_pos hm hn,?_,⟨hxA,hxB⟩,ha.inf hb,fun y => ?_⟩
  · refine (unroundedSectionTest _ _ _ _ ht0).mpr fun P hp => ?_
    rw [heq]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (h₁ P hp))
      (mul_nonneg (Nat.cast_nonneg _) (h₂ P hp))
  · constructor
    · rintro ⟨hyA,hyB⟩
      obtain ⟨hy,_,L,hL,hl⟩ := (hA y).mp hyA
      obtain ⟨_,_,M,hM,hr⟩ := (hB y).mp hyB
      refine ⟨hy,ht0,L ⊓ M,⟨hL,hM⟩,fun P hp => ?_⟩
      rw [heq, hl P hp.1, hr P hp.2, mul_zero, mul_zero, add_zero]
    · rintro ⟨hy,_,L,hL,hl⟩
      let M := L ⊓ π ⁻¹ᵁ V.1
      have hzero (P : Prime X) (hp : P.val ∈ M) :
          (ord P f : ℝ)+m*D P = 0 ∧ (ord P g : ℝ)+n*E P = 0 := by
        have e := (heq P).symm.trans (hl P hp.1)
        have hnn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (h₁ P hp.2)
        have hnn' := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (h₂ P hp.2)
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have hm' : (0 : ℝ) < m := by exact_mod_cast hm
        exact ⟨(mul_eq_zero.mp (show (n : ℝ)*((ord P f : ℝ)+m*D P) = 0 from
          by linarith)).resolve_left hn'.ne', (mul_eq_zero.mp (show
            (m : ℝ)*((ord P g : ℝ)+n*E P) = 0 from by linarith)).resolve_left hm'.ne'⟩
      exact ⟨(hA y).mpr ⟨hy,hf0,M,⟨hL,hy⟩,fun P hp => (hzero P hp).1⟩,
        (hB y).mpr ⟨hy,hg0,M,⟨hL,hy⟩,fun P hp => (hzero P hp).2⟩⟩

theorem natAmpleCartier (h : AmpleCartier π D) {n : ℕ} (hn : 0 < n) :
    AmpleCartier π (n • D) := by
  induction n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n ih =>
    by_cases he : n = 0
    · simpa [he]
    rw [succ_nsmul]
    exact addAmpleCartier (ih (Nat.pos_of_ne_zero he)) h

theorem sumAmpleCartier {ι : Type*} (s : Finset ι) (A : ι → Divisor X)
    (ha : ∀ i, AmpleCartier π (A i)) (hs : s.Nonempty) :
    AmpleCartier π (∑ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rcases s.eq_empty_or_nonempty with he|he
    · simpa [he] using ha i
    exact addAmpleCartier (ha i) (ih he)

/-- A single functional can make finitely many weights integral while
preserving any specified finite list of strict positivity conditions. -/
theorem integerWeights (S T : Finset ℝ) (hs : ∀ x ∈ S, 0 < x) :
    ∃ φ : ℝ →ₗ[ℚ] ℚ, (∀ x ∈ S, 0 < φ x) ∧ (∀ x ∈ T, ∃ z : ℤ, φ x = z) := by
  let e := (Fintype.equivFin T).symm
  obtain ⟨φ,n,hφ,hn⟩ := integerFunctional (fun i => (e i).val) S hs
  refine ⟨φ,hφ,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
  exact ⟨n i,by simpa [hi] using hn i⟩

/-- Apply a rational functional coefficientwise to a real Weil divisor. -/
def mapped (φ : ℝ →ₗ[ℚ] ℚ) : Divisor X →+ Divisor X where
  toFun A := A.mapRange (fun x => (φ x : ℝ)) (by simp)
  map_zero' := by ext; simp
  map_add' := by intro A B; ext; simp

theorem mappedApply (φ : ℝ →ₗ[ℚ] ℚ) (A : Divisor X) (P : Prime X) :
    mapped φ A P = (φ (A P) : ℝ) := rfl

theorem mappedCartier (φ : ℝ →ₗ[ℚ] ℚ) (h : Cartier D) {c : ℝ} {z : ℤ}
    (he : φ c = z) : mapped φ (c • D) = z • D := by
  ext P
  obtain ⟨V,t,hp,_,ht⟩ := h P.val
  rw [mappedApply, Finsupp.smul_apply, Finsupp.smul_apply, zsmul_eq_mul, smul_eq_mul,
    ht P hp, mul_comm c, ← zsmul_eq_mul, map_zsmul, he, zsmul_eq_mul]
  simp [mul_comm]

theorem mappedRational (φ : ℝ →ₗ[ℚ] ℚ) (h : RationalDiv D) {m : ℕ}
    (he : φ 1 = m) : mapped φ D = m • D := by
  ext P
  obtain ⟨q,hq⟩ := h P
  have he' : φ (q : ℝ) = q * m := by
    simpa [Rat.smul_def,he] using φ.map_smul q (1 : ℝ)
  rw [mappedApply, Finsupp.smul_apply, nsmul_eq_mul, hq, he']
  simp [mul_comm]

theorem positiveIndex (φ : ℝ →ₗ[ℚ] ℚ) {x : ℝ} (hp : 0 < φ x)
    (hi : ∃ z : ℤ, φ x = z) : ∃ n : ℕ, 0 < n ∧ φ x = n := by
  obtain ⟨z,hz⟩ := hi
  have hz' : 0 < z := by exact_mod_cast hz ▸ hp
  exact ⟨z.toNat,by omega,hz.trans (by exact_mod_cast (Int.toNat_of_nonneg hz'.le).symm)⟩

theorem ampleMultiple (hd : RationalDiv D) (ha : Ample π D) :
    ∃ m : ℕ, 0 < m ∧ AmpleCartier π (m • D) := by
  obtain ⟨n,c,A,hA,hD⟩ := ha
  let S := insert 1 (Finset.univ.image c)
  have hs : ∀ x ∈ S, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact one_pos
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact (hA i).1
  obtain ⟨φ,hp,hi⟩ := integerWeights S S hs
  obtain ⟨m,hm,hφ⟩ := positiveIndex φ (hp _ (Finset.mem_insert_self ..)) (hi _ (Finset.mem_insert_self ..))
  have hc (i : Fin (n+1)) : c i ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ _))
  choose l hl hl' using fun i => positiveIndex φ (hp _ (hc i)) (hi _ (hc i))
  refine ⟨m,hm,?_⟩
  rw [← mappedRational φ hd hφ,hD,map_sum]
  refine sumAmpleCartier _ _ (fun i => ?_) Finset.univ_nonempty
  rw [mappedCartier φ (hA i).2.1 (show φ (c i) = ((l i : ℤ) : ℚ) by simpa using hl' i), natCast_zsmul]
  exact natAmpleCartier (hA i).2 (hl i)


end

section
variable {k : Type u} [Field k] {X W : Variety k}
private theorem appGerm (a : Modification W X) (O : X.S.Opens)
    [Nonempty O] [Nonempty (a.f ⁻¹ᵁ O)] (s : Γ(X.S,O)) :
    W.S.germToFunctionField _ (a.f.app O s) = a.pull (X.S.germToFunctionField O s) := by
  obtain ⟨x, hx⟩ := Classical.choice (show Nonempty (a.f ⁻¹ᵁ O) from inferInstance)
  rw [← W.S.algebraMap_germ_eq_germToFunctionField hx,
    ← Scheme.Hom.germ_stalkMap_apply a.f O x hx, ← Resolution.stalk_comm,
    X.S.algebraMap_germ_eq_germToFunctionField (x := a.f x) (U := O) hx]

/-- Regular sections descend across a projective birational morphism to a
normal variety, by testing the lifted function at every height-one point. -/
theorem contractionOfModification (a : Modification W X) (hx : IsNormal X.S) :
    Contraction a.f := by
  refine ⟨a.projective, hx, Resolution.surjective a, fun V => ?_⟩
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  by_cases he : V = ⊥
  · subst V
    have : Subsingleton Γ(W.S, a.f ⁻¹ᵁ ⊥) := by rw [Scheme.Hom.preimage_bot]; infer_instance
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  have hv : (V : Set X.S).Nonempty := Set.ne_empty_iff_nonempty.mp
    (fun e => he (Opens.ext e))
  have : Nonempty V := hv.to_subtype
  have : Nonempty (a.f ⁻¹ᵁ V) := by
    obtain ⟨x, hm⟩ := hv
    obtain ⟨w, rfl⟩ := Resolution.surjective a x
    exact ⟨⟨w,hm⟩⟩
  constructor
  · intro s t e
    apply X.S.germToFunctionField_injective V
    apply a.pull.injective
    rw [← appGerm a V, ← appGerm a V, e]
  intro t
  let f := a.pull.symm (W.S.germToFunctionField _ t)
  have hreg (P : Prime X) (hp : P.val ∈ V) : 0 ≤ ord P f := by
    obtain ⟨z, hz⟩ := Resolution.surjective a P.val
    let E : Prime W := ⟨z,Resolution.coheight_one a hx z (by rw [hz,P.property])⟩
    have he : a.f E.val = P.val := hz
    have hc : Order.coheight (a.f E.val) = 1 := by rw [he, P.property]
    rw [ord, ← he, ← Resolution.ord_pull a hx E.val hc]
    unfold f
    rw [a.pull.apply_symm_apply]
    have hE : E.val ∈ a.f ⁻¹ᵁ V := show a.f E.val ∈ V from he.symm ▸ hp
    by_cases ht : t = 0
    · subst t
      simp
    exact Scheme.ord_algebraMap_section_nonneg ⟨E.val, hE⟩ ht
  obtain ⟨s, hs⟩ := exists_regular_section hx V f hreg
  refine ⟨s, W.S.germToFunctionField_injective _ ?_⟩
  rw [appGerm, hs]
  exact a.pull.apply_symm_apply _


end

section
open Limits
private theorem epi_surjective {S T : Scheme.{u}} (a : S ⟶ T) [Surjective a]
    [QuasiCompact a] [IsReduced T] : Epi a := by
  have := IsSchemeTheoreticallyDominant.of_isDominant a
  constructor
  intro Z f g he
  have hbase : f.base = g.base := by
    ext y
    obtain ⟨x,rfl⟩ := a.surjective y
    exact congrArg (fun v : S ⟶ Z => v x) he
  apply Scheme.Hom.ext hbase
  intro V
  have : Mono (a.app (g ⁻¹ᵁ V)) :=
    ConcreteCategory.mono_of_injective _ (a.app_injective _)
  rw [← cancel_mono (a.app (g ⁻¹ᵁ V)),Category.assoc,a.naturality,← Category.assoc]
  exact (Scheme.Hom.congr_app he.symm V).symm

private theorem descend_affine {S T Y : Scheme.{u}} (a : S ⟶ T) (b : S ⟶ Y)
    [IsIso a.appTop] [IsAffine Y] : ∃ f : T ⟶ Y, a ≫ f = b := by
  refine ⟨T.toSpecΓ ≫ Spec.map (b.appTop ≫ inv a.appTop) ≫ inv Y.toSpecΓ, ?_⟩
  rw [← cancel_mono Y.toSpecΓ]
  simp only [Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  rw [← Category.assoc,Scheme.toSpecΓ_naturality,Category.assoc,← Spec.map_comp,
    Category.assoc,IsIso.inv_hom_id,Category.comp_id,Scheme.toSpecΓ_naturality]

variable {k : Type u} [Field k] {W X Y : Variety k}

private theorem descend_open (a : W.S ⟶ X.S) (b : W.S ⟶ Y.S) (ha : Contraction a)
    (U : X.S.Opens) (V : Y.S.Opens) (hv : IsAffineOpen V) (hle : a ⁻¹ᵁ U ≤ b ⁻¹ᵁ V) :
    ∃ f : U.toScheme ⟶ Y.S,
      pullback.fst a U.ι ≫ b = pullback.snd a U.ι ≫ f := by
  have htop : IsIso (a ∣_ U).appTop := by
    rw [morphismRestrict_appTop]
    exact IsIso.comp_isIso' (ha.2.2.2 _) (W.S.presheaf.map_isIso _)
  have : IsAffine V.toScheme := hv
  obtain ⟨f,hf⟩ := descend_affine (a ∣_ U) (b.resLE V _ hle)
  refine ⟨f ≫ V.ι,?_⟩
  rw [← cancel_epi (pullbackRestrictIsoRestrict a U).inv,
    pullbackRestrictIsoRestrict_inv_fst_assoc,← Category.assoc,← morphismRestrict,
    ← Category.assoc,hf,Scheme.Hom.resLE_comp_ι]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Descend through a modification when there are compatible affine
target charts near each fibre. -/
theorem descend_graph (a : Modification W X) (b : W.S ⟶ Y.S) (hx : IsNormal X.S)
    (h : ∀ x : X.S, ∃ (U : X.S.Opens) (V : Y.S.Opens), x ∈ U ∧
      IsAffineOpen V ∧ a.f ⁻¹ᵁ U ≤ b ⁻¹ᵁ V) : ∃ f : X.S ⟶ Y.S, a.f ≫ f = b := by
  have ha := contractionOfModification a hx
  have : Surjective a.f := ⟨ha.2.2.1⟩
  have := isProper_of_isProjectiveMorphism _ ha.1.1
  choose U V hu hv hle using h
  have hU : iSup U = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x,hu x⟩
  let 𝒰 := X.S.openCoverOfIsOpenCover U hU
  have hlocal : ∀ i : 𝒰.I₀, ∃ f : 𝒰.X i ⟶ Y.S,
      pullback.fst a.f (𝒰.f i) ≫ b = pullback.snd a.f (𝒰.f i) ≫ f :=
    fun i => descend_open a.f b ha (U i) (V i) (hv i) (hle i)
  choose u hfac using hlocal
  refine ⟨𝒰.glueMorphisms u ?_, ?_⟩
  · intro i j
    have := isReduced_of_isOpenImmersion (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i)
    have := epi_surjective (pullback.snd a.f (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i))
    rw [← cancel_epi (pullback.snd a.f (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i)),
      ← cancel_epi (pullback.congrHom rfl pullback.condition.symm).hom]
    conv_rhs =>
      simp only [pullback.congrHom_hom, limit.lift_π_assoc, PullbackCone.mk_pt, cospan_right,
        PullbackCone.mk_π_app, Category.comp_id]
    rw [← pullbackLeftPullbackSndIso_inv_snd_snd, Category.assoc,
      ← pullbackLeftPullbackSndIso_inv_snd_snd, Category.assoc, ← pullback.condition_assoc,
      ← hfac i, ← pullback.condition_assoc, ← hfac j]
    simp
  · apply Scheme.Cover.hom_ext (𝒰.pullback₁ a.f)
    intro i
    simp [pullback.condition_assoc, hfac]

theorem epi_modification (a : Modification W X) : Epi a.f := by
  have : Surjective a.f := ⟨Resolution.surjective a⟩
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  exact epi_surjective _
end

variable {k : Type u} [Field k] {X Y W T : Variety k}

private theorem iso_generic (a : Modification T X) :
    ∃ V : X.S.Opens, genericPoint X.S ∈ V ∧ IsIso (a.f ∣_ V) := by
  have : IsProper a.f := isProper_of_isProjectiveMorphism _ a.projective.1
  have : Finite (irreducibleComponents T.S) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  have : Finite (irreducibleComponents X.S) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  obtain ⟨V, hd, hv⟩ := exists_dense_open_isIso_morphismRestrict_of_isBirational a.f (Resolution.birational a)
    (Or.inl inferInstance) (Or.inl ⟨inferInstance, inferInstance⟩)
  obtain ⟨x, hx⟩ := hd.nonempty
  exact ⟨V, ((genericPoint_spec X.S).specializes (Set.mem_univ x)).mem_open V.isOpen hx, hv⟩



theorem uniqueOver (a : Modification W X) (b : Modification Y X) (f g : W.S ⟶ Y.S)
    (hf : f ≫ b.f = a.f) (hg : g ≫ b.f = a.f) : f = g := by
  obtain ⟨V,hv,hiso⟩ := iso_generic b
  let U := a.f ⁻¹ᵁ V
  have : IsProper b.f := isProper_of_isProjectiveMorphism _ b.projective.1
  have : IsDominant a.f := (Resolution.birational a).isDominant
  have hη : genericPoint W.S ∈ U := by
    change a.f (genericPoint W.S) ∈ V
    obtain ⟨w, hw⟩ := Resolution.surjective a (genericPoint X.S)
    exact ((genericPoint_specializes w).map a.f.continuous).mem_open V.isOpen (hw.symm ▸ hv)
  have : IsDominant U.ι := by
    refine ⟨fun w => closure_mono ?_ (genericPoint_specializes w).mem_closure⟩
    exact Set.singleton_subset_iff.mpr ⟨⟨_,hη⟩,rfl⟩
  apply ext_of_isDominant_of_isSeparated b.f (hf.trans hg.symm) U.ι
  have h1 : U ≤ f ⁻¹ᵁ (b.f ⁻¹ᵁ V) := by rw [← Scheme.Hom.comp_preimage,hf]
  have h2 : U ≤ g ⁻¹ᵁ (b.f ⁻¹ᵁ V) := by rw [← Scheme.Hom.comp_preimage,hg]
  rw [← Scheme.Hom.resLE_comp_ι f h1,← Scheme.Hom.resLE_comp_ι g h2]
  suffices he : f.resLE _ _ h1 = g.resLE _ _ h2 by rw [he]
  rw [← cancel_mono (b.f ∣_ V),← cancel_mono V.ι]
  simp only [Category.assoc,morphismRestrict_ι,Scheme.Hom.resLE_comp_ι_assoc,hf,hg]

/-- The order computed with a downstairs rational section on the small model. -/
def order (D : Divisor X) (n : ℕ) (u : X.F) (P : Prime X) : ℝ :=
  (ord P u : ℝ) + n * D P

def live (a : Modification W X) (ha : Small a) (D : Divisor X) (n : ℕ) (u : X.F) (x : W.S) : Prop :=
  ∃ O : W.S.Opens, x ∈ O ∧ ∀ P : Prime W, P.val ∈ O →
    order D n u ⟨a.f P.val,ha P⟩ = 0

/-- A chart for an integral ample transform may be described by a
downstairs rational section of some positive degree. -/
theorem chart (a : Modification W X) (hx : IsNormal X.S) (ha : Small a)
    (D : Divisor X) (L : Divisor W) (hd : IntegralDiv D) (hl : PushesTo a L D)
    (h : Ample a.f L) (V : X.S.affineOpens) (x : W.S) (hxV : a.f x ∈ V.1) :
    ∃ (n : ℕ) (u : X.F) (A : W.S.Opens), 0 < n ∧ u ≠ 0 ∧
      (∀ P : Prime X, P.val ∈ V.1 → 0 ≤ order D n u P) ∧
      live a ha D n u x ∧ IsAffineOpen A ∧
      ∀ y, a.f y ∈ V.1 → live a ha D n u y → y ∈ A := by
  have hrat : RationalDiv L := by
    intro P
    let Q : Prime X := ⟨_,ha P⟩
    obtain ⟨i,hi⟩ := hd Q
    exact ⟨i,by rw [hl Q P rfl,hi]; simp⟩
  obtain ⟨l,hl',hA⟩ := ampleMultiple hrat h
  obtain ⟨m,g,A,hm,hs,hxA,hopen,hgen⟩ := hA.2 V x hxV
  obtain ⟨h0,U,hu,hU⟩ := ((hgen _).mp hxA).2
  let u := a.pull.symm g
  have he (P : Prime W) :
      order D (m*l) u ⟨a.f P.val,ha P⟩ = (ord P g : ℝ) + m * (l • L) P := by
    rw [order,ord,← Resolution.ord_pull a hx P.val (ha P) u,
      show a.pull u = g from a.pull.apply_symm_apply _,← hl _ P rfl,
      Finsupp.nsmul_apply,nsmul_eq_mul,Nat.cast_mul,mul_assoc]
    rfl
  refine ⟨m*l,u,A,Nat.mul_pos hm hl',(map_ne_zero _).mpr h0,?_,
    ⟨U,hu,fun P hP => (he P).trans (hU P hP)⟩,hopen,?_⟩
  · intro Q hQ
    obtain ⟨z,hz⟩ := Resolution.surjective a Q.val
    let P : Prime W := ⟨z,Resolution.coheight_one a hx z (by rw [hz,Q.property])⟩
    have hh : (⟨a.f P.val,ha P⟩ : Prime X) = Q := Subtype.ext hz
    rw [← hh,he]
    exact (unroundedSectionTest _ _ _ _ h0).mp hs P (show a.f z ∈ V.1 from hz.symm ▸ hQ)
  · rintro y hy ⟨O,ho,hO⟩
    exact (hgen y).mpr ⟨hy,h0,O,ho,fun P hP => (he P).symm.trans (hO P hP)⟩

private theorem ratio_order (D : Divisor X) {n m : ℕ} {u v : X.F}
    (hu : u ≠ 0) (hv : v ≠ 0) (Q : Prime X) :
    (ord Q (v^n / u^m) : ℝ) =
      n * order D m v Q - m * order D n u Q := by
  simp only [order,ord,Scheme.ord_div _ (pow_ne_zero n hv) (pow_ne_zero m hu),
    Scheme.ord_pow,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  ring

/-- A local section of positive degree nonvanishing at a point allows
all other sections over the same open to be compared by regular ratios. -/
private theorem ratio_regular (a : Modification W X) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (ha : Small a) (D : Divisor X) {n m : ℕ} {u v : X.F}
    (hu : u ≠ 0) (hv : v ≠ 0) (V : X.S.Opens) (x : W.S) (hxV : a.f x ∈ V)
    (h : live a ha D n u x) (h' : ∀ P : Prime X, P.val ∈ V → 0 ≤ order D m v P) :
    ∃ t : W.S.presheaf.stalk x, algebraMap (W.S.presheaf.stalk x) W.S.functionField t =
      a.pull (v^n/u^m) ∧
      (0 < n → IsUnit t → live a ha D m v x) := by
  obtain ⟨U,hu',hU⟩ := h
  let O := U ⊓ (a.f ⁻¹ᵁ V)
  have ho : x ∈ O := ⟨hu',hxV⟩
  have he (P : Prime W) (hp : P.val ∈ O) :
      (ord P (a.pull (v^n/u^m)) : ℝ) = n * order D m v ⟨a.f P.val,ha P⟩ := by
    let Q : Prime X := ⟨_,ha P⟩
    have h1 : ord P (a.pull (v^n/u^m)) = ord Q (v^n/u^m) :=
      Resolution.ord_pull a hx P.val (ha P) _
    rw [h1,ratio_order D hu hv,hU P hp.1,mul_zero,sub_zero]
  have : Nonempty O := ⟨⟨x,ho⟩⟩
  obtain ⟨s,hs⟩ := exists_regular_section hw O (a.pull (v^n/u^m)) (by
    intro P hp
    suffices h : 0 ≤ (ord P (a.pull (v^n/u^m)) : ℝ) by exact_mod_cast h
    rw [he P hp]
    exact mul_nonneg (Nat.cast_nonneg _) (h' _ hp.2))
  refine ⟨W.S.presheaf.germ O x ho s,(W.S.algebraMap_germ_eq_germToFunctionField ho s).trans hs,
    fun hn ht => ⟨W.S.basicOpen s,(W.S.mem_basicOpen s x ho).mpr ht,?_⟩⟩
  intro P hp
  have hp' := W.S.basicOpen_le s hp
  have hh := he P hp'
  rw [← hs,ord,← W.S.algebraMap_germ_eq_germToFunctionField hp',
    Scheme.ord_algebraMap_eq_zero_of_isUnit ((W.S.mem_basicOpen s P.val hp').mp hp),Int.cast_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

theorem transfer (a : Modification W X) (b : Modification Y X)
    (hx : IsNormal X.S) (hw : IsNormal W.S) (hy : IsNormal Y.S)
    (ha : Small a) (hb : Small b) (D : Divisor X) (hd : IntegralDiv D)
    (L : Divisor W) (hl : PushesTo a L D) (hL : Ample a.f L)
    (c : Modification T W) (d : Modification T Y) (hcd : c.f ≫ a.f = d.f ≫ b.f)
    (V : X.S.affineOpens) (z : T.S) (hz : a.f (c.f z) ∈ V.1) (m : ℕ) (v : X.F)
    (hv : v ≠ 0) (hs : ∀ P : Prime X, P.val ∈ V.1 → 0 ≤ order D m v P)
    (h : live b hb D m v (d.f z)) : live a ha D m v (c.f z) := by
  have he : a.f (c.f z) = b.f (d.f z) := congrArg (fun f : T.S ⟶ X.S => f z) hcd
  obtain ⟨n,u,_,hn,hu,hu',hgen,_⟩ := chart a hx ha D L hd hl hL V (c.f z) hz
  obtain ⟨r,hr,ht⟩ := ratio_regular a hx hw ha D hu hv V.1 _ hz hgen hs
  obtain ⟨s,hs',_⟩ := ratio_regular b hx hy hb D hv hu V.1 _ (he ▸ hz) h hu'
  apply ht hn
  apply (isUnit_map_iff (c.f.stalkMap z).hom r).mp
  refine IsUnit.of_mul_eq_one (d.f.stalkMap z s) ?_
  apply IsFractionRing.injective (T.S.presheaf.stalk z) T.S.functionField
  let p := Resolution.compose a c
  have hp : c.f ≫ a.f = p.f := rfl
  rw [map_mul,map_one,← Resolution.stalk_comm,← Resolution.stalk_comm,hr,hs',
    Resolution.pull_comp a c p hp,Resolution.pull_comp b d p hcd.symm,← map_mul,
    div_mul_div_cancel₀ (pow_ne_zero m hu),div_self (pow_ne_zero n hv),map_one]

theorem factor (a : Modification W X) (b : Modification Y X)
    (hx : IsNormal X.S) (hw : IsNormal W.S) (hy : IsNormal Y.S)
    (ha : Small a) (hb : Small b) (D : Divisor X) (hd : IntegralDiv D)
    (L : Divisor W) (G : Divisor Y) (hl : PushesTo a L D) (hg : PushesTo b G D)
    (hL : Ample a.f L) (hG : Ample b.f G) :
    ∃ f : W.S ⟶ Y.S, f ≫ b.f = a.f := by
  obtain ⟨T,c,d,_,hcd⟩ := commonModel hx a b
  have hc : ∀ z : T.S, a.f (c.f z) = b.f (d.f z) :=
    fun z => congrArg (fun f : T.S ⟶ X.S => f z) hcd
  have hh (x : W.S) : ∃ (U : W.S.Opens) (A : Y.S.Opens), x ∈ U ∧
      IsAffineOpen A ∧ c.f ⁻¹ᵁ U ≤ d.f ⁻¹ᵁ A := by
    obtain ⟨z,rfl⟩ := Resolution.surjective c x
    obtain ⟨V,hV,hv,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (a.f (c.f z)))
    let B : X.S.affineOpens := ⟨V,hV⟩
    obtain ⟨m,v,A,_,hv0,hs,hlive,hA,hi⟩ := chart b hx hb D G hd hg hG B (d.f z) (hc z ▸ hv)
    obtain ⟨O,ho,hO⟩ := transfer a b hx hw hy ha hb D hd L hl hL c d hcd B z hv m v hv0 hs hlive
    refine ⟨O ⊓ (a.f ⁻¹ᵁ V), A, ⟨ho,hv⟩,hA,?_⟩
    intro t ht
    have hbt : b.f (d.f t) ∈ V := (hc t) ▸ (show a.f (c.f t) ∈ V from ht.2)
    exact hi _ hbt (transfer b a hx hy hw hb ha D hd G hg hG d c hcd.symm B t hbt m v
      hv0 hs ⟨O,ht.1,hO⟩)
  obtain ⟨f,hf⟩ := descend_graph c d.f hw hh
  have := epi_modification c
  exact ⟨f,by rw [← cancel_epi c.f,← Category.assoc,hf,hcd]⟩

theorem uniqueModel (a : Modification W X) (b : Modification Y X)
    (hx : IsNormal X.S) (hw : IsNormal W.S) (hy : IsNormal Y.S)
    (h1 : Small a) (h2 : Small b) (D : Divisor X) (hd : IntegralDiv D)
    (L : Divisor W) (G : Divisor Y) (ha : PushesTo a L D) (hb : PushesTo b G D)
    (hl : Ample a.f L) (hg : Ample b.f G) :
    ∃! i : W.S ≅ Y.S, i.hom ≫ b.f = a.f := by
  obtain ⟨f,hf⟩ := factor a b hx hw hy h1 h2 D hd L G ha hb hl hg
  obtain ⟨g,hg⟩ := factor b a hx hy hw h2 h1 D hd G L hb ha hg hl
  have hfg : f ≫ g = 𝟙 W.S :=
    uniqueOver a a _ _ (by rw [Category.assoc,hg,hf]) (Category.id_comp _)
  have hgf : g ≫ f = 𝟙 Y.S :=
    uniqueOver b b _ _ (by rw [Category.assoc,hf,hg]) (Category.id_comp _)
  exact ⟨⟨f,g,hfg,hgf⟩,hf,fun i hi => Iso.ext (uniqueOver a b i.hom f hi hf)⟩

end BCHM.Session3.Models
end
