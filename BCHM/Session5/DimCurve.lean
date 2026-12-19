module

public import BCHM.Foundations
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Properties.Dimension

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Dimension.CurveTheory

open BCHM.Foundations
variable {k : Type u} [Field k] {X : Variety k}
attribute [local instance] Variety.scalars

theorem properScalars [IsAlgClosed k] (hp : IsHProjective X.toSpec) :
    Function.Bijective (((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop).hom :
      k →+* Γ(X.S, ⊤)) := by
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  apply IsAlgClosed.ringHom_bijective_of_isIntegral
  apply RingHom.isIntegral_respectsIso.2
    (e := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv)
  exact isIntegral_appTop_of_universallyClosed X.toSpec

theorem constantOfRegular [IsAlgClosed k] (hp : IsHProjective X.toSpec)
    (hx : IsNormal X.S) (z : X.F) (hz : ∀ P : Prime X, 0 ≤ ord P z) :
    ∃ a : k, algebraMap k X.F a = z := by
  obtain ⟨s, hs, _⟩ := regularInCodimensionOne hx ⊤ z (fun P _ => hz P)
  obtain ⟨a, ha⟩ := (properScalars hp).2 s
  exact ⟨a, (congrArg (X.S.germToFunctionField ⊤) ha).trans hs⟩

theorem closedPrime (hd : topologicalKrullDim X.S = 1) (P : Prime X) :
    IsClosed ({P.val} : Set X.S) := by
  apply isClosed_of_closure_subset
  intro y hy
  have hle := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hy)
  by_cases hy' : P.val ≤ y
  · exact ((Scheme.le_iff_specializes.mp hy').antisymm (Scheme.le_iff_specializes.mp hle)).eq
  have hlt : y < P.val := ⟨hle, hy'⟩
  have h := Order.coheight_strictAnti hlt (by rw [P.property]; simp)
  rw [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk] at hd
  have h' := (le_iSup (fun x : X.S => ringKrullDim (X.S.presheaf.stalk x)) y).trans hd.le
  rw [ringKrullDim_stalk_eq_coheight] at h'
  rw [P.property] at h
  exact (not_lt_of_ge h' (WithBot.coe_lt_coe.mpr h)).elim

theorem pointDegreeOne [IsAlgClosed k] (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (P : Prime X) : pointDegree P = 1 := by
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  have := isClosed_singleton_iff_isClosedImmersion.mp (closedPrime hd P)
  let f := X.S.fromSpecResidueField P.val ≫ X.toSpec
  let e := (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
    (Scheme.ΓSpecIso (X.S.residueField P.val)).hom
  let := e.hom.toAlgebra
  apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
  apply IsAlgClosed.ringHom_bijective_of_isIntegral
  apply RingHom.isIntegral_respectsIso.2
    (e := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv)
  apply RingHom.isIntegral_respectsIso.1
    (e := (Scheme.ΓSpecIso (X.S.residueField P.val)).commRingCatIsoToRingEquiv)
  exact isIntegral_appTop_of_universallyClosed f

def total (D : Divisor X) := D.sum (fun _ x => x)

theorem degreeTotal [IsAlgClosed k] (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (D : Divisor X) : curveDegree D = total D := by
  simp [curveDegree, total, pointDegreeOne hp hd]


def point (k : Type u) [Field k] : Variety k where
  S := Spec (.of k)
  toSpec := 𝟙 _
  quasiProjective := IsHProjective.isHQuasiProjective
    ⟨0, (projectiveSpaceOver.zeroIsoBase _).inv, inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩

local instance pointSubsingleton (k : Type u) [Field k] : Subsingleton (point k).S :=
  inferInstanceAs (Subsingleton (PrimeSpectrum k))

theorem pointIso (k : Type u) [Field k] :
    IsIso ((point k).S.fromSpecStalk (genericPoint (point k).S)) := by
  change IsIso ((Spec (.of k)).fromSpecStalk _)
  erw [Subsingleton.elim (genericPoint (point k).S) (IsLocalRing.closedPoint k),
    ← Spec_stalkClosedPointIso]
  infer_instance

theorem pointAlgClosed (k : Type u) [Field k] [IsAlgClosed k] : IsAlgClosed (point k).F := by
  let e : CommRingCat.of k ≅ (point k).S.presheaf.stalk (genericPoint (point k).S) :=
    (stalkClosedPointIso (.of k)).symm ≪≫ (point k).S.presheaf.stalkCongr
      (Inseparable.of_eq (Subsingleton.elim _ _))
  exact IsAlgClosed.of_ringEquiv k _ e.commRingCatIsoToRingEquiv

theorem pointNormal (k : Type u) [Field k] : IsNormal (point k).S := by
  apply (isNormal_iff_stalk_normal _).mpr
  intro x
  refine ⟨inferInstance, ?_⟩
  rw [show x = IsLocalRing.closedPoint k from Subsingleton.elim _ _]
  exact IsIntegrallyClosed.of_equiv (R := k) (stalkClosedPointIso (.of k)).symm.commRingCatIsoToRingEquiv

theorem pointContraction [IsAlgClosed k] (hp : IsHProjective X.toSpec) :
    Contraction (U := point k) X.toSpec := by
  refine ⟨⟨hp, Category.comp_id _⟩, pointNormal k,
    Function.surjective_to_subsingleton _, fun V => ?_⟩
  by_cases hv : Nonempty V
  · have : V = ⊤ := top_unique fun x _ => by
      obtain ⟨y⟩ := hv
      exact (Subsingleton.elim y.val x) ▸ y.property
    subst V
    have : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (properScalars hp)
    exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of k)).inv X.toSpec.appTop
  · have : V = ⊥ := bot_unique fun x hx => (hv ⟨⟨x, hx⟩⟩).elim
    subst V
    have hbot : Subsingleton Γ(X.S, X.toSpec ⁻¹ᵁ (⊥ : (point k).S.Opens)) := by erw [Scheme.Hom.preimage_bot]; infer_instance
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨Function.injective_of_subsingleton _, fun y => ⟨0, @Subsingleton.elim _ hbot _ y⟩⟩


theorem pointCurve [IsAlgClosed k] (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (hx : IsNormal X.S)
    (K : Divisor X) (hK : IsCanonical K) :
    ∃ (g : X.S ⟶ Spec (CommRingCat.of (point k).F)) (hg : IsHProjective g),
      let C : Variety (point k).F := ⟨X.S, g, hg.isHQuasiProjective⟩
      hZero (0 : Divisor C) = 1 ∧ DualizingCurve (X := C) K := by
  let U := point k
  let a := U.S.fromSpecStalk (genericPoint U.S)
  have : IsIso a := pointIso k
  let f : X.S ⟶ U.S := X.toSpec
  let g := f ≫ inv a
  have hcomp : g ≫ a = f := by simp [g]
  have hg : IsHProjective g :=
    IsProjectiveMorphism.of_comp g a (by rw [hcomp]; exact hp)
  let C : Variety U.F := ⟨X.S, g, hg.isHQuasiProjective⟩
  let G : GenericCurve (U := U) (X := X) X.toSpec :=
    ⟨C, 𝟙 _, IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans hcomp.symm⟩, hd, hx, hg⟩
  obtain ⟨hc, D, hD, hK'⟩ := localizeDualizing hx (pointContraction hp) G K hK
  have h : D = K := Finsupp.ext fun P => hD P P rfl
  subst D
  exact ⟨g, hg, hc, hK'⟩


theorem totalAdd (D G : Divisor X) : total (D+G) = total D + total G :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem totalSub (D G : Divisor X) : total (D-G) = total D - total G := by
  apply eq_sub_of_add_eq
  rw [← totalAdd, sub_add_cancel]

theorem totalNat (D : Divisor X) (n : ℕ) : total (n • D) = n * total D := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [succ_nsmul, totalAdd, ih, Nat.cast_succ, add_mul, one_mul]

theorem totalNonneg {D : Divisor X} (h : 0 ≤ D) : 0 ≤ total D :=
  Finset.sum_nonneg (fun i _ => h i)

theorem totalZero {D : Divisor X} (h : 0 ≤ D) (h0 : total D = 0) : D = 0 := by
  ext P
  by_cases hp : P ∈ D.support
  · exact (Finset.sum_eq_zero_iff_of_nonneg (s := D.support) (f := D)
      (fun i _ => h i)).mp h0 P hp
  · exact Finsupp.notMem_support_iff.mp hp

theorem nonconstantIdentity (hd : topologicalKrullDim X.S = 1) :
    ∃ x y : X.S, (𝟙 X.S : X.S ⟶ X.S) x ≠ (𝟙 X.S : X.S ⟶ X.S) y := by
  by_contra! h
  have : Subsingleton X.S := ⟨h⟩
  exact zero_ne_one ((topologicalKrullDim_eq_zero_of_subsingleton (Y := X.S)).symm.trans hd)

def asCurve (hp : IsHProjective X.toSpec) (hd : topologicalKrullDim X.S = 1)
    (hx : IsNormal X.S) : Curve X :=
  ⟨X, hx, hd, hp, 𝟙 _, Category.id_comp _, nonconstantIdentity hd⟩

theorem principalTotal [IsAlgClosed k] (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (hx : IsNormal X.S)
    {D : Divisor X} {z : X.F} (hz : Principal D z) :
    total D = 0 := by
  let C := asCurve hp hd hx
  have hc : Cartier D := fun _ => ⟨⊤, z, trivial, hz.1, fun P _ => hz.2 P⟩
  have hl (x : X.S) : LocalEquation D x z := ⟨⊤, trivial, hz.1, fun P _ => hz.2 P⟩
  have he (G : Divisor X) (s : X.F) (hG : Principal G s) : Restricts C.f D G := by
    refine ⟨1, fun _ => 1, fun _ => D, fun _ => G, fun _ =>
      ⟨hc, (fun _ => ⟨⊤, s, trivial, hG.1, fun P _ => hG.2 P⟩), z, s, hl _, hG.1,
        fun P => ⟨z, 1, hl _, ⟨1, ?_, ?_⟩, one_ne_zero, ?_⟩⟩, by simp, ?_⟩
    · simp [hz.1]
    · simp
    · change G P = (ord (X := X) P (s * 1) : ℝ)
      rw [mul_one]; exact hG.2 P
    · change G = ∑ _ : Fin 1, (1 : ℝ) • G
      simp
  have hdeg := (degreeRestriction C D ⟨1, fun _ => 1, fun _ => D, fun _ => hc, by simp⟩ hx).2
  exact (hdeg D (he D z hz)).symm.trans (by
    simpa using hdeg 0 (he 0 1 ⟨one_ne_zero, fun P => by simp [ord]⟩))


theorem primeCartier (hd : topologicalKrullDim X.S = 1) (hx : IsNormal X.S) (P : Prime X) :
    Cartier P.divisor := by
  intro x
  by_cases h : x = P.val
  · subst x
    have := primeStalkDVR hx P
    obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
    let f : X.F := algebraMap (X.S.presheaf.stalk P.val) X.S.functionField a
    have hf : f ≠ 0 := Scheme.algebraMap_functionField_ne_zero ha.ne_zero
    obtain ⟨D, hD, _⟩ := principalExists (X := X) f hf
    let S := (D.support.erase P : Set (Prime X))
    have hs : IsClosed (⋃ Q ∈ S, ({Q.val} : Set X.S)) :=
      (Finset.finite_toSet _).isClosed_biUnion fun Q _ => closedPrime hd Q
    refine ⟨⟨_, hs.isOpen_compl⟩, f, ?_, hf, fun Q hQ => ?_⟩
    · intro hn
      obtain ⟨Q, hQ, he⟩ := Set.mem_iUnion₂.mp hn
      exact (Finset.mem_erase.mp hQ).1 (Subtype.ext (Eq.symm he))
    · by_cases he : P = Q
      · subst Q
        simp [Prime.divisor, f, ord, Scheme.ord_algebraMap_irreducible ha]
      have hq : Q ∉ D.support := fun hb => hQ
        (Set.mem_iUnion₂.mpr ⟨Q, Finset.mem_erase.mpr ⟨Ne.symm he, hb⟩, rfl⟩)
      rw [← hD.2, Finsupp.notMem_support_iff.mp hq]
      simp [Prime.divisor, he]
  · refine ⟨⟨_, (closedPrime hd P).isOpen_compl⟩, 1, h, one_ne_zero, fun Q hQ => ?_⟩
    have he : P ≠ Q := fun e => hQ (congrArg Subtype.val e.symm)
    simp [Prime.divisor, ord, he]

theorem subCartier {D G : Divisor X} (h : Cartier D) (g : Cartier G) : Cartier (D-G) := by
  intro x
  obtain ⟨U, z, hu, hz, he⟩ := h x
  obtain ⟨V, w, hv, hw, hf⟩ := g x
  refine ⟨U ⊓ V, z/w, ⟨hu,hv⟩, div_ne_zero hz hw, fun P hP => ?_⟩
  rw [Finsupp.sub_apply, he P hP.1, hf P hP.2]
  simp [ord, Scheme.ord_div _ hz hw]

theorem nonzeroSection (D : Divisor X) (h : 0 < hZero D) :
    ∃ z : X.F, z ≠ 0 ∧ IsSection D ⊤ 1 z := by
  by_contra! h'
  have hbot : Submodule.span k {z : X.F | IsSection D ⊤ 1 z} = ⊥ := by
    exact bot_unique (Submodule.span_le.mpr fun z hz =>
      (show z = 0 from Classical.byContradiction fun hne => h' z hne hz))
  rw [hZero, hbot] at h; simp at h

theorem trivialOfDegreeZero [IsAlgClosed k] (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (hx : IsNormal X.S)
    (h0 : hZero (0 : Divisor X) = 1) (K : Divisor X) (hk : DualizingCurve K)
    (hg : hZero K = 0) (D : Divisor X) (hc : Cartier D) (hd0 : total D = 0) :
    ∃ z, Principal D z := by
  have h := curveRiemannRoch hx hp hd h0 K D hk hc
  rw [degreeTotal hp hd, hd0, hg, Nat.cast_zero] at h
  have hpos : 0 < (hZero D : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (hZero (K-D))]
  obtain ⟨z, hz, hs⟩ := nonzeroSection D (by exact_mod_cast hpos)
  obtain ⟨G, hG, _⟩ := principalExists (X := X) z hz
  have he : 0 ≤ G+D := by
    intro P
    rw [Finsupp.zero_apply, Finsupp.add_apply, hG.2]
    simpa using ((unroundedSectionTest D ⊤ 1 z hz).mp hs P trivial)
  have hzero := totalZero he (by rw [totalAdd, principalTotal hp hd hx hG, hd0, zero_add])
  have hD : D = -G := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  refine ⟨z⁻¹, inv_ne_zero hz, fun P => ?_⟩
  rw [hD, Finsupp.neg_apply, hG.2]
  simp [ord]


theorem primeTotal (P : Prime X) : total P.divisor = 1 := by
  exact Finsupp.sum_single_index (h := fun _ r => r) rfl

theorem pencil [IsAlgClosed k] (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (hx : IsNormal X.S)
    (h0 : hZero (0 : Divisor X) = 1) (K : Divisor X) (hk : DualizingCurve K)
    (hg : hZero K = 0) (P : Prime X) :
    ∃ t : X.F, ∀ z : X.F, IsSection P.divisor ⊤ 1 z →
      ∃ a b : k, a • (1 : X.F) + b • t = z := by
  have hc := primeCartier hd hx P
  have h := curveRiemannRoch hx hp hd h0 K P.divisor hk hc
  have h' := curveSectionBound hx hp hd P.divisor hc
  rw [degreeTotal hp hd, primeTotal, hg, Nat.cast_zero] at h
  rw [degreeTotal hp hd, primeTotal, max_eq_right (by norm_num)] at h'
  let V := Submodule.span k {z : X.F | IsSection P.divisor ⊤ 1 z}
  have hV : Module.finrank k V = 2 := by
    have hh : (hZero P.divisor : ℝ) = 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) (hZero (K-P.divisor))]
    exact_mod_cast hh
  have hfin := Module.finite_of_finrank_pos (hV.symm ▸ (by decide : 0 < 2))
  have h1 : (1 : X.F) ∈ V := by
    apply Submodule.subset_span
    exact Or.inr fun Q _ => by
      by_cases he : P = Q <;> simp [ord, Prime.divisor, he]
  have hline := finrank_span_singleton (K := k) (one_ne_zero (α := X.F))
  obtain ⟨t, ht, ht'⟩ : ∃ t ∈ V, t ∉ Submodule.span k ({1} : Set X.F) := by
    by_contra! hall
    have := Submodule.finrank_mono (show V ≤ Submodule.span k ({1} : Set X.F) from
      fun t ht => hall _ ht)
    omega
  let W := Submodule.span k ({1,t} : Set X.F)
  have hWV : W ≤ V := by
    apply Submodule.span_le.mpr
    rintro x (rfl|rfl)
    · exact h1
    · exact ht
  have := Submodule.finiteDimensional_of_le hWV
  have hlt : Submodule.span k ({1} : Set X.F) < W := by
    refine lt_of_le_of_ne (Submodule.span_mono (by simp)) ?_
    exact fun h => ht' (h.symm ▸ Submodule.subset_span (by simp))
  have hW := Submodule.finrank_lt_finrank_of_lt hlt
  have he : W = V := Submodule.eq_of_le_of_finrank_eq hWV
    (by have := Submodule.finrank_mono hWV; omega)
  exact ⟨t, fun z hz => Submodule.mem_span_pair.mp (show z ∈ W from
    he.symm ▸ Submodule.subset_span hz)⟩


/-- Every divisor of degree zero is a sum of the differences of points
with one fixed point. Recover a function realizing the prescribed orders. -/
theorem generatorOfRatios [IsAlgClosed k] (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (hx : IsNormal X.S) (P : Prime X)
    (f : Prime X → X.F) (hf : ∀ Q, Principal (Q.divisor - P.divisor) (f Q))
    (F : Subfield X.F) (hF : ∀ Q, f Q ∈ F) (hconst : ∀ z, (∀ Q, 0 ≤ ord (X := X) Q z) → z ∈ F) :
    ∀ z, z ∈ F := by
  intro z
  by_cases hz : z = 0
  · rw [hz]; exact F.zero_mem
  obtain ⟨D, hD, _⟩ := principalExists (X := X) z hz
  have hsum : ∑ Q ∈ D.support, D Q = 0 := principalTotal hp hd hx hD
  let g := ∏ Q ∈ D.support, (f Q) ^ ord Q z
  have hfg : ∀ Q ∈ D.support, (f Q) ^ ord Q z ≠ 0 :=
    fun Q _ => zpow_ne_zero _ (hf Q).1
  have hg : g ≠ 0 := Finset.prod_ne_zero_iff.mpr hfg
  have hgF : g ∈ F := F.prod_mem fun Q _ => F.zpow_mem (hF Q) _
  have he (R : Prime X) : (ord R g : ℝ) = D R := by
    calc
      (ord R g : ℝ) = ∑ Q ∈ D.support, D Q * (Q.divisor R - P.divisor R) := by
        unfold g
        rw [ord, Scheme.ord_prod _ _ _ hfg, Int.cast_sum]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [Scheme.ord_zpow, Int.cast_mul, hD.2, ← Finsupp.sub_apply, (hf Q).2]
        rfl
      _ = D R := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, zero_mul, sub_zero]
        simp only [Prime.divisor, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finsupp.mem_support_iff]
        split <;> simp_all only [not_not]
  have hratio : z/g ∈ F := by
    apply hconst
    intro R
    rw [ord, Scheme.ord_div _ hz hg]
    have h := Int.cast_injective (α := ℝ) ((he R).trans (hD.2 R))
    exact sub_nonneg.mpr h.le
  exact div_mul_cancel₀ z hg ▸ F.mul_mem hratio hgF

theorem universalGenerator [IsAlgClosed k] (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (hx : IsNormal X.S)
    (h0 : hZero (0 : Divisor X) = 1) (K : Divisor X) (hk : DualizingCurve K)
    (hg : hZero K = 0) (P : Prime X) :
    ∃ t : X.F, ∀ F : Subfield X.F, t ∈ F →
      (∀ z, (∀ Q, 0 ≤ ord (X := X) Q z) → z ∈ F) → ∀ z, z ∈ F := by
  have he (Q : Prime X) : ∃ f, Principal (Q.divisor - P.divisor) f :=
    trivialOfDegreeZero hp hd hx h0 K hk hg _
      (subCartier (primeCartier hd hx Q) (primeCartier hd hx P))
      (by rw [totalSub, primeTotal, primeTotal, sub_self])
  choose f hf using he
  obtain ⟨t, ht⟩ := pencil hp hd hx h0 K hk hg P
  refine ⟨t, fun F hF hconst => generatorOfRatios hp hd hx P f hf F ?_ hconst⟩
  intro Q
  have hs : IsSection P.divisor ⊤ 1 (f Q) := by
    apply (unroundedSectionTest _ _ _ _ (hf Q).1).mpr
    intro R _
    rw [← (hf Q).2, Finsupp.sub_apply, Nat.cast_one, one_mul, sub_add_cancel]
    by_cases h : Q = R <;> simp [Prime.divisor, h]
  obtain ⟨a, b, hab⟩ := ht (f Q) hs
  have ha (c : k) : algebraMap k X.F c ∈ F := by
    apply hconst
    intro R
    by_cases h : c = 0
    · simp [h, ord]
    let m := (Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop
    have hm := (isUnit_iff_ne_zero.mpr h).map m.hom
    exact (Scheme.ord_of_isUnit hm (x := R.val) trivial).ge
  rw [← hab, Algebra.smul_def, Algebra.smul_def, mul_one]
  exact F.add_mem (ha a) (F.mul_mem (ha b) hF)


theorem rationalFromGenerator [IsAlgClosed k] (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (hx : IsNormal X.S)
    (t : X.F) (ht : ∀ F : Subfield X.F, t ∈ F →
      (∀ z, (∀ Q, 0 ≤ ord (X := X) Q z) → z ∈ F) → ∀ z, z ∈ F) :
    (asCurve hp hd hx).Rational := by
  refine ⟨t, ?_⟩
  change ∀ z : X.F, ∃ a b : Polynomial k,
    Polynomial.aeval t b ≠ 0 ∧ z = Polynomial.aeval t a / Polynomial.aeval t b
  intro z
  let F := IntermediateField.adjoin k ({t} : Set X.F)
  have hf : t ∈ F := IntermediateField.mem_adjoin_simple_self k t
  have hconst (y : X.F) (hy : ∀ Q, 0 ≤ ord (X := X) Q y) : y ∈ F := by
    obtain ⟨a, rfl⟩ := constantOfRegular hp hx y hy
    exact F.algebraMap_mem a
  obtain ⟨r, s, he⟩ := (IntermediateField.mem_adjoin_simple_iff k z).mp
    (show z ∈ F from ht F.toSubfield hf hconst z)
  by_cases hs : Polynomial.aeval t s = 0
  · refine ⟨0, 1, by simp, ?_⟩
    simp [he, hs]
  · exact ⟨r, s, hs, he⟩

/-- Use the generic-curve duality result over the point. The underlying
scheme, rational functions and orders are unchanged. The statement with
a subfield containing regular functions avoids any change of scalars in
the description of rationality. -/
theorem negativeCanonical [IsAlgClosed k] (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (hx : IsNormal X.S)
    (K : Divisor X) (hK : IsCanonical K) (hn : total K < 0) :
    total K = -2 ∧ (asCurve hp hd hx).Rational ∧
    ∀ D : Divisor X, Cartier D → total D = 0 → ∃ z, Principal D z := by
  obtain ⟨g, hg, h0, hk⟩ := pointCurve hp hd hx K hK
  let C : Variety (point k).F := ⟨X.S, g, hg.isHQuasiProjective⟩
  have := pointAlgClosed k
  have he := (canonicalLowerBound (X := C) hx hg hd h0 K hk).1
  rw [degreeTotal (X := C) hg hd] at he
  change total K = 2 * (hZero (X := C) K : ℝ) - 2 at he
  have hgenus : hZero (X := C) K = 0 := by
    by_contra hc
    have hpos : (1 : ℝ) ≤ hZero (X := C) K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
    linarith
  refine ⟨by rw [hgenus, Nat.cast_zero] at he; linarith, ?_,
    trivialOfDegreeZero (X := C) hg hd hx h0 K hk hgenus⟩
  have hne : K ≠ 0 := fun hz => by simp [hz, total] at hn
  obtain ⟨P, _⟩ := Finsupp.support_nonempty_iff.mpr hne
  obtain ⟨t, ht⟩ := universalGenerator (X := C) hg hd hx h0 K hk hgenus P
  exact rationalFromGenerator hp hd hx t ht

theorem identityRestriction (D : Divisor X) (hc : Cartier D) :
    RestrictsCartier (X := X) (Y := X) (𝟙 X.S) D D := by
  obtain ⟨V, t, hv, ht, he⟩ := hc (genericPoint X.S)
  refine ⟨hc, hc, t, t, ⟨V, hv, ht, he⟩, ht, ?_⟩
  intro P
  obtain ⟨W, a, hw, ha, hf⟩ := hc P.val
  refine ⟨a, a/t, ⟨W, hw, ha, hf⟩, ⟨a/t, ?_, ?_⟩, div_ne_zero ha ht, ?_⟩
  · change (X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S))).hom (a/t) = _
    rw [TopCat.Presheaf.stalkSpecializes_refl]; rfl
  · rw [Scheme.Hom.stalkMap_id]; rfl
  · rw [mul_div_cancel₀ _ ht, hf P hw]

theorem clsTotal [IsAlgClosed k] (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (hx : IsNormal X.S)
    (D : Divisor X) (hc : RCartier D) :
    (asCurve hp hd hx).cls D = total D := by
  rw [Curve.cls, ite_eq_left hc]
  refine (degreeRestriction (asCurve hp hd hx) D hc hx).2 D ?_
  obtain ⟨r, c, A, ha, he⟩ := hc
  exact ⟨r, c, A, A, fun i => identityRestriction _ (ha i), he, he⟩

theorem amplePositive [IsAlgClosed k] (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (hx : IsNormal X.S)
    (P : Prime X) (D : Divisor X) (ha : AbsAmple D) : 0 < total D := by
  obtain ⟨T, f, ht, hf, ha⟩ := ha
  let C := asCurve hp hd hx
  have hv : C.Vertical f := by
    intro x y
    apply (asIso T.toSpec).hom.homeomorph.injective
    exact Subsingleton.elim _ _
  have hmem : C.cls ∈ Cone f := by
    apply subset_closure
    exact ⟨1, fun _ => C, fun _ => 1,
      fun _ => ⟨hv, Set.subset_univ _, zero_le_one⟩, by simp⟩
  have hne : C.cls ≠ 0 := by
    have hc : RCartier P.divisor := ⟨1, fun _ => 1, fun _ => P.divisor,
      fun _ => primeCartier hd hx P, by simp⟩
    intro hz
    have he : C.cls P.divisor = 1 := (clsTotal hp hd hx _ hc).trans (primeTotal P)
    rw [hz] at he
    exact zero_ne_one he
  have hc : RCartier D := by
    obtain ⟨r, c, A, hA, he⟩ := ha
    exact ⟨r+1, c, A, fun i => (hA i).2.1, he⟩
  rw [← clsTotal hp hd hx D hc]
  exact (ampleConeCriterion f hf hx D hc).mp ha C.cls hmem hne

end BCHM.Dimension.CurveTheory
end
end
