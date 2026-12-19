module

public import BCHM.Intersection
public import BCHM.Session1.BBSections
public import BCHM.Session1.PrincipalDegree
public import BCHM.Session3.Weil
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import BCHM.Session1.BBDifferential
import BCHM.Session1.JetLength
import BCHM.Session2.Sections
import BCHM.Session5.DimCurve
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.RingTheory.OrderOfVanishing.Norm

/-! Riemann–Roch for the actual canonical divisor of an algebraically
closed curve. Duality over the function field of the point transports
because both fields are canonically the global constants. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB
open Dimension.CurveTheory
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}
attribute [local instance] Variety.scalars

theorem curveRR (C : Curve X) (J D : Divisor C.T) (hj : IsCanonical J) (hd : Cartier D) :
    Session1.total C.T D + 1 - hZero J ≤ (hZero D : ℝ) := by
  obtain ⟨g,hg,h0,hk⟩ := pointCurve C.proper C.dim C.normal J hj
  let L := (point k).F
  let Y : Variety L := ⟨C.T.S,g,hg.isHQuasiProjective⟩
  have : IsAlgClosed L := pointAlgClosed k
  let u : k ≃+* Γ(C.T.S,⊤) := RingEquiv.ofBijective _ (properScalars C.proper)
  let v : L ≃+* Γ(C.T.S,⊤) := RingEquiv.ofBijective _ (properScalars (X := Y) hg)
  let σ := u.trans v.symm
  have he (c : k) : @algebraMap L C.T.F _ _ Y.scalars (σ c) =
      @algebraMap k C.T.F _ _ C.T.scalars c := by
    change C.T.S.germToFunctionField ⊤ (v (v.symm (u c))) = C.T.S.germToFunctionField ⊤ (u c)
    rw [RingEquiv.apply_symm_apply]
  have hh (D : Divisor C.T) : hZero D = hZero (X := Y) D :=
    @finrankSpanTwist k L C.T.F _ _ _ C.T.scalars Y.scalars σ he
      {t : C.T.F | IsSection D ⊤ 1 t}
  have h := Foundations.curveRiemannRoch (X := Y) C.normal hg C.dim h0 J D hk hd
  rw [degreeTotal (X := Y) hg C.dim] at h
  rw [hh J,hh D]
  exact h.ge.trans (sub_le_self _ (Nat.cast_nonneg _))

end BCHM.BB
end

/-! The number of linear conditions imposed at a closed point by
membership in a lattice is the order of its determinant. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing
open scoped Classical
universe u
namespace BCHM.BB
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}
attribute [local instance] Variety.scalars

private theorem matrixCodimension (R : Type u) [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [Algebra k R] (hR : Module.length k (ResidueField R) = 1)
    {Z : Type u} [AddCommGroup Z] [Module k Z] [Module.Finite k Z]
    {n : ℕ} (L : Z →ₗ[k] (Fin n → R)) (T : Matrix (Fin n) (Fin n) R) (ht : T.det ≠ 0)
    (m : ℕ) (hm : Module.length R (R ⧸ Ideal.span {T.det}) = m) :
    ∃ W : Submodule k Z, Module.finrank k Z ≤ Module.finrank k W + m ∧
      ∀ z ∈ W, ∃ u, T.mulVec u = L z := by
  let B := LinearMap.range T.mulVecLin
  let M := (Fin n → R) ⧸ B
  let f := (B.mkQ.restrictScalars k).comp L
  have hlen : Module.length R M = m :=
    (matrix_cokerLen_eq_spanLen R n T ht).trans hm
  have hfin : IsFiniteLength R M := Module.length_ne_top_iff.mp (by rw [hlen];simp)
  have hle := Module.length_le_of_injective (LinearMap.range f).subtype (LinearMap.range f).subtype_injective
  rw [Module.length_eq_finrank k _,length_over_field k R hR M hfin,hlen] at hle
  refine ⟨LinearMap.ker f,?_,fun z hz => ?_⟩
  · rw [← f.finrank_range_add_finrank_ker,add_comm]
    exact Nat.add_le_add_left (by exact_mod_cast hle) _
  exact (Submodule.Quotient.mk_eq_zero B).mp (LinearMap.mem_ker.mp hz)

theorem determinantCodimension (C : Curve X) (P : Prime C.T)
    {Z : Type u} [AddCommGroup Z] [Module k Z] [Module.Finite k Z] {n : ℕ}
    (f : Z →ₗ[k] (Fin n → C.T.F))
    (T : Matrix (Fin n) (Fin n) (C.T.S.presheaf.stalk P.val)) (ht : T.det ≠ 0)
    (hf : ∀ z i, f z i ∈ Set.range (algebraMap (C.T.S.presheaf.stalk P.val) C.T.S.functionField)) :
    let ι := algebraMap (C.T.S.presheaf.stalk P.val) C.T.S.functionField
    ∃ W : Submodule k Z,
      (Module.finrank k Z : ℝ) ≤ Module.finrank k W + (ord P (ι T.det) : ℝ) ∧
      ∀ z ∈ W, ∃ u, (T.map ι).mulVec (ι ∘ u) = f z := by
  let R := C.T.S.presheaf.stalk P.val
  let ι := algebraMap R C.T.S.functionField
  let g := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ C.T.toSpec.appTop
  let : Algebra k R := (g ≫ C.T.S.presheaf.germ ⊤ _ trivial).hom.toAlgebra
  have hsc (c : k) : ι (algebraMap k R c) = algebraMap k C.T.F c :=
    C.T.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top P.val) (g c)
  have := primeStalkDVR C.normal P
  have hlen : Module.length k (ResidueField R) = 1 := by
    have := isProper_of_isProjectiveMorphism C.T.toSpec C.proper
    have : Module.Finite k (ResidueField R) := residueFinite C.T _ (curve_prime_closed C P)
    rw [Module.length_eq_finrank,
      Module.finrank_of_bijective_algebraMap IsAlgClosed.algebraMap_bijective_of_isIntegral]
    rfl
  choose b hb using hf
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  let L : Z →ₗ[k] (Fin n → R) :=
    { toFun := b
      map_add' := fun z w => funext fun i => inj (by
        change ι (b (z+w) i) = ι (b z i+b w i)
        rw [map_add,show ∀ z i, ι (b z i) = f z i from hb,hb,hb,map_add];rfl)
      map_smul' := fun c z => funext fun i => inj (by
        change ι (b (c • z) i) = ι (c • b z i)
        rw [Algebra.smul_def,map_mul,hsc,show ∀ z i, ι (b z i) = f z i from hb,hb,
          map_smul,Pi.smul_apply,Algebra.smul_def]) }
  obtain ⟨p,hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨m,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht hp
  have hm : Module.length R (R ⧸ Ideal.span {T.det}) = m := by
    rw [hu,Ideal.span_singleton_mul_left_unit u.isUnit,← Ideal.span_singleton_pow,
      ← hp.maximalIdeal_eq]
    exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal R m
  obtain ⟨W,hw,h⟩ := matrixCodimension R hlen L T ht m hm
  refine ⟨W,?_,fun z hz => ?_⟩
  · rw [ord,Scheme.ord_algebraMap_eq_of_eq_unit_mul_pow T.det u hp m hu,Int.cast_natCast]
    exact_mod_cast hw
  obtain ⟨v,hv⟩ := h z hz
  refine ⟨v,funext fun i => ?_⟩
  change (T.map ι).mulVec (ι ∘ v) i = _
  rw [← hb z i]
  change _ = ι (L z i)
  rw [← hv]
  simp [Matrix.mulVec,dotProduct]


theorem imposeLattice (C : Curve X) (P : Prime C.T)
    {Z : Type u} [AddCommGroup Z] [Module k Z] [Module.Finite k Z] {n : ℕ}
    (f : Z →ₗ[k] (Fin n → C.T.F)) (T : Matrix (Fin n) (Fin n) C.T.F)
    (ht : T.det ≠ 0) (a : C.T.F) (ha : a ≠ 0)
    (hf : ∀ z i, a * f z i ∈ Set.range (algebraMap (C.T.S.presheaf.stalk P.val) C.T.S.functionField))
    (hT : ∀ i j, a * T⁻¹ i j ∈ Set.range (algebraMap (C.T.S.presheaf.stalk P.val) C.T.S.functionField)) :
    ∃ W : Submodule k Z,
      (Module.finrank k Z : ℝ) ≤ Module.finrank k W + (n * (ord P a : ℝ) - ord P T.det) ∧
      ∀ z ∈ W, ∀ i, (T.mulVec (f z)) i ∈
        Set.range (algebraMap (C.T.S.presheaf.stalk P.val) C.T.S.functionField) := by
  let R := C.T.S.presheaf.stalk P.val
  let ι := algebraMap R C.T.S.functionField
  choose m hm using hT
  let M := Matrix.of m
  have he : ι.mapMatrix M = a • T⁻¹ := by ext i j; exact hm i j
  have hdet : ι M.det * T.det = a^n := by
    rw [RingHom.map_det,he,Matrix.det_smul,Fintype.card_fin,mul_assoc,
      Matrix.det_nonsing_inv_mul_det T (isUnit_iff_ne_zero.mpr ht),mul_one]
  have hd : ι M.det ≠ 0 := left_ne_zero_of_mul (hdet ▸ pow_ne_zero n ha)
  have hm0 : M.det ≠ 0 := fun h => hd (by rw [h,map_zero])
  have hord : (ord P (ι M.det) : ℝ) = n * (ord P a : ℝ) - ord P T.det := by
    rw [eq_sub_iff_add_eq,← Int.cast_add,ord,ord,← Scheme.ord_mul hd ht,hdet,
      Scheme.ord_pow,Int.cast_mul,Int.cast_natCast];rfl
  obtain ⟨W,hW,h⟩ := determinantCodimension C P (a • f) M hm0 hf
  refine ⟨W,by rw [← hord];exact hW,fun z hz i => ?_⟩
  obtain ⟨w,hw⟩ := h z hz
  change (M.map ι).mulVec (ι ∘ w) = a • f z at hw
  change (ι.mapMatrix M).mulVec (ι ∘ w) = a • f z at hw
  rw [he,Matrix.smul_mulVec] at hw
  have h1 : T⁻¹.mulVec (ι ∘ w) = f z := smul_right_injective _ ha hw
  refine ⟨w i,?_⟩
  rw [← h1,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht),
    Matrix.one_mulVec];rfl

end BCHM.BB
end

/-! Simultaneous integrality for a collection of local lattices on a curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing
open scoped Classical nonZeroDivisors
universe u
namespace BCHM.BB
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}
attribute [local instance] Variety.scalars

theorem imposeLattices (C : Curve X)
    {Z : Type u} [AddCommGroup Z] [Module k Z] [Module.Finite k Z] {n : ℕ}
    (f : ∀ _ : Prime C.T, Z →ₗ[k] (Fin n → C.T.F))
    (T : Prime C.T → Matrix (Fin n) (Fin n) C.T.F)
    (ht : ∀ P, (T P).det ≠ 0) (a : Prime C.T → C.T.F) (ha : ∀ P, a P ≠ 0)
    (S : Finset (Prime C.T))
    (hf : ∀ P ∈ S, ∀ z i, a P * f P z i ∈
      Set.range (algebraMap (C.T.S.presheaf.stalk P.val) C.T.S.functionField))
    (hT : ∀ P ∈ S, ∀ i j, a P * (T P)⁻¹ i j ∈
      Set.range (algebraMap (C.T.S.presheaf.stalk P.val) C.T.S.functionField)) :
    ∃ W : Submodule k Z,
      (Module.finrank k Z : ℝ) ≤ Module.finrank k W +
        ∑ P ∈ S, (n * (ord P (a P) : ℝ) - ord P (T P).det) ∧
      ∀ z ∈ W, ∀ P ∈ S, ∀ i, ((T P).mulVec (f P z)) i ∈
        Set.range (algebraMap (C.T.S.presheaf.stalk P.val) C.T.S.functionField) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨⊤,by simp,by simp⟩
  | @insert P S hp ih =>
    obtain ⟨W,hW,h⟩ := ih (fun Q hQ => hf Q (Finset.mem_insert_of_mem hQ))
      (fun Q hQ => hT Q (Finset.mem_insert_of_mem hQ))
    obtain ⟨U,hU,hu⟩ := imposeLattice C P ((f P).comp W.subtype) (T P) (ht P) (a P) (ha P)
      (fun z => hf P (Finset.mem_insert_self P S) z) (hT P (Finset.mem_insert_self P S))
    refine ⟨U.map W.subtype,?_,?_⟩
    · rw [Submodule.finrank_map_subtype_eq,Finset.sum_insert hp]
      linarith
    rintro _ ⟨z,hz,rfl⟩ Q hQ
    rcases Finset.mem_insert.mp hQ with rfl|hq
    · exact hu z hz
    · exact h z z.property Q hq

theorem localDenominator (C : Curve X) (P : Prime C.T)
    {ι : Type*} [Finite ι] (f : ι → C.T.F) :
    ∃ a : C.T.F, a ≠ 0 ∧ 0 ≤ ord P a ∧ ∀ i, a * f i ∈
      Set.range (algebraMap (C.T.S.presheaf.stalk P.val) C.T.S.functionField) := by
  let R := C.T.S.presheaf.stalk P.val
  let φ := algebraMap R C.T.S.functionField
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰ f
  have hne : φ b.val ≠ 0 :=
    (map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero b.property)
  refine ⟨φ b.val,hne,?_,fun i => ?_⟩
  · exact Scheme.ord_algebraMap_nonneg (nonZeroDivisors.ne_zero b.property)
  · obtain ⟨c,hc⟩ := hb i
    rw [Algebra.smul_def] at hc
    exact ⟨c,hc⟩

end BCHM.BB
end

/-! A lower bound for sections of a vector bundle on a curve by pointwise
codimension estimates. Lifts of any independent family of quotient sections
allow us to include also the dimension of that family. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}
attribute [local instance] Variety.scalars

variable (C : Curve X)

def atPoint (P : Prime C.T) : Subalgebra k C.T.F where
  carrier := Set.range (algebraMap (C.T.S.presheaf.stalk P.val) C.T.S.functionField)
  zero_mem' := ⟨0,map_zero _⟩
  one_mem' := ⟨1,map_one _⟩
  add_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩;exact ⟨_,map_add _ a b⟩
  mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩;exact ⟨_,map_mul _ a b⟩
  algebraMap_mem' c := ⟨_,C.T.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top P.val)
    (C.T.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c))⟩

def sectionAt (P : Prime C.T) (D : Divisor C.T) : Submodule k C.T.F where
  carrier := {z | z = 0 ∨ 0 ≤ (ord P z : ℝ) + D P}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro z w (rfl|h) (rfl|g)
    · exact Or.inl (zero_add _)
    · rw [zero_add];exact Or.inr g
    · rw [add_zero];exact Or.inr h
    by_cases he : z+w = 0
    · exact Or.inl he
    have := Comparison.primeDVR C.normal P
    refine Or.inr (neg_le_iff_add_nonneg.mp ?_)
    exact (le_min (neg_le_iff_add_nonneg.mpr h) (neg_le_iff_add_nonneg.mpr g)).trans
      (by unfold ord; exact_mod_cast Scheme.ord_add (x := P.val) he)
  smul_mem' := by
    intro c z hz
    by_cases h : c • z = 0
    · exact Or.inl h
    rw [Algebra.smul_def] at h ⊢
    have hc := left_ne_zero_of_mul h
    have hw := right_ne_zero_of_mul h
    obtain ⟨a,ha⟩ := (atPoint C P).algebraMap_mem c
    have ha' : a ≠ 0 := fun h0 => hc (by rw [← ha,h0,map_zero])
    have he := Scheme.ord_algebraMap_nonneg (x := P.val) ha'
    rw [ha] at he
    right
    rw [ord,Scheme.ord_mul hc hw,Int.cast_add,add_assoc]
    exact add_nonneg (by exact_mod_cast he) (hz.resolve_left hw)

theorem sectionAt_integral {P : Prime C.T} {D : Divisor C.T}
    {z w : C.T.F} (hz : z ∈ sectionAt C P D) (hw : w ∈ atPoint C P) :
    z * w ∈ sectionAt C P D := by
  by_cases h : z*w = 0
  · exact Or.inl h
  obtain ⟨a,ha⟩ := hw
  have hz' := left_ne_zero_of_mul h
  have hw' := right_ne_zero_of_mul h
  have ha' : a ≠ 0 := fun h0 => hw' (by rw [← ha,h0,map_zero])
  have he := Scheme.ord_algebraMap_nonneg (x := P.val) ha'
  rw [ha] at he
  right
  rw [ord,Scheme.ord_mul hz' hw',Int.cast_add,add_right_comm]
  exact add_nonneg (hz.resolve_left hz') (by exact_mod_cast he)

theorem sectionSpace_eq {D : Divisor C.T} :
    Module.finrank k (sectionSpace C.normal D) = hZero D := by
  unfold hZero
  rw [show {t | IsSection D ⊤ 1 t} = (sectionSpace C.normal D : Set C.T.F) from rfl,
    Submodule.span_eq]

theorem section_all {D : Divisor C.T} {z : C.T.F} :
    z ∈ sectionSpace C.normal D ↔ ∀ P, z ∈ sectionAt C P D := by
  by_cases hz : z = 0
  · simp [hz]
  constructor
  · exact fun h P => Or.inr (by simpa using (unroundedSectionTest D ⊤ 1 z hz).mp h P trivial)
  · exact fun h => (unroundedSectionTest D ⊤ 1 z hz).mpr fun P _ => by simpa using (h P).resolve_left hz

private theorem divisorOfBound (S : Finset (Prime C.T))
    (a : Prime C.T → C.T.F) (ha : ∀ P, a P ≠ 0) (ha' : ∀ P, 0 ≤ ord P (a P)) :
    ∃ B : Divisor C.T, Cartier B ∧ Session1.total C.T B = ∑ P ∈ S, (ord P (a P) : ℝ) ∧
      ∀ z ∈ sectionSpace C.normal B, ∀ P, (if P ∈ S then a P else 1) * z ∈ atPoint C P := by
  let A := fun P => (ord P (a P)).toNat • P.divisor
  let B := ∑ P ∈ S, A P
  have hB : Cartier B := Comparison.cartierSum _ _ fun P =>
    Comparison.cartierNat (Dimension.CurveTheory.primeCartier C.dim C.normal P) _
  have he (P : Prime C.T) : B P = if P ∈ S then (ord P (a P) : ℝ) else 0 := by
    simp [B,A,Finsupp.smul_apply,Prime.divisor,
      Finsupp.single_apply,smul_ite,nsmul_eq_mul]
    rw [show (↑(ord P (a P)).toNat : ℝ) = ↑(ord P (a P)) by exact_mod_cast Int.toNat_of_nonneg (ha' P)]
  refine ⟨B,hB,?_,fun z hz P => ?_⟩
  · unfold B
    rw [map_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    have h : Session1.total C.T P.divisor = 1 := by simp [total_eq,Prime.divisor]
    rw [show A P = _ from rfl,map_nsmul,h,nsmul_eq_mul,mul_one]
    exact_mod_cast Int.toNat_of_nonneg (ha' P)
  by_cases h : z = 0
  · simp [h]
  have := Comparison.primeDVR C.normal P
  have ho := (unroundedSectionTest B ⊤ 1 z h).mp hz P trivial
  rw [he,Nat.cast_one,one_mul] at ho
  apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
  split_ifs at ho ⊢
  · rw [Scheme.ord_mul (ha P) h,add_comm]
    exact_mod_cast ho
  · rw [one_mul]
    rw [add_zero] at ho
    exact_mod_cast ho

variable {r N b m : ℕ}

private def perturbed (B : Divisor C.T) (c : Fin m → Fin r → C.T.F) :
    ((Fin m → k) × (Fin r → sectionSpace C.normal B)) →ₗ[k] (Fin r → C.T.F) where
  toFun z := (∑ i, z.1 i • c i) + fun i => (z.2 i).val
  map_add' := by
    intro z w
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    funext i
    simp only [Pi.add_apply,Submodule.coe_add]
    abel
  map_smul' := by
    intro t z
    funext i
    change (∑ j, (t * z.1 j) • c j) i + t • (z.2 i).val =
      t • ((∑ j, z.1 j • c j) i + (z.2 i).val)
    simp only [Finset.sum_apply,smul_add,Finset.smul_sum,Pi.smul_apply,smul_smul]

private theorem perturbed_space (T : Prime C.T → Matrix (Fin r) (Fin r) C.T.F)
    (ht : ∀ P, (T P).det ≠ 0) (c : ∀ _ : Prime C.T, Fin m → Fin r → C.T.F)
    (S : Finset (Prime C.T)) (hoff : ∀ P ∉ S, T P = 1 ∧ c P = 0)
    (J : Divisor C.T) (hj : IsCanonical J) :
    ∃ B : Divisor C.T, ∃ W : Submodule k ((Fin m → k) × (Fin r → sectionSpace C.normal B)),
      (∑ P ∈ S, (ord P (T P).det : ℝ)) + r * (1-(hZero J : ℝ)) + m ≤ Module.finrank k W ∧
      ∀ z ∈ W, ∀ P i, (T P).mulVec (perturbed C B (c P) z) i ∈ atPoint C P := by
  choose a ha ha' hclear using fun P =>
    localDenominator C P (Sum.elim (fun ij : Fin r × Fin r => (T P)⁻¹ ij.1 ij.2) (Function.uncurry (c P)))
  obtain ⟨B,hB,he,h⟩ := divisorOfBound C S a ha ha'
  have : Module.Finite k (sectionSpace C.normal B) := sectionFinite C.normal C.proper C.dim _
  have hf (P) (hp : P ∈ S) (z) (i) : a P * perturbed C B (c P) z i ∈ atPoint C P := by
    change a P * ((∑ j, z.1 j • c P j) i + (z.2 i).val) ∈ atPoint C P
    rw [mul_add,Finset.sum_apply,Finset.mul_sum]
    refine add_mem ((atPoint C P).sum_mem fun j _ => ?_) (by simpa only [if_pos hp] using h _ (z.2 i).2 P)
    rw [Pi.smul_apply,Algebra.smul_def,mul_left_comm]
    exact mul_mem ((atPoint C P).algebraMap_mem _) (hclear P (.inr (j,i)))
  obtain ⟨W,hW,hw⟩ := imposeLattices C (fun P => perturbed C B (c P)) T ht a ha S
    hf (fun P _ i j => hclear P (.inl (i,j)))
  refine ⟨B,W,?_,fun z hz P i => ?_⟩
  · rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,Fintype.card_fin,sectionSpace_eq C,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_mul,Finset.sum_sub_distrib,← Finset.mul_sum,← he] at hW
    push_cast at hW
    linarith [mul_le_mul_of_nonneg_left (curveRR C J B hj hB) (Nat.cast_nonneg (α := ℝ) r)]
  by_cases hp : P ∈ S
  · exact hw z hz P hp i
  rw [(hoff P hp).1,(hoff P hp).2,Matrix.one_mulVec]
  simpa [perturbed,if_neg hp] using h _ (z.2 i).2 P

theorem vectorSectionBound (D J : Divisor C.T) (hj : IsCanonical J)
    (A : (Fin N → C.T.F) →ₗ[k] (Fin b → C.T.F))
    (g : (Fin r → C.T.F) →ₗ[k] (Fin N → C.T.F)) (hg : Function.Injective g)
    (hker : ∀ x, A (g x) = 0)
    (v : Fin m → Fin N → C.T.F) (hv : LinearIndependent k (A ∘ v))
    (T : Prime C.T → Matrix (Fin r) (Fin r) C.T.F)
    (ht : ∀ P, (T P).det ≠ 0) (c : ∀ _ : Prime C.T, Fin m → Fin r → C.T.F)
    (S : Finset (Prime C.T)) (hoff : ∀ P ∉ S, T P = 1 ∧ c P = 0)
    (hl : ∀ P j i, (v j - g (c P j)) i ∈ sectionAt C P D)
    (hw : ∀ P x, (∀ i, (T P).mulVec x i ∈ atPoint C P) →
      ∀ i, g x i ∈ sectionAt C P D) :
    (∑ P ∈ S, (ord P (T P).det : ℝ)) + r * (1-(hZero J : ℝ)) + m ≤
      (N : ℝ) * hZero D := by
  obtain ⟨B,W,hW,h⟩ := perturbed_space C T ht c S hoff J hj
  have : Module.Finite k (sectionSpace C.normal D) := sectionFinite C.normal C.proper C.dim _
  let e : W →ₗ[k] (Fin r → C.T.F) :=
    { toFun := fun z i => z.val.2 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : W →ₗ[k] (Fin N → C.T.F) :=
    { toFun := fun z => (∑ j, z.val.1 j • v j) + g (e z)
      map_add' := by
        intro z w
        simp only [Submodule.coe_add,Prod.fst_add,Pi.add_apply,add_smul,
          Finset.sum_add_distrib,map_add]
        abel
      map_smul' := by
        intro t z
        simp [smul_add,Finset.smul_sum,smul_smul] }
  have hf : Function.Injective f := by
    intro x y he
    suffices ∀ z : W, f z = 0 → z = 0 from sub_eq_zero.mp (this (x-y) ((f.map_sub x y).trans (sub_eq_zero.mpr he)))
    intro z hz
    change (∑ j, z.val.1 j • v j) + g (e z) = 0 at hz
    have h0 := congrArg A hz
    rw [map_add,hker,add_zero,map_sum,map_zero] at h0
    have h1 : z.val.1 = 0 := funext fun i =>
      Fintype.linearIndependent_iff.mp hv z.val.1 (by simpa [Function.comp_def] using h0) i
    rw [h1] at hz
    simp only [Pi.zero_apply,zero_smul,Finset.sum_const_zero,zero_add] at hz
    have h2 : e z = 0 := hg (hz.trans (map_zero g).symm)
    exact Subtype.ext (Prod.ext h1 (funext fun i => Subtype.ext (congrFun h2 i)))
  have hi (z : W) (i : Fin N) : f z i ∈ sectionSpace C.normal D := by
    refine (section_all C).mpr fun P => ?_
    have hz : f z = (∑ j, z.val.1 j • (v j - g (c P j))) +
        g (perturbed C B (c P) z.val) := by
      change (∑ j, z.val.1 j • v j) + g (e z) = _ +
        g ((∑ j, z.val.1 j • c P j) + e z)
      simp only [smul_sub,Finset.sum_sub_distrib,map_add,map_sum,map_smul]
      abel
    rw [hz,Pi.add_apply,Finset.sum_apply]
    refine add_mem ((sectionAt C P D).sum_mem fun j _ => ?_) (hw P _ (h _ z.property P) i)
    rw [Pi.smul_apply]
    exact Submodule.smul_mem _ _ (hl P j i)
  let F : W →ₗ[k] (Fin N → sectionSpace C.normal D) :=
    { toFun := fun z i => ⟨_,hi z i⟩
      map_add' := fun z w => funext fun i => Subtype.ext (congrFun (map_add f z w) i)
      map_smul' := fun a z => funext fun i => Subtype.ext (congrFun (map_smul f a z) i) }
  have hF : Function.Injective F := fun z w e =>
    hf (funext fun i => congrArg Subtype.val (congrFun e i))
  have hd := LinearMap.finrank_le_finrank_of_injective hF
  rw [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,sectionSpace_eq C] at hd
  exact hW.trans (by exact_mod_cast hd)

end BCHM.BB
end

/-! Bound for the quotient dimension when each local tangent lattice is
given by a transition matrix. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BB
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}
attribute [local instance] Variety.scalars
variable (C : Curve X) {r m N b : ℕ}

private theorem almostRegular (D : Divisor C.T) {ι : Type*} [Finite ι]
    (w : ι → C.T.F) :
    ∃ S : Finset (Prime C.T), ∀ P ∉ S, ∀ i, w i ∈ sectionAt C P D := by
  have h := Set.finite_iUnion (fun i => finiteOrderSupport (X := C.T) (w i))
  refine ⟨D.support ∪ h.toFinset,fun P hP i => ?_⟩
  have hs := Finset.notMem_union.mp hP
  have he : ord P (w i) = 0 := by
    by_contra hn
    exact hs.2 (h.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i,hn⟩))
  exact Or.inr (by rw [he,Finsupp.notMem_support_iff.mp hs.1];simp)

private theorem allButFinite (D : Divisor C.T)
    (g : (Fin r → C.T.F) →ₗ[C.T.F] (Fin N → C.T.F)) :
    ∃ S : Finset (Prime C.T), ∀ P ∉ S, ∀ x, (∀ i, x i ∈ atPoint C P) →
      ∀ j, g x j ∈ sectionAt C P D := by
  let e := Pi.basisFun C.T.F (Fin r)
  obtain ⟨S,hS⟩ := almostRegular C D (fun a : Fin r × Fin N => g (e a.1) a.2)
  refine ⟨S,fun P hp x hx j => ?_⟩
  have h : g x = ∑ i, x i • g (e i) := by
    have hh := congrArg g (e.sum_repr x)
    simp only [map_sum,map_smul] at hh
    exact hh.symm
  rw [h,Finset.sum_apply]
  apply (sectionAt C P D).sum_mem
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,mul_comm]
  exact sectionAt_integral C (hS P hp (i,j)) (hx i)

private theorem localLifts (D : Divisor C.T)
    (A : (Fin N → C.T.F) →ₗ[k] (Fin b → C.T.F))
    (V : Set (Fin b → C.T.F))
    (hv : ∀ y ∈ V, ∀ P, ∃ w, A w = y ∧ ∀ i, w i ∈ sectionAt C P D)
    (y : Submodule.span k V) (P : Prime C.T) :
    ∃ w, A w = y ∧ ∀ i, w i ∈ sectionAt C P D := by
  obtain ⟨y,hy⟩ := y
  change ∃ w, A w = y ∧ ∀ i, w i ∈ sectionAt C P D
  induction hy using Submodule.span_induction with
  | mem x hx => exact hv x hx P
  | zero => exact ⟨0,map_zero _,fun _ => zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,hw⟩ := hx
    obtain ⟨v,hv,hz⟩ := hy
    exact ⟨u+v,by rw [map_add,hu,hv],fun i => add_mem (hw i) (hz i)⟩
  | smul c x _ hx =>
    obtain ⟨u,hu,hw⟩ := hx
    exact ⟨c • u,by rw [map_smul,hu],fun i => Submodule.smul_mem _ c (hw i)⟩

theorem quotientBound (D J L : Divisor C.T) (hj : IsCanonical J)
    (A : (Fin N → C.T.F) →ₗ[k] (Fin b → C.T.F))
    (g : (Fin r → C.T.F) →ₗ[C.T.F] (Fin N → C.T.F)) (hg : Function.Injective g)
    (hker : ∀ x, A (g x) = 0) (hsurj : ∀ x, A x = 0 → ∃ y, g y = x)
    (V : Set (Fin b → C.T.F)) (hfin : Module.Finite k (Submodule.span k V))
    (hv : ∀ y ∈ V, ∀ P, ∃ w, A w = y ∧ ∀ i, w i ∈ sectionAt C P D)
    (hv' : ∀ y ∈ V, ∃ w, A w = y)
    (ht : ∀ P, ∃ T : Matrix (Fin r) (Fin r) C.T.F,
      T.det ≠ 0 ∧ L P = (ord P T.det : ℝ) ∧
      ∀ x, (∀ i, T.mulVec x i ∈ atPoint C P) → ∀ i, g x i ∈ sectionAt C P D) :
    Session1.total C.T L + r * (1-(hZero J : ℝ)) + Module.finrank k (Submodule.span k V) ≤
      (N : ℝ) * hZero D := by
  let e := Module.finBasis k (Submodule.span k V)
  have hr : Submodule.span k V ≤ LinearMap.range A := Submodule.span_le.mpr hv'
  choose v h using fun i => hr (e i).property
  have hli : LinearIndependent k (A ∘ v) := by
    have he : A ∘ v = (Submodule.span k V).subtype ∘ e := funext h
    rw [he]
    exact e.linearIndependent.map' _ (Submodule.ker_subtype _)
  choose w hw hw' using fun P i => localLifts C D A V hv (e i) P
  choose c hc using fun P i => hsurj (v i - w P i) (by rw [map_sub,h,hw,sub_self])
  obtain ⟨U,hU⟩ := almostRegular C D (Function.uncurry v)
  obtain ⟨W,hW⟩ := allButFinite C D g
  let S := L.support ∪ U ∪ W
  choose T hT hL hlocal using ht
  let T' := fun P => if P ∈ S then T P else 1
  let c' := fun P => if P ∈ S then c P else 0
  have he : Session1.total C.T L = ∑ P ∈ S, (ord P (T' P).det : ℝ) := by
    rw [total_eq,Finsupp.sum]
    refine (Finset.sum_subset (s₁ := L.support) (s₂ := S)
      (by intro P hP;simp [S,hP]) (fun P _ hP => Finsupp.notMem_support_iff.mp hP)).trans ?_
    exact Finset.sum_congr rfl fun P hp => by rw [show T' P = T P by simp [T',hp],hL]
  rw [he]
  refine vectorSectionBound C D J hj A (g.restrictScalars k) hg hker v hli T'
    (fun P => by unfold T';split;exact hT _;simp) c' S
    (fun P hp => by simp [T',c',hp]) ?_ ?_
  · intro P j i
    change (v j - g (c' P j)) i ∈ _
    by_cases hp : P ∈ S
    · rw [show c' P = c P by simp [c',hp],hc,sub_sub_cancel]
      exact hw' P j i
    · have hP : P ∉ U := fun h0 => hp (by simp [S,h0])
      simpa [c',hp,Function.uncurry] using hU P hP (j,i)
  · intro P x hx i
    by_cases hp : P ∈ S
    · exact hlocal P x (by simpa only [T',if_pos hp] using hx) i
    · have hP : P ∉ W := fun h0 => hp (by simp [S,h0])
      exact hW P hP x (by simpa [T',hp] using hx) i

end BCHM.BB
end
