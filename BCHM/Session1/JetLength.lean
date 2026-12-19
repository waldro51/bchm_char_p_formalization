module

public import BCHM.Session1.RealDegree
public import StacksFrontier.RingTheory.Length.MaximalIdealPower
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith

/-! Jet evaluation in the rational frame of a Cartier divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session1

section Length
variable (k R : Type u) [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]

/-- A local algebra with rational residue field has equal length and
vector space dimension on modules of finite length. -/
theorem length_over_field (h : Module.length k (ResidueField R) = 1)
    : ∀ (M : Type u) [AddCommGroup M] [Module R M] (_ : IsFiniteLength R M)
      [Module k M] [IsScalarTower k R M], Module.length k M = Module.length R M := by
  intro M _ _ hm
  induction hm with
  | @of_subsingleton M _ _ _ =>
    intro _ _
    have h₁ : Module.length k M = 0 := Module.length_eq_zero_iff.mpr ‹Subsingleton M›
    have h₂ : Module.length R M = 0 := Module.length_eq_zero_iff.mpr ‹Subsingleton M›
    rw [h₁,h₂]
  | @of_simple_quotient M _ _ P hsimp _ ih =>
    intro _ _
    have he : Module.length k (M ⧸ P) = 1 := by
      obtain ⟨I,hI,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimp
      obtain rfl : I = maximalIdeal R := eq_maximalIdeal hI
      exact (e.restrictScalars k).length_eq.trans h
    rw [Module.length_eq_add_of_exact (P.subtype.restrictScalars k) (P.mkQ.restrictScalars k)
      P.subtype_injective P.mkQ_surjective (LinearMap.exact_subtype_mkQ P),
      Module.length_eq_add_of_exact P.subtype P.mkQ P.subtype_injective P.mkQ_surjective
        (LinearMap.exact_subtype_mkQ P), ih, he, Module.length_eq_one_iff.mpr hsimp]

theorem jet_finite_length [IsNoetherianRing R] (n : ℕ) :
    IsFiniteLength R (R ⧸ maximalIdeal R ^ n) := by
  cases n with
  | zero =>
    rw [pow_zero,Ideal.one_eq_top]
    exact .of_subsingleton
  | succ n =>
    have h := Module.finiteLength_quotient_by_maximalIdealPower R R n
    change IsFiniteLength R (R ⧸ (maximalIdeal R ^ (n + 1) * (⊤ : Ideal R))) at h
    rwa [Ideal.mul_top] at h

theorem jet_kernel [IsNoetherianRing R] (h : Module.length k (ResidueField R) = 1)
    (n : ℕ) (S : Type u) [AddCommGroup S] [Module k S]
    (f : S →ₗ[k] R)
    (hgt : (Module.length R (R ⧸ maximalIdeal R ^ n)).toNat < Module.finrank k S) :
    ∃ s, s ≠ 0 ∧ f s ∈ maximalIdeal R ^ n := by
  let J := maximalIdeal R ^ n
  let g := (J.mkQ.restrictScalars k).comp f
  have hne : ¬ Function.Injective g := by
    intro hi
    have := Module.finite_of_finrank_pos (Nat.zero_lt_of_lt hgt)
    have hle := Module.length_le_of_injective g hi
    rw [Module.length_eq_finrank k S,
      length_over_field k R h (R ⧸ J) (jet_finite_length R n)] at hle
    have hn := Module.length_ne_top_iff.mpr (jet_finite_length R n)
    exact hgt.not_ge (by simpa using ENat.toNat_le_toNat hle hn)
  rw [← LinearMap.ker_eq_bot] at hne
  obtain ⟨s,hs,hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨s,hs0,(Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hs)⟩
end Length

variable {k : Type u} [Field k] {X : Variety k}
attribute [local instance] Variety.scalars

theorem section_span_mem (hx : IsNormal X.S) (D : Divisor X) (t : X.F)
    (ht : t ∈ Submodule.span k {t : X.F | IsSection D ⊤ 1 t}) : IsSection D ⊤ 1 t := by
  induction ht using Submodule.span_induction with
  | mem x h => exact h
  | zero => exact Or.inl rfl
  | add a b _ _ ha hb =>
    by_cases hn : a+b = 0
    · exact Or.inl hn
    rcases ha with rfl | ha
    · simpa using hb
    rcases hb with rfl | hb
    · rw [add_zero]; exact Or.inr ha
    refine Or.inr fun P hp => ?_
    have := primeStalkDVR hx P
    have hm := Scheme.ord_add (x := P.val) hn
    have h1 := ha P hp
    have h2 := hb P hp
    unfold ord at *
    omega
  | smul a t _ ht =>
    by_cases ha : a = 0
    · exact Or.inl (by simp [ha])
    by_cases hn : t = 0
    · exact Or.inl (by simp [hn])
    refine Or.inr fun P hp => ?_
    let g := (Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop
    have hu := (isUnit_iff_ne_zero.mpr ha).map g.hom
    have he : Scheme.ord (algebraMap k X.F a) P.val = 0 :=
      Scheme.ord_of_isUnit hu (Opens.mem_top _)
    rw [Algebra.smul_def, ord, Scheme.ord_mul ((map_ne_zero (algebraMap k X.F)).mpr ha) hn,
      he, zero_add]
    exact (ht.resolve_left hn) P hp

theorem section_jet [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (x : X.S) (hcl : IsClosed ({x} : Set X.S)) {D : Divisor X} (hd : Cartier D) (n : ℕ)
    (hgt : let R := X.S.presheaf.stalk x
           (Module.length R (R ⧸ maximalIdeal R ^ n)).toNat <
           Module.finrank k (Submodule.span k {t : X.F | IsSection D ⊤ 1 t})) :
    ∃ t : X.F, t ≠ 0 ∧ IsSection D ⊤ 1 t ∧ ∃ f, LocalEquation D x f ∧
        ∃ a : X.S.presheaf.stalk x, a ∈ maximalIdeal _ ^ n ∧
          algebraMap (X.S.presheaf.stalk x) X.S.functionField a = t*f := by
  let R := X.S.presheaf.stalk x
  let g := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop
  let : Algebra k R := (g ≫ X.S.presheaf.germ ⊤ x trivial).hom.toAlgebra
  have hlen : Module.length k (ResidueField R) = 1 := by
    have := isProper_of_isProjectiveMorphism X.toSpec hp
    have : Module.Finite k (ResidueField R) := residueFinite X x hcl
    rw [Module.length_eq_finrank,
      Module.finrank_of_bijective_algebraMap IsAlgClosed.algebraMap_bijective_of_isIntegral]
    rfl
  let S := Submodule.span k {t : X.F | IsSection D ⊤ 1 t}
  obtain ⟨V,f,hv,hf,he⟩ := hd x
  have hex (t : S) : ∃ u : R, algebraMap R X.F u = t.val * f := by
    by_cases ht : t.val = 0
    · exact ⟨0,by rw [map_zero,ht,zero_mul]⟩
    apply germ_of_order_nonneg hx hv
    intro P hP
    have ht' := (unroundedSectionTest D ⊤ 1 t.val ht).mp
      (section_span_mem hx D t.val t.property) P trivial
    rw [he P hP,Nat.cast_one,one_mul] at ht'
    rw [ord, Scheme.ord_mul ht hf]
    exact_mod_cast ht'
  choose a ha using hex
  have hinj := FaithfulSMul.algebraMap_injective R X.F
  let l : S →ₗ[k] R :=
    { toFun := a
      map_add' := fun t u => hinj (by rw [ha,map_add,ha,ha,Submodule.coe_add,add_mul])
      map_smul' := fun c t => hinj (by
        change algebraMap R X.F (a (c • t)) = algebraMap R X.F (c • a t)
        have hsc : algebraMap R X.F (algebraMap k R c) = algebraMap k X.F c :=
          X.S.algebraMap_germ_eq_germToFunctionField (show x ∈ (⊤ : X.S.Opens) from trivial)
            (g c)
        rw [ha,Algebra.smul_def, map_mul, hsc, ha, Submodule.coe_smul_of_tower,
          Algebra.smul_def,mul_assoc]) }
  obtain ⟨t,ht,hm⟩ := jet_kernel k R hlen n S l hgt
  exact ⟨t,fun h => ht (Subtype.ext h),section_span_mem hx D _ t.property,
    f,⟨V,hv,hf,he⟩,a t,hm,ha t⟩
end BCHM.Session1
end
