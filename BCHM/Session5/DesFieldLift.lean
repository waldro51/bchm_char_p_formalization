module

public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-! Lifting a transcendence basis through a local ring. The fraction field
of the polynomial algebra on the lifts embeds into the local ring itself,
since every nonzero polynomial on those lifts is a unit. -/

@[expose] public noncomputable section
open scoped Classical nonZeroDivisors
open IsLocalRing
universe u
namespace BCHM.NV

private lemma oneMore {a b : Cardinal.{u}} (ha : a < Cardinal.aleph0) (h : a+b ≤ a+1) :
    b ≤ 1 := by
  obtain ⟨n,rfl⟩ := Cardinal.lt_aleph0.mp ha
  have hb : b < Cardinal.aleph0 :=
    (le_add_self.trans h).trans_lt (by rw [← Nat.cast_one, ← Nat.cast_add]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨m,rfl⟩ := Cardinal.lt_aleph0.mp hb
  have h' : n+m ≤ n+1 := by exact_mod_cast h
  exact_mod_cast Nat.le_of_add_le_add_left h'

theorem liftCoefficientField (k F R K : Type u) [Field k] [Field F] [CommRing R] [IsLocalRing R]
    [Field K] [Algebra k F] [Algebra F R] [Algebra k R] [IsScalarTower k F R]
    [Algebra R K] [Algebra k K] [IsScalarTower k R K]
    (hd : Algebra.trdeg k K ≤ Algebra.trdeg k (ResidueField R) + 1)
    (hf : Algebra.trdeg k (ResidueField R) < Cardinal.aleph0) :
    ∃ (L : Type u) (_ : Field L) (j : L →+* R), Set.range (algebraMap F R) ⊆ Set.range j ∧
      letI := ((algebraMap R K).comp j).toAlgebra
      Algebra.trdeg L K ≤ 1 := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis F (ResidueField R)
  choose x hx using fun i : s => residue_surjective (R := R) i.val
  let A := MvPolynomial s F
  let f : A →ₐ[F] R := MvPolynomial.aeval x
  have he : (IsScalarTower.toAlgHom F R (ResidueField R)).comp f =
      MvPolynomial.aeval (fun i : s => i.val) := by
    ext i
    simp only [AlgHom.comp_apply,f,MvPolynomial.aeval_X]
    exact hx i
  have hu : ∀ p : A⁰, IsUnit (f.toRingHom p) := by
    intro p
    apply (residue_ne_zero_iff_isUnit _).mp
    change (IsScalarTower.toAlgHom F R (ResidueField R)).comp f p ≠ 0
    rw [he]
    exact (map_ne_zero_iff _ (algebraicIndependent_iff_injective_aeval.mp hs.1)).mpr
      (nonZeroDivisors.ne_zero p.property)
  let L := FractionRing A
  let j : L →+* R := IsLocalization.lift hu
  have hj (a : F) : j (algebraMap F L a) = algebraMap F R a := by
    rw [IsScalarTower.algebraMap_apply F A L]
    exact (IsLocalization.lift_eq hu _).trans (f.commutes a)
  refine ⟨L,inferInstance,j,?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,hj a⟩
  let := ((algebraMap R K).comp j).toAlgebra
  let := ((algebraMap R K).comp (algebraMap F R)).toAlgebra
  have : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun a =>
    congrArg (algebraMap R K) (hj a).symm
  have : IsScalarTower k F K := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k R K, IsScalarTower.algebraMap_apply k F R]
    rfl
  have hle : Algebra.trdeg F (ResidueField R) ≤ Algebra.trdeg F L := by
    rw [← hs.cardinalMk_eq_trdeg]
    exact ((MvPolynomial.algebraicIndependent_X s F).map'
      (f := IsScalarTower.toAlgHom F A L) (IsFractionRing.injective A L)).cardinalMk_le_trdeg
  apply oneMore hf
  rw [← trdeg_add_eq k F (A := ResidueField R)]
  refine le_trans ?_ (hd.trans_eq (by rw [trdeg_add_eq k F]))
  rw [add_assoc]
  calc
    _ ≤ Algebra.trdeg k F + (Algebra.trdeg F L + Algebra.trdeg L K) :=
      add_le_add_right (add_le_add_left hle _) _
    _ = _ := by rw [trdeg_add_eq F L, trdeg_add_eq k F]

end BCHM.NV
