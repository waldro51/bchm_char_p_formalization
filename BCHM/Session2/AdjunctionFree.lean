module
public import StacksFrontier.Algebra.Module.Reflexive
public import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.RegularDimensionTwo
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Localization.Module
import Mathlib.Tactic.NormNum

/-! A dual-basis expansion with a denominator away from a chosen
prime of height two. Over a regular base the localization of any finite
reflexive module at that prime is free. -/
@[expose] public noncomputable section
open Module
open scoped Classical
universe u
namespace BCHM.Adjunction.Duality
variable {S M N : Type u} [CommRing S] [IsDomain S] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N]

theorem common (P : Ideal S) [P.IsPrime] (f : M →ₗ[S] N) [IsLocalizedModule P.primeCompl f]
    {ι : Type u} [Fintype ι] (v : ι → N) :
    ∃ s ∉ P, ∃ x : ι → M, ∀ i, f (x i) = s • v i := by
  choose a ha using fun i => IsLocalizedModule.surj P.primeCompl f (v i)
  let d (i : ι) : S := (a i).2
  refine ⟨∏ i, d i,?_,fun i => (∏ j ∈ Finset.univ.erase i, d j) • (a i).1,fun i => ?_⟩
  · exact P.primeCompl.prod_mem (fun i _ => (a i).2.property)
  rw [map_smul,← ha i,Submonoid.smul_def,← mul_smul]
  change ((∏ j ∈ Finset.univ.erase i, d j) * d i) • v i = _
  rw [Finset.prod_erase_mul _ _ (Finset.mem_univ _)]

theorem decomposition (M : Type u) [AddCommGroup M] [Module S M] [Module.Finite S M]
    [Module.IsReflexive S M] [IsRegularRing S]
    (h : ∀ a : S, a ≠ 0 → IsSMulRegular M a)
    (P : Ideal S) [P.IsPrime] (hp : P.height ≤ 2) :
    ∃ c ∉ P, ∃ (ι : Type u) (_ : Fintype ι) (v : ι → M) (w : ι → Dual S M),
      ∀ x : M, c • x = ∑ i, (w i x) • (v i) := by
  let T := Localization.AtPrime P
  let B := LocalizedModule P.primeCompl M
  let g := LocalizedModule.mkLinearMap P.primeCompl M
  have hall : ∀ (q : Ideal S) [q.IsPrime],
      Module.IsReflexive (Localization.AtPrime q) (LocalizedModule q.primeCompl M) :=
    ((reflexive_tfae S M).out 1 2).mp (inferInstance : Module.IsReflexive S M)
  have : Module.IsReflexive T B := hall P
  have : Module.Free T B := Module.free_of_isReflexive_of_ringKrullDim_le_two (by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P T]
    simpa only [WithBot.coe_ofNat] using WithBot.coe_le_coe.mpr hp)
  let ι := Module.Free.ChooseBasisIndex T B
  let b : Basis ι T B := Module.Free.chooseBasis T B
  have : Fintype ι := Fintype.ofFinite _
  let W := IsLocalizedModule.mapExtendScalars P.primeCompl g (Algebra.linearMap S T) T
  have : Module.FinitePresentation S M := Module.finitePresentation_of_finite S M
  have : IsLocalizedModule P.primeCompl W :=
    Module.FinitePresentation.isLocalizedModule_mapExtendScalars P.primeCompl g (Algebra.linearMap S T) T
  obtain ⟨a,ha,v,hv⟩ := common P g b
  obtain ⟨d,hd,w,hw⟩ := common P W b.coord
  have hi : Function.Injective g := (IsLocalizedModule.injective_iff_isRegular
    P.primeCompl g).mpr (fun r => h r (fun e => r.property (e.symm ▸ P.zero_mem)))
  refine ⟨d*a,fun he => ((‹P.IsPrime›).mem_or_mem he).elim hd ha,ι,inferInstance,v,w,fun x => hi ?_⟩
  have eq (i : ι) : algebraMap S T (w i x) = d • (b.coord i (g x)) := by
    have h := DFunLike.congr_fun (hw i) (g x)
    unfold W at h
    rw [IsLocalizedModule.mapExtendScalars_apply_apply,IsLocalizedModule.map_apply] at h
    exact h
  rw [map_smul,map_sum,← b.sum_repr (g x),Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul,hv i,← algebraMap_smul T (w i x),eq,mul_smul,smul_assoc]
  rw [smul_comm a]
  rfl

end BCHM.Adjunction.Duality
end
