module

public import BCHM.Session5.MemberCopy
public import BCHM.Session5.Specialization
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! Two generic points with identical relations over a subfield are
conjugate over that subfield. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical IntermediateField.algebraAdjoinAdjoin
universe u
namespace BCHM.NR
variable {k E Ω : Type u} [Field k] [Field E] [Field Ω] [Algebra k E] [Algebra k Ω]

theorem Relations.conjugate [IsAlgClosed Ω] [FinTrdeg k E]
    (K : IntermediateField k Ω) {y z : E →ₐ[k] Ω}
    (hy : Relations K y z) (hz : Relations K z y) :
    ∃ σ : Ω ≃ₐ[k] Ω, (∀ t ∈ K, σ t = t) ∧ ∀ t, σ (y t) = z t := by
  let R := Algebra.adjoin K (Set.range y)
  let F := IntermediateField.adjoin K (Set.range y)
  let f : MvPolynomial E K →ₐ[K] R :=
    (aeval y).codRestrict R fun p => by
      unfold R
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨p,rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨r,hr⟩
    change r ∈ Algebra.adjoin K (Set.range y) at hr
    rw [Algebra.adjoin_range_eq_range_aeval] at hr
    obtain ⟨p,hp⟩ := hr
    exact ⟨p,Subtype.ext hp⟩
  have hker : RingHom.ker f.toRingHom ≤ RingHom.ker (aeval (R := K) z).toRingHom :=
    fun p hp => hy.poly p (congrArg Subtype.val (show f p = 0 from hp))
  let g := AlgHom.liftOfSurjective f hf (aeval z) hker
  have hg (p : MvPolynomial E K) : g (f p) = aeval z p :=
    AlgHom.liftOfSurjective_apply f hf (aeval z) hker p
  have hgi : Function.Injective g := by
    intro r s he
    obtain ⟨p,rfl⟩ := hf r
    obtain ⟨q,rfl⟩ := hf s
    rw [hg,hg] at he
    apply Subtype.ext
    exact sub_eq_zero.mp (by
      change aeval y p - aeval y q = 0
      rw [← map_sub]
      exact hz.poly _ (by rw [map_sub,he,sub_self]))
  let u : F →ₐ[K] Ω := IsFractionRing.liftAlgHom hgi
  have : FinTrdeg K F := finiteAdjoin k K E Ω y.toRingHom (by
    ext t
    exact (IsScalarTower.algebraMap_apply k K Ω t).symm.trans (y.commutes t).symm)
  obtain ⟨σ,hσ⟩ := extendEmbedding F u
  refine ⟨σ.restrictScalars k,fun t ht => σ.commutes ⟨t,ht⟩,fun t => ?_⟩
  have hval : ((algebraMap R F (f (X t))) : Ω) = y t := by
    change aeval (R := K) y (X t) = y t
    rw [aeval_X]
  change σ (y t) = z t
  rw [← hval,hσ]
  change IsFractionRing.lift hgi (algebraMap R F (f (X t))) = z t
  rw [IsFractionRing.lift_algebraMap]
  exact (hg (X t)).trans (aeval_X z t)

end BCHM.NR
end
