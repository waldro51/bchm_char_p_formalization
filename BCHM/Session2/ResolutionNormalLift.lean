module

public import BCHM.Session2.ResolutionNormalChart

/-! Transport a marked fan to a finite normalization. The two extreme
axes and every intermediate axis remain marked. Their multiplicities
in all three wall sums are unchanged. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.NormalFan
open Resolution
variable {k : Type u} [Field k] {X Y Z W : Variety k} {m : ℕ}
    {F : Fan m} {T U : FanModel F W} {i : Fin m}


structure Lift (T U : FanModel F W) where
  a : Modification U.Y T.Y
  R : Mark a
  base : a.f ≫ T.f.f = U.f.f
  axes : ∀ j, R.prime (U.E j) = T.E j

namespace Lift

def self (T : FanModel F W) : Lift T T where
  a := .identity _
  R := ⟨by change AlgebraicGeometry.IsFinite (𝟙 T.Y.S); infer_instance,
    Equiv.refl _,fun _ => rfl,fun _ _ => rfl⟩
  base := Category.id_comp _
  axes := fun _ => rfl

theorem exists_normal (T : FanModel F W) (g : Modification T.Y Z)
    (hz : IsNormal Z.S) (hg : Small g) :
    ∃ U : FanModel F W, IsNormal U.Y.S ∧ Nonempty (Lift T U) := by
  obtain ⟨Y,a,hy,ha⟩ := Resolution.normalization T.Y
  obtain ⟨R⟩ := mark a ha g hz hg
  let E := R.prime.symm ∘ T.E
  have he (j : Fin (m+1)) : a.f (E j).val = (T.E j).val := by
    rw [R.place]
    simp [E]
  have hdis : separated E := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro y hi hj
    refine Set.disjoint_left.mp (T.apart i j hij) (show a.f y ∈ (T.E i).locus from ?_) ?_
    · rw [Prime.locus,← he]
      exact specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hi).map a.f.continuous)
    · rw [Prime.locus,← he]
      exact specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hj).map a.f.continuous)
  refine ⟨⟨Y,compose T.f a,R.factorial T.fac,E,
    R.prime.symm.injective.comp T.distinct,hdis⟩,hy,⟨⟨a,R,rfl,?_⟩⟩⟩
  exact fun j => R.prime.apply_symm_apply _

variable (L : Lift T U)

theorem coeff (j : Fin (m+1)) (P : Prime U.Y) :
    (T.E j).divisor (L.R.prime P) = (U.E j).divisor P := by
  rw [← L.axes j]
  simp [Prime.divisor,Finsupp.single_apply,L.R.prime.injective.eq_iff]

theorem total : L.R.lift T.total = U.total := by
  ext P
  simp only [L.R.coeff,FanModel.total,Finsupp.finsetSum_apply,Finsupp.smul_apply,L.coeff]

theorem wall_eq (i : Fin m) : L.R.lift (wall F T.E i) = wall F U.E i := by
  ext P
  simp only [L.R.coeff,wall,left,right,Finsupp.finsetSum_apply,
    apply_ite (fun D : Divisor T.Y => D (L.R.prime P)),
    apply_ite (fun D : Divisor U.Y => D P),Finsupp.smul_apply,Finsupp.zero_apply,L.coeff]

end Lift


end BCHM.Comparison.NormalFan
end
