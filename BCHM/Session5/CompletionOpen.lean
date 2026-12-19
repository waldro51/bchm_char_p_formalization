module

public import BCHM.Session5.LocalNegativity
import BCHM.Session2.DilutionRegular
import BCHM.Session2.Sections

/-! Extend a Cartier divisor to a regular ambient model by taking the
closures of its finitely many prime components with unchanged multiplicity. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Completion
open NV
variable {k : Type u} [Field k] {X Y : Variety k}

theorem extendCartier (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hx : IsNormal X.S)
    (hr : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x))
    {D : Divisor Y} (hd : Cartier D) : ∃ E, RestrictsCartier i E D := by
  choose c hc using Comparison.integralOfCartier hd
  let E := ∑ P ∈ D.support, c P • (primeInclusion i P).divisor
  have he : Cartier E := Comparison.cartierSum _ _ fun _ =>
    Comparison.cartierInt (Dilution.primeCartierOnRegular hx hr _) _
  have eq : openDiv i E = D := by
    ext P
    unfold E
    rw [openDiv_apply,Finset.sum_apply',Finset.sum_eq_single P]
    · simp [Prime.divisor,hc P,zsmul_eq_mul]
    · intro Q _ hne
      simp [Prime.divisor,hne]
    · intro hp
      simp [Finsupp.notMem_support_iff.mp hp,← hc]
  exact ⟨E,eq ▸ openCartier i he⟩

end BCHM.NR.Completion
end
