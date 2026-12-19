module

public import BCHM.BasePointFreeStages
public import BCHM.Session3.OpenDiscrepancy
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.BPF.Patch
open Session3.Open
variable {k : Type u} [Field k] {X U W T : Variety k} {π : X.S ⟶ U.S}
    {L : Divisor X} {R : Quotient π L}

def CompatiblePlace (A : LocalStart R) (K Θ : Divisor X) : Prop :=
  letI : IsOpenImmersion A.i := A.openSource.1
  PushesTo A.extract A.K (divisor A.i K) ∧
    PullsTo A.extract (divisor A.i (K+Θ)) (A.K + (A.S.divisor + A.Λ))

theorem pushOpen {Y Z : Variety k} (c : Modification T Y) (b : Modification Z W)
    (i : Y.S ⟶ W.S) (j : T.S ⟶ Z.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (he : j ≫ b.f = c.f ≫ i) {D : Divisor W} {F : Divisor Z}
    (h : PushesTo b F D) : PushesTo c (divisor j F) (divisor i D) := by
  intro P Q hQ
  apply h (prime i P) (prime j Q)
  change (j ≫ b.f) Q.val = i P.val
  rw [he,Scheme.Hom.comp_apply,hQ]

theorem coeffOnOpen [IsAlgClosed k] {Y Z : Variety k} (c : Modification T Y) (b : Modification Z W)
    (i : Y.S ⟶ W.S) (j : T.S ⟶ Z.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (he : j ≫ b.f = c.f ≫ i) {D : Divisor W} {F : Prime T} {d : ℝ}
    (h : PullbackCoeff b D (prime j F) d) : PullbackCoeff c (divisor i D) F d := by
  have := dominant i
  have := dominant j
  obtain ⟨V,n,c',t,hV,ht,hD,hd⟩ := h
  refine ⟨i ⁻¹ᵁ V,n,c',fun r => dominantFunctionFieldMap i (t r),?_,
    fun r => (map_ne_zero _).mpr (ht r),?_,?_⟩
  · change (c.f ≫ i) F.val ∈ V
    rw [← he]
    exact hV
  · intro P hP
    simp only [ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    exact hD (prime i P) hP
  · have hF : (prime j F).val = j F.val := rfl
    simpa only [pull_square c b i j he,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion,hF] using hd

end BCHM.BPF.Patch
end
