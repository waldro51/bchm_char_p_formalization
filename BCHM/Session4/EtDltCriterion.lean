module

public import BCHM.Session4.NonLocus
import BCHM.Session2.DilutionDescent
import BCHM.Session3.GStepsSupport
import Mathlib.Tactic.Linarith
import BCHM.Session4.ExPullback

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Session4.EtaleChange

variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}

/-- A positive Cartier perturbation on the resolution excludes zero
discrepancies over every point covered by its support. -/
theorem dltFromCrepantPerturbation (a : Modification W X)
    {K B : Divisor X} {L G F : Divisor W}
    (hX : SubPair K B) (hB : 0 ≤ B) (hW : SubLC L G)
    (hPush : PushesTo a L K) (hPull : PullsTo a (K+B) (L+G))
    (V : X.S.Opens) (hV : ∀ y ∈ V, SNCAt B y)
    (hFc : Cartier F) (hF : 0 ≤ F) (hCover : ∀ y, a.f y ∉ V → y ∈ support F)
    {ε : ℝ} (hε : 0 < ε) (hPert : SubLC L (G+ε • F)) : Dlt K B := by
  have hLC : LC K B := ⟨hB,
    (Dilution.subLcCrepant a hX hW.1 hPush hPull).mpr hW⟩
  refine ⟨hLC,V,hV,?_⟩
  intro T hT b E hZero
  by_contra hout
  obtain ⟨R,c,d,hR,hSquare⟩ := commonModel hX.1 a b
  obtain ⟨E',hE'⟩ := (d.primeOver hT E).exists
  have hOver : LogDiscrepancy (composeModification d b) K B E' 0 :=
    discrepancyOver hX (v := ⟨T,hT,b,E⟩) hZero d hR E' hE'
  rw [modificationEqOfMap (composeModification d b) (composeModification c a) hSquare.symm] at hOver
  have hZero' : LogDiscrepancy c L G E' 0 :=
    (crepantDiscrepancy a c _ rfl hR K B L G hX hW.1 hPush hPull E' 0).mpr hOver
  have hCentres : a.f (c.f E'.val) = b.f E.val := by
    change (c.f ≫ a.f) E'.val = b.f E.val
    rw [hSquare,Scheme.Hom.comp_apply,hE']
  have hMem : c.f E'.val ∈ support F := hCover _ (hCentres.symm ▸ hout)
  obtain ⟨J,hJ,_,_⟩ := pullbackExists hW.1.1 hR c F (Session1.realCartier hFc)
  have hQ : QCartier F := ⟨1,one_pos,by simpa using hFc⟩
  have hSupp : E'.val ∈ support J := by
    rw [Graphs.pull_support_eq hW.1.1 hR hQ hF hJ]
    exact hMem
  obtain ⟨Q,hQJ,hQe⟩ := Set.mem_iUnion₂.mp hSupp
  have he : Q = E' := by
    have hsp := specializes_iff_mem_closure.mpr hQe
    have hle := Scheme.le_iff_specializes.mpr hsp
    by_contra hne
    have hlt := lt_of_le_not_ge hle (fun h' => hne (Subtype.ext
      (hsp.antisymm (Scheme.le_iff_specializes.mp h')).eq))
    have hb := Order.coheight_add_one_le hlt
    rw [E'.property,Q.property] at hb
    norm_num at hb
  have hJpos : 0 < J E' := ((hJ E').nonneg hW.1.1 hF).lt_of_ne
    (Finsupp.mem_support_iff.mp (he ▸ hQJ)).symm
  obtain ⟨M,hM,hMpush,hMcoeff⟩ := hZero'
  have hNeg : LogDiscrepancy c L (G+ε • F) E' (-(ε*J E')) := by
    refine ⟨M,hM,hMpush,?_⟩
    simpa only [add_assoc,sub_zero,sub_neg_eq_add] using hMcoeff.add_smul (hJ E') ε
  obtain ⟨u,hu,hun⟩ := hPert.2 R hR c E'
  rw [← discrepancyUnique hPert.1 hR hNeg hu] at hun
  exact (neg_lt_zero.mpr (mul_pos hε hJpos)).not_ge hun

end BCHM.Session4.EtaleChange
end
