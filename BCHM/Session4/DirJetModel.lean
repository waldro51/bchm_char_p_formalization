module

public import BCHM.Session4.DirJetIso
public import BCHM.Session4.DirJetNormalization
public import BCHM.Session4.GlueLift
import BCHM.Session4.StageIdeal
import BCHM.Session4.StagePoint
import BCHM.Session2.ResolutionGraph
import BCHM.Applications

/-! A fixed normal model for all the source jet orders. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Patch
open Session4
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
    {L : Divisor X} {R : Quotient π L} {A : LocalStart R}

/-- Choose the normalized blowup once, before the polarizations and
the vanishing orders are fixed. The punctured model witnesses that
the ideal is nonzero at the generic point. -/
theorem oldJetModel [IsAlgClosed k] (hx : IsNormal X.S)
    (T : LocalReplacement A) (hj : SourceJets R) :
    ∃ (W : Variety k) (r : Modification W X) (E : Divisor W), IsNormal W.S ∧
      IsIso (r.f ∣_ outside R.I) ∧ IdealDivisor (R.I.comap r.f) E ∧ Cartier E ∧ 0 ≤ E ∧
      support E = r.f ⁻¹' (R.I.support : Set X.S) ∧
      ∀ D : Divisor X, AmpleCartier π D → ∀ c : ℕ, 0 < c →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ m : ℕ, 0 < m ∧ Cartier (m • (D+n • L)) ∧
        ∀ F, PullsTo r (m • (D+n • L)) F → AmpleCartier (r.f ≫ π) (F-(m*c) • E) := by
  have hη : genericPoint X.S ∉ R.I.support := by
    intro h
    let x := (T.i ≫ A.i) (genericPoint T.O.S)
    exact punctureImage T (Set.mem_range_self (genericPoint T.O.S))
      ((genericPoint_specializes x).mem_closed R.I.support.isClosed h)
  obtain ⟨Z,q,hq,hqo⟩ := Applications.blowupModification R.I hη
  obtain ⟨W,b,hw,hb⟩ := Resolution.normalization Z
  let r := Resolution.compose q b
  have hi : ∀ x, InvertibleAt (R.I.comap r.f) x := by
    change ∀ x, InvertibleAt (R.I.comap (b.f ≫ q.f)) x
    rw [Scheme.IdealSheafData.comap_comp]
    exact Resolution.invertible_pull b _ hq.1
  obtain ⟨E,hE⟩ := idealDivisorExists _ hi
  obtain ⟨hE0,hEs⟩ := idealSupport hw hE
  have hcE : Cartier E := by
    intro x
    obtain ⟨V,hxV,t,_,ht⟩ := hE x
    exact ⟨V.val,_,hxV,ht⟩
  have := pointStructureIso R.point
  have hu := IsAffine.of_isIso U.toSpec
  refine ⟨W,r,E,hw,isoOutside hx q hqo b hb r rfl,hE,hcE,hE0,?_,fun D hD c hc => ?_⟩
  · simpa only [Scheme.IdealSheafData.support_comap,Closeds.coe_preimage] using hEs
  obtain ⟨n₀,hn₀⟩ := hj D hD c hc Z q hq
  exact ⟨n₀,fun n hn => Jets.onNormalization hx hu π (hn₀ n hn) b hw hb rfl hE⟩

end BCHM.BPF.Patch
end
