module

public import BCHM.Session4.ParameterBound
public import BCHM.Session4.ZeroCentre
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Graphs
variable {k : Type u} [Field k] {X W : Variety k} {K B : Divisor X}

/-- A finite list containing generic points of all intersections. -/
private theorem finiteIntersections (B : Divisor X) :
    ∃ S : Finset X.S, ∀ x : X.S, ∃ y ∈ S, y ⤳ x ∧
      ∀ P, B P ≠ 0 → x ∈ P.locus → y ∈ P.locus := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  let I (J : Finset (Prime X)) : Set X.S := ⋂ P ∈ J, P.locus
  have hcl (J) : IsClosed (I J) := isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_closure
  have sob (J) : QuasiSober (I J) := (hcl J).isClosedEmbedding_subtypeVal.quasiSober
  let F (J : Finset (Prime X)) :=
    Set.range (fun C : irreducibleComponents (I J) => (genericPoints.ofComponent C).val.val)
  have hf (J) : (F J).Finite := by
    have : Finite (irreducibleComponents (I J)) :=
      NoetherianSpace.finite_irreducibleComponents.to_subtype
    exact Set.finite_range _
  let S := B.support.powerset.finite_toSet.biUnion (fun J _ => hf J)
  refine ⟨S.toFinset,fun x => ?_⟩
  let J := B.support.filter fun P => x ∈ P.locus
  let w : I J := ⟨x,Set.mem_iInter₂.mpr fun _ h => (Finset.mem_filter.mp h).2⟩
  let C : irreducibleComponents (I J) :=
    ⟨irreducibleComponent w, irreducibleComponent_mem_irreducibleComponents w⟩
  let t := (genericPoints.ofComponent C).val
  have ht : t ⤳ w := (genericPoints.isGenericPoint_ofComponent C).specializes
    mem_irreducibleComponent
  exact ⟨t.val,S.mem_toFinset.mpr (Set.mem_iUnion₂.mpr
    ⟨J,Finset.mem_powerset.mpr (Finset.filter_subset _ _),C,rfl⟩),
    ht.map continuous_subtypeVal, fun P hp h =>
      Set.mem_iInter₂.mp t.property P (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hp,h⟩)⟩

variable [IsAlgClosed k] {p : ℕ} [CharP k p]

/-- A zero discrepancy centre on an SNC pair has no strict generization
lying on all the same boundary components. -/
theorem zero_maximal (hp : p.Prime) (h : SubPair K B) (hs : ∀ x, SNCAt B x)
    (hb : ∀ P, B P ≤ 1) (W : Variety k) (hw : IsNormal W.S)
    (a : Modification W X) (E : Prime W) (hd : LogDiscrepancy a K B E 0)
    (y : X.S) (hy' : y ⤳ a.f E.val)
    (hkeep : ∀ P, B P ≠ 0 → a.f E.val ∈ P.locus → y ∈ P.locus) :
    y = a.f E.val := by
  have hwgt : SeparatedWeights B 0 0 := ⟨fun P => sub_nonneg.mpr (hb P),
    fun P _ _ _ _ _ => Or.inl (sub_nonneg.mpr (hb P))⟩
  obtain ⟨n,t,c,hdim,ht,hc,_,hmax,hB⟩ := parameterWeights (a := a) (E := E)
    (hs _) zero_le_one zero_le_one hwgt
  apply hmax y (hs y) hy' hkeep
  obtain ⟨L,hl,hpush,hD⟩ := hd
  have hr : Regular X := fun x => (hs x).1
  obtain ⟨M,hM,_,_⟩ := pullbackExists h.1 hw a K
    (Dilution.realCartierOnRegular h.1 hr _)
  have hdisc := discrepancyAtPrime hp hr hw a K L h.2.1 hl hpush E (M E) (hM E)
  let v (l) := (ord E (a.pull (germ X (a.f E.val) (t l))) : ℝ)
  have huv : ∑ l, v l ≤ 1+L E-M E :=
    Directed.parameter_sum hw hdisc hr t hdim ht
  have heq : 1 + L E - 0 = M E + ∑ l, c l * v l := by
    apply hD.unique _ h.1
    simpa only [one_smul,one_mul] using (hM E).add_smul hB 1
  have hv (l) (hl : t l ≠ 0) : 0 < v l := by
    exact (Directed.centre_order a hw E _ hl).2.mpr (by
      rw [← mem_nonunits_iff,← IsLocalRing.mem_maximalIdeal,← ht]
      exact Ideal.subset_span (Set.mem_range_self l))
  intro i hi hi'
  have hlt : ∑ l, c l * v l < ∑ l, v l := by
    apply Finset.sum_lt_sum _ ⟨i,Finset.mem_univ i,by rw [hi',zero_mul]; exact hv _ hi⟩
    intro l _
    by_cases h0 : t l = 0
    · simp [v,h0,germ,ord]
    exact mul_le_of_le_one_left (hv l h0).le (sub_nonneg.mp (hc l))
  linarith

private theorem zeroList (hp : p.Prime) (h : SubPair K B) (hs : ∀ x, SNCAt B x)
    (hb : ∀ P, B P ≤ 1) :
    ∃ S : Finset X.S, ∀ (W : Variety k), IsNormal W.S → ∀ (a : Modification W X)
      (E : Prime W), LogDiscrepancy a K B E 0 → a.f E.val ∈ S := by
  obtain ⟨S,hS⟩ := finiteIntersections B
  refine ⟨S,fun W hw a E hd => ?_⟩
  obtain ⟨y,hy,hy',hkeep⟩ := hS (a.f E.val)
  exact zero_maximal hp h hs hb W hw a E hd y hy' hkeep ▸ hy

/-- The centre of every zero discrepancy place on a dlt pair lies in
a fixed finite set of points of its SNC locus. -/
theorem zeroCentres (hp : p.Prime) (h : Dlt K B) :
    ∃ S : Finset X.S, (∀ x ∈ S, SNCAt B x) ∧
    ∀ (W : Variety k), IsNormal W.S → ∀ (a : Modification W X)
      (E : Prime W), LogDiscrepancy a K B E 0 → a.f E.val ∈ S := by
  obtain ⟨W,a,L,G,hsub,hl,hg,hs,hb,_⟩ := Directed.resolve_dlt hp h
  obtain ⟨S,hS⟩ := zeroList hp hsub hs hb
  have hx := h.1.2.1
  have hw := hsub.1
  obtain ⟨V,hV,hz⟩ := h.2
  refine ⟨(S.image (⇑a.f)).filter (SNCAt B),fun _ hh => (Finset.mem_filter.mp hh).2,
    fun Y hy b E hd => Finset.mem_filter.mpr ⟨?_,hV _ (hz Y hy b E hd)⟩⟩
  obtain ⟨T,r,s,ht,hcomm⟩ := commonModel hx.1 a b
  obtain ⟨F,hF⟩ := (s.primeOver hy E).exists
  have he : a.f (r.f F.val) = b.f E.val := by
    rw [← Scheme.Hom.comp_apply,hcomm,Scheme.Hom.comp_apply,hF]
  have hlog := (crepantDiscrepancy a r (composeModification s b) hcomm ht
    K B L G hx hsub hl hg F 0).mpr
      (discrepancyOver hx (v := ⟨Y,hy,b,E⟩) hd s ht F hF)
  exact Finset.mem_image.mpr ⟨_,hS T ht r F hlog,he⟩

end BCHM.Session4
end
end
