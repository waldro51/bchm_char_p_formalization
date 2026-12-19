module

public import BCHM.ValuationsSteps
public import BCHM.Session3.ValRegular
import BCHM.Session3.Frames

/-! The zero boundary on a regular model and change of canonical frame in discrepancies. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X : Variety k}

lemma Regular.snc_zero (h : Regular X) (x : X.S) : SNCAt (0 : Divisor X) x := by
  have := h x
  let R := X.S.presheaf.stalk x
  obtain ⟨s, hcard, hspan⟩ := (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R)
    ).exists_span_finset_card_eq_spanFinrank
  let f : Fin s.card → R := fun i => (s.equivFin.symm i).val
  have he : Set.range f = (s : Set R) := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact (s.equivFin.symm i).property
    · intro hy
      exact ⟨s.equivFin ⟨y,hy⟩,by simp [f]⟩
  refine ⟨h x,s.card,f,?_,?_,fun P => (P.property.1 rfl).elim,?_,?_⟩
  · change ringKrullDim R = _
    rw [hcard, IsRegularLocalRing.spanFinrank_maximalIdeal]
  · rw [he]; exact hspan
  · intro P; exact (P.property.1 rfl).elim
  · intro P; exact (P.property.1 rfl).elim

lemma Regular.klt_zero [IsAlgClosed k] (h : Regular X) (K : Divisor X)
    (hK : IsCanonical K) : Klt K 0 := by
  have hp : PushesTo (.identity X) K K := by
    intro P Q he
    exact congrArg K (Subtype.ext he)
  have hsub : SubPair K 0 := ⟨h.normal,hK,h.realCartier _⟩
  have hpull : PullsTo (.identity X) (K+0) (K+0) := by
    intro P
    obtain ⟨V,r,c,f,hv,hf,hD⟩ := hsub.2.2.localData P.val
    exact ⟨V,r,c,f,hv,hf,hD,hD P hv⟩
  exact (kltOnResolution K 0 hsub (.identity X) h.normal K 0 hK hp hpull h.snc_zero).mpr
    (fun _ => zero_lt_one)

lemma Test.changeFrame [PerfectField k] {K K' B : Divisor X} (hn : IsNormal X.S)
    (hK : IsCanonical K) (hK' : IsCanonical K') {v : X.F → ℝ} {r : ℝ}
    (ht : Test K B v r) : Test K' B v r := by
  obtain ⟨W,hW,a,L,G,hL,hpush,hpull,hrest⟩ := ht
  obtain ⟨f,hf⟩ := canonicalRatio K' K hK' hK
  obtain ⟨H,hH,_⟩ := principalExists (a.pull f) ((map_ne_zero a.pull).mpr hf.1)
  have hpf : PullsTo a (K'-K) H := by
    intro P
    refine ⟨⊤,1,fun _ => 1,fun _ => f,trivial,fun _ => hf.1,?_,?_⟩
    · intro Q _; simpa using hf.2 Q
    · simpa using hH.2 P
  refine ⟨W,hW,a,L+H,G+H,hL.changeFrame hH,?_,?_,?_⟩
  · intro P E he
    rw [Finsupp.add_apply,hpush P E he,hH.2,a.ord_pull hn hW.normal E P he,
      ← hf.2, Finsupp.sub_apply]
    ring
  · have hh := pullbackLinear a _ _ _ _ hpull hpf 1
    rw [one_smul,one_smul,show K + B + (K'-K) = K'+B by abel] at hh
    exact hh
  · rw [add_sub_add_right_eq_sub]
    exact hrest

lemma Discrepancy.pair_zero [PerfectField k] {v : X.F → ℝ} {d : ℝ}
    (h : Discrepancy X v d) {K : Divisor X} (hp : SubPair K 0) :
    PairDiscrepancy K 0 v d := by
  obtain ⟨L,hL,hc,hl⟩ := h
  have he : {r | Test K 0 v r} = {r | Test L 0 v r} := by
    ext r
    exact ⟨Test.changeFrame hp.1 hp.2.1 hL.2.1, Test.changeFrame hp.1 hL.2.1 hp.2.1⟩
  exact ⟨hp,hc,he.symm ▸ hl⟩

end BCHM.Graphs
end
end
