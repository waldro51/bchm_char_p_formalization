module

public import BCHM.Session4.DirSecondCharts
import BCHM.Session3.GStepsSupport
import BCHM.Session3.OpenModel
import BCHM.Session4.DirMarked
import BCHM.Session4.DirSupport
import BCHM.Session5.DesNef
import BCHM.Session5.DesRestriction
import BCHM.Session5.Ample
import BCHM.Session5.Vertices
import Mathlib.Tactic.Linarith

/-! The two polarizations have identical graph pullbacks off the
marked fibre. Negativity gives one inequality directly. In the other
direction a large multiple of the special fibre absorbs all possible
negative coefficients along the finitely many vertical primes. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.BPF.Second
open Session1 Session4 Session5 Session3.Open
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W U : Variety k}
    {π : X.S ⟶ U.S} {ρ : Y.S ⟶ U.S} {a : Modification W X} {b : Modification W Y}
    {D : Divisor X} {G S : Divisor Y} {L N F : Divisor W}

theorem compareNef (hx : IsNormal X.S) (hy : IsNormal Y.S) (hw : IsNormal W.S)
    (hρ : ProjectiveOver ρ) (hc : a.f ≫ π = b.f ≫ ρ)
    (hd : RCartier D) (hg : Nef ρ G) (hl : PullsTo a D L) (hn : PullsTo b G N)
    (h : ∀ E : Prime W, Order.coheight (a.f E.val) = 1 → N E ≤ L E) : N ≤ L := by
  have hL := pullRCartier a hx hw hd hl
  have hN := NV.nefAlong b hy hw a.f a.projective ρ hρ π hc hg hn
  obtain ⟨J,hJ,_⟩ := pushforwardUnique a hx hw (L-N)
  refine sub_nonneg.mp (negativity a hx hw (L-N) J ?_ hJ ?_)
  · rw [neg_sub]
    refine (nefCurveCriterion _ a.projective hw _ (realSub hN.1 hL)).mpr fun C hv => ?_
    rw [degreeSub hw C hN.1 hL,degreePullConstant a hx hw C hv hd hl,sub_zero]
    exact (nefCurveCriterion _ a.projective hw _ hN.1).mp hN C hv
  · intro P
    obtain ⟨E,hE⟩ := (a.primeOver hx P).exists
    rw [← hJ P E hE,Finsupp.sub_apply]
    exact sub_nonneg.mpr (h E (by rw [hE,P.property]))

private theorem verticalOrder (hy : IsNormal Y.S) (hw : IsNormal W.S)
    (hs : 0 ≤ S) (hq : QCartier S) (hf : PullsTo b S F)
    (E : Prime W) (he : b.f E.val ∈ support S) : 0 < F E := by
  have hF := effectivePullback b hy hw _ _ (realOfQ hq) hs hf
  refine lt_of_le_of_ne (hF E) fun hz => ?_
  have hzero : PullbackCoeff b S E 0 := by
    rw [hz]
    exact hf E
  obtain ⟨O,hO,_,hv⟩ := Directed.zero_near hy hw ⊤ (show b.f E.val ∈ (⊤ : Y.S.Opens) from trivial)
    hzero (fun Q _ => hs Q)
  obtain ⟨Q,hQ,h⟩ := Set.mem_iUnion₂.mp he
  exact (Finsupp.mem_support_iff.mp hQ)
    (hv Q ((specializes_iff_mem_closure.mpr h).mem_open O.isOpen hO))

private theorem absorb (hy : IsNormal Y.S) (hw : IsNormal W.S)
    (hs : 0 ≤ S) (hq : QCartier S) (hf : PullsTo b S F)
    (h : ∀ E : Prime W, Order.coheight (a.f E.val) = 1 →
      b.f E.val ∉ support S → N E ≤ L E) :
    ∀ᶠ m : ℕ in atTop, ∀ E : Prime W, Order.coheight (a.f E.val) = 1 →
      (N - m • F) E ≤ L E := by
  have hF := effectivePullback b hy hw _ _ (realOfQ hq) hs hf
  have hv : ∀ᶠ m : ℕ in atTop, ∀ E ∈ (N-L).support,
      b.f E.val ∈ support S → (N-L) E ≤ (m • F) E := by
    refine (eventually_all_finset _).mpr fun E _ => ?_
    by_cases he : b.f E.val ∈ support S
    · have hpos := verticalOrder hy hw hs hq hf E he
      obtain ⟨n,hn⟩ := exists_nat_gt ((N-L) E / F E)
      filter_upwards [eventually_ge_atTop n] with m hm
      intro _
      rw [Finsupp.smul_apply,nsmul_eq_mul]
      exact ((div_lt_iff₀ hpos).mp (hn.trans_le (Nat.cast_le.mpr hm))).le
    · exact Eventually.of_forall fun _ ht => (he ht).elim
  filter_upwards [hv] with m hm
  intro E hE
  rw [Finsupp.sub_apply,sub_le_comm]
  have hpos : 0 ≤ (m • F) E := nsmul_nonneg hF m E
  by_cases he : b.f E.val ∈ support S
  · by_cases hmem : E ∈ (N-L).support
    · exact hm E hmem he
    · exact (Finsupp.notMem_support_iff.mp hmem).le.trans hpos
  exact (sub_nonpos.mpr (h E hE he)).trans hpos

set_option maxHeartbeats 1600000 in
theorem markedOpen [IsAffine U.S] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hw : IsNormal W.S) (hπ : Contraction π) (hρ : ProjectiveOver ρ)
    (hc : a.f ≫ π = b.f ≫ ρ) (z : U.S) (hz : IsClosed ({z} : Set U.S))
    (hz' : genericPoint U.S ≠ z) (hq : QCartier S) (hs : 0 ≤ S)
    (hS : support S = ρ ⁻¹' {z})
    (hd : QCartier D) (ha : Ample π D) (hg : QCartier G)
    (ht : ∃ m₀ : ℕ, ∀ m ≥ m₀, Ample ρ (G-m • S))
    (hl : PullsTo a D L) (hn : PullsTo b G N)
    (he : ∀ E : Prime W, Order.coheight (b.f E.val) = 1 → L E = N E)
    (hf : ∀ E : Prime W, Order.coheight (a.f E.val) = 1 →
      b.f E.val ∉ support S → N E ≤ L E) :
    ∃ (O : Variety k) (i : O.S ⟶ X.S) (j : O.S ⟶ Y.S),
      IsOpenImmersion i ∧ IsOpenImmersion j ∧ i ≫ π = j ≫ ρ ∧
      Set.range (⇑i) = (π ⁻¹' {z})ᶜ ∧ Set.range (⇑j) = (support S)ᶜ ∧
      (∀ (w : W.S) (x : O.S), a.f w = i x → b.f w = j x) ∧
      ∃ (V : Variety k) (u : V.S ⟶ W.S) (l : V.S ⟶ O.S),
        IsOpenImmersion u ∧ u ≫ a.f = l ≫ i ∧ u ≫ b.f = l ≫ j := by
  obtain ⟨F,hF,_,_⟩ := pullbackExists hy hw b S (realOfQ hq)
  obtain ⟨m₀,hamp⟩ := ht
  obtain ⟨m,hmm,hm⟩ := ((eventually_ge_atTop m₀).and (absorb hy hw hs hq hF hf)).exists
  have hg' := hamp m hmm
  have hq' : QCartier (G-m • S) := by
    apply rationalCartierOfReal (ampleReal hg')
    intro P
    obtain ⟨g,hg⟩ := ratOfQC hg P
    obtain ⟨s,hs'⟩ := ratOfQC hq P
    exact ⟨g-m*s,by simp [hg,hs',nsmul_eq_mul]⟩
  have hn' := pullsSub b hn (NV.pullsMultiple b hF m)
  have h₁ := compareNef hx hy hw hρ hc (realOfQ hd) (nefOfAmple hg') hl hn' hm
  have h₂ := compareNef hy hx hw hπ.1 hc.symm (realOfQ hg) (nefOfAmple ha) hn hl
    (fun E h => (he E h).le)
  let V : X.S.Opens := ⟨(π ⁻¹' {z})ᶜ,(hz.preimage π.continuous).isOpen_compl⟩
  let T : Y.S.Opens := ⟨(support S)ᶜ,(Graphs.support_closed S).isOpen_compl⟩
  let O := a.f ⁻¹ᵁ V
  have hcomp (w : W.S) : π (a.f w) = ρ (b.f w) := by
    rw [← Scheme.Hom.comp_apply,hc,Scheme.Hom.comp_apply]
  have ho : b.f ⁻¹ᵁ T = O := by
    ext w
    change b.f w ∉ support S ↔ π (a.f w) ≠ z
    rw [hS,hcomp]
    rfl
  have hv : (V : Set X.S).Nonempty := by
    obtain ⟨x,hx'⟩ := hπ.2.2.1 (genericPoint U.S)
    exact ⟨x,fun h => hz' (hx'.symm.trans h)⟩
  have how : (O : Set W.S).Nonempty := by
    obtain ⟨x,hx'⟩ := hv
    obtain ⟨w,rfl⟩ := Resolution.surjective a x
    exact ⟨w,hx'⟩
  have hty : (T : Set Y.S).Nonempty := by
    obtain ⟨w,hw'⟩ := how
    exact ⟨b.f w,show w ∈ b.f ⁻¹ᵁ T from ho.symm ▸ hw'⟩
  have heq (E : Prime W) (hE : E.val ∈ O) :
      L E = (N - m • F) E ∧ N E = L E := by
    have hzero : F E = 0 := by
      by_contra hne
      have hh := Graphs.pull_support_subset hy hF (Graphs.support_of_coeff hne)
      exact (show E.val ∈ b.f ⁻¹ᵁ T from ho.symm ▸ hE) hh
    have h := h₁ E
    simp only [Finsupp.sub_apply,Finsupp.smul_apply,hzero,smul_zero,sub_zero] at h ⊢
    exact ⟨le_antisymm (h₂ E) h,le_antisymm h (h₂ E)⟩
  obtain ⟨c,hc'⟩ := restrictModification a hv how rfl
  obtain ⟨d,hd'⟩ := restrictModification b hty how ho
  obtain ⟨i,hi⟩ := descendOpen hx hy hw hd hq' hg' hl hn' h₁ (fun E h => (heq E h).1)
    c d hc' hd'
  obtain ⟨j,hj⟩ := descendOpen hy hx hw hg hd ha hn hl h₂ (fun E h => (heq E h).2)
    d c hd' hc'
  have := Directed.epi_modification c
  have := Directed.epi_modification d
  have : IsIso i := ⟨j,by rw [← cancel_epi c.f,← Category.assoc,hi,hj,Category.comp_id],
    by rw [← cancel_epi d.f,← Category.assoc,hj,hi,Category.comp_id]⟩
  refine ⟨openPart X V hv,V.ι,i ≫ T.ι,inferInstance,inferInstance,?_,V.range_ι,?_,?_,?_⟩
  · rw [← cancel_epi c.f]
    simp only [← Category.assoc,hc',hi,hd']
    rw [Category.assoc,Category.assoc,hc]
  · change Set.range (T.ι ∘ i) = _
    rw [Set.range_comp,Set.range_eq_univ.mpr i.surjective,Set.image_univ]
    exact T.range_ι
  · intro w x hx'
    let u : O.toScheme := ⟨w,show a.f w ∈ V from hx'.symm ▸ x.property⟩
    have hx'' : c.f u = x := V.ι.isOpenEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply,hc',Scheme.Hom.comp_apply]
      exact hx')
    rw [← hx'',← Scheme.Hom.comp_apply,← Category.assoc,hi,hd',Scheme.Hom.comp_apply]
    rfl
  · exact ⟨openPart W O how,O.ι,c.f,inferInstance,hc'.symm,
      by rw [← Category.assoc,hi,hd']⟩

end BCHM.BPF.Second
end
