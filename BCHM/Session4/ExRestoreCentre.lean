module

public import BCHM.Session4.ExDltRestoration
import BCHM.Session3.ParameterForms
import BCHM.Session1.FrameRelations
import BCHM.Session4.ExSNC
import BCHM.Session4.Lower
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}
attribute [local instance] Variety.scalars

private theorem localCanonicalFrame (hx : IsNormal X.S) {K B : Divisor X} {x : X.S}
    (hK : IsCanonical K) (hB : SNCAt B x) : ∃ t, LocalEquation K x t := by
  obtain ⟨n,hn,ω,hω,hK⟩ := hK
  obtain ⟨_,r,t,hd,ht,_,_,_⟩ := hB
  let := X.stalkScalars x
  have : IsScalarTower k (X.S.presheaf.stalk x) X.F :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _).symm
  obtain ⟨s,j,hj,hs⟩ := X.parameters x hn t hd ht
  let g (i : Fin n) := algebraMap (X.S.presheaf.stalk x) X.F (s i)
  let w := exteriorPower.ιMulti X.F n (fun i => KaehlerDifferential.D k X.F (g i))
  obtain ⟨f,hf⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn) hω w
  have hw : w ≠ 0 := generator_nonzero s hs (X.topLine n hn)
  have hf0 : f ≠ 0 := fun hzero => hw (by rw [← hf,hzero,zero_smul])
  exact ⟨f⁻¹,canonicalParameterEquation hx x s hs ω hω hK hf0 hf.symm⟩

private theorem localReducedBoundaryFrame (B : Divisor X) {x : X.S} (hS : SNCAt B x)
    (hOff : x ∉ support (Fraction B)) : ∃ t, LocalEquation B x t := by
  let J := B.support.filter (fun P => x ∈ P.locus)
  let I := {P : Prime X // P ∈ J}
  obtain ⟨_,n,t,hd,ht,j,hj,hEq⟩ := hS
  have hFrame (P : I) : ∃ f, f ≠ 0 ∧ ∀ Q : Prime X, Q.val ⤳ x →
      P.val.divisor Q = (ord Q f : ℝ) := by
    have hp := Finset.mem_filter.mp P.property
    let P₀ : {Q : Prime X // B Q ≠ 0 ∧ x ∈ Q.locus} :=
      ⟨P.val,Finsupp.mem_support_iff.mp hp.1,hp.2⟩
    obtain ⟨V,hV,hF,hEq'⟩ := hEq P₀
    exact ⟨_,hF,fun Q hQ => hEq' Q (hQ.mem_open V.isOpen hV)⟩
  choose f hf he using hFrame
  refine ⟨∏ P : I, f P,equation_of_generization B x (Finset.prod_ne_zero_iff.mpr fun P _ => hf P) ?_⟩
  intro Q hQ
  have hQx := hQ.mem_closure
  have h₀ : ∀ i, (ord Q (f i) : ℝ) = i.val.divisor Q := fun i => (he i Q hQ).symm
  unfold ord
  rw [Scheme.ord_prod Q.val Finset.univ f (fun i _ => hf i),Int.cast_sum]
  change B Q = ∑ i : I, (ord Q (f i) : ℝ)
  simp_rw [h₀]
  by_cases hQB : B Q = 0
  · rw [hQB]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hNe : i.val ≠ Q := by
      intro heq
      exact (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp i.property).1) (heq.symm ▸ hQB)
    simp [Prime.divisor,hNe]
  · have hUnit : B Q = 1 := by
      by_contra hNe
      apply hOff
      refine Set.mem_iUnion₂.mpr ⟨Q,Finsupp.mem_support_iff.mpr ?_,hQx⟩
      rwa [Fraction,Finsupp.filter_apply,ite_eq_left hNe]
    let q : I := ⟨Q,Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hQB,hQx⟩⟩
    rw [hUnit,Finset.sum_eq_single q]
    · simp [q,Prime.divisor]
    · intro i _ hi
      have hNe : i.val ≠ Q := fun heq => hi (Subtype.ext heq)
      simp [Prime.divisor,hNe]
    · simp

/-- A discrepancy strictly between zero and one has centre disjoint from
every zero-discrepancy centre in the sense of specialization. -/
theorem fractionalDiscrepancyAvoidsZeroCentre {p : ℕ} [CharP k p] (hp : p.Prime)
    (hfac : QFactorial X) {K B : Divisor X} (h : Dlt K B)
    (a : Modification Y X) (hy : IsNormal Y.S) (E : Prime Y) {d : ℝ}
    (hd : LogDiscrepancy a K B E d) (hd₀ : 0 < d) (hd₁ : d < 1)
    {T : Variety k} (b : Modification T X) (ht : IsNormal T.S) (F : Prime T)
    (hzero : LogDiscrepancy b K B F 0) : ¬ (a.f E.val ⤳ b.f F.val) := by
  intro hSpec
  have hx := h.1.2.1.1
  have hOff := zeroPlaceOffFraction hp hfac h b ht F hzero
  have hOff' : a.f E.val ∉ support (Fraction B) := fun hh =>
    hOff (hSpec.mem_closed (supportClosed _) hh)
  obtain ⟨V,hV,hVzero⟩ := h.2
  have hs := hV _ (hSpec.mem_open V.isOpen (hVzero T ht b F hzero))
  obtain ⟨f,hf⟩ := localCanonicalFrame hx h.1.2.1.2.1 hs
  obtain ⟨g,hg⟩ := localReducedBoundaryFrame B hs hOff'
  obtain ⟨O,hO,hEq⟩ := Session1.frame_mul hf hg
  obtain ⟨L,hL,_,hD⟩ := hd
  have he := hD.unique (hEq.pullCoeff a E hO) hx
  obtain ⟨_,_,_,_,hOrd⟩ := hL
  obtain ⟨m,hm,_⟩ := hOrd E
  have he' : d = ((1+m-ord E (a.pull (f*g)) : ℤ) : ℝ) := by
    push_cast
    linarith only [he,hm]
  have hlow : (0 : ℤ) < 1+m-ord E (a.pull (f*g)) := by exact_mod_cast (he' ▸ hd₀)
  have hhigh : 1+m-ord E (a.pull (f*g)) < (1 : ℤ) := by exact_mod_cast (he' ▸ hd₁)
  omega

/-- A finite list of strict subunit discrepancies remains below one after
lowering a dlt boundary to a klt boundary. -/
theorem lowerDltForPlaces {p : ℕ} [CharP k p] (hp : p.Prime) (hfac : QFactorial X)
    {K B : Divisor X} (h : Dlt K B) (F : Finset (Place X))
    (hF : ∀ v ∈ F, Exceptional v.a v.E ∧ ∃ d, LogDiscrepancy v.a K B v.E d ∧ d < 1) :
    ∃ B', KltPair K B' ∧ ∀ v ∈ F, LowPlace K B' v := by
  have hx := h.1.2.1.1
  let I := {v : Place X // v ∈ F}
  have hLow (i : I) := (hF i.val i.property).2
  choose d hd hlt using hLow
  have hCoeff (i : I) : ∃ b, PullbackCoeff i.val.a B i.val.E b ∧ 0 ≤ b := by
    obtain ⟨G,hG,_,_⟩ := pullbackExists hx i.val.normal i.val.a B (realCartierOfFactorial hfac B)
    exact ⟨G i.val.E,hG i.val.E,(hG i.val.E).nonneg hx h.1.1⟩
  choose b hb hbn using hCoeff
  let f (i : I) := (1-d i)/(b i+1)
  let S : Finset ℝ := insert 1 (Finset.univ.image f)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  let z := S.min' hS
  have hz : 0 < z := (Finset.lt_min'_iff S hS).mpr fun t ht => by
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact one_pos
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact div_pos (sub_pos.mpr (hlt i)) (add_pos_of_nonneg_of_pos (hbn i) one_pos)
  let ε := z/2
  have hε : 0 < ε := half_pos hz
  have hε₁ : ε < 1 := (half_lt_self hz).trans_le (Finset.min'_le S 1 (Finset.mem_insert_self _ _))
  refine ⟨(1-ε) • B,shrinkDlt hp hfac h (sub_nonneg.mpr hε₁.le) (sub_lt_self _ hε),?_⟩
  intro v hv
  let i : I := ⟨v,hv⟩
  have hεf : ε < f i := (half_lt_self hz).trans_le <| Finset.min'_le S _ <|
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hm : ε*(b i+1) < 1-d i := (lt_div_iff₀ (add_pos_of_nonneg_of_pos (hbn i) one_pos)).mp hεf
  obtain ⟨L,hL,hLp,hc⟩ := hd i
  have hPull := hc.add_smul (hb i) (-ε)
  have he : K+B+(-ε) • B = K+(1-ε) • B := by rw [sub_smul,one_smul,neg_smul,add_assoc,← sub_eq_add_neg]
  rw [he,show 1+L v.E-d i+(-ε)*b i = 1+L v.E-(d i+ε*b i) by ring] at hPull
  exact ⟨(hF v hv).1,d i+ε*b i,⟨L,hL,hLp,hPull⟩,by linarith only [hm,hε]⟩


end BCHM.Session4
end
end
