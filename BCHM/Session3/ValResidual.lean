module

public import BCHM.Session3.ValOrder
public import BCHM.Session3.ValMultiplier
public import BCHM.Session3.ValPrime
public import BCHM.Session3.ValGeometry
public import BCHM.Session3.ValOperators
public import BCHM.Session3.ValEtale
import BCHM.Session1.Restriction
import StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSpecialization
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import BCHM.Session3.GStepsCenter
import BCHM.Session3.ValValue
import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X : Variety k}

namespace Tube
variable {J : Prime X} {U : PrimeChart J}

variable [IsAlgClosed k] {p : ℕ} [CharP k p]

lemma regular_comparison (hp : p.Prime) (A : Tube U) (hx : Regular X) (x : U.S.S)
    (f : A.M.F) (r : U.S.F) (hr : r ≠ 0) (h : RestrictsFunction A.j f r)
    (hf : AtPoint A.M (A.j x) f) :
    ∃ (V : U.S.S.Opens) (C : ℝ), x ∈ V ∧
      ∀ y ∈ V, ∀ (w : A.M.F → ℝ) (d j : ℝ), Divisorial A.M w → Center A.M w (A.j y) →
        Discrepancy A.M w d → Value (w ∘ A.a) J.divisor j → j < d → C*(d-j) < j →
        w f = w (A.b r) := by
  let g := f - A.b r
  by_cases hg : g = 0
  · exact ⟨⊤,0,trivial,fun _ _ _ _ _ _ _ _ _ _ _ => congrArg _ (sub_eq_zero.mp hg)⟩
  have hz : RestrictsFunction A.j g 0 := by
    obtain ⟨u,hu,hu'⟩ := h
    obtain ⟨v,hv,hv'⟩ := A.restrict_b r
    exact ⟨u-v,by rw [map_sub,hu,hv],by rw [map_sub,hu',hv',sub_self]⟩
  have hreg : AtPoint A.M (A.j x) g := by
    obtain ⟨u,hu⟩ := hf
    have he := Session1.restrict_germ A.j x u
    rw [hu] at he
    have hv : AtPoint U.S (A.π (A.j x)) r := by
      rw [← Scheme.Hom.comp_apply,A.sectionMap]
      exact ⟨_,Session1.restrict_unique he h⟩
    obtain ⟨v,hv⟩ := hv
    exact ⟨u-A.π.stalkMap _ v,by rw [map_sub,hu,A.fb.stalk,hv]⟩
  obtain ⟨m,hm,hpow⟩ := A.regular_power hx x g hreg hz
  obtain ⟨V,hV,hV'⟩ := atPoint_open _ _ hpow
  obtain ⟨K,hK⟩ := canonicalExists U.S U.regular.normal
  have hs : SubPair K 0 := ⟨U.regular.normal,hK,U.regular.realCartier _⟩
  obtain ⟨C,hC,hC'⟩ := rational_order_bound hp K 0 hs (U.regular.klt_zero K hK) r hr
  refine ⟨A.j ⁻¹ᵁ V,(m:ℝ)*C,hV,fun y hy w d j hd hc hdisc hj hlt hsmall => ?_⟩
  have hw := hdisc.choose_spec.2.1.1
  have hw' : w (A.a U.t) = j := A.value_parameter hx hw hc hj
  have hlow : j ≤ (m:ℝ) * w g := by
    obtain ⟨u,hu⟩ := hV' _ hy
    have := hc.nonneg hw u
    rw [hu,div_eq_mul_inv,hw.2.2.1 _ _ (pow_ne_zero _ hg)
      (inv_ne_zero ((map_ne_zero A.a).mpr U.cuts.1)),hw.pow _ hg, hw.inverse, hw'] at this
    exact neg_le_neg_iff.mp (by linarith)
  obtain ⟨e,he,hdis⟩ := residualBound hp hx U A y w d j hd hc hdisc hj hlt
  have hres : w (A.b r) / (d-j) ≤ C :=
    (hC' _ _ (hdis.pair_zero hs)).trans (mul_le_of_le_one_right hC he)
  have hr' := (div_le_iff₀ (sub_pos.mpr hlt)).mp hres
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hlt' : w (A.b r) < w g := lt_of_mul_lt_mul_left (by
    rw [mul_assoc] at hsmall
    exact (mul_le_mul_of_nonneg_left hr' hm'.le).trans_lt (hsmall.trans_le hlow)) hm'.le
  have he := (hw.add_low ((map_ne_zero _).mpr hr) hg hlt').2
  rwa [show A.b r + g = f by unfold g;abel] at he

lemma comparison (hp : p.Prime) (A : Tube U) (hx : Regular X)
    (f : A.M.F) (r : U.S.F) (hf : f ≠ 0) (hr : r ≠ 0) (h : RestrictsFunction A.j f r) :
    ∃ C : ℝ, ∀ (w : A.M.F → ℝ) (d j : ℝ), Divisorial A.M w →
      (∃ x, Center A.M w (A.j x)) → Discrepancy A.M w d →
      Value (w ∘ A.a) J.divisor j → j < d → C*(d-j) < j → w f = w (A.b r) := by
  have hloc (x : U.S.S) : ∃ (V : U.S.S.Opens) (C : ℝ), x ∈ V ∧
      ∀ y ∈ V, ∀ (w : A.M.F → ℝ) (d j : ℝ), Divisorial A.M w → Center A.M w (A.j y) →
        Discrepancy A.M w d → Value (w ∘ A.a) J.divisor j → j < d → C*(d-j) < j →
        w f = w (A.b r) := by
    obtain ⟨g,b,hg,hb,hg',hfg,hb'⟩ := A.present_local x f r h
    obtain ⟨V,C,hV,he⟩ := A.regular_comparison hp hx x g b hb hb' hg'
    obtain ⟨W,D,hW,he'⟩ := A.regular_comparison hp hx x (f*g) (r*b)
      (mul_ne_zero hr hb) (Session1.restrict_mul h hb') hfg
    refine ⟨V ⊓ W,max C D,⟨hV,hW⟩,fun y hy w d j hd hc hdisc hj hlt hsmall => ?_⟩
    have h₁ := he y hy.1 w d j hd hc hdisc hj hlt
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hlt.le)).trans_lt hsmall)
    have h₂ := he' y hy.2 w d j hd hc hdisc hj hlt
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hlt.le)).trans_lt hsmall)
    have hw := hdisc.choose_spec.2.1.1
    rw [hw.2.2.1 _ _ hf hg,h₁,map_mul,hw.2.2.1 _ _ ((map_ne_zero _).mpr hr)
      ((map_ne_zero _).mpr hb)] at h₂
    exact add_right_cancel h₂
  choose V C hV hC using hloc
  have := U.S.compact
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set U.S.S))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hV x⟩)
  obtain ⟨B,hB⟩ := (s.finite_toSet.image C).bddAbove
  refine ⟨B,?_⟩
  rintro w d j hd ⟨x,hx⟩ hdisc hj hlt hsmall
  obtain ⟨z,hz,hz'⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact hC z x hz' w d j hd hx hdisc hj hlt
    ((mul_le_mul_of_nonneg_right (hB ⟨z,hz,rfl⟩) (sub_nonneg.mpr hlt.le)).trans_lt hsmall)

end Tube
end BCHM.Graphs
end
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] [alg : IsAlgClosed k] {X : Variety k} {J : Prime X}
  {p : ℕ} [ch : CharP k p]

include alg ch in
-- @supports val:res-A
-- @proof val:lead | 7309 | hard
/-- Once the prime order dominates the transverse discrepancy, a fixed
function has exactly the order of its initial term on the étale chart. -/
theorem leadingOrder (hp : p.Prime) (hx : Regular X) (U : PrimeChart J) (A : Tube U)
    (f : X.F) (r : U.S.F) (hr : Leading U f r) :
    ∃ C : ℝ, ∀ (w : A.M.F → ℝ) (d j : ℝ), Divisorial A.M w →
      (∃ x, Center A.M w (A.j x)) → Discrepancy A.M w d →
      Value (w ∘ A.a) J.divisor j → j < d → C*(d-j) < j →
      w (A.a f) = (ord J f : ℝ)*j + w (A.b r) := by
  let F := f * U.t ^ (-ord J f)
  have hF : F ≠ 0 := mul_ne_zero hr.1 (zpow_ne_zero _ U.cuts.1)
  have h : RestrictsFunction A.j (A.a F) r := by
    apply A.fa.restrict
    rw [A.lifts]
    exact hr.2.2
  obtain ⟨C,hC⟩ := A.comparison hp hx _ _ ((map_ne_zero _).mpr hF) hr.2.1 h
  refine ⟨C,fun w d j hw hc hd hv hlt hsmall => ?_⟩
  have he := hC w d j hw hc hd hv hlt hsmall
  obtain ⟨x,hc⟩ := hc
  have hwt := hd.choose_spec.2.1.1
  unfold F at he
  rw [map_mul,map_zpow₀,hwt.2.2.1 _ _ ((map_ne_zero _).mpr hr.1)
    (zpow_ne_zero _ ((map_ne_zero _).mpr U.cuts.1)), hwt.zpow _
      ((map_ne_zero _).mpr U.cuts.1),A.value_parameter hx hwt hc hv,Int.cast_neg] at he
  linarith

end BCHM.Graphs
end
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k} {J : Prime X} {U : PrimeChart J}

lemma localTubeOn [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : Regular X) (hj : SmoothPrime J) (x : X.S) (h : x ∈ J.locus)
    (V : X.S.Opens) (hxV : x ∈ V) :
    ∃ U : PrimeChart J, x ∈ Set.range U.i ∧ U.V ≤ V ∧ Nonempty (Tube U) := by
  obtain ⟨U,⟨y,rfl⟩,⟨A⟩⟩ := localTube hp hx hj x h
  obtain ⟨_,⟨S,hs,rfl⟩,hy,hS⟩ := U.S.S.isBasis_affineOpens.exists_subset_of_mem_open
    (show y ∈ U.i ⁻¹ᵁ V from hxV) (U.i ⁻¹ᵁ V).isOpen
  have : Nonempty S := ⟨⟨y,hy⟩⟩
  have := U.immersion
  obtain ⟨B,hB,hS'⟩ := U.i.isEmbedding.isInducing.isOpen_iff.mp S.isOpen
  let W : X.S.Opens := ⟨B,hB⟩
  let W' := U.V ⊓ V ⊓ W
  have he (z) : U.i z ∈ W' ↔ z ∈ S := by
    have hW : U.i z ∈ W ↔ z ∈ S := Set.ext_iff.mp hS' z
    have him : U.i z ∈ J.locus ∩ (U.V : Set X.S) := by rw [← U.image]; exact Set.mem_range_self _
    exact ⟨fun h => hW.mp h.2,fun hz => ⟨⟨him.2,hS hz⟩,hW.mpr hz⟩⟩
  obtain ⟨U',hU',hT⟩ := A.restrict S hs W' (inf_le_left.trans inf_le_left) he
  refine ⟨U',?_,?_,hT⟩
  · rw [U'.image,hU']
    exact ⟨h,(he y).mpr hy⟩
  · rw [hU']
    exact inf_le_left.trans inf_le_right

end BCHM.Graphs
end
end

/-! Extraction and linear profile inequalities on a common affine chart. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X : Variety k} {J : Prime X} {U : PrimeChart J}
  {Θ : Divisor X} {w : X.F → ℝ} {ξ : U.S.S}

lemma Recorded.value {P : Profile X} (hp : Recorded U Θ P)
    (h : Weight X w) (hc : Center X w (U.i ξ)) : Value w Θ (evaluate P w) := by
  let g := fun f : X.F => if f = 0 then (1 : X.F) else f
  have hg (f) : g f ≠ 0 := by unfold g; split <;> simp_all
  have hv : U.i ξ ∈ U.V :=
    (show U.i ξ ∈ J.locus ∩ (U.V : Set X.S) by rw [← U.image]; exact Set.mem_range_self _).2
  have he : evaluate P w = ∑ i : P.support, P i.val * w (g i.val) := by
    rw [Finset.sum_coe_sort P.support (fun i => P i * w (g i))]
    unfold evaluate Finsupp.sum
    refine Finset.sum_congr rfl (fun f _ => ?_)
    by_cases hf : f = 0 <;> simp [hf,g,h.1,h.one]
  rw [he]
  apply Value.of_finite hc U.V hv (fun i : P.support => P i.val)
    (fun i => g i.val) (fun i => hg _)
  intro Q hQ
  rw [← hp Q hQ,Finset.sum_coe_sort P.support (fun i => P i * (ord Q (g i) : ℝ))]
  unfold evaluate Finsupp.sum
  refine Finset.sum_congr rfl (fun f _ => ?_)
  by_cases hf : f = 0 <;> simp [hf,g,ord]


lemma continuous_profile (U : PrimeChart J) (P : Profile X) :
    Continuous (fun μ => evaluate P (residual U μ)) := by
  unfold evaluate Finsupp.sum
  exact continuous_finsetSum _ fun f _ => continuous_const.mul (continuous_residual U f)

lemma eventual_profile {C : Set X.F} (D : ResidualData J Θ C) (hX : Regular X)
    (σ : ℕ → ℕ) (v : ℕ → U.S.F → ℝ) (j : ℕ → ℝ)
    (hJ : ∀ n, Value (D.sequence (σ n)) J.divisor (j n))
    (he : ∀ f : X.F, f ≠ 0 → ∀ᶠ n in atTop,
      ∃ i, Value (D.sequence (σ n)) J.divisor i ∧
        D.sequence (σ n) f = (ord J f : ℝ)*i + D.L (σ n)*residual U (v n) f)
    (P : Profile X) :
    ∀ᶠ n in atTop, evaluate P (D.sequence (σ n)) =
      j n * evaluate P (fun f => (ord J f : ℝ)) + D.L (σ n) * evaluate P (residual U (v n)) := by
  have h : ∀ᶠ n in atTop, ∀ f ∈ P.support,
      D.sequence (σ n) f = (ord J f : ℝ)*j n + D.L (σ n)*residual U (v n) f := by
    refine (eventually_all_finset _).mpr (fun f _ => ?_)
    by_cases hf : f = 0
    · refine Eventually.of_forall (fun i => ?_)
      obtain ⟨_,_,_,hd,_⟩ := D.scores (σ i)
      simp [hf,hd.choose_spec.2.1.1.1,ord,residual,Leading]
    filter_upwards [he f hf] with i hi
    obtain ⟨z,hz,he'⟩ := hi
    rw [(D.divisorial _).value_unique hX.normal hz (hJ _)] at he'
    exact he'
  filter_upwards [h] with i hi
  unfold evaluate Finsupp.sum
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun f hf => ?_)
  dsimp only
  rw [hi f hf]
  ring

variable {p : ℕ} [IsAlgClosed k] [CharP k p]
lemma recordedTube (hp : p.Prime) (hx : Regular X) (J : Prime X)
    (hj : SmoothPrime J) (Θ : Divisor X) (C : Set X.F) (D : ResidualData J Θ C) :
    ∃ (U : PrimeChart J) (P : Profile X) (_ : Tube U) (σ : ℕ → ℕ) (x : ℕ → U.S.S),
      Recorded U Θ P ∧ StrictMono σ ∧ ∀ i, Center X (D.sequence (σ i)) (U.i (x i)) := by
  have he (n : ℕ) : ∃ x, Center X (D.sequence n) x := by
    obtain ⟨_,_,_,hd,_⟩ := D.scores n
    exact hd.choose_spec.2.1.2
  choose x hx' using he
  have hmem : ∀ᶠ n in atTop, x n ∈ J.locus := by
    filter_upwards [D.divergent 0] with n hn
    obtain ⟨j,hj,hj'⟩ := hn
    obtain ⟨_,_,_,hd,_⟩ := D.scores n
    exact hj.center_mem hd.choose_spec.1.1 (D.divisorial n) (by simpa using hj') (hx' n)
  have := X.compact
  obtain ⟨y,hy,hcl⟩ := (show IsCompact J.locus from isClosed_closure.isCompact).exists_mapClusterPt
    (u := x) (f := atTop) (tendsto_principal.mpr hmem)
  have hr := hx.realCartier Θ
  obtain ⟨V,n,c,f,hyV,hf,he⟩ := hr.localData y
  obtain ⟨U,hyU,hUV,⟨A⟩⟩ := localTubeOn hp hx hj y hy V hyV
  let P : Profile X := ∑ i, Finsupp.single (f i) (c i)
  have hP : Recorded U Θ P := by
    intro Q hQ
    unfold evaluate P
    rw [he Q (hUV hQ), Finsupp.sum_finsetSum _ _ _ (fun a => zero_mul _) (fun _ u v => add_mul u v _)]
    exact Finset.sum_congr rfl (fun i _ => Finsupp.sum_single_index (zero_mul _))
  rw [U.image] at hyU
  have hv : ∃ᶠ n in atTop, x n ∈ U.V := hcl.frequently (U.V.isOpen.mem_nhds hyU.2)
  obtain ⟨σ,hσ,hσ'⟩ := extraction_of_frequently_atTop (hv.and_eventually hmem)
  choose z hz using fun n => (show x (σ n) ∈ Set.range U.i by
    rw [U.image]; exact ⟨(hσ' n).2,(hσ' n).1⟩)
  exact ⟨U,P,A,σ,z,hP,hσ,fun i => by rw [hz]; exact hx' _⟩

lemma recordedSequence (hp : p.Prime) (hx : Regular X) (J : Prime X)
    (hj : SmoothPrime J) (Θ : Divisor X) (C : Set X.F) (D : ResidualData J Θ C) :
    ∃ (U : PrimeChart J) (P : Profile X) (σ : ℕ → ℕ) (μ : ℕ → U.S.F → ℝ),
      Recorded U Θ P ∧ (∀ n, ∃ x, Center X (D.sequence (σ n)) (U.i x)) ∧
      StrictMono σ ∧ (∀ n, ∃ d ≤ 1, Discrepancy U.S (μ n) d) ∧
      ∀ f : X.F, f ≠ 0 → ∃ r : U.S.F, Leading U f r ∧
        ∀ᶠ n in atTop, ∃ j, Value (D.sequence (σ n)) J.divisor j ∧
          D.sequence (σ n) f = (ord J f : ℝ)*j + D.L (σ n)*μ n r := by
  classical
  obtain ⟨U,P,A,σ,x,hP,hσ,hx'⟩ := recordedTube hp hx J hj Θ C D
  choose d t j hscore using fun n => D.scores (σ n)
  have hd (i : ℕ) := (hscore i).1
  have hj' (i : ℕ) := (hscore i).2.2.1
  have hl (i : ℕ) := (hscore i).2.2.2.2
  have hlt (i : ℕ) : j i < d i := sub_pos.mp ((hl i) ▸ D.transverse (σ i))
  choose w hw hc he hd' using fun i =>
    liftTube hp hx U A (x i) _ _ (D.divisorial (σ i)) (hx' i) (hd i)
  have hv (i : ℕ) : Value (w i ∘ A.a) J.divisor (j i) := (he i).symm ▸ hj' i
  refine ⟨U,P,σ,fun n g => w n (A.b g) / (d n - j n),hP,fun n => ⟨_,hx' n⟩,hσ,?_,?_⟩
  · intro n
    exact residualBound hp hx U A (x n) (w n) (d n) (j n)
      (hw n) (hc n) (hd' n) (hv n) (hlt n)
  intro f hf
  obtain ⟨E,_⟩ := adaptedExpansion hp hx hj U (x 0)
  have hr := (E.terms _ hf).2
  obtain ⟨M,hM⟩ := leadingOrder hp hx U A _ _ hr
  refine ⟨_,hr,?_⟩
  filter_upwards [hσ.tendsto_atTop.eventually (D.divergent M)] with n hn
  obtain ⟨j',hjv,hjl⟩ := hn
  have hn' := (D.divisorial (σ n)).value_unique (hd n).choose_spec.1.1 hjv (hj' n)
  rw [hn',hl] at hjl
  have hv' := hM (w n) (d n) (j n) (hw n) ⟨x n,hc n⟩ (hd' n) (hv n) (hlt n) hjl
  have hff : w n (A.a f) = D.sequence (σ n) f := congrFun (he n) f
  refine ⟨j n,hj' n,?_⟩
  rw [hl, mul_div_cancel₀ _ (sub_pos.mpr (hlt n)).ne', ← hff]
  exact hv'


lemma tubeSequence (hp : p.Prime) (hx : Regular X) (J : Prime X)
    (hj : SmoothPrime J) (Θ : Divisor X) (C : Set X.F) (D : ResidualData J Θ C) :
    ∃ (U : PrimeChart J) (σ : ℕ → ℕ) (μ : ℕ → U.S.F → ℝ),
      StrictMono σ ∧ (∀ n, ∃ d ≤ 1, Discrepancy U.S (μ n) d) ∧
      ∀ f : X.F, f ≠ 0 → ∃ r : U.S.F, Leading U f r ∧
        ∀ᶠ n in atTop, ∃ j, Value (D.sequence (σ n)) J.divisor j ∧
          D.sequence (σ n) f = (ord J f : ℝ)*j + D.L (σ n)*μ n r := by
  obtain ⟨U,_,σ,μ,_,_,hσ,hd,he⟩ := recordedSequence hp hx J hj Θ C D
  exact ⟨U,σ,μ,hσ,hd,he⟩

lemma profile_of_compact (hp : p.Prime) (hx : Regular X) (hj : SmoothPrime J)
    {Θ : Divisor X} {C : Set X.F} (D : ResidualData J Θ C)
    (hcompact : ∀ U : PrimeChart J, IsCompact {μ | ∃ d ≤ 1, Discrepancy U.S μ d}) :
    ∃ (U : PrimeChart J) (P : Profile X) (μ : U.S.F → ℝ) (d : ℝ),
      Recorded U Θ P ∧ ResidualLimit D U μ ∧ Discrepancy U.S μ d ∧ d ≤ 1 ∧
      (∃ r, μ r ≠ 0) ∧ ∀ i, 1 - evaluate P (residual U μ) ≤ evaluate (D.rows i) (residual U μ) := by
  obtain ⟨U,P,σ,v,hP,hc,hσ,hd,he⟩ := recordedSequence hp hx J hj Θ C D
  obtain ⟨μ,⟨d,hd',hdisc⟩,hcl⟩ := (hcompact U).exists_mapClusterPt
    (u := v) (f := atTop) (tendsto_principal.mpr <| Eventually.of_forall hd)
  have he' (f : X.F) (hf : f ≠ 0) : ∀ᶠ n in atTop,
      ∃ i, Value (D.sequence (σ n)) J.divisor i ∧
        D.sequence (σ n) f = (ord J f : ℝ)*i + D.L (σ n)*residual U (v n) f := by
    obtain ⟨r,hr,hr'⟩ := he f hf
    simp_rw [hr.residual_eq]
    exact hr'
  have hlim : ResidualLimit D U μ := ⟨σ,v,hσ,hd,he',mapClusterPt_def.mp hcl⟩
  choose a t j hs using fun n => D.scores (σ n)
  have hJ (i) := (hs i).2.2.1
  have hJ' : J.val ∈ U.V := by
    let y := genericPoint U.S.S
    have h : U.i y ∈ J.locus ∩ (U.V : Set X.S) := by rw [← U.image]; exact Set.mem_range_self _
    exact (specializes_iff_mem_closure.mpr h.1).mem_open U.V.isOpen h.2
  have hprofile : ∀ i, 1-evaluate P (residual U μ) ≤ evaluate (D.rows i) (residual U μ) := by
    intro i
    apply (isClosed_le (continuous_const.sub (continuous_profile U P))
      (continuous_profile U _)).mem_of_mapClusterPt hcl
    filter_upwards [eventual_profile D hx σ v j hJ he' P,
      eventual_profile D hx σ v j hJ he' (D.rows i)] with n hP' hr
    change 1-evaluate P (residual U (v n)) ≤ evaluate (D.rows i) (residual U (v n))
    obtain ⟨x,hx'⟩ := hc n
    obtain ⟨ha,ht,_,hQ,hL⟩ := hs n
    have ht' := (D.divisorial _).value_unique hx.normal ht
      (hP.value ha.choose_spec.2.1.1 hx')
    have hnorm : evaluate (D.rows i) (fun f => (ord J f : ℝ)) = 1-Θ J := by
      have h := D.normalized i
      unfold evaluate primeWeight Finsupp.sum at h
      simp only [← mul_div_assoc, ← Finset.sum_div] at h
      exact (div_eq_one_iff_eq D.positive.ne').mp h
    rw [hP J hJ'] at hP'
    rw [hnorm] at hr
    apply le_of_mul_le_mul_left _ (D.transverse (σ n))
    linarith only [D.upper (σ n) i,ht',hQ,hL,hr,hP']
  refine ⟨U,P,μ,d,hP,hlim,hdisc,hd',?_,hprofile⟩
  by_contra! hz
  have hzero : residual U μ = 0 := by
    funext f
    by_cases hf : f = 0
    · simp [hf,residual,Leading]
    obtain ⟨r,hr,_⟩ := he f hf
    exact (hr.residual_eq _).trans (hz r)
  have := hprofile 0
  simp [hzero,evaluate] at this
  linarith

end BCHM.Graphs
end
end

/-! Iterating the coefficient relation of a single Frobenius projection. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k} {J : Prime X} {U : PrimeChart J}
  {ξ : U.S.S} {p : ℕ}

open HahnSeries in
private lemma coeff_pow_char {K : Type*} [Field K] [CharP K p] (hp : p.Prime)
    (x : LaurentSeries K) (j b : ℤ) (hb : -(p : ℤ) < b) (hb' : b < p) :
    (x ^ p).coeff (p*j + b) = if b = 0 then x.coeff j ^ p else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (LaurentSeries K) p := CharP.of_ringHom_of_ne_zero
    (C : K →+* LaurentSeries K) p hp.ne_zero
  have hp' : (0:ℤ) < p := by exact_mod_cast hp.pos
  suffices ∀ (d : ℕ) (y : LaurentSeries K), (∀ i : ℤ, i < j+1-d → y.coeff i = 0) →
      (y ^ p).coeff (p*j + b) = if b = 0 then y.coeff j ^ p else 0 by
    refine this (j+1-x.order).toNat x (fun i hi => ?_)
    by_contra hn
    have := order_le_of_coeff_ne_zero hn
    omega
  intro d
  induction d with
  | zero =>
    intro y hy
    have hz : y.coeff j = 0 := hy j (by omega)
    simp only [hz,zero_pow hp.ne_zero,ite_self]
    by_contra hn
    have hn' := order_le_of_coeff_ne_zero hn
    rw [order_pow,nsmul_eq_mul] at hn'
    have hle : y.order < j+1 :=
      lt_of_mul_lt_mul_left (by rw [mul_add,mul_one];exact hn'.trans_lt (add_lt_add_right hb' _))
        hp'.le
    have he := coeff_order_eq_zero.mp (hy y.order (by omega))
    simp [he,zero_pow hp.ne_zero] at hn
  | succ d ih =>
    intro y hy
    let m := j-(d:ℤ)
    let z := y - single m (y.coeff m)
    have hz (i : ℤ) (hi : i < j+1-d) : z.coeff i = 0 := by
      unfold z
      rw [coeff_sub]
      by_cases h : i = m
      · rw [h,coeff_single_same,sub_self]
      rw [coeff_single_of_ne h,sub_zero]
      exact hy i (by unfold m at h; omega)
    have he : y ^ p = z ^ p + single m (y.coeff m) ^ p := by
      rw [← add_pow_char]
      simp [z]
    rw [he,coeff_add,ih _ hz,single_pow,nsmul_eq_mul,coeff_single]
    rcases d with _|d
    · simp [z,m,coeff_sub,zero_pow hp.ne_zero]
    have hlt : m+1 ≤ j := by unfold m;omega
    have hne : (p:ℤ)*j+b ≠ (p:ℤ)*m := by
      have hle := mul_le_mul_of_nonneg_left hlt hp'.le
      rw [mul_add,mul_one] at hle
      omega
    rw [ite_eq_right hne,add_zero]
    simp [z,coeff_sub,coeff_single_of_ne (show j ≠ m by omega)]

private lemma projections_from_basis {ι : Type} [Fintype ι] (n : ℕ)
    (e : ι ≃ Fin (p^n)) (b : ι → X.F)
    (hb : ∀ f : X.F, ∃! c : ι → X.F, f = ∑ i, b i * (c i)^p) :
    ∃ B : Projections X p n, ∀ f : X.F, f = ∑ i, b i * (B.coord (e i) f)^p := by
  choose c hc using fun f => (hb f).exists
  refine ⟨⟨fun i => b (e.symm i),fun i f => c f (e.symm i),?_,?_⟩,?_⟩
  · intro f
    exact (hc f).trans (e.symm.sum_comp (fun i => b i * (c f i)^p)).symm
  · intro f z h i
    have hz : f = ∑ i, b i * (z (e i))^p := by
      rw [h,← e.sum_comp (fun i => b (e.symm i) * (z i)^p)]
      simp
    simpa using congrFun ((hb f).unique (hc f) hz) (e.symm i)
  · intro f
    simpa using hc f

private lemma Expansion.coeff_projection [CharP k p] (hp : p.Prime) (A : Expansion U ξ)
    (r : ℕ) (y : Fin r → X.F) (z : Fin r → U.S.F)
    (hz : ∀ i, ∀ j : ℤ, (A.e (y i)).coeff j = if j = 0 then z i else 0)
    (f : X.F) (c : Fin p × (Fin r → Fin p) → X.F)
    (he : f = ∑ i, U.t^i.1.val * (∏ j, (y j)^(i.2 j).val) * c i ^ p)
    (i : Fin p) (j : ℤ) :
    (A.e f).coeff (p*j + i.val) = ∑ a : Fin r → Fin p, (∏ l, (z l)^(a l).val) *
      ((A.e (c (i,a))).coeff j)^p := by
  let := U.S.scalars
  have : CharP U.S.F p := CharP.of_ringHom_of_ne_zero (algebraMap k U.S.F) p hp.ne_zero
  have ht : A.e U.t = HahnSeries.single (1:ℤ) (1 : U.S.F) := by
    ext t
    rw [HahnSeries.coeff_single,A.parameter]
    by_cases h : t = 1 <;> simp [h]
  have hy (l) : A.e (y l) = HahnSeries.C (z l) := by
    ext t
    rw [HahnSeries.C_apply,HahnSeries.coeff_single,hz]
    by_cases h : t = 0 <;> simp [h]
  rw [he,map_sum,HahnSeries.coeff_sum,Fintype.sum_prod_type]
  have h (m : Fin p) (a : Fin r → Fin p) :
      (A.e (U.t^m.val * (∏ l, (y l)^(a l).val) * c (m,a) ^ p)).coeff (p*j+i.val) =
        if i = m then (∏ l, (z l)^(a l).val) * ((A.e (c (m,a))).coeff j)^p else 0 := by
    simp only [map_mul,map_pow,map_prod,ht,hy]
    simp only [← map_pow HahnSeries.C,← map_prod HahnSeries.C]
    rw [HahnSeries.C_apply,HahnSeries.single_pow,nsmul_eq_mul,mul_one,one_pow,
      HahnSeries.single_mul_single,add_zero,one_mul,HahnSeries.coeff_single_mul,add_sub_assoc,
      coeff_pow_char hp _ _ _ (by omega) (by omega)]
    by_cases hi : i = m
    · simp [hi]
    simp [hi, show (i.val:ℤ)-m.val ≠ 0 by omega]
  simp only [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by simp


lemma decay_of_adapted [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hw : IsNormal W.S) (haff : IsAffine W.S) (a : Modification X W) (D : Prime W)
    (A : Expansion U ξ) (ha : Adapted A p)
    (μ : U.S.F → ℝ) (hv : Weight U.S μ) (hc : Center U.S μ ξ)
    (hn : ∀ f ∈ Complement a D, 0 ≤ ord J f) (hi : InitialBound U μ (Complement a D)) :
    Decay A μ (Complement a D) := by
  obtain ⟨r,y,z,hz,hz',hY⟩ := ha
  let e := Fintype.equivFinOfCardEq (α := Fin p × (Fin r → Fin p))
    (show Fintype.card (Fin p × (Fin r → Fin p)) = p^(r+1) by simp [pow_succ',Fintype.card_fun])
  obtain ⟨B,hB⟩ := projections_from_basis (X := X) (p := p) (r+1) e
    (fun i => U.t^i.1.val * (∏ l, y l ^ (i.2 l).val)) hY
  obtain ⟨d,hd,_,hd'⟩ := clearingProjection hp hw haff a D B
  let F := fun (f : X.F) (i : Fin p) (a : Fin r → Fin p) => B.coord (e (i,a)) f
  let Z := fun a : Fin r → Fin p => ∏ l, z l ^ (a l).val
  have hcoeff (f : X.F) (i : Fin p) (j : ℤ) :
      (A.e f).coeff (p*j+i.val) = ∑ a, Z a * ((A.e (F f i a)).coeff j)^p :=
    A.coeff_projection hp r y z (fun i => (hz i).2) f (fun i => B.coord (e i) f) (hB _) i j
  have hZ (a : Fin r → Fin p) (h : Z a ≠ 0) : 0 ≤ μ (Z a) := by
    have h' := Finset.prod_ne_zero_iff.mp h
    unfold Z
    rw [hv.prod _ _ h']
    refine Finset.sum_nonneg (fun i hi => ?_)
    by_cases hh : (a i).val = 0
    · simp [hh,hv.one]
    have hzi : z i ≠ 0 := fun he => h' i hi (by rw [he, zero_pow hh])
    rw [hv.pow _ hzi]
    obtain ⟨t,ht⟩ := (hz i).1
    rw [← ht]
    exact mul_nonneg (Nat.cast_nonneg _) (hc t (fun he => hzi (by rw [← ht,he,map_zero]))).1
  let ok := fun f : X.F => ∀ j : ℤ, j < 0 → (A.e f).coeff j = 0
  have hcomp (f : X.F) (hf : f ∈ Complement a D) : ok f := by
    intro j hj
    by_cases h : f = 0
    · simp [h]
    exact (A.terms _ h).1 j (hj.trans_le (hn _ hf))
  have hpr (f) (hf : ok f) (i : Fin p) (a : Fin r → Fin p) : ok (F f i a) := by
    intro j hj
    have hneg : (p:ℤ)*j+i.val < 0 := by
      have h := mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) (Int.natCast_nonneg p)
      rw [mul_neg_one] at h
      omega
    have hsum := (hf _ hneg).symm.trans (hcoeff f i j)
    have he : (fun a => (A.e (F f i a)).coeff j) = fun _ => (0 : U.S.F) :=
      (hz' 0).unique hsum (by simp [zero_pow hp.ne_zero])
    exact congrFun he a
  let stable := fun f : X.F => ∀ digits : List (Fin (p^(r+1))),
    d^2 * digits.foldl (fun z i => B.coord i z) f ∈ Complement a D
  have hst (f) (hf : stable f) (i : Fin p) (a : Fin r → Fin p) : stable (F f i a) :=
    fun digits => hf (e (i,a) :: digits)
  obtain ⟨C,_,hC⟩ := hi
  let δ := d^2
  have hδ : δ ≠ 0 := pow_ne_zero _ hd
  let M := |C*(ord J δ : ℝ) + μ (A.e δ).leadingCoeff|
  have hM : 0 ≤ M := abs_nonneg _
  have base (f) (hf : stable f) (ht : ok f) (hne : (A.e f).coeff 0 ≠ 0) :
      -M ≤ μ ((A.e f).coeff 0) := by
    have hf0 : f ≠ 0 := fun he => hne (by simp [he])
    have ho : ord J f = 0 := by
      rw [← A.order_eq hf0]
      exact le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hne)
        (le_of_not_gt (fun h => (map_ne_zero A.e).mpr hf0
          (HahnSeries.coeff_order_eq_zero.mp (ht _ h))))
    have h := hC (δ * f) (hf []) _ (A.terms _ (mul_ne_zero hδ hf0)).2
    have hprod : ord J (δ * f) = ord J δ + ord J f := Scheme.ord_mul hδ hf0
    rw [← A.coeff_eq (A.terms _ (mul_ne_zero hδ hf0)).2,map_mul,HahnSeries.leadingCoeff_mul,
      hv.2.2.1 _ _ (HahnSeries.leadingCoeff_ne_zero.mpr ((map_ne_zero A.e).mpr hδ))
        (HahnSeries.leadingCoeff_ne_zero.mpr ((map_ne_zero A.e).mpr hf0)),hprod,
      HahnSeries.leadingCoeff_eq (x := A.e f), A.order_eq hf0,ho,add_zero] at h
    have hle : C*(ord J δ : ℝ) + μ (A.e δ).leadingCoeff ≤ M := le_abs_self _
    linarith only [hle,h]
  have bound (n : ℕ) : ∀ f, stable f → ok f → ∀ j : ℕ, j < p^n →
      (A.e f).coeff j ≠ 0 → -M*(p:ℝ)^n ≤ μ ((A.e f).coeff j) := by
    induction n with
    | zero =>
      intro f hs ht j hj
      rw [pow_zero] at hj
      have hj0 : j = 0 := by omega
      simpa [hj0] using base f hs ht
    | succ n ih =>
      intro f hs ht j hj hne
      let i : Fin p := ⟨j%p,Nat.mod_lt j hp.pos⟩
      have hsum := hcoeff f i ((j/p:ℕ):ℤ)
      have he : (p:ℤ)*((j/p:ℕ):ℤ)+i.val = j := by
        exact_mod_cast (Nat.add_comm _ _).trans (Nat.mod_add_div j p)
      rw [he] at hsum
      rw [hsum] at hne ⊢
      obtain ⟨a,_,ha,hlo⟩ := hv.term_of_sum _ _ hne
      have hz0 := left_ne_zero_of_mul ha
      have ha0 : (A.e (F f i a)).coeff ((j/p:ℕ):ℤ) ≠ 0 :=
        fun h => right_ne_zero_of_mul ha (by rw [h,zero_pow hp.ne_zero])
      rw [hv.2.2.1 _ _ hz0 (right_ne_zero_of_mul ha),hv.pow _ ha0] at hlo
      have hj' : j/p < p^n := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [← pow_succ])
      have hl := ih _ (hst _ hs i a) (hpr _ ht i a) _ hj' ha0
      refine le_trans ?_ hlo
      rw [pow_succ,← mul_assoc,mul_comm _ (p:ℝ)]
      exact le_add_of_nonneg_of_le (hZ a hz0) (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  refine ⟨M*p,mul_nonneg hM (Nat.cast_nonneg _),?_⟩
  intro f hf u hu hne
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hu.le
  have hj : j ≠ 0 := by omega
  have hl := bound _ f (hd' _ hf) (hcomp f hf) _ (Nat.lt_pow_succ_log_self hp.one_lt j) hne
  have hm : (p:ℝ)^Nat.log p j ≤ j := by exact_mod_cast Nat.pow_log_le_self p hj
  rw [pow_succ] at hl
  push_cast
  linarith only [hl,mul_le_mul_of_nonneg_left hm (mul_nonneg hM (Nat.cast_nonneg p))]

end BCHM.Graphs
end
end

/-! Frobenius coefficients commute with taking the corresponding Laurent
coefficient, after lifting the transverse coordinates to finite precision. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X : Variety k} {J : Prime X} {U : PrimeChart J}
  {ξ : U.S.S} {n p : ℕ}

namespace Expansion
variable {A : Expansion U ξ} {N : ℤ}

lemma coefficient_zero (A : Expansion U ξ) (hx : Regular X)
    (a : X.S.presheaf.stalk (U.i ξ)) :
    (A.e (germ X _ a)).coeff 0 = germ U.S ξ (U.i.stalkMap ξ a) := by
  by_cases ha : a = 0
  · simp [ha]
  have hn := Scheme.algebraMap_functionField_ne_zero ha
  have ht := A.terms _ hn
  have hp := PrimeChart.nonneg (U := U) (ξ := ξ) a
  rcases hp.eq_or_lt with h|h
  · have hr := ht.2.2.2
    rw [← h,neg_zero,zpow_zero,mul_one] at hr
    exact Session1.restrict_unique hr (Session1.restrict_germ U.i ξ a)
  · rw [ht.1 _ h, (prime_stalk_zero_iff U.i hx U.generic_image ξ _ ha).mpr h, map_zero]

lemma order_nonneg (A : Expansion U ξ) (a : X.S.presheaf.stalk (U.i ξ)) :
    0 ≤ (A.e (germ X _ a)).order := by
  by_cases ha : a = 0
  · simp [ha]
  rw [A.order_eq (Scheme.algebraMap_functionField_ne_zero ha)]
  exact PrimeChart.nonneg a

def ConstantTo (A : Expansion U ξ) (N : ℤ)
    (f : X.S.presheaf.stalk (U.i ξ)) (z : U.S.F) : Prop :=
  ∀ (g : X.S.presheaf.stalk (U.i ξ)) (i : ℤ), i ≤ N →
    (A.e (germ X _ (f*g))).coeff i = z * (A.e (germ X _ g)).coeff i

lemma lift_constant (A : Expansion U ξ) (hx : Regular X) (N : ℤ) (hn : 0 ≤ N)
    (z : U.S.S.presheaf.stalk ξ) :
    ∃ y : X.S.presheaf.stalk (U.i ξ), U.i.stalkMap ξ y = z ∧
      A.ConstantTo N y (germ U.S ξ z) := by
  let b := fun i : Fin (N.toNat+1) => if i.val = 0 then z else 0
  obtain ⟨y,hy⟩ := A.jets _ b
  have h0 := hy 0
  simp only [b,Fin.val_zero,↓reduceIte,Nat.cast_zero,A.coefficient_zero hx] at h0
  let e := A.e (germ X _ y) - HahnSeries.C (germ U.S ξ z)
  have he : ∀ i ≤ N, e.coeff i = 0 := by
    intro i hi
    unfold e
    rw [HahnSeries.coeff_sub,HahnSeries.C_apply,HahnSeries.coeff_single,sub_eq_zero]
    by_cases hi' : i < 0
    · rw [if_neg hi'.ne,HahnSeries.coeff_eq_zero_of_lt_order (hi'.trans_le (A.order_nonneg y))]
    obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi')
    have h := hy ⟨m,by omega⟩
    simpa [b,apply_ite] using h
  refine ⟨y,IsFractionRing.injective _ _ h0,fun g i hi => ?_⟩
  let c := A.e (germ X _ g)
  have hz : (e*c).coeff i = 0 := by
    by_cases he0 : e = 0
    · simp [he0]
    by_cases hc0 : c = 0
    · simp [hc0]
    have ho : N < e.order := lt_of_not_ge fun h =>
      he0 (HahnSeries.coeff_order_eq_zero.mp (he _ h))
    exact HahnSeries.coeff_eq_zero_of_lt_order (by
      rw [HahnSeries.order_mul he0 hc0]
      exact (hi.trans_lt ho).trans_le (le_add_of_nonneg_right (A.order_nonneg g)))
  unfold e c at hz
  rw [sub_mul,HahnSeries.coeff_sub,sub_eq_zero,HahnSeries.C_apply,
    HahnSeries.coeff_single_zero_mul] at hz
  rw [map_mul,map_mul,hz]

namespace ConstantTo
variable {a b : X.S.presheaf.stalk (U.i ξ)} {c d : U.S.F}

lemma one (A : Expansion U ξ) (N : ℤ) : A.ConstantTo N 1 1 := fun g i _ => by simp
lemma mul (ha : A.ConstantTo N a c) (hb : A.ConstantTo N b d) :
    A.ConstantTo N (a*b) (c*d) := by
  intro g i hi
  rw [mul_assoc,ha _ _ hi,hb _ _ hi,mul_assoc]
lemma pow (ha : A.ConstantTo N a c) (m : ℕ) : A.ConstantTo N (a^m) (c^m) := by
  induction m with
  | zero => rw [pow_zero,pow_zero];exact one _ _
  | succ m ih => rw [pow_succ,pow_succ];exact ih.mul ha
lemma prod {ι : Type*} (t : Finset ι)
    (f : ι → X.S.presheaf.stalk (U.i ξ)) (g : ι → U.S.F)
    (h : ∀ i, A.ConstantTo N (f i) (g i)) :
    A.ConstantTo N (∏ i ∈ t, f i) (∏ i ∈ t, g i) := by
  induction t using Finset.induction_on with
  | empty => simpa using one A N
  | @insert a s ha ih => rw [Finset.prod_insert ha,Finset.prod_insert ha];exact (h a).mul ih

end ConstantTo

variable [IsAlgClosed k] [CharP k p]
  {R : Operator X (n+1) p} {S : Operator U.S n p}

lemma projection_lift (hp : p.Prime) (hx : Regular X) (A : Expansion U ξ)
    (Q : TopProjection S ξ) (R : Operator X (n+1) p) (N : ℤ) (hN : 0 ≤ N) :
    ∃ P : TopProjection R (U.i ξ),
      germ X _ (P.z 0) = U.t ∧ ∀ i,
        A.ConstantTo N (P.z i.succ) (germ U.S ξ (Q.z i)) := by
  let r := (U.i.stalkMap ξ).hom
  let L := X.S.presheaf.stalk (U.i ξ)
  let := X.stalkScalars (U.i ξ)
  have : Fact p.Prime := ⟨hp⟩
  have : CharP L p := CharP.of_ringHom_of_ne_zero (algebraMap k L) p hp.ne_zero
  have := finite_powers hp hx (U.i ξ)
  have := U.immersion
  have hs : Function.Surjective r := U.i.stalkMap_surjective _
  have hmem : U.i ξ ∈ U.V := ((Set.ext_iff.mp U.image _).mp ⟨ξ,rfl⟩).2
  obtain ⟨t,ht⟩ := Session1.germ_of_order_nonneg hx.normal hmem U.t (by
    intro Q hQ
    have hz := U.cuts.2 Q hQ
    have : (0:ℝ) ≤ J.divisor Q := by simp [Prime.divisor,Finsupp.single_apply];split <;> norm_num
    exact_mod_cast (this.trans_eq hz))
  have hk : RingHom.ker r = Ideal.span {t} := prime_stalk_kernel U.i hx U.generic_image ξ t
    (by rw [show germ X _ t = U.t from ht]; exact ⟨_,hmem,U.cuts⟩)
  have hm : t ∈ maximalIdeal L := by
    have hz : r t = 0 := by
      rw [← RingHom.mem_ker,hk]
      exact Ideal.subset_span rfl
    exact fun hu => (hu.map r).ne_zero hz
  choose y hy hy' using fun i => A.lift_constant hx N hN (Q.z i)
  have h := power_lift r hs t hm hk y (show BB.PowerCoordinates (r ∘ y) p by
    rw [show r ∘ y = Q.z from funext hy]; exact Q.hz)
  obtain ⟨P,hP⟩ := TopProjection.of_coordinates hp hx R (U.i ξ) _ h
  exact ⟨P,by rw [hP,Fin.cons_zero];exact ht,fun i => by rw [hP,Fin.cons_succ];exact hy' i⟩

set_option maxHeartbeats 600000 in
lemma projection_coeff (hp : p.Prime) (A : Expansion U ξ) (Q : TopProjection S ξ)
    (P : TopProjection R (U.i ξ)) (h₀ : germ X _ (P.z 0) = U.t)
    (hy : ∀ i, A.ConstantTo N (P.z i.succ) (germ U.S ξ (Q.z i)))
    (j : Fin p) (hj : j.val+1 = p) (m : ℤ) (hm : p*m+(j.val:ℤ) ≤ N)
    (f : X.S.presheaf.stalk (U.i ξ)) :
    Q.op ((A.e (germ X _ f)).coeff (p*m+j.val)) = (A.e (P.op (germ X _ f))).coeff m := by
  let := U.S.scalars
  have : CharP U.S.F p := CharP.of_ringHom_of_ne_zero (algebraMap k U.S.F) p hp.ne_zero
  have ht : A.e U.t = HahnSeries.single (1:ℤ) (1 : U.S.F) := by
    ext t
    rw [HahnSeries.coeff_single,A.parameter]
    by_cases h : t = 1 <;> simp [h]
  obtain ⟨b,hb⟩ := P.hz f
  let c i := germ X _ (b i)
  have he : germ X _ f = ∑ i, c i ^ p * ∏ l, germ X _ (P.z l) ^ (i l).val := by
    rw [hb];simp [c]
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Fin p)
  let d := fun i : Fin n → Fin p => (A.e (c (Fin.cons j i))).coeff m
  have he' : d (fun _ => j) = (A.e (P.op (germ X _ f))).coeff m := by
    rw [P.op_apply j hj _ c he]
    have hj' : Fin.cons j (fun _ : Fin n => j) = fun _ : Fin (n+1) => j := by
      funext i
      induction i using Fin.cases <;> simp
    simp only [d,hj']
  rw [← he']
  apply Q.op_apply j hj _ d
  rw [hb,map_sum,map_sum,HahnSeries.coeff_sum,← Equiv.sum_comp e,Fintype.sum_prod_type]
  have step (l : Fin p) (i : Fin n → Fin p) :
      (A.e (germ X _ (b (e (l,i)) ^ p *
        ∏ a, P.z a ^ (e (l,i) a).val))).coeff (p*m+j.val) =
      if j = l then d i ^ p * ∏ a, germ U.S ξ (Q.z a) ^ (i a).val else 0 := by
    let v := ∏ a, P.z a.succ ^ (i a).val
    have hv : A.ConstantTo N v (∏ a, germ U.S ξ (Q.z a) ^ (i a).val) :=
      ConstantTo.prod _ _ _ (fun a => (hy a).pow _)
    let u := b (e (l,i)) ^ p
    have hs : (b (e (l,i)) ^ p * ∏ a, P.z a ^ (e (l,i) a).val) = P.z 0 ^ l.val * (v*u) := by
      rw [Fin.prod_univ_succ]
      simp only [e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,v,u]
      ring
    rw [hs,map_mul,map_pow,h₀,map_mul,map_pow,ht,HahnSeries.single_pow,nsmul_eq_mul,mul_one,
      one_pow,HahnSeries.coeff_single_mul,one_mul,hv u _ (by omega)]
    unfold u
    rw [map_pow,map_pow,add_sub_assoc,coeff_pow_char hp _ _ _ (by omega) (by omega)]
    by_cases h : j = l
    · subst l
      rw [sub_self,ite_eq_left rfl,ite_eq_left rfl]
      exact mul_comm _ _
    rw [ite_eq_right h,ite_eq_right (show (j.val:ℤ)-l.val ≠ 0 by omega),mul_zero]
  simp only [step]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by simp

end Expansion
end BCHM.Graphs
end
end

/-! A weighted series valuation with rationally scaled divisorial residual
order has discrepancy equal to the weighted sum. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Graphs.Measures
variable {k : Type u} [Field k] {X : Variety k} {J : Prime X} {U : PrimeChart J}
  {ξ : U.S.S} {n p : ℕ} {A : Expansion U ξ}
  {w : X.F → ℝ} {μ : U.S.F → ℝ} {s d e : ℝ}

lemma discrete (q r : ℚ) (hw : Measures A μ q w)
    (hμ : ∀ f : U.S.F, ∃ z : ℤ, μ f = r * (z:ℝ)) : Discrete w := by
  let t := q*r
  let a := (t.den : ℝ)⁻¹
  have ht : (0:ℝ) < t.den := by exact_mod_cast t.den_pos
  have he : ∀ f : X.S.presheaf.stalk (U.i ξ), f ≠ 0 →
      ∃ z : ℤ, w (germ X _ f) = a * z := by
    intro f hf
    obtain ⟨i,hi,h⟩ := (hw.2 f hf).1
    obtain ⟨z,hz⟩ := hμ ((A.e (germ X _ f)).coeff i)
    refine ⟨(t.den:ℤ)*i+t.num*z,?_⟩
    rw [h,hz,← mul_assoc,← Rat.cast_mul,show q*r = t from rfl,Rat.cast_def]
    unfold a
    push_cast
    field_simp
  refine ⟨a,inv_pos.mpr ht,fun f => ?_⟩
  by_cases hf : f = 0
  · exact ⟨0,by simp [hf,hw.1.1]⟩
  obtain ⟨u,v,hu,hv,huv⟩ := germ_fraction (U.i ξ) f hf
  obtain ⟨m,hm⟩ := he u hu
  obtain ⟨l,hl⟩ := he v hv
  have h := congrArg w huv
  rw [hw.1.2.2.1 _ _ hf (Scheme.algebraMap_functionField_ne_zero hv),hl,hm] at h
  exact ⟨m-l,by rw [Int.cast_sub,mul_sub];linarith⟩

lemma precise_lift (hs : 0 < s) (hv : Weight U.S μ) (hc : Center U.S μ ξ)
    (hw : Measures A μ s w) (g : U.S.S.presheaf.stalk ξ) (hg : g ≠ 0) (m : ℕ) :
    ∃ f : X.S.presheaf.stalk (U.i ξ), f ≠ 0 ∧
      (A.e (germ X _ f)).coeff m = germ U.S ξ g ∧
      w (germ X _ f) = m + s*μ (germ U.S ξ g) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((m:ℝ)+s*μ (germ U.S ξ g))
  have hm : m < N := by
    exact_mod_cast (lt_of_le_of_lt (le_add_of_nonneg_right
      (mul_nonneg hs.le (hc g hg).1)) hN)
  let b := fun i : Fin N => if i.val = m then g else 0
  obtain ⟨f,hf⟩ := A.jets N b
  have he : (A.e (germ X _ f)).coeff m = germ U.S ξ g := by simpa [b] using hf ⟨m,hm⟩
  have hn := he.trans_ne (Scheme.algebraMap_functionField_ne_zero hg)
  have hf' : f ≠ 0 := by rintro rfl; simp at hn
  refine ⟨f,hf',he,?_⟩
  obtain ⟨i,hi,he'⟩ := (hw.2 f hf').1
  have hle : w (germ X _ f) ≤ (m:ℝ)+s*μ (germ U.S ξ g) :=
    (hw.2 f hf').2 ⟨m,hn,by rw [he,Int.cast_natCast]⟩
  have h0 := (A.order_nonneg f).trans (HahnSeries.order_le_of_coeff_ne_zero hi)
  obtain ⟨l,rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [Int.cast_natCast] at he'
  have hl : l < N := by
    have hp := mul_nonneg hs.le (A.coeff_nonneg hv hc f l)
    exact_mod_cast (show (l:ℝ) < N by linarith)
  have hl' : l = m := by
    by_contra h
    exact hi (by simpa [b,h] using hf ⟨l,hl⟩)
  rwa [hl',he] at he'

variable [IsAlgClosed k] [CharP k p] {R : Operator X (n+1) p} {S : Operator U.S n p}

lemma series_upper (hp : p.Prime) (hx : Regular X) (hs : 0 < s)
    (hμ : Divisorial U.S μ) (hc : Center U.S μ ξ) (hd : Discrepancy U.S μ d)
    (hw : Measures A μ s w) (hc' : Center X w (U.i ξ))
    (Q : TopProjection S ξ) (R : Operator X (n+1) p) :
    ∃ e ≤ 1+s*d, Discrepancy X w e := by
  let j : Fin p := ⟨p-1,by have := hp.pos;omega⟩
  have hj : j.val+1 = p := Nat.sub_add_cancel hp.pos
  obtain ⟨P,_⟩ := A.projection_lift hp hx Q R 0 le_rfl
  refine P.discrepancy hp hx hw.1 hc' ?_
  intro g hg
  obtain ⟨m,hm,he⟩ := (hw.2 g hg).1
  have hm' := (A.order_nonneg g).trans (HahnSeries.order_le_of_coeff_ne_zero hm)
  let N : ℤ := p*m+j.val
  obtain ⟨P,hP,hP'⟩ := A.projection_lift hp hx Q R N (by unfold N;positivity)
  refine ⟨P,fun f hf hfg => ?_⟩
  have ht := A.projection_coeff hp Q P hP hP' j hj m le_rfl f
  rw [hfg] at ht
  have hQ := ht.trans_ne hm
  have hb := Q.upper hp U.regular hμ hc hd _ hQ
  rw [ht] at hb
  have hn : (A.e (germ X _ f)).coeff N ≠ 0 := fun e =>
    hQ (by change Q.op ((A.e (germ X _ f)).coeff N) = 0;rw [e,Q.op_zero])
  have hle := (hw.2 f hf).2
    (show (N:ℝ) + s*μ ((A.e (germ X _ f)).coeff N) ∈ _ from ⟨N,hn,rfl⟩)
  have heN : (N:ℝ) = p*(m:ℝ)+((p:ℝ)-1) := by
    unfold N
    push_cast
    rw [show j.val = p-1 from rfl,Nat.cast_sub hp.pos,Nat.cast_one]
  rw [heN] at hle
  rw [he]
  unfold N at hle
  linarith only [hle,mul_le_mul_of_nonneg_left hb hs.le]

lemma series_lower (hp : p.Prime) (hx : Regular X) (hs : 0 < s)
    (hc : Center U.S μ ξ) (hd : Discrepancy U.S μ d)
    (hw : Measures A μ s w) (hc' : Center X w (U.i ξ))
    (hdiv : Divisorial X w) (he : Discrepancy X w e)
    (Q : TopProjection S ξ) (R : Operator X (n+1) p) : 1+s*d ≤ e := by
  let j : Fin p := ⟨p-1,by have := hp.pos;omega⟩
  have hj : j.val+1 = p := Nat.sub_add_cancel hp.pos
  have hsub : SubPair S.K.K 0 :=
    ⟨U.regular.normal,⟨n,S.K.dim,S.K.ω,S.K.nz,S.K.coeff⟩, U.regular.realCartier _⟩
  have hu : d ≤ (e-1)/s := by
    apply (hd.pair_zero hsub).2.2.2
    intro b h
    have hv := hd.choose_spec.2.1.1
    obtain ⟨g,hg,hQ,hb⟩ := Q.saturate hp U.regular hv hc h
    obtain ⟨f,hf,hfg,hval⟩ := hw.precise_lift hs hv hc g hg j.val
    obtain ⟨P,hP,hP'⟩ := A.projection_lift hp hx Q R j.val (by positivity)
    have ht := A.projection_coeff hp Q P hP hP' j hj 0 (by simp) f
    rw [mul_zero,zero_add,hfg] at ht
    have hz := ht.symm.trans_ne hQ
    have hp' : P.op (germ X _ f) ≠ 0 := fun e => hz (by rw [e,map_zero];rfl)
    have hbound := P.upper hp hx hdiv hc' he _ hp'
    obtain ⟨y,hy⟩ := P.op_regular hp f
    have hy' : y ≠ 0 := fun h => hp' (hy.symm.trans (by rw [h,map_zero]))
    have hle : w (P.op (germ X _ f)) ≤ s*μ (Q.op (germ U.S ξ g)) := by
      rw [← hy] at ht hz ⊢
      exact (hw.2 y hy').2 ⟨0,hz,by rw [← ht,Int.cast_zero,zero_add]⟩
    rw [show j.val = p-1 from rfl,Nat.cast_sub hp.pos,Nat.cast_one] at hval
    rw [le_div_iff₀ hs]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < p-1 from sub_pos.mpr (by exact_mod_cast hp.one_lt))
    linarith only [hval,hbound,mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg p),
      mul_le_mul_of_nonneg_left hb hs.le]
  linarith [(le_div_iff₀ hs).mp hu]

end BCHM.Graphs.Measures
end
end
