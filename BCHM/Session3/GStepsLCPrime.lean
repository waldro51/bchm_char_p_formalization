module

public import BCHM.Session3.GStepsDifferentials
public import BCHM.Session3.GStepsRatios
import BCHM.Session3.GStepsLate
import StacksFrontier.RingTheory.RegularLocalRing.RegularParameterFactorization
import Mathlib.Tactic.Linarith

/-! Rationally valued places of zero discrepancy are divisorial.
We factor all entries of a local differential frame as powers of a single
rational function times units on a higher model. Its logarithmic derivative
costs at most one parameter. Thus the centre upstairs has codimension one. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical nonZeroDivisors
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y : Variety k} {v : X.F → ℝ} {n p : ℕ}
attribute [local instance] Variety.scalars

lemma CrossingChart.positive_parameters {x : X.S} {A : Divisor X}
    (C : CrossingChart X A x) (hx : Regular X) (hc : Center X v x) (i : Fin C.n) :
    0 < C.parameters v i := by
  let S := X.S.presheaf.stalk x
  haveI := hx x
  let xs := List.ofFn C.t
  have hgen : Ideal.ofList xs = IsLocalRing.maximalIdeal S := by
    unfold Ideal.ofList
    rw [← C.span]
    congr 1
    ext z
    simp [xs,List.mem_ofFn]
  have hlen : xs.length = (IsLocalRing.maximalIdeal S).spanFinrank := by
    rw [List.length_ofFn]
    exact_mod_cast C.dim.symm.trans (IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).symm
  have hp : _root_.Prime (C.t i) :=
    IsRegularLocalRing.prime_of_mem_of_ofList_eq_maximalIdeal hgen hlen
      (List.mem_ofFn.mpr ⟨i, rfl⟩)
  exact (hc _ hp.ne_zero).2.mpr hp.not_isUnit

private lemma nonzero_coheight {x : X.S} (hv : Weight X v) (hc : Center X v x)
    (ht : ∃ f, v f ≠ 0) : Order.coheight x ≠ 0 := by
  intro h
  have he : x = genericPoint X.S :=
    ((genericPoint_specializes x).antisymm (Order.coheight_eq_zero.mp h
      (show x ≤ genericPoint X.S from genericPoint_specializes x))).eq.symm
  subst x
  obtain ⟨g,hg⟩ := ht
  have hu (z : X.S.presheaf.stalk (genericPoint X.S)) :
      v (germ X _ z) = 0 := by
    by_cases hz : z = 0
    · rw [hz,map_zero,hv.1]
    exact le_antisymm (le_of_not_gt fun h => (hc z hz).2.mp h (isUnit_iff_ne_zero.mpr hz))
      (hc z hz).1
  have hid : germ X (genericPoint X.S) g = g := by
    change X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S)) g = g
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  exact hg ((congrArg v hid).symm.trans (hu g))

/-- The order of the change of frame is computed by one discrepancy test. -/
private lemma frame_test [PerfectField k] {K : Divisor X} {L : Divisor Y}
    {d : ℝ} (hd : PairDiscrepancy K 0 v d) (a : Modification Y X)
    (hy : Regular Y) (hL : IsCanonical L) (hk : PushesTo a L K)
    {x : X.S} (hx : Center X v x) {f : X.F} (hf : LocalEquation K x f⁻¹)
    {y : Y.S} {A : Divisor Y} (C : CrossingChart Y A y)
    (hc : Center Y (v ∘ a.pull.symm) y) {l : Y.F} (hl : LocalEquation L y l⁻¹) :
    -(v (a.pull.symm l)) - -(v f) + ∑ i, C.parameters (v ∘ a.pull.symm) i ≤ d := by
  have hv := hd.2.1.1
  have hv' := hv.pull a
  obtain ⟨V,hV,hf,hf'⟩ := hf
  obtain ⟨U,hU,hl,hl'⟩ := hl
  have ht : Value v (K+0) (-(v f)) :=
    ⟨x,V,1,fun _ => 1,fun _ => f⁻¹,hx,hV,fun _ => hf,
      fun P hP => by simpa using hf' P hP, by simp [hv.inverse]⟩
  have ht' : Value (v ∘ a.pull.symm) L (-(v (a.pull.symm l))) :=
    ⟨y,U,1,fun _ => 1,fun _ => l⁻¹,hc,hU,fun _ => hl,
      fun P hP => by simpa using hl' P hP, by simp [hv.inverse]⟩
  obtain ⟨M,hM,_⟩ := pullbackExists hd.1.1 hy.normal a _ hd.1.2.2
  have hdiff := ht'.sub hv' (ht.pull hv hd.1.1 a hM)
  exact hd.2.2.1 (show Test K 0 v _ from
    ⟨Y,hy,a,L,M,hL,hk,hM,y,C.n,C.t,_,hc,C.dim,C.span,hdiff,rfl⟩)

set_option maxHeartbeats 800000 in
private lemma lower_weight [PerfectField k] (hn : topologicalKrullDim Y.S = n)
    {y : Y.S} {A : Divisor Y} (C : CrossingChart Y A y) (hy : Regular Y)
    {w : Y.F → ℝ} (hw : Weight Y w) (hc : Center Y w y)
    (i : Fin C.n) (hm : ∀ j, C.parameters w j ≤ C.parameters w i)
    {t : Y.F} (ht : Principal A t)
    (r : Fin n → Y.S.presheaf.stalk y) (a : Fin n → ℤ)
    (g : Fin n → Y.F) (hg : ∀ j, g j = germ Y y (r j) * t ^ a j)
    (hg' : ∀ j, w (g j) = (a j : ℝ) * w t)
    (ν : ⋀[Y.F]^n (KaehlerDifferential k Y.F)) (hν : ν ≠ 0)
    (f : Y.F) (hf : f ≠ 0)
    (he : exteriorPower.ιMulti Y.F n (fun j => D k Y.F (g j)) = f • ν)
    (L : Divisor Y) (hL : ∀ P, ∃ m : ℤ, L P = (m:ℝ) ∧ IsLeast (frameOrders P ν) (-m)) :
    ∃ l, LocalEquation L y l⁻¹ ∧ (∑ j, w (g j)) + w l ≤ w f + C.parameters w i := by
  let R := Y.S.presheaf.stalk y
  let := Y.stalkScalars y
  have : IsScalarTower k R Y.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (Y.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top y) _).symm
  obtain ⟨s,_,_,hs⟩ := Y.parameters y hn C.t C.dim C.span
  let ω := exteriorPower.ιMulti Y.F n (fun j => D k Y.F (germ Y y (s j)))
  have hω : ω ≠ 0 := generator_nonzero s hs (Y.topLine n hn)
  obtain ⟨l,hl⟩ := exists_smul_eq_of_finrank_eq_one (Y.topLine n hn) hν ω
  have hl0 : l ≠ 0 := fun e => hω (by rw [← hl,e,zero_smul])
  refine ⟨l,canonicalParameterEquation hy.normal y s hs ν hν hL hl0 hl.symm,?_⟩
  let b : hw.ring := ⟨germ Y y (C.t i),hc.nonneg hw _⟩
  have hb : b.val ≠ 0 := fun he => (C.positive_parameters hy hc i).ne
    ((congrArg w he).trans hw.1).symm
  have hdet := C.log_integral hy.normal ht hw hc b hb hm
  have hR (z : R) : ∃ u : hw.ring, algebraMap hw.ring Y.F u = algebraMap R Y.F z :=
    ⟨⟨germ Y y z,hc.nonneg hw z⟩,rfl⟩
  have : IsLocalization (⊥ : Submonoid R) R := IsLocalization.self bot_le
  obtain ⟨c,hc'⟩ := determinant_one_log r t ht.1 a b hb hR ω
    (fun u => generator_integral (⊥ : Submonoid R) s hs u) hdet
  simp_rw [hg] at he
  change b.val • exteriorPower.ιMulti Y.F n (fun j => D k Y.F (germ Y y (r j) * t ^ a j)) =
    ((∏ j, t ^ a j) * c.val) • ω at hc'
  rw [he,← hl,smul_smul,smul_smul] at hc'
  have hsc := smul_left_injective Y.F hν hc'
  change b.val * f = ((∏ j, t ^ a j) * c.val) * l at hsc
  have hne := mul_ne_zero hb hf
  rw [hsc] at hne
  have hne' := left_ne_zero_of_mul hne
  have hh := congrArg w hsc
  rw [hw.2.2.1 _ _ hb hf,hw.2.2.1 _ _ hne' hl0,hw.2.2.1 _ _ (left_ne_zero_of_mul hne')
    (right_ne_zero_of_mul hne'),hw.prod _ _ (fun j _ => zpow_ne_zero _ ht.1)] at hh
  have hh' : ∑ j, w (t ^ a j) = ∑ j, w (g j) := by
    simp_rw [hw.zpow t ht.1,hg']
  rw [hh'] at hh
  change _ ≤ w f + w b.val
  linarith [show 0 ≤ w c.val from c.property]

set_option maxHeartbeats 1400000 in
theorem lc_rational_divisorial [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hx : Regular X) (K B : Divisor X) (hs : ∀ x, SNCAt B x) (hl : SubLC K B)
    (hu : PairDiscrepancy K B v 0) (hnt : ∃ f, v f ≠ 0)
    (hr : ∀ f, ∃ r : ℚ, v f = r) : Divisorial X v := by
  have hv := hu.2.1.1
  obtain ⟨x,hc⟩ := hu.2.1.2
  obtain ⟨r,t,d,hr',ht,hD,hle⟩ := snc_value_le (hs x) hl.bound hv hc
  have hd : PairDiscrepancy K 0 v d := by
    have hgt : Value v (0-B) (-d) := by simpa using hD.boundary_smul (-1)
    simpa using hu.subtract hx hgt
  obtain ⟨n,hn,ω,hω,hK⟩ := hu.1.2.1
  let R := X.S.presheaf.stalk x
  let := X.stalkScalars x
  have : IsScalarTower k R X.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _).symm
  obtain ⟨s,j,hj,hgen⟩ := X.parameters x hn t hr' ht
  let g (i : Fin n) := germ X x (s i)
  let W := exteriorPower.ιMulti X.F n (fun i => D k X.F (g i))
  obtain ⟨f,hf⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn) hω W
  have hw : W ≠ 0 := generator_nonzero s hgen (X.topLine n hn)
  have hf0 : f ≠ 0 := fun e => hw (by rw [← hf,e,zero_smul])
  have hgl (i) : g i ≠ 0 := by
    intro he
    exact hw ((exteriorPower.ιMulti X.F n).toMultilinearMap.map_coord_zero i
      (by change D k X.F (g i) = 0; rw [he,map_zero]))
  have hdg : d ≤ ∑ i, v (g i) := by
    apply le_trans hle
    calc
      _ = ∑ i, v (g (j i)) := Finset.sum_congr rfl fun i _ => by simp only [g,hj]
      _ = ∑ i ∈ Finset.univ.image j, v (g i) := by
        rw [Finset.sum_image j.injective.injOn]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        hc.nonneg hv (s i)
  have heq := canonicalParameterEquation hx.normal x s hgen ω hω hK hf0 hf.symm
  obtain ⟨z,m,hz,hm⟩ := common_weight hv hr g hgl
  let q (i : Fin n) := g i / z ^ m i
  have hq (i) : v (q i) = 0 := by
    unfold q
    rw [div_eq_mul_inv,hv.2.2.1 _ _ (hgl i) (inv_ne_zero (zpow_ne_zero _ hz)),
      hv.inverse,hv.zpow _ hz,hm,add_neg_cancel]
  obtain ⟨Y,a,y,A,hy,hyc,hA,hsnc,hreg⟩ := resolve_units hp hx.normal hu.2.1
    (Finset.univ.image q) (by
      intro s hs
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
      exact hq i) z hz
  choose u hu' using fun i => hreg (q i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let w := v ∘ a.pull.symm
  have hw : Weight Y w := hv.pull a
  have hwg (i) : w (a.pull (g i)) = (m i:ℝ) * w (a.pull z) := by simp [w,hm]
  have hgu (i) : a.pull (g i) = germ Y y (u i) * a.pull z ^ m i := by
    rw [hu',← map_zpow₀,← map_mul,show q i * z^m i = g i from div_mul_cancel₀ _ (zpow_ne_zero _ hz)]
  obtain ⟨C⟩ := CrossingChart.of_snc hsnc
  have hco : Order.coheight y ≠ 0 := by
    obtain ⟨b,hb⟩ := hnt
    exact nonzero_coheight hw hyc ⟨a.pull b,by simpa [w] using hb⟩
  have hdim : Order.coheight y = C.n := by
    have h := C.dim
    rw [ringKrullDim_stalk_eq_coheight] at h
    exact_mod_cast h
  have hn' : 0 < C.n := Nat.pos_of_ne_zero (fun h => hco (by rw [hdim,h,Nat.cast_zero]))
  letI : Nonempty (Fin C.n) := ⟨⟨0,hn'⟩⟩
  obtain ⟨i,_,hmi⟩ := Finset.exists_max_image Finset.univ (C.parameters w) Finset.univ_nonempty
  obtain ⟨hny,ν,hν,hform,hcomp⟩ := a.liftFrame hx.normal hy.normal hn ω hω
  obtain ⟨L,hL⟩ := canonicalFromFrame hy.normal hny ν hν
  have hpush : PushesTo a L K := by
    intro P E he
    obtain ⟨b,hb,hb'⟩ := hL E
    obtain ⟨c,hc,hc'⟩ := hK P
    rw [hcomp E P he] at hb'
    rw [hb,hc,neg_inj.mp (hb'.unique hc')]
  obtain ⟨l,hl,hw'⟩ := lower_weight hny C hy hw hyc i (fun j => hmi j (Finset.mem_univ _))
    hA u m (fun j => a.pull (g j)) hgu hwg ν hν (a.pull f) ((map_ne_zero a.pull).mpr hf0)
    (hform g f hf.symm) L hL
  have htest := frame_test hd a hy ⟨n,hny,ν,hν,hL⟩ hpush hc heq C hyc hl
  have hsum : (∑ j, C.parameters w j) ≤ C.parameters w i := by
    have hw₁ (s : X.F) : w (a.pull s) = v s := by simp [w]
    simp only [hw₁] at hw'
    change -(w l) - -(v f) + ∑ j, C.parameters w j ≤ d at htest
    linarith
  have hall (j : Fin C.n) : j = i := by
    by_contra hne
    have he : C.parameters w i < ∑ j, C.parameters w j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact lt_add_of_pos_right _ (Finset.sum_pos (fun j _ => C.positive_parameters hy hyc j)
        ⟨j,Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩⟩)
    exact he.not_ge hsum
  have hone : Order.coheight y = 1 := by
    have ht : (Finset.univ : Finset (Fin C.n)) = {i} := by ext j; simp [hall j]
    have he : C.n = 1 := by simpa using congrArg Finset.card ht
    rw [hdim,he,Nat.cast_one]
  let P : Prime Y := ⟨y,hone⟩
  obtain ⟨b,hb,he⟩ := centered_proportional (J := P) (Θ := 0) hy.normal
    (by simp) hw hyc
  refine ⟨Y,hy.normal,a,P,b,hb,fun r => ?_⟩
  simpa [w,primeWeight] using he (a.pull r)

end BCHM.Graphs
end
