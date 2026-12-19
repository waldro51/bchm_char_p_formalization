module
public import BCHM.Divisors
public import BCHM.Session2.DilutionDescent
public import BCHM.Session2.LocalOrders
import BCHM.Session1.ChartClearing
import BCHM.Session2.ResolutionGraph
import BCHM.Session4.FibreDimensions
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Small additions away from all zero-discrepancy centres. In particular
the contribution of a prime through the image of a branch is strictly
positive on that branch, and can be tested on the plt ambient pair. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Adjunction
open Comparison
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X} {p n : ℕ}

theorem perturbLc [IsAlgClosed k] [CharP k p] (hp : p.Prime) {K B : Divisor X}
    (h : LC K B) {A : Divisor X} (ha : RCartier A) (he : 0 ≤ A)
    (hz : ∀ (W : Variety k), IsNormal W.S → ∀ (a : Modification W X) (E : Prime W),
      LogDiscrepancy a K B E 0 → a.f E.val ∉ support A) :
    ∃ ε : ℝ, 0 < ε ∧ LC K (B+ε • A) := by
  obtain ⟨W,a,L,G,H,hw,hl,hk,hg,hh,hs⟩ := Session3.resolvePencil hp h.2.1 A ha
  obtain ⟨ε,hε,hbound⟩ := Session3.upperPerturbation G H
  have hsub : SubPair K (B + ε • A) :=
    ⟨h.2.1.1,h.2.1.2.1, by rw [← add_assoc]; exact Session1.realAdd h.2.1.2.2 (Session1.realSmul ha ε)⟩
  have hpull : PullsTo a (K+(B+ε • A)) (L+(G+ε • H)) := by
    simpa only [add_assoc] using pullbackLinear a _ _ _ _ hg hh ε
  have hr : Graphs.Regular W := fun x => (hs ε x).1
  have hG : SubPair L G := ⟨hw,hl,hr.realCartier _⟩
  have hG' : SubPair L (G+ε • H) := ⟨hw,hl,hr.realCartier _⟩
  have hb := ((Dilution.subLcCrepant a h.2.1 hG hk hg).mp h.2).bound
  refine ⟨ε,hε,add_nonneg h.1 (smul_nonneg hε.le he),
    (Dilution.subLcCrepant a hsub hG' hk hpull).mpr ((sncSubLC _ _ hG' (hs ε)).mpr ?_)⟩
  intro E
  change G E + ε * H E ≤ 1
  rcases (hb E).lt_or_eq with hlt | heq
  · exact (hbound E hlt).le
  have hd : LogDiscrepancy a K B E 0 := by
    refine ⟨L,hl,hk,?_⟩
    simpa [heq,add_comm] using hg E
  have hm := hz W hw a E hd
  have hlocal : LocalEquation A (a.f E.val) 1 := by
    refine equation_of_generization _ _ one_ne_zero fun Q hQ => ?_
    have hQ' : Q ∉ A.support := fun hQ' => hm (Set.mem_iUnion₂.mpr
      ⟨Q,hQ',specializes_iff_mem_closure.mp hQ⟩)
    simp [Finsupp.notMem_support_iff.mp hQ',ord]
  obtain ⟨V,hV,hv⟩ := hlocal
  have hzero : H E = 0 := by simpa [ord] using (hh E).unique (hv.pullCoeff a E hV) h.2.1.1
  simp [heq,hzero]

theorem pltPerturb [IsAlgClosed k] [CharP k p] (hp : p.Prime) {K : Divisor X}
    (h : Plt K P.divisor) (hf : QFactorial X)
    {A : Divisor X} (he : 0 ≤ A) (hz : A P = 0) :
    ∃ ε : ℝ, 0 < ε ∧ LC K (P.divisor+ε • A) := by
  refine perturbLc hp h.1 (realCartierOfFactorial hf _) he (fun W hw a E hd => ?_)
  have hc : Order.coheight (a.f E.val) = 1 := Classical.byContradiction fun hn =>
    (h.2 W hw a E hn 0 hd).false
  let Q : Prime X := ⟨a.f E.val,hc⟩
  obtain ⟨L,hl,hk,hp'⟩ := hd
  have hQ : P.divisor Q = 1 := by
    obtain ⟨V,r,c,t,hV,_,hD,hE⟩ := hp'
    have eq := hD Q hV
    have ho (i) := a.ord_pull h.1.2.1.1 hw E Q rfl (t i)
    simp only [ho,hk Q E rfl,Finsupp.add_apply] at hE eq
    linarith only [hE,eq]
  have hPQ : P = Q := by
    by_contra hn
    simp [Prime.divisor,hn] at hQ
  intro hm
  obtain ⟨R,hR,hr⟩ := Set.mem_iUnion₂.mp hm
  have heq : R = Q := by
    have hs : R.val ⤳ Q.val := specializes_iff_mem_closure.mpr hr
    by_contra hn
    have hlt := Order.coheight_add_one_le (show Q.val < R.val from
      lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hs,fun h' =>
        hn (Subtype.ext (hs.antisymm (Scheme.le_iff_specializes.mp h')).eq)⟩)
    rw [Q.property,R.property] at hlt
    norm_num at hlt
  exact Finsupp.mem_support_iff.mp hR (by rw [heq,← hPQ,hz])

theorem meetsRestriction (ν : Normalization P Y) (hx : IsNormal X.S)
    {A : Divisor X} {G : Divisor Y} (h : Restriction ν.ι A G) (he : 0 ≤ A) (Q : Prime Y) :
    0 ≤ G Q ∧ (0 < G Q ↔ ν.ι Q.val ∈ support A) := by
  have h0 : 0 ≤ G Q := by
    have hloc : Local A (ν.ι Q.val) 1 := .inr fun R _ => by simpa [ord] using he R
    simpa [ord] using restrictionOrder hx ν.ι Q 1 one_ne_zero hloc
      ⟨1,map_one _,map_one (ν.ι.stalkMap _).hom⟩ h
  obtain ⟨m,hm,_,_,hh⟩ := h
  obtain ⟨t,s,⟨V,hv,ht,ht'⟩,hs,hs',heq⟩ := hh Q
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have ho (R : Prime X) (hR : R.val ∈ V) : (m:ℝ)*A R = (ord R t : ℝ) := by
    simpa [nsmul_eq_mul] using ht' R hR
  refine ⟨h0,?_,?_⟩
  · intro hpos
    by_contra hn
    let W : X.S.Opens := ⟨(support A)ᶜ,(isClosed_biUnion_finset fun _ _ => isClosed_closure).isOpen_compl⟩
    have hw : ν.ι Q.val ∈ V ⊓ W := ⟨hv,hn⟩
    obtain ⟨u,hu,hu'⟩ := Session1.germ_unit_of_order_zero hx hw t ht (fun R hR => by
      have hz : A R = 0 := by
        by_contra hz
        exact hR.2 (Set.mem_iUnion₂.mpr ⟨R,Finsupp.mem_support_iff.mpr hz,subset_closure rfl⟩)
      exact_mod_cast (show (ord R t : ℝ) = 0 by rw [← ho R hR.1,hz,mul_zero]))
    have hr := Session1.restrict_germ ν.ι Q.val u
    rw [hu'] at hr
    have he' := restrictUnique hs hr
    have hl : (0 : ℝ) < ord Q s := heq ▸ mul_pos hm' hpos
    rw [he',ord,Scheme.ord_algebraMap_eq_zero_of_isUnit (hu.map (ν.ι.stalkMap Q.val).hom),
      Int.cast_zero] at hl
    exact lt_irrefl _ hl
  · intro hmQ
    obtain ⟨R,hR,hmR⟩ := Set.mem_iUnion₂.mp hmQ
    have hr : R.val ⤳ ν.ι Q.val := specializes_iff_mem_closure.mpr hmR
    have hpos : 0 < (ord R t : ℝ) := (ho R (hr.mem_open V.isOpen hv)) ▸
      mul_pos hm' (lt_of_le_of_ne (he R) (Finsupp.mem_support_iff.mp hR).symm)
    obtain ⟨u,hu⟩ := Session1.germ_of_order_nonneg hx hv t (fun T hT => by
      exact_mod_cast (show (0:ℝ) ≤ ord T t by rw [← ho T hT];exact mul_nonneg hm'.le (he T)))
    have hn : ¬ IsUnit u := by
      intro hi
      obtain ⟨v,hv'⟩ := isUnit_iff_exists_inv.mp hi
      have hu' : Graphs.germ X (ν.ι Q.val) v = t⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        rw [← hu,← map_mul,hv',map_one]
      have hm := (Modification.identity X).pull_germ_nonneg R hr v
      change (0:ℝ) ≤ ord R (Graphs.germ X (ν.ι Q.val) v) at hm
      rw [hu',ord,Scheme.ord_inv,Int.cast_neg] at hm
      exact hpos.not_ge (neg_nonneg.mp hm)
    have hr' := Session1.restrict_germ ν.ι Q.val u
    rw [hu] at hr'
    have he' := restrictUnique hs hr'
    have hn' : ν.ι.stalkMap Q.val u ≠ 0 := fun hz => hs' (by rw [he',hz,map_zero])
    have := primeStalkDVR ν.normal Q
    have ho' : 0 < ord Q s := by
      rw [he',ord]
      exact (Scheme.mem_maximalIdeal_iff_one_le_ord hn').mp
        (fun hi => hn ((isUnit_map_iff (ν.ι.stalkMap Q.val).hom _).mp hi))
    exact (mul_pos_iff_of_pos_left hm').mp (heq.trans_gt (by exact_mod_cast ho'))

theorem throughPoint (hx : IsNormal X.S) (P : Prime X) (x : X.S)
    (hp : P.val ⤳ x) (hne : x ≠ P.val) :
    ∃ R : Prime X, R ≠ P ∧ x ∈ R.locus := by
  obtain ⟨U,ha,hxU,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have hm : P.val ∉ closure ({x} : Set X.S) := fun h =>
    hne ((specializes_iff_mem_closure.mpr h).antisymm hp).eq
  obtain ⟨q,hq,hP⟩ := ha.exists_basicOpen_le (V := ⟨_,isClosed_closure.isOpen_compl⟩)
    ⟨P.val,hm⟩ (hp.mem_open U.isOpen hxU)
  have : Nonempty U := ⟨⟨x,hxU⟩⟩
  let t := X.S.germToFunctionField U q
  have ht : t ≠ 0 := by
    unfold t
    rw [← X.S.algebraMap_germ_eq_germToFunctionField (X.S.basicOpen_le q hP)]
    exact Scheme.algebraMap_functionField_ne_zero ((X.S.mem_basicOpen _ _ _).mp hP).ne_zero
  by_contra! hn
  have hlocal : LocalEquation 0 x t := by
    apply equation_of_generization _ _ ht
    intro R hR
    obtain rfl : R = P := Classical.byContradiction fun h => hn R h
      (specializes_iff_mem_closure.mp hR)
    unfold t
    rw [ord,← X.S.algebraMap_germ_eq_germToFunctionField (X.S.basicOpen_le q hP),
      Scheme.ord_algebraMap_eq_zero_of_isUnit ((X.S.mem_basicOpen _ _ _).mp hP)]
    simp
  obtain ⟨V,hV,_,he⟩ := hlocal
  obtain ⟨u,hu,hu'⟩ := Session1.germ_unit_of_order_zero hx hV t ht (fun R hR => by
    have hh := he R hR
    rw [Finsupp.zero_apply] at hh
    exact_mod_cast hh.symm)
  have huq : X.S.presheaf.germ U x hxU q = u := by
    apply IsFractionRing.injective (X.S.presheaf.stalk x) X.S.functionField
    rw [X.S.algebraMap_germ_eq_germToFunctionField hxU,hu']
  have hx' := (X.S.mem_basicOpen q x hxU).mpr (huq.symm ▸ hu)
  exact (show x ∉ closure ({x} : Set X.S) from hq hx') (subset_closure rfl)

theorem codimensionOfPrime (ν : Normalization P Y)
    (K : Frame X (n+1)) (R : Frame Y n) (E : Prime Y) :
    Order.coheight (ν.ι E.val) = 2 ∧ ν.ι E.val ∈ P.locus := by
  have := ν.finite
  have hs : P.val ⤳ ν.ι E.val := by
    rw [← ν.generic]
    exact (genericPoint_specializes _).map ν.ι.continuous
  have hne : ν.ι E.val ≠ P.val := by
    intro he
    let F := ν.ι ⁻¹' ({P.val} : Set X.S)
    have : DiscreteTopology F := isDiscrete_iff_discreteTopology.mp
      (ν.ι.isDiscrete_preimage_singleton P.val)
    have ht : (⟨genericPoint Y.S, ν.generic⟩ : F) ⤳ ⟨E.val, he⟩ :=
      Topology.IsInducing.subtypeVal.specializes_iff.mp (genericPoint_specializes _)
    have heq : genericPoint Y.S = E.val := congrArg Subtype.val ht.eq
    have hmax : IsMax E.val := by
      rw [← heq]
      exact fun y _ => Scheme.le_iff_specializes.mpr (genericPoint_specializes y)
    have hc := Order.coheight_eq_zero.mpr hmax
    rw [E.property] at hc
    exact one_ne_zero hc
  refine ⟨le_antisymm ?_ ?_, specializes_iff_mem_closure.mp hs⟩
  · have hp : ProjectiveOver ν.ι := ⟨Resolution.finiteProjective _, ν.overK⟩
    have h := Session4.dimClosure hp 0
      (fun y => by simpa using topologicalKrullDim_zero_of_discreteTopology (ν.ι.fiber y)) E.val
    rw [Nat.cast_zero, zero_add] at h
    let y := ν.ι E.val
    let c := topologicalKrullDim (closure ({y} : Set X.S))
    have ht : c ≠ ⊤ := ne_of_lt (Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans_lt
      (K.dim.trans_lt (lt_top_iff_ne_top.mpr (natCast_ne_top_withBot _))))
    have hb : c ≠ ⊥ := fun he => ((topologicalKrullDim_eq_bot_iff_isEmpty _).mp he).false
      ⟨y, subset_closure (Set.mem_singleton _)⟩
    let m := (c.unbotD 0).toNat
    have he : c = (m : WithBot ℕ∞) := eq_natCast_unbotD_toNat hb ht
    have hh : (m : WithBot ℕ∞) + (Order.coheight y : WithBot ℕ∞) ≤ m + 2 := by
      rw [← he]
      unfold c
      rw [← Session4.dimensionAt X y, K.dim, Nat.cast_add, Nat.cast_one,
        ← R.dim, Session4.dimensionAt Y E.val, E.property, WithBot.coe_one, add_assoc,
        one_add_one_eq_two]
      exact add_le_add_left h _
    exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top m)).mp
      (show (m : ℕ∞) + Order.coheight y ≤ m + 2 by
        apply WithBot.coe_le_coe.mp
        simpa only [WithBot.coe_add, WithBot.coe_natCast, WithBot.coe_ofNat] using hh)
  · have h := Order.coheight_add_one_le (show ν.ι E.val < P.val from
      lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hs, fun h =>
        hne (Specializes.antisymm (Scheme.le_iff_specializes.mp h) hs).eq⟩)
    simpa only [P.property, one_add_one_eq_two] using h

end BCHM.Adjunction
end
