module

public import BCHM.Session3.GStepsTransport
import BCHM.Session3.GStepsSupport
import BCHM.Session3.StratumWall
import BCHM.Session4.DirSupport
import BCHM.Session4.ExPullback
import BCHM.Session4.StageRestrict
import BCHM.Session3.Rational
import Mathlib.Tactic.Linarith

/-!
# Where the graph comparison is strict

At any changing point of the wall the pullback difference is nonzero
in a neighbourhood of every point lying over it. Proper restriction of
a real Cartier divisor to a normalized prime detects this support.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session4 Inversion
variable {k : Type u} [Field k] {X Y U : Variety k} {P : Prime X}
    {N : PrimeNormalization P} {D : Divisor X} {G : Divisor N.T}

theorem nonneg (hx : IsNormal X.S) (he : 0 ≤ D) (h : ProperRestriction N.ν D G) :
    0 ≤ G := by
  obtain ⟨r,c,A,_,rfl,h⟩ := h
  intro Q
  obtain ⟨a,b,hab,hq⟩ := h Q
  rw [hq]
  refine nonnegative_restriction (f := N.ν) hx c Q a b ?_ _ he ?_
  · intro i
    obtain ⟨_,_,hi,_⟩ := (hab i).1
    exact ⟨hi,(hab i).2⟩
  intro R hr
  rw [Finset.sum_apply']
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨V,hv,_,hh⟩ := (hab i).1
  rw [Finsupp.smul_apply,smul_eq_mul,hh _ (hr.mem_open V.isOpen hv)]

/-- A rational linear functional is only required to preserve the signs
of the finitely many nonzero coefficients of the ambient divisor. -/
theorem detects_support (hx : IsNormal X.S) (he : 0 ≤ D) (hz : D P = 0)
    (h : ProperRestriction N.ν D G) :
    N.ν ⁻¹' support D ⊆ support G := by
  intro y hy
  by_contra hn
  have hd : RCartier D := by
    obtain ⟨r,c,A,hA,hD,_⟩ := h
    exact ⟨r,c,A,hA,hD⟩
  obtain ⟨r,c,A,H,hA,hH,hh⟩ := proper_frames hx hd hz h
  choose a b ha hr hb using hh y
  have ha' (i) : a i ≠ 0 := (ha i).choose_spec.2.1
  have hb' (i) : b i ≠ 0 := (hb i).choose_spec.2.1
  obtain ⟨φ,m,hφ,hm⟩ := integerFunctional c (D.support.image D) (by
    intro z h
    obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp h
    exact (he R).lt_of_ne (Finsupp.mem_support_iff.mp hR).symm)
  let M := D.mapRange (fun z => (φ z : ℝ)) (by simp)
  have hM (R : Prime X) : M R = (φ (D R) : ℝ) := rfl
  have hp (R : Prime X) (hR : R ∈ D.support) : 0 < M R := by
    rw [hM]
    exact_mod_cast hφ _ (Finset.mem_image_of_mem D hR)
  have hm0 (R : Prime X) : 0 ≤ M R := by
    by_cases hR : R ∈ D.support
    · exact (hp R hR).le
    simp [hM,Finsupp.notMem_support_iff.mp hR]
  let t := ∏ i, a i ^ m i
  let s := ∏ i, b i ^ m i
  have ht : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (ha' i)
  have hs : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hb' i)
  have ht' : LocalEquation M (N.ν y) t := by
    apply equation_of_generization M _ ht
    intro R hR
    have hf : D R = ∑ i, c i * (ord R (a i) : ℝ) := by
      rw [hA,Finset.sum_apply']
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨V,hv,_,heq⟩ := ha i
      rw [Finsupp.smul_apply,smul_eq_mul,heq _ (hR.mem_open V.isOpen hv)]
    rw [hM,hf,product_order c φ m hm a ha']
    simp [t]
  have hs' : LocalEquation 0 y s := by
    apply equation_of_generization 0 _ hs
    intro R hR
    have hG : G R = 0 := Finsupp.notMem_support_iff.mp
      (fun h => hn (Set.mem_iUnion₂.mpr ⟨R,h,specializes_iff_mem_closure.mp hR⟩))
    have hf : G R = ∑ i, c i * (ord R (b i) : ℝ) := by
      rw [hH,Finset.sum_apply']
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨V,hv,_,heq⟩ := hb i
      rw [Finsupp.smul_apply,smul_eq_mul,heq _ (hR.mem_open V.isOpen hv)]
    have hq := congrArg φ (hf.symm.trans hG)
    rw [product_order c φ m hm b hb',map_zero] at hq
    change (0:ℝ) = (ord R s : ℝ)
    exact_mod_cast hq.symm
  obtain ⟨V,hV,_,heq⟩ := ht'
  obtain ⟨u,hu⟩ := germ_of_order_nonneg hx hV t (fun R hR =>
    by exact_mod_cast (hm0 R).trans_eq (heq R hR))
  have hres := restrict_germ N.ν y u
  rw [hu] at hres
  have hsu := restrict_unique hres (product_restrict a b hr hb' m Finset.univ)
  obtain ⟨V',hv',_,heq'⟩ := hs'
  obtain ⟨v,hv,hv'⟩ := germ_unit_of_order_zero N.normal hv' s hs
    (fun R hR => by simpa using (heq' R hR).symm)
  have hu' : IsUnit u := by
    apply (isUnit_map_iff (N.ν.stalkMap y).hom u).mp
    have he : N.ν.stalkMap y u = v :=
      IsFractionRing.injective _ N.T.F (hsu.trans hv'.symm)
    rwa [show (N.ν.stalkMap y).hom u = v from he]
  have ht'' : LocalEquation M (N.ν y) t := ⟨V,hV,ht,heq⟩
  obtain ⟨R,hR,hyR⟩ := Set.mem_iUnion₂.mp (show N.ν y ∈ support D from hy)
  exact (BPF.unitOfFrame hx hu ht'').mp hu'
    (Set.mem_iUnion₂.mpr ⟨R,Finsupp.mem_support_iff.mpr (hp R hR).ne',hyR⟩)

variable [IsAlgClosed k] {p : ℕ} [CharP k p] {s t : Stage U} {v : ℝ}

/-- A place centred at a point on the strict transform of the unit
divisor lets us apply the graph criterion even when this point itself
is not a codimension-one point. -/
theorem iso_off_difference (hp : p.Prime) (w : Wall s t v) {L M : Divisor w.W}
    (hl : PullsTo w.a s.D L) (hm : PullsTo w.b t.D M) (hle : M ≤ L)
    {E : Prime w.W} {P : Prime s.X} (he : w.a.f E.val = P.val) (hu : s.B P = 1)
    {x : w.W.S} (hx : x ∈ E.locus) (hn : x ∉ support (L-M)) :
    IsoAt w.f.f (w.f.f (w.a.f x)) ∧ IsoAt w.g.f (w.g.f (w.b.f x)) := by
  obtain ⟨K,hK,ha,_⟩ := w.canonical
  have hs := pullRCartier _ s.pair.1.2.1.1 w.normal s.pair.1.2.1.2.2 hl
  have ht := pullRCartier _ t.pair.1.2.1.1 w.normal t.pair.1.2.1.2.2 hm
  have hsub : SubPair K (L-K) := ⟨w.normal,hK,by simpa using hs⟩
  have hmem : E ∈ (L-K).support := by
    refine Finsupp.mem_support_iff.mpr ?_
    rw [Finsupp.sub_apply,pullPush w.a s.pair.1.2.1.1 w.normal s.pair.1.2.1.2.2 hl _ _ he,
      ha _ _ he,Finsupp.add_apply,hu]
    simp
  obtain ⟨u,hu⟩ := Session3.Strata.place_at hp hsub x (Set.mem_iUnion₂.mpr ⟨E,hmem,hx⟩)
  obtain ⟨A,hA,_⟩ := pullbackExists w.normal u.normal u.a L hs
  obtain ⟨B,hB,_⟩ := pullbackExists w.normal u.normal u.a M ht
  have hh := pullsSub u.a hA hB
  have hle' : B ≤ A := sub_nonneg.mp
    (effectivePullback u.a w.normal u.normal _ _ (realSub hs ht) (sub_nonneg.mpr hle) hh)
  have hh' : B u.E = A u.E := by
    apply Eq.symm
    apply sub_eq_zero.mp
    change (A-B) u.E = 0
    apply Finsupp.notMem_support_iff.mp
    intro h
    apply hn
    rw [← hu]
    exact pull_support_subset w.normal hh
      (Set.mem_iUnion₂.mpr ⟨u.E,h,subset_closure rfl⟩)
  rw [← hu]
  refine Directed.isoOfZeroOnGraph (composeModification u.a w.a) (composeModification u.a w.b)
    w.f w.g ?_ s.pair.1.2.1.1 t.pair.1.2.1.1 u.normal w.cf w.cg w.neg w.pos
    (pullbackComposite w.a u.a _ rfl s.pair.1.2.1.1 w.normal u.normal _ _ _
      s.pair.1.2.1.2.2 hl hA)
    (pullbackComposite w.b u.a _ rfl t.pair.1.2.1.1 w.normal u.normal _ _ _
      t.pair.1.2.1.2.2 hm hB) hle' u.E hh'
  change (u.a.f ≫ w.a.f) ≫ w.f.f = (u.a.f ≫ w.b.f) ≫ w.g.f
  rw [Category.assoc,Category.assoc,w.comm]

end BCHM.Graphs.Cuts
end
