module
public import BCHM.Session3.GMainCoordinate
public import BCHM.Session3.CoordinateResolution
import BCHM.Session3.GMainGraph
import BCHM.Session3.GStepsSupport
import BCHM.Session3.GStepsPolarization
import BCHM.Session2.ResolutionProduct
import BCHM.Session2.ResolutionStalk
import BCHM.Session4.DirSupport
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import BCHM.Session3.GStepsCluster
import BCHM.Session3.ValPrime
import BCHM.Session3.ValRegular
import Mathlib.Tactic.Linarith

/-! Simultaneous principalization of the marked system and the point
on the graph. We retain the orders for every prime of the resolution. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs

variable {k : Type u} [Field k] {T X : Variety k} {Z : Chart T}
  {F : Finset Z.Y.F} {G : CoordinateGraph Z.a Z.D F} {χ : T.F → k}
  {I : Finset T.F}

structure FixedIdeal (b : T.F ≃+* X.F) (I : Finset T.F) (L : Divisor X) : Prop where
  cartier : Cartier L
  effective : 0 ≤ L
  orders : ∀ P : Prime X, L P = idealOrder I (fun f => (ord P (b f) : ℝ))
  free : ∀ x : X.S, ∃ f ∈ I, LocalEquation L x (b f)

private theorem fixed_of_minima (b : T.F ≃+* X.F)
    (hn : ∀ f ∈ I, f ≠ 0)
    (hr : ∀ f ∈ I, ∀ P : Prime X, 0 ≤ ord P (b f))
    (h : ∀ x : X.S, ∃ (i : I) (V : X.S.Opens), x ∈ V ∧ ∀ j : I,
      ∀ P : Prime X, P.val ∈ V → ord P (b i.val) ≤ ord P (b j.val)) :
    ∃ L : Divisor X, FixedIdeal b I L := by
  choose i V hv hle using h
  let m (P : Prime X) := (ord P (b (i P.val).val) : ℝ)
  have hm : (Function.support m).Finite := by
    refine (Set.finite_iUnion (fun j : I => finiteOrderSupport (b j.val))).subset ?_
    intro P hP
    refine Set.mem_iUnion.mpr ⟨i P.val,?_⟩
    intro hz
    exact hP (by simp [m,hz])
  let L : Divisor X := Finsupp.ofSupportFinite m hm
  have local_eq (x : X.S) : LocalEquation L x (b (i x).val) := by
    refine ⟨V x,hv x,(map_ne_zero b).mpr (hn _ (i x).property),fun P hP => ?_⟩
    have he := le_antisymm (hle P.val (i x) P (hv P.val))
      (hle x (i P.val) P hP)
    change (ord P (b (i P.val).val) : ℝ) = _
    rw [he]
  refine ⟨L,fun x => ?_,fun P => ?_,fun P => ?_,fun x => ⟨_,(i x).property,local_eq x⟩⟩
  · obtain ⟨U,hu,e⟩ := local_eq x
    exact ⟨U,b (i x).val,hu,e⟩
  · exact Int.cast_nonneg (hr _ (i P.val).property P)
  · have least : IsLeast {s : ℝ | ∃ f ∈ (I : Set T.F), f ≠ 0 ∧ s = (ord P (b f) : ℝ)}
        (L P) := by
      refine ⟨⟨_,(i P.val).property,hn _ (i P.val).property,rfl⟩,?_⟩
      rintro _ ⟨f,hf,_,rfl⟩
      exact Int.cast_le.mpr (hle P.val ⟨f,hf⟩ P (hv P.val))
    exact least.csInf_eq.symm

structure CoordinateGraph.WeightData (G : CoordinateGraph Z.a Z.D F) (B : Marks Z)
    (I : Finset T.F) (𝔞 : G.Z.S.IdealSheafData) where
  A : Finset (Divisor Z.Y)
  J : Finset G.Z.S.IdealSheafData
  R : CoordinateResolution G A J
  point : 𝔞 ∈ J
  P : Variety k
  ρ : Modification P G.Z
  normal : IsNormal P.S
  H : Divisor P
  cartier : Cartier H
  effective : 0 ≤ H
  ample : AmpleCartier ρ.f (-H)
  locus : support H = ρ.f ⁻¹' (𝔞.support : Set G.Z.S)
  τ : Modification R.M P
  triangle : τ.f ≫ ρ.f = R.d.f
  floor : Z.S.divisor ∈ A
  marked : ∀ i, ∃ H ∈ A, Principal H (Z.ι (B.f i))
  generators : ∀ f ∈ I, ∃ H ∈ A, Principal H (Z.ι f)
  L : Divisor R.M
  fixed : FixedIdeal (Z.ι.trans R.c.pull) I L

namespace CoordinateGraph.MarkedOpen

theorem regular_pull (c : Modification X Z.Y)
    {f : T.F} (hf : f ∈ Z.A) (hf0 : f ≠ 0) (P : Prime X) :
    0 ≤ ord P (c.pull (Z.ι f)) := by
  let u := Resolution.compose Z.a c
  let g := Z.a.pull.symm (Z.ι f)
  have hg : g ≠ 0 := (map_ne_zero _).mpr ((map_ne_zero _).mpr hf0)
  obtain ⟨H,hH,_⟩ := principalExists g hg
  obtain ⟨J,hJ,_⟩ := principalExists (u.pull g) ((map_ne_zero _).mpr hg)
  have ht := Directed.principal_pull u hH hJ
  have hp : 0 ≤ J P := by
    refine (ht P).nonneg Z.data.2.2.2.2.2.2.1.2.1 (fun Q => ?_)
    rw [hH.2]
    rcases hf with e|h
    · exact (hg e).elim
    · exact Int.cast_nonneg (by simpa using h Q trivial)
  have hu : u.pull g = c.pull (Z.ι f) := congrArg c.pull (Z.a.pull.apply_symm_apply _)
  rw [hJ.2,hu] at hp
  exact_mod_cast hp

end CoordinateGraph.MarkedOpen

theorem CoordinateGraph.weight_data (G : CoordinateGraph Z.a Z.D F) (B : Marks Z)
     [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (𝔞 : G.Z.S.IdealSheafData) (h𝔞 : 𝔞.support ≠ ⊤) (hi : I.Nonempty) (hz : 0 ∉ I) (hm : (I : Set T.F) ⊆ Z.A) :
    Nonempty (G.WeightData B I 𝔞) := by
  have := Z.affine
  have hn (f) (h : f ∈ I) : f ≠ 0 := fun e => hz (e ▸ h)
  let s : I → G.Z.F := fun i => G.fieldMap i.val
  have hs (i) : s i ≠ 0 := (map_ne_zero _).mpr (hn _ i.property)
  obtain ⟨f,hf⟩ := hi
  obtain ⟨J,hJ,hmin⟩ := graph_local_ideal G.b s ⟨⟨f,hf⟩,hs _⟩
  choose M hM using fun i => (principalExists (Z.ι (B.f i))
    ((map_ne_zero _).mpr (B.regular i).2)).exists
  choose N hN using fun i : I => (principalExists (Z.ι i.val)
    ((map_ne_zero _).mpr (hn _ i.property))).exists
  let A := insert Z.S.divisor (Finset.univ.image M ∪ Finset.univ.image N)
  let J' := ({𝔞,J} : Finset G.Z.S.IdealSheafData)
  have hJ' (i) (h : i ∈ J') : i.support ≠ ⊤ := by
    simp only [J',Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact h𝔞
    · exact hJ
  have hz' : 𝔞 ≠ ⊥ :=
    fun he => h𝔞 (Scheme.IdealSheafData.support_eq_top_iff.mpr he)
  obtain ⟨P,ρ,H,hP,hcH,hH,haH,hsH⟩ := ideal_polarization (X := G.Z) 𝔞 hz'
  let q : Σ Y : Variety k, Modification Y G.Z := ⟨P,ρ⟩
  obtain ⟨R,hR⟩ := G.resolve_models hp Z.data Z.image A J' hJ' {q}
  obtain ⟨τ,hτ⟩ := hR q (Finset.mem_singleton_self _)
  have he (i : I) : R.d.pull (s i) = R.c.pull (Z.ι i.val) := by
    let u := Resolution.compose G.b R.d
    let g := Z.a.pull.symm (Z.ι i.val)
    exact (Resolution.pull_comp Z.a R.c u R.comm g).symm.trans
      (congrArg R.c.pull (Z.a.pull.apply_symm_apply _))
  obtain ⟨L,hL⟩ := fixed_of_minima (Z.ι.trans R.c.pull) hn
    (fun f h => CoordinateGraph.MarkedOpen.regular_pull R.c (hm h) (hn _ h)) (by
      intro x
      obtain ⟨i,V,_,hx,hmin'⟩ := hmin R.M R.d (R.invertible J (by simp [J'])) x
      refine ⟨i,V,hx,fun j P hP => ?_⟩
      have hh := hmin' j (hs j) P hP
      rw [he,he] at hh
      exact hh)
  refine ⟨⟨A,J',R,by simp [J'],P,ρ,hP,H,hcH,hH,haH,hsH,τ,hτ,
    Finset.mem_insert_self _ _,?_,?_,L,hL⟩⟩
  · exact fun i => ⟨M i,Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem M (Finset.mem_univ _))),hM i⟩
  · exact fun g hg => ⟨N ⟨g,hg⟩,Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem N (Finset.mem_univ _))),hN _⟩

namespace CoordinateGraph.WeightData
variable {B : Marks Z} {𝔞 : G.Z.S.IdealSheafData} (R : G.WeightData B I 𝔞)

def weight (P : Prime R.R.M) (f : T.F) : ℝ := ord P (R.R.c.pull (Z.ι f))

lemma order (P : Prime R.R.M) : R.L P = idealOrder I (R.weight P) :=
  R.fixed.orders P

lemma ordinary (P : Prime R.R.M) :
    R.weight P ∘ Z.ι.symm = fun f => (ord P (R.R.c.pull f) : ℝ) := by
  ext f
  simp [weight]

lemma positive [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {t : ℚ} (h : Positive Z B.val I t)
    {K L : Divisor R.R.M} (hk : IsCanonical K) (hK : PushesTo R.R.c K Z.K)
    (hL : PullsTo R.R.c (Z.K+Z.bareBoundary) L) (P : Prime R.R.M) :
    B.val (R.weight P) + (t:ℝ)*R.L P < 1 + K P - L P := by
  have hn := R.R.reg.normal
  have hp' : Z.PrimeOrder (R.weight P) := by
    rw [Chart.PrimeOrder,R.ordinary]
    exact ⟨R.R.M,hn,R.R.c,P,1,one_pos,fun f => (one_mul _).symm⟩
  rw [R.order]
  apply h _ hp'
  rw [Z.q_iff,R.ordinary]
  exact pair_discrepancy_prime hp R.R.c hn Z.K Z.bareBoundary Z.barePair K hk hK P _ (hL P)

/-- Full principal markings, before removing the exceptional parts. -/
lemma mark_divisors (t : ℚ) (ht : 0 ≤ t) :
    ∃ M : Divisor R.R.M, 0 ≤ M ∧ RationalDiv M ∧
      (∀ P : Prime R.R.M, M P = B.val (R.weight P) + (t:ℝ)*R.L P) ∧
      ∀ P, M P ≠ 0 → ¬Exceptional R.R.c P →
        ∃ A ∈ R.A, R.R.c.f P.val ∈ support A := by
  have hn (i) : R.R.c.pull (Z.ι (B.f i)) ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero _).mpr (B.regular i).2)
  choose V hV using fun i => (principalExists _ (hn i)).exists
  let M := ∑ i, (B.e i:ℝ) • V i
  let A := M + (t:ℝ) • R.L
  have eval (P : Prime R.R.M) : A P = B.val (R.weight P) + (t:ℝ)*R.L P := by
    have hh (i) : V i P = (ord P (R.R.c.pull (Z.ι (B.f i))) : ℝ) := (hV i).2 P
    simp only [A,M,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.finsetSum_apply,
      Finsupp.zero_apply,add_zero,Marks.val,weight,hh]
  refine ⟨A,fun P => ?_,fun P => ?_,eval,?_⟩
  · rw [eval]
    refine add_nonneg (Finset.sum_nonneg (fun i _ => ?_))
      (mul_nonneg (by exact_mod_cast ht) (R.fixed.effective P))
    exact mul_nonneg (by exact_mod_cast B.effective i)
      (Int.cast_nonneg (CoordinateGraph.MarkedOpen.regular_pull R.R.c (B.regular i).1 (B.regular i).2 P))
  · obtain ⟨f,hf,U,hU,_,he⟩ := R.fixed.free P.val
    refine ⟨(∑ i, B.e i * (ord P (R.R.c.pull (Z.ι (B.f i))) : ℚ)) +
      t * (ord P (R.R.c.pull (Z.ι f)) : ℚ),?_⟩
    rw [eval,he P hU]
    simp [Marks.val,weight]
  · intro P hP hex
    have hq : Order.coheight (R.R.c.f P.val) = 1 := by simpa [Exceptional] using hex
    let Q : Prime Z.Y := ⟨_,hq⟩
    by_contra! hall
    have hzero {f : T.F} (hv : ∃ H ∈ R.A, Principal H (Z.ι f)) :
        R.weight P f = 0 := by
      obtain ⟨H,hH,hf⟩ := hv
      have hz : H Q = 0 := by_contra fun hh => hall H hH (support_of_coeff hh)
      rw [weight,R.R.c.ord_pull Z.barePair.1 R.R.reg.normal P Q rfl,← hf.2 Q,hz]
    obtain ⟨f,hf,U,hU,_,he⟩ := R.fixed.free P.val
    have hL : R.L P = 0 := (he P hU).trans (hzero (R.generators f hf))
    apply hP
    rw [eval,hL,mul_zero,add_zero,Marks.val]
    exact Finset.sum_eq_zero fun i _ => by rw [hzero (R.marked i),mul_zero]


lemma avoids_floor {V : G.Z.S.Opens} (hV : ∀ P : Prime G.Z, P.val ∈ V → G.H P = 0)
    (P : Prime R.R.M) (hp : R.R.d.f P.val ∈ V) :
    R.R.c.f P.val ≠ Z.S.val := by
  intro he
  have he' : G.b.f (R.R.d.f P.val) = Z.D.val := by
    rw [← Scheme.Hom.comp_apply,← R.R.comm,Scheme.Hom.comp_apply,he,Z.image]
  let Q : Prime G.Z := ⟨R.R.d.f P.val,Resolution.coheight_one G.b Z.data.2.2.2.2.2.2.1.2.1 _
    (by rw [he'];exact Z.D.property)⟩
  exact (G.pole Q he').ne' (hV Q hp)

/-- The fixed marked boundary is reduced precisely on the exceptional primes.
On the coordinate open its difference from the bare pullback plus the full
marks has strictly positive exceptional coefficients and no other support. -/
theorem weighted_boundary {V : G.Z.S.Opens} (hV : ∀ P : Prime G.Z, P.val ∈ V → G.H P = 0)
    [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {t : ℚ} (ht : 0 ≤ t) (h : Positive Z B.val I t) :
    ∃ K Ω E L A : Divisor R.R.M, Dlt K Ω ∧ RationalDiv Ω ∧ (∀ x, SNCAt Ω x) ∧
      (∀ P, Ω P = 1 ↔ Exceptional R.R.c P) ∧
      PushesTo R.R.c K Z.K ∧ PullsTo R.R.c (Z.K+Z.bareBoundary) L ∧
      (∀ P, A P = B.val (R.weight P) + (t:ℝ)*R.L P) ∧
      0 ≤ E ∧ (∀ P, 0 < E P ↔ Exceptional R.R.c P) ∧
      (∀ P : Prime R.R.M, R.R.d.f P.val ∈ V → ¬Exceptional R.R.c P → Ω P = A P) ∧
      ∀ P : Prime R.R.M, R.R.d.f P.val ∈ V → (K+Ω-E) P = (L+A) P := by
  have hx := Z.barePair.1
  have hn := R.R.reg.normal
  obtain ⟨K,⟨hk,hK⟩,_⟩ := canonicalLift R.R.c hx hn Z.K Z.barePair.2.1
  obtain ⟨L,hL,_,hl⟩ := pullbackExists hx hn R.R.c _ Z.barePair.2.2
  obtain ⟨A,hA,hr,ha,hs⟩ := R.mark_divisors t ht
  have hpos (P : Prime R.R.M) : A P < 1 + K P - L P := by
    rw [ha]
    exact R.positive hp h hk hK hL P
  let exc := Exceptional R.R.c
  let old := fun P : Prime R.R.M => R.R.c.f P.val = Z.S.val
  let Ω := A.filter (fun P => ¬exc P ∧ ¬old P) + ∑ Q ∈ R.R.J.support, Q.divisor
  have expr (P) : Ω P = if exc P then 1 else if old P then 0 else A P := by
    have hi : P ∈ R.R.J.support ↔ exc P := Finsupp.mem_support_iff.trans (R.R.full P)
    simp only [Ω,Finsupp.add_apply,Finsupp.filter_apply,Finsupp.finsetSum_apply]
    by_cases he : exc P
    · rw [Finset.sum_eq_single_of_mem P (hi.mpr he)]
      · simp [Prime.divisor,he]
      · intro Q _ hq
        simp [Prime.divisor,hq]
    · rw [Finset.sum_eq_zero]
      · by_cases ho : old P <;> simp [he,ho]
      · intro Q hQ
        have hne : Q ≠ P := fun h' => he (hi.mp (h' ▸ hQ))
        simp [Prime.divisor,hne]
  have same (P) (he : ¬exc P) (ho : ¬old P) : L P = K P := by
    have hq : Order.coheight (R.R.c.f P.val) = 1 := by simpa [exc,Exceptional] using he
    let Q : Prime Z.Y := ⟨_,hq⟩
    have hne : Z.S ≠ Q := fun e => ho (congrArg Subtype.val e.symm)
    rw [hl Q P rfl,hK Q P rfl]
    simp [Chart.bareBoundary,Prime.divisor,hne]
  have small (P) (he : ¬exc P) : 0 ≤ Ω P ∧ Ω P < 1 ∧ ∃ q : ℚ, Ω P = q := by
    rw [expr,if_neg he]
    split
    · exact ⟨le_rfl,one_pos,0,by simp⟩
    · rename_i ho
      have hu := hpos P
      rw [same P he ho,add_sub_cancel_right] at hu
      exact ⟨hA P,hu,hr P⟩
  have coeff (P) : 0 ≤ Ω P ∧ Ω P ≤ 1 ∧ ∃ q : ℚ, Ω P = q := by
    by_cases he : exc P
    · rw [expr,if_pos he]
      exact ⟨zero_le_one,le_rfl,1,by simp⟩
    obtain ⟨h₀,h₁,hq⟩ := small P he
    exact ⟨h₀,h₁.le,hq⟩
  have snc : ∀ x, SNCAt Ω x := by
    apply R.R.snc
    intro P hP
    by_cases he : exc P
    · exact .inl he
    rw [expr,if_neg he] at hP
    split at hP
    · exact (hP rfl).elim
    exact .inr (hs P hP he)
  have hsub : SubPair K Ω := ⟨hn,hk,R.R.reg.realCartier _⟩
  have hlc : LC K Ω := ⟨fun P => (coeff P).1,(sncSubLC K Ω hsub snc).mpr fun P => (coeff P).2.1⟩
  let E := (K+Ω-(L+A)).filter exc
  have pos (P) (he : exc P) : 0 < E P := by
    simp only [E,Finsupp.filter_apply,if_pos he,Finsupp.sub_apply,Finsupp.add_apply,expr]
    linarith only [hpos P]
  have zero (P) (he : ¬exc P) : E P = 0 := by simp [E,he]
  refine ⟨K,Ω,E,L,A,⟨hlc,⊤,fun x _ => snc x,by intros; trivial⟩,fun P => (coeff P).2.2,
    snc,?_,hK,hL,ha,?_,?_,?_,?_⟩
  · intro P
    exact ⟨fun h' => by_contra fun he => (small P he).2.1.ne h',
      fun he => (expr P).trans (if_pos he)⟩
  · intro P
    by_cases he : exc P
    · exact (pos P he).le
    exact (zero P he).symm.le
  · exact fun P => ⟨fun h' => by_contra fun he => h'.ne' (zero P he),pos P⟩
  · intro P hP he
    exact (expr P).trans (by rw [if_neg he,if_neg (R.avoids_floor hV P hP)])
  · intro P hP
    by_cases he : exc P
    · simp [E,he]
    have ho : ¬old P := R.avoids_floor hV P hP
    simp [zero P he,same P he ho,expr,he,ho]

end CoordinateGraph.WeightData
end BCHM.Graphs
end
