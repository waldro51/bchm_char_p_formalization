module

public import BCHM.Dilution
public import BCHM.Session1.SystemsOrders
public import BCHM.Session1.SystemsShift
public import BCHM.Session2.ResolutionProduct
public import BCHM.Session3.ValRegular
import BCHM.Graphs
import BCHM.Session1.ChartClearing
import BCHM.Session4.ExSNC
import BCHM.Session5.AmpleSums
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Regular
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth

/-!
# Resolving finite systems and choosing their members

Represent fixed orders on normalized graphs and use a simultaneous
resolution to test all weights. Residual systems on that resolution
are free. Their incidence and discrepancy bounds give long generating
averages and simultaneous minima on every lc place. The final sections
apply these facts to actual leading sections in a prescribed ideal.
-/

/-! Relating the minimum over sections to the graph order in §13. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Bounded

open Graphs
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X W : Variety k} {l n p : ℕ}
  {a : Modification W X} {E : Prime W} {D K B : Divisor X}

private theorem markSystem (M : Mark X) : Graphs.LinearSystem M.G M.V := by
  refine ⟨M.rational, ⟨Submodule.exists_mem_ne_zero_of_ne_bot M.ne, ?_⟩, ?_⟩
  · obtain ⟨r, f, he⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
      (Module.Finite.iff_fg.mp M.finite)
    refine ⟨r, f, fun z => ?_⟩
    change z ∈ M.V ↔ _
    rw [← he, Submodule.mem_span_range_iff_exists_fun k]
    simp_rw [Algebra.smul_def, eq_comm (a := z)]
  · intro f hf hf0
    obtain ⟨F, hF, _⟩ := principalExists f hf0
    refine ⟨F + M.G, by simpa using hF, fun P => ?_⟩
    rw [Finsupp.add_apply, hF.2, add_comm]
    exact M.effective f hf hf0 P

private theorem coeffMember {M : Mark X} {d : ℝ} (h : PullbackCoeff a M.G E d)
    {f : X.F} (hf : Graphs.Member M.G f D) :
    PullbackCoeff a D E (d + ord E (a.pull f)) := by
  simpa using coeffAdd h (coeffPrincipal hf.1)

private theorem markBase (hx : IsNormal X.S) (hw : IsNormal W.S)
    {M : Mark X} {v : ℝ} (h : MarkOrder a E M v) (hp : 0 < v) :
    a.f E.val ∈ BaseSet M.G M.V := by
  intro f hf D hd
  obtain ⟨b, hb, hmin⟩ := h
  by_contra hn
  have hclosed : IsClosed (support D) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  let V : X.S.Opens := ⟨(support D)ᶜ, hclosed.isOpen_compl⟩
  have hzero : PullbackCoeff a D E 0 := by
    refine ⟨V, 0, 0, 0, hn, fun i => Fin.elim0 i, fun P hP => ?_, by simp⟩
    have hp0 : D P = 0 := by
      by_contra hne
      exact hP (Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr
        ⟨Finsupp.mem_support_iff.mpr hne, subset_closure (Set.mem_singleton _)⟩⟩)
    simp [hp0]
  have hc : Cartier (D - M.G) :=
    fun _ => ⟨⊤, f, trivial, hd.1.1, fun P _ => hd.1.2 P⟩
  have hr : RCartier D := by
    simpa using Session1.realAdd (Session1.realCartier hc) (qCartierReal M.rational)
  have he := (pullbackCoeffUnique hx hw a E D hr).unique (coeffMember hb hd) hzero
  exact hp.not_ge (hmin.2 ⟨f, hf, hd.1.1, he.symm⟩)

private theorem someComponent (hd : topologicalKrullDim X.S = l)
    {Z : Set X.S} (hz : Z.Nonempty) :
    ∃ (x : X.S) (c : ℕ), Graphs.Component Z x ∧ Order.coheight x = c ∧ c ≤ l := by
  have hle (x : X.S) : Order.coheight x ≤ (l : ℕ∞) := by
    have h : (Order.coheight x : WithBot ℕ∞) ≤ l := by
      rw [← hd, topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
      exact Order.coheight_le_krullDim x
    exact_mod_cast h
  let x := Function.argminOn Order.coheight Z hz
  obtain ⟨c, hc, hc'⟩ := ENat.le_natCast_iff.mp (hle x)
  refine ⟨x, c, ⟨Function.argminOn_mem _ Z hz, ?_⟩, hc, hc'⟩
  intro y hy hxy
  have hle' : x ≤ y := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hxy)
  by_contra hne
  have hlt : x < y := lt_of_le_not_ge hle' (fun hyx => hne
    (inseparable_iff_eq.mp ((Scheme.le_iff_specializes.mp hle').antisymm
      (Scheme.le_iff_specializes.mp hyx))))
  exact Function.not_lt_argminOn Order.coheight Z hy
    (Order.coheight_strictAnti hlt ((hle y).trans_lt (WithTop.coe_lt_top _)))

theorem activeWeightBound [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hl : 0 < l) (hd : topologicalKrullDim X.S = l) (h : RationalPair K B)
    {M : Fin n → Mark X} (hf : Fractions B (K+B) (fun j => (M j).G))
    {w : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j) (ht : TestSystems K B M w false)
    (i : Fin n) (hact : ∃ (Y : Variety k) (_ : IsNormal Y.S) (b : Modification Y X)
       (F : Prime Y) (v : ℝ), MarkOrder b F (M i) v ∧ 0 < v) : w i ≤ l := by
  have hx := h.1.1.1
  obtain ⟨T, ht', b, F, r, hr, hr0⟩ := hact
  obtain ⟨x, c, hc, hcod, hcl⟩ := someComponent hd
    ⟨b.f F.val, markBase hx ht' hr hr0⟩
  have hfrac : FractionBound B (M i).G := by
    intro j P
    simpa [Finsupp.smul_apply, zsmul_eq_mul] using
      hf 0 (fun k => if i = k then j else 0) P
  have hdim : 0 < topologicalKrullDim X.S := by rw [hd]; exact_mod_cast hl
  have hsys := markSystem (M i)
  obtain ⟨Y, g, G, hg, _, _⟩ := buildGraph hp hx _ _ hsys
  obtain ⟨⟨E, hE, hpos⟩, horder⟩ := graphOrder hp hx hdim K B _ h.1.1.2.1 h.1.2.1
    (fun P => (kltBelowOne K B h.1 P).le) h.2.1 h.2.2 hfrac _ hsys x hc c hcod g G hg
  obtain ⟨hmin, δ, hδ, hbound⟩ := horder E hE hpos
  obtain ⟨d, v, hd', hv, hs⟩ := ht Y hg.1 g E
  have hge : G E ≤ v i := by
    obtain ⟨t, ht, ⟨f, hf, hf0, he⟩, _⟩ := hv i
    obtain ⟨D, hD⟩ := hsys.2.2 f hf hf0
    refine hmin.2 ⟨f, hf, D, hD, ?_⟩
    rw [he]
    exact coeffMember ht hD
  apply le_trans (b := (c : ℝ)) _ (by exact_mod_cast hcl)
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ ≤ w i * v i := mul_le_mul_of_nonneg_left hge (hw i)
    _ ≤ ∑ j, w j * v j := Finset.single_le_sum
      (fun j _ => mul_nonneg (hw j) ((hv j).nonneg hx hg.1)) (Finset.mem_univ _)
    _ ≤ d := hs
    _ = δ := discUnique h.1.1 hg.1 hd' hδ
    _ ≤ _ := hbound

/-- A fixed divisor on a higher model represents a system if all further
valuations compute the order of the system by pulling back that divisor. -/
def Represents {Y : Variety k} (a : Modification Y X) (M : Mark X) (F : Divisor Y) : Prop :=
  RCartier F ∧ ∀ (Z : Variety k), IsNormal Z.S → ∀ (b : Modification Z Y)
    (c : Modification Z X), b.f ≫ a.f = c.f → ∀ (E : Prime Z) (v : ℝ),
      PullbackCoeff b F E v → MarkOrder c E M v

variable {Y Z : Variety k}

private theorem graphRepresents (hx : IsNormal X.S) {M : Mark X}
    {a : Modification Y X} {F : Divisor Y} (h : GraphModel M.G M.V a F) :
    Represents a M F := by
  obtain ⟨hy, hF, _, L, hL, hfree⟩ := h
  refine ⟨qCartierReal hF, fun Z hz b c hc E v hv => ?_⟩
  obtain ⟨u, hu⟩ := (pullbackCoeffUnique hx hz c E _ (qCartierReal M.rational)).exists
  have order (s) (hs : s ∈ M.V) (hs0 : s ≠ 0) :
      0 ≤ L s ∧ RCartier (L s) ∧
      ∀ t, PullbackCoeff b (L s) E t → u + (ord E (c.pull s) : ℝ) = v + t := by
    obtain ⟨D, hD⟩ := (markSystem M).2.2 s hs hs0
    obtain ⟨he, ha, hp⟩ := hL s hs D hD
    have hcD : Cartier (D - M.G) :=
      fun _ => ⟨⊤, s, trivial, hD.1.1, fun P _ => hD.1.2 P⟩
    have hr : RCartier D := by
      simpa using Session1.realAdd (Session1.realCartier hcD) (qCartierReal M.rational)
    exact ⟨he, Session1.realCartier ha.1, fun t ht =>
      (pullbackCoeffUnique hx hz c E D hr).unique (coeffMember hu hD)
        ((pullCoeffComposite hc hx hy hr hp E _).mp (coeffAdd hv ht))⟩
  refine ⟨u, hu, ?_, ?_⟩
  · obtain ⟨s, hs, hs0, hn⟩ := hfree (b.f E.val)
    have hz' : PullbackCoeff b (L s) E 0 := by
      have hclosed : IsClosed (support (L s)) := isClosed_biUnion_finset fun _ _ =>
        isClosed_closure
      refine ⟨⟨_, hclosed.isOpen_compl⟩, 0, 0, 0, hn, fun i => Fin.elim0 i,
        fun P hP => ?_, by simp⟩
      have hp : L s P = 0 := by
        by_contra hne
        exact hP (Set.mem_iUnion₂.mpr ⟨P, Finsupp.mem_support_iff.mpr hne,
          subset_closure (Set.mem_singleton _)⟩)
      simp [hp]
    exact ⟨s, hs, hs0, by simpa using ((order s hs hs0).2.2 0 hz').symm⟩
  · rintro _ ⟨s, hs, hs0, rfl⟩
    obtain ⟨he, hr, heq⟩ := order s hs hs0
    obtain ⟨t, ht⟩ := (pullbackCoeffUnique hy hz b E _ hr).exists
    rw [heq t ht]
    exact le_add_of_nonneg_right (coeffNonneg hy hz hr he ht)

theorem Represents.lift (hy : IsNormal Y.S) (hz : IsNormal Z.S)
    {a : Modification Y X} {b : Modification Z Y} {c : Modification Z X}
    (hc : b.f ≫ a.f = c.f) {M : Mark X} {F : Divisor Y} (h : Represents a M F) :
    ∃ G, Represents c M G ∧ PullsTo b F G := by
  obtain ⟨G, hG, hR, _⟩ := pullbackExists hy hz b F h.1
  refine ⟨G, ⟨hR, fun U hu d e he E v hv => ?_⟩, hG⟩
  apply h.2 U hu (Resolution.compose b d) e _ E v
  · exact (pullCoeffComposite (c := Resolution.compose b d) rfl hy hz h.1 hG E v).mp hv
  · change (d.f ≫ b.f) ≫ a.f = e.f
    rw [Category.assoc, hc, he]

theorem principalizeList [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hx : IsNormal X.S)
    (M : Fin n → Mark X) : ∃ (Y : Variety k) (a : Modification Y X), IsNormal Y.S ∧
      ∀ i, ∃ F, Represents a (M i) F := by
  induction n with
  | zero => exact ⟨X, Modification.identity X, hx, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨Y, a, hy, hF⟩ := ih (fun i => M i.succ)
    obtain ⟨Z, c, G, hc, _⟩ := buildGraph hp hx _ _ (markSystem (M 0))
    obtain ⟨W, b, d, hw, hcomm⟩ := commonModel hx a c
    refine ⟨W, Resolution.compose a b, hw, fun i => ?_⟩
    cases i using Fin.cases
    · obtain ⟨F, hF', _⟩ := (graphRepresents (M := M 0) hx hc).lift hc.1 hw
        (b := d) (c := Resolution.compose a b) hcomm.symm
      exact ⟨F, hF'⟩
    · rename_i i
      obtain ⟨F, hF'⟩ := hF i
      obtain ⟨G, hG, _⟩ := hF'.lift hy hw (b := b) (c := Resolution.compose a b) rfl
      exact ⟨G, hG⟩

theorem freeOfTrivialOrders [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hx : IsNormal X.S)
    (M : Mark X) (h : ∀ (Y : Variety k), IsNormal Y.S → ∀ (a : Modification Y X)
      (E : Prime Y), MarkOrder a E M 0) :
    ∀ x, ∃ s ∈ M.V, GeneratesAt M.G 1 s x := by
  obtain ⟨Y, a, D, hg, hs, _⟩ := buildGraph hp hx _ _ (markSystem M)
  have hD : D = 0 := by
    ext P
    have hy := hg.1
    have hr := graphRepresents (M := M) hx hg
    obtain ⟨v, hv⟩ := (pullbackCoeffUnique hy hy (Modification.identity Y) P _ hr.1).exists
    rw [identityCoeff _ _ hv] at hv
    exact (hr.2 Y hy (Modification.identity Y) a (Category.id_comp _) P _ hv).unique hx hy
      (h Y hy a P)
  intro x
  have hn : x ∉ BaseSet M.G M.V := by
    obtain ⟨y, rfl⟩ := Resolution.surjective a x
    intro hm
    have he : y ∈ support D := by rw [hs]; exact hm
    simp [hD, support] at he
  unfold BaseSet at hn
  simp only [Set.mem_ofPred_eq] at hn
  push Not at hn
  obtain ⟨s, hs, G, hg, hm⟩ := hn
  have hcl : IsClosed (support G) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨s, hs, hg.1.1, ⟨_, hcl.isOpen_compl⟩, hm, fun P hP => ?_⟩
  have hP' : G P = 0 := Finsupp.notMem_support_iff.mp fun h =>
    hP (Set.mem_iUnion₂.mpr ⟨P, h, subset_closure (Set.mem_singleton _)⟩)
  rw [← hg.1.2, Finsupp.sub_apply, hP', Nat.cast_one, one_mul, sub_add_cancel]

end BCHM.Bounded
end
end

/-! A single normal crossings test for all nonnegative weights of a finite
family of systems. The fixed divisors are first obtained on the common
graph and then pulled up to a simultaneous resolution. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded

variable {k : Type u} [Field k] {X Y Z W : Variety k}
  {n p : ℕ} {K B : Divisor X}

private theorem cleanPrime {a : Modification Y X} (P : Prime Y)
    (h : IsoAt a.f (a.f P.val)) : Order.coheight (a.f P.val) = 1 := by
  obtain ⟨U, hU, _⟩ := h
  let Q : (a.f ⁻¹ᵁ U).toScheme := ⟨P.val, hU⟩
  calc
    _ = Order.coheight ((a.f ∣_ U) Q) := by
      rw [← morphismRestrict_base_coe a.f U Q]
      exact coheight_eq_of_isOpenImmersion U.ι
    _ = Order.coheight Q := coheight_eq_of_isOpenImmersion (a.f ∣_ U)
    _ = Order.coheight P.val := (coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ U).ι).symm
    _ = 1 := P.property

private theorem resolvePrimes [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (S : Finset (Prime X)) :
    ∃ (Y : Variety k) (a : Modification Y X) (T : Closeds Y.S), IsNormal Y.S ∧
      Smooth Y.toSpec ∧ (∀ y, StrictAt Y.S T y) ∧
      ∀ Q : Prime Y, Q.val ∉ T → ∃ P : Prime X, a.f Q.val = P.val ∧ P ∉ S := by
  have : Fact p.Prime := ⟨hp⟩
  have hf : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let Z : Closeds X.S := ⟨⋃ P ∈ S, P.locus, isClosed_biUnion_finset fun _ _ =>
    isClosed_closure⟩
  have hz : Z ≠ ⊤ := by
    intro he
    have hm : genericPoint X.S ∈ ⋃ P ∈ S, P.locus :=
      show genericPoint X.S ∈ Z from by rw [he]; trivial
    obtain ⟨P, _, hP⟩ := Set.mem_iUnion₂.mp hm
    have heq : P.val = genericPoint X.S :=
      ((specializes_iff_mem_closure.mpr hP).antisymm ((genericPoint_spec X.S).specializes trivial)).eq
    have hc : Order.coheight (genericPoint X.S) = 0 := Order.coheight_top _
    have hp' := P.property
    rw [heq, hc] at hp'
    exact zero_ne_one hp'
  let M : Markings X :=
    ⟨{Z}, fun z h => (Finset.mem_singleton.mp h).symm ▸ hz, ∅, by simp, ∅, ∅, by simp⟩
  have hM : M.closedUnion = Z := by simp [M, Markings.closedUnion]
  have hg : M.GoodOn ⊥ := by simp [Markings.GoodOn, M]
  obtain ⟨Y, a, _, hy, _, _, _, ⟨T, hT, hbad, hs⟩, _⟩ :=
    simultaneousResolution hf hx M ⊥ hg
  refine ⟨Y, a, T, hy, ?_, hs, fun Q hQ => ?_⟩
  · have := Y.locallyFiniteType
    exact smooth_of_isRegular_over_perfectField Y.toSpec
      ((isRegular_iff_regular_stalks Y.S).mpr ⟨inferInstance, fun y => (hs y).1⟩)
  · have hiso : IsoAt a.f (a.f Q.val) := by
      by_contra h
      exact hQ (hbad Q.val h)
    let P : Prime X := ⟨a.f Q.val, cleanPrime Q hiso⟩
    refine ⟨P, rfl, fun hp => hQ (hT ?_)⟩
    rw [hM]
    change P.val ∈ ⋃ P ∈ S, P.locus
    exact Set.mem_iUnion₂.mpr ⟨P, hp, subset_closure (Set.mem_singleton _)⟩

/-- Resolved data with a crepant, possibly signed boundary. -/
structure ResolvedSystems (K B : Divisor X) (M : Fin n → Mark X) where
  Y : Variety k
  a : Modification Y X
  L : Divisor Y
  G : Divisor Y
  F : Fin n → Divisor Y
  smooth : Smooth Y.toSpec
  base : SubPair L G
  pushes : PushesTo a L K
  crepant : PullsTo a (K+B) (L+G)
  rep : ∀ i, Represents a (M i) (F i)
  supported : ∀ A : Divisor Y, (∀ P, G P = 0 → (∀ i, F i P = 0) → A P = 0) →
    ∀ x, SNCAt A x

theorem ResolvedSystems.snc {M : Fin n → Mark X} (R : ResolvedSystems K B M)
    (w : Fin n → ℝ) : ∀ x, SNCAt (R.G + ∑ i, w i • R.F i) x := by
  apply R.supported
  intro P hG hF
  simp [hG, hF]

theorem resolveSubpairSystems [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (h : SubPair K B) (M : Fin n → Mark X) : Nonempty (ResolvedSystems K B M) := by
  have hx := h.1
  obtain ⟨Y, a, hy, hF⟩ := principalizeList hp hx M
  choose F hr using hF
  obtain ⟨L, ⟨hL, hpush⟩, _⟩ := canonicalLift a hx hy K h.2.1
  obtain ⟨H, hH, hcart, _⟩ := pullbackExists hx hy a _ h.2.2
  let S := (H-L).support ∪ Finset.univ.biUnion fun i => (F i).support
  obtain ⟨W, b, T, hw, hs, hT, hclean⟩ := resolvePrimes hp hy S
  let c := Resolution.compose a b
  obtain ⟨J, ⟨hJ, hpush'⟩, _⟩ := canonicalLift b hy hw L hL
  obtain ⟨A, hA, hcart', hpA⟩ := pullbackExists hy hw b H hcart
  choose D hd hD using fun i => (hr i).lift hy hw (b := b) (c := c) rfl
  refine ⟨⟨W, c, J, A-J, D, hs, ⟨hw, hJ, by simpa using hcart'⟩,
    PushesTo.compose rfl hx hy hpush hpush', ?_, hd, fun _ hsupp x => ?_⟩⟩
  · simpa using (PullsTo.compose (c := c) rfl hx hy hH hA h.2.2)
  · refine Session4.sncAtOfStrictAt hw T _ ?_ x (hT x)
    simp only [support, Set.iUnion_subset_iff]
    intro Q hQ
    suffices hQT : Q.val ∈ T from closure_minimal (Set.singleton_subset_iff.mpr hQT) T.isClosed
    by_contra hn
    obtain ⟨P, hp, hp'⟩ := hclean Q hn
    have hbase := Finsupp.notMem_support_iff.mp (show P ∉ (H-L).support from
      fun hm => hp' (Finset.mem_union_left _ hm))
    have hmark (i) : D i Q = 0 := by
      rw [coeffSource hy hw (hr i).1 (hD i Q) P hp]
      exact Finsupp.notMem_support_iff.mp (fun hm =>
        hp' (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm⟩)))
    rw [Finsupp.sub_apply] at hbase
    exact Finsupp.mem_support_iff.mp hQ (hsupp Q
      (by rw [Finsupp.sub_apply, hpA P Q hp, hpush' P Q hp, hbase]) hmark)

theorem resolveSystems [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (h : RationalPair K B) (M : Fin n → Mark X) : Nonempty (ResolvedSystems K B M) :=
  resolveSubpairSystems hp h.1.1 M

variable {M : Fin n → Mark X}

theorem orderBelow (hx : IsNormal X.S) (hy : IsNormal Y.S) (hz : IsNormal Z.S)
    {a : Modification Y X} {b : Modification Z Y} {c : Modification Z X}
    (hc : b.f ≫ a.f = c.f) {Q : Prime Z} {P : Prime Y} (hP : b.f Q.val = P.val)
    {L : Mark X} {v : ℝ} (h : MarkOrder c Q L v) : MarkOrder a P L v := by
  obtain ⟨u, hu, hm⟩ := h
  obtain ⟨D, hd, hcart, _⟩ := pullbackExists hx hy a _ (qCartierReal L.rational)
  have hv := (pullCoeffComposite hc hx hy (qCartierReal L.rational) hd Q u).mpr hu
  have he (s : X.F) : ord Q (c.pull s) = ord P (a.pull s) := by
    rw [← a.pull_comp b c hc, b.ord_pull hy hz Q P hP]
  simp_rw [he] at hm
  exact ⟨u, by rw [coeffSource hy hz hcart hv P hP]; exact hd P, hm⟩

theorem discrepancyBelow [IsAlgClosed k] (h : SubPair K B)
    (hy : IsNormal Y.S) (hz : IsNormal Z.S)
    {a : Modification Y X} {b : Modification Z Y} {c : Modification Z X}
    (hc : b.f ≫ a.f = c.f) {Q : Prime Z} {P : Prime Y} (hP : b.f Q.val = P.val)
    {d : ℝ} (hd : LogDiscrepancy c K B Q d) : LogDiscrepancy a K B P d := by
  obtain ⟨L, ⟨hl, hp⟩, _⟩ := canonicalLift a h.1 hy K h.2.1
  obtain ⟨J, ⟨hJ, hp'⟩, _⟩ := canonicalLift b hy hz L hl
  obtain ⟨L', hl', hpush, hcoef⟩ := hd
  obtain rfl := (canonicalLift c h.1 hz K h.2.1).unique
    ⟨hl', hpush⟩ ⟨hJ, PushesTo.compose hc h.1 hy hp hp'⟩
  obtain ⟨D, hD, hcart, _⟩ := pullbackExists h.1 hy a _ h.2.2
  have hv := (pullCoeffComposite hc h.1 hy h.2.2 hD Q _).mpr hcoef
  have heq := coeffSource hy hz hcart hv P hP
  rw [hp' P Q hP] at heq
  exact ⟨L, hl, hp, by rw [heq]; exact hD P⟩

private theorem pullsIdentity (hy : IsNormal Y.S) {D : Divisor Y}
    (hc : RCartier D) : PullsTo (Modification.identity Y) D D := by
  intro P
  obtain ⟨v, hv⟩ := (pullbackCoeffUnique hy hy (Modification.identity Y) P D hc).exists
  rwa [identityCoeff _ _ hv] at hv

theorem sncTest [IsAlgClosed k] {J C : Divisor Y}
    (h : SubPair J C) (hs : ∀ x, SNCAt C x) (strict : Bool)
    (hc : ∀ P, if strict then C P < 1 else C P ≤ 1)
    {Z : Variety k} (hz : IsNormal Z.S) (b : Modification Z Y) (Q : Prime Z) :
    ∃ d, LogDiscrepancy b J C Q d ∧ if strict then 0 < d else 0 ≤ d := by
  cases strict
  · exact ((sncSubLC J C h hs).mpr hc).2 Z hz b Q
  · have hk : Klt J C :=
      (kltOnResolution J C h (Modification.identity Y) h.1 J C h.2.1
        (fun _ _ he => congrArg J (Subtype.ext he)) (pullsIdentity h.1 h.2.2) hs).mpr hc
    obtain ⟨L, hl, hp, hpos⟩ := hk Z hz b
    obtain ⟨u, hu, hlt⟩ := hpos Q
    exact ⟨1 + L Q - u, ⟨L, hl, hp, by simpa using hu⟩, sub_pos.mpr hlt⟩

theorem ResolvedSystems.test [IsAlgClosed k] (h : RationalPair K B)
    (R : ResolvedSystems K B M) :
    ∃ S : Finset (Prime R.Y), ∀ (w : Fin n → ℝ) (strict : Bool),
      TestSystems K B M w strict ↔
        ∀ E ∈ S, ∃ (d : ℝ) (v : Fin n → ℝ), LogDiscrepancy R.a K B E d ∧
        (∀ i, MarkOrder R.a E (M i) (v i)) ∧
        if strict then ∑ i, w i * v i < d else ∑ i, w i * v i ≤ d := by
  have hy := R.base.1
  let S := R.G.support ∪ Finset.univ.biUnion fun i => (R.F i).support
  refine ⟨S, fun w strict => ⟨fun ht E _ => ht R.Y hy R.a E, fun ht => ?_⟩⟩
  let C := R.G + ∑ i, w i • R.F i
  have hC : SubPair R.L C := by
    refine ⟨hy, R.base.2.1, ?_⟩
    unfold C
    rw [← add_assoc]
    exact Session1.realAdd R.base.2.2 (Session1.realSum _ _ fun i =>
      Session1.realSmul (R.rep i).1 _)
  have hbound (P) : if strict then C P < 1 else C P ≤ 1 := by
    have happly : C P = R.G P + ∑ i, w i * R.F i P := by
      simp only [C, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [happly]
    by_cases hp : P ∈ S
    · obtain ⟨d, v, hd, hv, hle⟩ := ht P hp
      have hdisc : LogDiscrepancy R.a K B P (1 - R.G P) := by
        refine ⟨R.L, R.base.2.1, R.pushes, ?_⟩
        convert R.crepant P using 1
        rw [Finsupp.add_apply]
        ring
      have he (i) : v i = R.F i P :=
        (hv i).unique h.1.1.1 hy ((R.rep i).2 _ hy (Modification.identity R.Y) R.a
          (Category.id_comp _) P _ (pullsIdentity hy (R.rep i).1 P))
      rw [discUnique h.1.1 hy hd hdisc] at hle
      simp_rw [he] at hle
      cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hle ⊢ <;> linarith
    · have h0 : R.G P = 0 := Finsupp.notMem_support_iff.mp
        (fun hm => hp (Finset.mem_union_left _ hm))
      have hv0 (i) : R.F i P = 0 := Finsupp.notMem_support_iff.mp
        (fun hm => hp (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm⟩)))
      simp [h0, hv0]
  intro Z hz c E
  obtain ⟨W, b, d, hw, hcomm⟩ := commonModel h.1.1.1 R.a c
  let e := Resolution.compose R.a b
  have he : d.f ≫ c.f = e.f := hcomm.symm
  obtain ⟨Q, hQ⟩ := (d.primeOver hz E).exists
  obtain ⟨δ, _, hδ⟩ := discPositive h.1 hw e Q
  choose v hv using fun i => (pullbackCoeffUnique hy hw b Q _ (R.rep i).1).exists
  have hdisc := (crepantDiscrepancy R.a b e rfl hw K B R.L R.G h.1.1
    R.base R.pushes R.crepant Q δ).mpr hδ
  refine ⟨δ, v, discrepancyBelow h.1.1 hz hw he hQ hδ, fun i =>
    orderBelow h.1.1.1 hz hw he hQ ((R.rep i).2 W hw b e rfl Q _ (hv i)), ?_⟩
  obtain ⟨z, hz', hpos⟩ := sncTest hC (R.snc w) strict hbound hw b Q
  rw [discUnique hC hw hz'
    (discSub hdisc (coeffSum Finset.univ fun i => coeffSmul (hv i) (w i)))] at hpos
  cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpos ⊢ <;> linarith

end BCHM.Bounded
end
end

/-! Twisting a finite list of Cartier divisors by the same ample power
so that their minimum becomes the order of a single finite system. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace BCHM.Session1
open scoped Classical
universe u
namespace BCHM.Bounded

attribute [local instance] Variety.scalars

variable {k : Type u} [Field k] {X Y Z : Variety k} {π : X.S ⟶ Z.S}
  {D H : Divisor X} {ι : Type}

private theorem localClearShift [IsAffine Z.S] (hx : IsNormal X.S)
    (ha : AmpleCartier π H) (hc : Cartier D) (x : X.S) :
    ∃ (r : ℕ) (V : X.S.Opens), 0 < r ∧ x ∈ V ∧
    ∀ n : ℕ, 0 < n → ∃ s : X.F, s ≠ 0 ∧
      (∀ P, D P ≤ (ord P s : ℝ) + ((r*n) • H) P) ∧
      (∀ P : Prime X, P.val ∈ V → D P = (ord P s : ℝ) + ((r*n) • H) P) := by
  obtain ⟨m, t, W, hm, ht, hxW, hW, hgen⟩ := ha.2 ⟨⊤, isAffineOpen_top _⟩ x trivial
  have ht0 := ((hgen x).mp hxW).2.1
  have htW (P : Prime X) (hP : P.val ∈ W) : (ord P t : ℝ) + (m • H) P = 0 := by
    obtain ⟨_, V, hV, he⟩ := ((hgen _).mp hP).2
    simpa only [Finsupp.smul_apply, nsmul_eq_mul] using he P hV
  have ht' (P : Prime X) (_ : P.val ∈ (⊤ : X.S.Opens)) (hP : P.val ∉ W) :
      0 < (ord P t : ℝ) + (m • H) P := by
    rw [Finsupp.smul_apply, nsmul_eq_mul]
    exact generator_boundary ht0 ht P trivial (fun h => hP ((hgen _).mpr ⟨trivial, h⟩))
  obtain ⟨s, hj, hf0, U, hxU, he⟩ := chart_section hx (cartier_neg hc) hW hxW
  obtain ⟨l, hl⟩ := clear_poles (-D) (m • H) _ t hf0 ht0 hj htW ht'
  refine ⟨(l+1)*m, W ⊓ U, Nat.mul_pos (Nat.succ_pos _) hm, ⟨hxW, hxU⟩, fun n hn => ?_⟩
  let p := (l+1)*n
  have hlp : l ≤ p := by
    exact (Nat.le_succ l).trans (Nat.le_mul_of_pos_right _ hn)
  have heq (P : Prime X) :
      (ord P (s*t^p) : ℝ) + (((l+1)*m*n) • H) P =
      (ord P s : ℝ) + p * ((ord P t : ℝ) + (m • H) P) := by
    simp only [ord, Scheme.ord_mul hf0 (pow_ne_zero p ht0), Scheme.ord_pow, Int.cast_add,
      Int.cast_mul, Int.cast_natCast, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_mul, p]
    ring
  refine ⟨_, mul_ne_zero hf0 (pow_ne_zero p ht0), fun P => ?_, fun P hP => ?_⟩
  · have hle := hl P trivial
    have ht0' : 0 ≤ (ord P t : ℝ) + (m • H) P := by
      by_cases hP : P.val ∈ W
      · exact (htW P hP).ge
      exact (ht' P trivial hP).le
    rw [heq]
    rw [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, nsmul_eq_mul, ord,
      Scheme.ord_mul hf0 (pow_ne_zero l ht0), Scheme.ord_pow] at hle
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hle
    have hp := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlp : (l:ℝ) ≤ p) ht0'
    unfold ord at *
    linarith
  · rw [heq, htW P hP.1, mul_zero, add_zero]
    have hu := he P hP.2
    rw [Nat.cast_one, one_mul, Finsupp.neg_apply] at hu
    linarith

private theorem simultaneousClear [IsAffine Z.S] [Fintype ι] (hx : IsNormal X.S)
    (ha : AmpleCartier π H) (D : ι → Divisor X) (hc : ∀ i, Cartier (D i)) :
    ∃ (F : Divisor X) (L : ι → Finset X.F), (∃ n : ℕ, 0 < n ∧ F = n • H) ∧ Cartier F ∧
      (∀ i, ∀ s ∈ L i, s ≠ 0 ∧ ∀ P, D i P ≤ (ord P s : ℝ) + F P) ∧
      ∀ i (x : X.S), ∃ s ∈ L i, ∃ V : X.S.Opens, x ∈ V ∧
        ∀ P : Prime X, P.val ∈ V → D i P = (ord P s : ℝ) + F P := by
  choose r V hr hxV hgen using fun i x => localClearShift hx ha (hc i) x
  have := X.compact
  choose S hS using fun i => isCompact_univ.elim_finite_subcover
    (fun x => (V i x : Set X.S)) (fun x => (V i x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxV i x⟩)
  let N := ∏ i, ∏ x ∈ S i, r i x
  have hN : 0 < N := Finset.prod_pos fun i _ => Finset.prod_pos fun x _ => hr i x
  have he (i) (x : S i) : ∃ s : X.F, s ≠ 0 ∧
      (∀ P, D i P ≤ (ord P s : ℝ) + (N • H) P) ∧
      (∀ P : Prime X, P.val ∈ V i x.val → D i P = (ord P s : ℝ) + (N • H) P) := by
    obtain ⟨n, hn⟩ := (show r i x.val ∣ N from dvd_trans (Finset.dvd_prod_of_mem _ x.property)
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
    rw [hn]
    exact hgen i x.val n (Nat.pos_of_ne_zero fun he => hN.ne' (by rw [hn, he, Nat.mul_zero]))
  choose s hs hlow heq using he
  refine ⟨N • H, fun i => Finset.univ.image (s i), ⟨N,hN,rfl⟩, ?_, ?_, fun i x => ?_⟩
  · intro x
    obtain ⟨U, f, hxU, hf, he⟩ := ha.1 x
    exact ⟨U, f^N, hxU, pow_ne_zero _ hf, fun P hP => by
      simp [ord, he P hP, nsmul_eq_mul]⟩
  · intro i f hf
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨hs i x, hlow i x⟩
  · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hS i (Set.mem_univ x))
    exact ⟨_, Finset.mem_image_of_mem (s i) (Finset.mem_univ ⟨y, hy⟩), V i y, hxy, heq i ⟨y,hy⟩⟩

theorem orderOnSpan (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (a : Modification Y X) (E : Prime Y) {S : Set X.F} {b : ℝ}
    (h : ∀ s ∈ S, s ≠ 0 → b ≤ (ord E (a.pull s) : ℝ))
    (s : X.F) (hs : s ∈ Submodule.span k S) :
    s ≠ 0 → b ≤ (ord E (a.pull s) : ℝ) := by
  induction hs using Submodule.span_induction with
  | mem x hx' => exact h _ hx'
  | zero => exact fun hn => (hn rfl).elim
  | add x y _ _ ih ih' =>
    intro hxy
    by_cases h₁ : x = 0
    · rw [h₁, zero_add] at hxy ⊢
      exact ih' hxy
    by_cases h₂ : y = 0
    · rw [h₂, add_zero] at hxy ⊢
      exact ih hxy
    have := primeStalkDVR hy E
    have hne := (map_ne_zero_iff a.pull a.pull.injective).mpr hxy
    rw [map_add] at hne ⊢
    refine (le_min (ih h₁) (ih' h₂)).trans ?_
    exact_mod_cast Scheme.ord_add (x := E.val) hne
  | smul c x _ ih =>
    rw [Algebra.smul_def]
    intro hn
    obtain ⟨hc, hx'⟩ := mul_ne_zero_iff.mp hn
    have hconst : algebraMap k X.F c ∈ Submodule.span k ({1} : Set X.F) :=
      Submodule.mem_span_singleton.mpr ⟨c, by simp [Algebra.smul_def]⟩
    have he := (pullbackCoeffUnique hx hy a E 0 realZero).unique
      (coeffPrincipal (constantPrincipal _ hconst hc)) (coeffZero a E)
    rw [map_mul, ord, Scheme.ord_mul ((map_ne_zero_iff a.pull a.pull.injective).mpr hc)
      ((map_ne_zero_iff a.pull a.pull.injective).mpr hx'), Int.cast_add]
    unfold ord at he
    rw [he, zero_add]
    exact ih hx'

private theorem memberOrder (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {a : Modification Y X} {E : Prime Y} {F : Divisor X} {s : X.F} {b v : ℝ}
    (hF : Cartier F) (hD : Cartier D) (hb : PullbackCoeff a F E b)
    (hv : PullbackCoeff a D E v) (hs : s ≠ 0) :
    ((∀ P, D P ≤ (ord P s : ℝ) + F P) → v ≤ b + (ord E (a.pull s) : ℝ)) ∧
    (∀ V : X.S.Opens, a.f E.val ∈ V →
      (∀ P : Prime X, P.val ∈ V → D P = (ord P s : ℝ) + F P) →
      v = b + (ord E (a.pull s) : ℝ)) := by
  obtain ⟨G, hG, _⟩ := principalExists s hs
  have hCart : Cartier G := fun _ => ⟨⊤, s, trivial, hs, fun P _ => hG.2 P⟩
  have hr := realSub (realAdd (realCartier hF) (realCartier hCart)) (realCartier hD)
  have hc : PullbackCoeff a (F+G-D) E (b + (ord E (a.pull s) : ℝ) - v) := by
    simpa [sub_eq_add_neg] using coeffLinear (coeffAdd hb (coeffPrincipal hG)) hv (-1)
  refine ⟨fun h => ?_, fun V hV he => ?_⟩
  · refine sub_nonneg.mp (coeffNonneg hx hy hr (fun P => ?_) hc)
    rw [Finsupp.sub_apply, Finsupp.add_apply, hG.2, Finsupp.zero_apply, add_comm]
    exact sub_nonneg.mpr (h P)
  · have hz : PullbackCoeff a (F+G-D) E 0 :=
      ⟨V, 0, 0, 0, hV, fun i => Fin.elim0 i, fun P hP => by
        simp [he P hP, hG.2, add_comm], by simp⟩
    exact (sub_eq_zero.mp ((pullbackCoeffUnique hx hy a E _ hr).unique hc hz)).symm

theorem minimumMarkOver [Fintype ι] [Nonempty ι] [IsAffine Z.S]
    (hx : IsNormal X.S) (ha : AmpleCartier π H)
    (D : ι → Divisor X) (hc : ∀ i, Cartier (D i)) (he : ∀ i, 0 ≤ D i) :
    ∃ M : Mark X, (∃ n : ℕ, 0 < n ∧ M.G = n • H) ∧
      ∀ (Y : Variety k), IsNormal Y.S → ∀ (a : Modification Y X)
      (E : Prime Y) (v : ι → ℝ), (∀ i, PullbackCoeff a (D i) E (v i)) →
      ∀ j, (∀ i, v j ≤ v i) → MarkOrder a E M (v j) := by
  obtain ⟨F, L, hN, hF, hsec, hgen⟩ := simultaneousClear hx ha D hc
  let S := Finset.univ.biUnion L
  have hne : Submodule.span k (S : Set X.F) ≠ ⊥ := by
    intro h
    let i := Classical.arbitrary ι
    obtain ⟨f, hf, _⟩ := hgen i (genericPoint X.S)
    have hf' : f ∈ Submodule.span k (S : Set X.F) :=
      Submodule.subset_span (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hf⟩)
    exact (hsec i f hf).1 (by simpa [h] using hf')
  have heff (s : X.F) (hs : s ∈ Submodule.span k (S : Set X.F)) (h : s ≠ 0)
      (P : Prime X) : 0 ≤ F P + (ord P s : ℝ) := by
    apply neg_le_iff_add_nonneg'.mp
    refine orderOnSpan hx hx (Modification.identity X) P ?_ s hs h
    intro f hf _
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hf
    exact neg_le_iff_add_nonneg.mpr ((he i P).trans ((hsec i f hi).2 P))
  refine ⟨⟨F, Submodule.span k (S : Set X.F), Module.Finite.iff_fg.mpr ⟨S, rfl⟩,
    hne, ⟨1, one_pos, by simpa using hF⟩, heff⟩, hN, fun Y hy a E v hv j hj => ?_⟩
  obtain ⟨b, hb⟩ := (pullbackCoeffUnique hx hy a E _ (realCartier hF)).exists
  refine ⟨b, hb, ?_, ?_⟩
  · obtain ⟨s, hs, V, hV, hval⟩ := hgen j (a.f E.val)
    have hs' := (hsec j s hs).1
    exact ⟨s, Submodule.subset_span (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hs⟩),
      hs', (memberOrder hx hy hF (hc j) hb (hv j) hs').2 V hV hval⟩
  · rintro _ ⟨s, hs, hs', rfl⟩
    rw [add_comm, ← sub_le_iff_le_add]
    refine orderOnSpan hx hy a E (S := S) ?_ s hs hs'
    intro f hf hf0
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hf
    rw [sub_le_iff_le_add, add_comm]
    exact (hj i).trans ((memberOrder hx hy hF (hc i) hb (hv i) hf0).1 (hsec i f hi).2)

theorem minimumMark [Fintype ι] [Nonempty ι] [IsAffine Z.S]
    (hx : IsNormal X.S) (ha : Ample π H)
    (D : ι → Divisor X) (hc : ∀ i, Cartier (D i)) (he : ∀ i, 0 ≤ D i) :
    ∃ M : Mark X, ∀ (Y : Variety k), IsNormal Y.S → ∀ (a : Modification Y X)
      (E : Prime Y) (v : ι → ℝ), (∀ i, PullbackCoeff a (D i) E (v i)) →
      ∀ j, (∀ i, v j ≤ v i) → MarkOrder a E M (v j) := by
  obtain ⟨r, c, A, hA, _⟩ := ha
  obtain ⟨M, _, hM⟩ := minimumMarkOver hx (hA 0).2 D hc he
  exact ⟨M, hM⟩

private theorem integerCartier (h : Cartier D) (m : ℤ) : Cartier (m • D) := by
  intro x
  obtain ⟨U, f, hx, hf, he⟩ := h x
  exact ⟨U, f^m, hx, zpow_ne_zero _ hf, fun P hP => by
    simp [ord, he P hP, zsmul_eq_mul, Scheme.ord_zpow]⟩

private theorem naturalCartier (h : Cartier D) (m : ℕ) : Cartier (m • D) := by
  simpa using integerCartier h (m : ℤ)

theorem rationalCartierScale (h : QCartier D) (s : ℚ) :
    QCartier ((s : ℝ) • D) := by
  obtain ⟨m, hm, h⟩ := h
  refine ⟨s.den * m, Nat.mul_pos s.den_pos hm, ?_⟩
  rw [mul_smul, smul_comm m (s : ℝ), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    Rat.cast_def, mul_div_cancel₀ _ (by exact_mod_cast s.den_ne_zero : (s.den : ℝ) ≠ 0),
    Int.cast_smul_eq_zsmul]
  exact integerCartier h _

theorem commonCartierMultiple [Fintype ι] {D : ι → Divisor X} (h : ∀ i, QCartier (D i)) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, Cartier (N • D i) := by
  choose m hm hcart using h
  refine ⟨∏ i, m i, Finset.prod_pos (fun i _ => hm i), fun i => ?_⟩
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  rw [hr, Nat.mul_comm, mul_smul]
  exact naturalCartier (hcart i) r

theorem rationalCartierSum [Fintype ι] {D : ι → Divisor X} (h : ∀ i, QCartier (D i)) :
    QCartier (∑ i, D i) := by
  obtain ⟨N, hn, hc⟩ := commonCartierMultiple h
  refine ⟨N, hn, ?_⟩
  rw [Finset.smul_sum]
  suffices aux : ∀ S : Finset ι, Cartier (∑ i ∈ S, N • D i) from aux Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact fun x => ⟨⊤, 1, trivial, one_ne_zero, by simp [ord, Scheme.ord_one]⟩
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact cartier_add (hc i) ih

end BCHM.Bounded
end
end

/-! Removing the fixed divisor leaves a free system on the smooth model. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded

attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y Z : Variety k}
  {n p : ℕ} {K B D : Divisor X} {M : Mark X} {a : Modification Y X} {F : Divisor Y}

theorem Represents.value (h : Represents a M F) (hy : IsNormal Y.S) (P : Prime Y) :
    MarkOrder a P M (F P) := by
  obtain ⟨z, hz⟩ := (pullbackCoeffUnique hy hy (Modification.identity Y) P _ h.1).exists
  rw [identityCoeff _ _ hz] at hz
  exact h.2 Y hy _ a (Category.id_comp _) P _ hz

theorem Represents.residual [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (hy : Graphs.Regular Y) (h : Represents a M F) :
    ∃ U : Dilution.FreeSystem Y, ∀ (G : Divisor Y), 0 ≤ G →
      (∃ s ∈ U.V, Principal (G - U.D) s) →
        ∃ D : Divisor X, 0 ≤ D ∧ (∃ s ∈ M.V, Principal (D - M.G) s) ∧
          RCartier D ∧ PullsTo a D (F + G) := by
  have hn := hy.normal
  obtain ⟨A, hA, hr, _⟩ := pullbackExists hx hn a _ (qCartierReal M.rational)
  let L : X.F →ₗ[k] Y.F := (AlgEquiv.ofCommutes a.pull a.pull_constants).toLinearMap
  have hval (P) : IsLeast {r : ℝ | ∃ f ∈ M.V, f ≠ 0 ∧
      r = A P + (ord P (a.pull f) : ℝ)} (F P) := by
    obtain ⟨z, hz, hm⟩ := h.value hn P
    rwa [(pullbackCoeffUnique hx hn a P _ (qCartierReal M.rational)).unique hz (hA P)] at hm
  have hcart : Cartier (A - F) := by
    apply hy.integralCartier
    intro P
    obtain ⟨f, _, _, he⟩ := (hval P).1
    refine ⟨-ord P (a.pull f), ?_⟩
    rw [Finsupp.sub_apply, he, Int.cast_neg]
    ring
  have heff (s : Y.F) (hs : s ∈ M.V.map L) (hs0 : s ≠ 0) (P : Prime Y) :
      0 ≤ (A-F) P + (ord P s : ℝ) := by
    obtain ⟨f, hf, rfl⟩ := hs
    have hne : f ≠ 0 := fun he => hs0 (by rw [he, map_zero])
    have hle : F P ≤ A P + (ord P (a.pull f) : ℝ) := (hval P).2 ⟨f, hf, hne, rfl⟩
    change 0 ≤ (A-F) P + (ord P (a.pull f) : ℝ)
    rw [Finsupp.sub_apply]
    linarith
  let J : Mark Y := {
    G := A-F
    V := M.V.map L
    finite := by have := M.finite; exact Module.Finite.map _ _
    ne := by
      obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot M.ne
      intro he
      have hmem : L s ∈ M.V.map L := Submodule.mem_map_of_mem hs
      rw [he, Submodule.mem_bot] at hmem
      exact (map_ne_zero_iff a.pull a.pull.injective).mpr hs0 hmem
    rational := ⟨1, one_pos, by simpa using hcart⟩
    effective := heff }
  have hzero (Z : Variety k) (hz : IsNormal Z.S) (b : Modification Z Y) (E) :
      MarkOrder b E J 0 := by
    obtain ⟨u, hu⟩ := (pullbackCoeffUnique hn hz b E A hr).exists
    obtain ⟨v, hv⟩ := (pullbackCoeffUnique hn hz b E F h.1).exists
    let c := Resolution.compose a b
    obtain ⟨d, hd, hm⟩ := h.2 Z hz b c rfl E v hv
    have he := (pullbackCoeffUnique hx hz c E _ (qCartierReal M.rational)).unique hd
      ((pullCoeffComposite (c := c) rfl hx hn (qCartierReal M.rational) hA E u).mp hu)
    rw [he] at hm
    refine ⟨u-v, ?_, ?_, ?_⟩
    · change PullbackCoeff b (A-F) E (u-v)
      simpa [sub_eq_add_neg] using coeffLinear hu hv (-1)
    · obtain ⟨f, hf, hf0, hf'⟩ := hm.1
      refine ⟨L f, Submodule.mem_map_of_mem hf, (map_ne_zero_iff a.pull a.pull.injective).mpr hf0, ?_⟩
      change 0 = u-v + (ord E (c.pull f) : ℝ)
      linarith
    · rintro _ ⟨s, ⟨f, hf, rfl⟩, hs, rfl⟩
      have hf0 : f ≠ 0 := fun h => hs (by rw [h, map_zero])
      have hle : v ≤ u + (ord E (c.pull f) : ℝ) := hm.2 ⟨f, hf, hf0, rfl⟩
      change 0 ≤ u-v + (ord E (c.pull f) : ℝ)
      linarith
  have hsec (s : Y.F) (hs : s ∈ J.V) : IsSection J.G ⊤ 1 s := by
    by_cases hs0 : s = 0
    · exact Or.inl hs0
    apply (unroundedSectionTest _ _ _ _ hs0).mpr
    intro P _
    rw [Nat.cast_one, one_mul, add_comm]
    exact J.effective s hs hs0 P
  refine ⟨⟨J.G, hcart, J.V, J.finite, hsec, freeOfTrivialOrders hp hn J hzero⟩, ?_⟩
  rintro G _ ⟨s, ⟨f, hf, rfl⟩, hpr⟩
  have hf0 : f ≠ 0 := fun h => hpr.1 (by rw [h, map_zero])
  obtain ⟨D, hd, _⟩ := principalExists f hf0
  have hc : Cartier D := fun _ => ⟨⊤, f, trivial, hd.1, fun P _ => hd.2 P⟩
  refine ⟨M.G+D, fun P => ?_, ⟨f, hf, by simpa using hd⟩,
    Session1.realAdd (qCartierReal M.rational) (Session1.realCartier hc), fun P => ?_⟩
  · rw [Finsupp.add_apply, hd.2]
    exact M.effective f hf hf0 P
  · have he := hpr.2 P
    change (G-(A-F)) P = (ord P (a.pull f) : ℝ) at he
    convert coeffAdd (hA P) (coeffPrincipal (a := a) (E := P) hd) using 1
    rw [Finsupp.sub_apply, Finsupp.sub_apply] at he
    rw [Finsupp.add_apply]
    linarith

end BCHM.Bounded
end
end

/-! Extracting many members at once. The sum of the errors in replacing
fixed orders by actual orders is bounded by a constant times the remaining
discrepancy. In particular all errors vanish on a computing place. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Bounded

variable {k : Type u} [Field k] {X Y Z : Variety k}
  {n p : ℕ} {K B : Divisor X} {M : Fin n → Mark X}

theorem ResolvedSystems.reducedSubpair [IsAlgClosed k] (h : SubPair K B)
    (R : ResolvedSystems K B M) :
    ∃ T : Divisor R.Y, Dilution.ReducedSNC T ∧
      ∀ w, TestSystems K B M w false → R.G + ∑ i, w i • R.F i ≤ T := by
  let S := R.G.support ∪ Finset.univ.biUnion fun i => (R.F i).support
  let T : Divisor R.Y := ∑ P ∈ S, P.divisor
  have hd (P) : T P = if P ∈ S then 1 else 0 := by
    simp [T, Prime.divisor, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have h0 (P) (hG : R.G P = 0) (hF : ∀ i, R.F i P = 0) : T P = 0 := by
    simp [hd, S, hG, hF]
  refine ⟨T, ⟨fun P => by rw [hd]; split <;> simp, R.supported _ h0⟩,
    fun w hw P => ?_⟩
  have heq : (R.G + ∑ i, w i • R.F i) P = R.G P + ∑ i, w i * R.F i P := by
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [heq, hd]
  split
  next hp =>
    obtain ⟨d, v, hd, hv, hle⟩ := hw R.Y R.base.1 R.a P
    have hdisc : LogDiscrepancy R.a K B P (1 - R.G P) := by
      refine ⟨R.L, R.base.2.1, R.pushes, ?_⟩
      convert R.crepant P using 1
      rw [Finsupp.add_apply]
      ring
    have he (i) : v i = R.F i P :=
      (hv i).unique h.1 R.base.1 ((R.rep i).value R.base.1 P)
    change ∑ i, w i * v i ≤ d at hle
    rw [discUnique h R.base.1 hd hdisc] at hle
    simp_rw [he] at hle
    linarith
  next hp =>
    have hG : R.G P = 0 := Finsupp.notMem_support_iff.mp
      (fun hm => hp (Finset.mem_union_left _ hm))
    have hF (i) : R.F i P = 0 := Finsupp.notMem_support_iff.mp
      (fun hm => hp (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm⟩)))
    simp [hG, hF]

private theorem ResolvedSystems.reduced [IsAlgClosed k] (h : RationalPair K B)
    (R : ResolvedSystems K B M) :
    ∃ T : Divisor R.Y, Dilution.ReducedSNC T ∧
      ∀ w, TestSystems K B M w false → R.G + ∑ i, w i • R.F i ≤ T :=
  R.reducedSubpair h.1.1

private theorem abovePrime (hx : IsNormal X.S) (hy : IsNormal Y.S) (hz : IsNormal Z.S)
    {a : Modification Y X} {b : Modification Z Y} {c : Modification Z X}
    (hc : b.f ≫ a.f = c.f) {Q : Prime Z} {P : Prime Y} (hP : b.f Q.val = P.val)
    {D : Divisor X} {v : ℝ} (hr : RCartier D) (hv : PullbackCoeff a D P v) :
    PullbackCoeff c D Q v := by
  obtain ⟨A, hA, hrA, _⟩ := pullbackExists hx hy a D hr
  obtain ⟨z, hz'⟩ := (pullbackCoeffUnique hx hz c Q D hr).exists
  have he := coeffSource hy hz hrA ((pullCoeffComposite hc hx hy hr hA Q _).mpr hz') P hP
  rw [he] at hz'
  rwa [(pullbackCoeffUnique hx hy a P D hr).unique hv (hA P)]

/-- A bound uniform in the number of members and the test weights. -/
theorem memberError [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (h : RationalPair K B) (M : Fin n → Mark X) :
    ∃ b d : ℕ, 0 < b ∧ ∀ r : ℕ, d < r → ∃ A : Fin n → Fin r → Divisor X,
      (∀ i j, 0 ≤ A i j ∧ (∃ f ∈ (M i).V, Principal (A i j - (M i).G) f) ∧
        RCartier (A i j)) ∧
      (∀ (Z : Variety k), IsNormal Z.S → ∀ (c : Modification Z X) (E : Prime Z)
        (i : Fin n), ∃ j v, MarkOrder c E (M i) v ∧ PullbackCoeff c (A i j) E v) ∧
      ∀ w, TestSystems K B M w false → ∀ (Z : Variety k), IsNormal Z.S →
      ∀ (c : Modification Z X) (E : Prime Z) (δ : ℝ) (v : Fin n → ℝ)
        (y : Fin n → Fin r → ℝ), LogDiscrepancy c K B E δ →
        (∀ i, MarkOrder c E (M i) (v i)) →
        (∀ i j, PullbackCoeff c (A i j) E (y i j)) →
        ∑ i, ∑ j, (y i j - v i) ≤ b * (δ - ∑ i, w i * v i) := by
  obtain ⟨R⟩ := resolveSystems hp h M
  have hx := h.1.1.1
  have hr : Graphs.Regular R.Y := fun y => (R.snc 0 y).1
  obtain ⟨T, hT, hbound⟩ := R.reduced h
  choose U hU using fun i => (R.rep i).residual hp hx hr
  obtain ⟨d, hd⟩ : ∃ d : ℕ, topologicalKrullDim R.Y.S = d := ⟨_, R.Y.genericDimension.2⟩
  obtain ⟨b, hb, ha⟩ := Dilution.simultaneousAverage hp R.smooth hd
    R.L T R.base.2.1 hT U
  refine ⟨b, d, hb, fun r hr' => ?_⟩
  obtain ⟨D, hD, _, hinc, hsum⟩ := ha (fun _ => r)
  choose A hA using fun i j => hU i _ (hD i j).1 (hD i j).2
  refine ⟨A, fun i j => ⟨(hA i j).1, (hA i j).2.1, (hA i j).2.2.1⟩,
    fun Z hz c E i => ?_, fun w hw Z hz c E δ v y hδ hv hy => ?_⟩
  · obtain ⟨W, f, g, hW, hcomm⟩ := commonModel hx R.a c
    let e := Resolution.compose R.a f
    have he : g.f ≫ c.f = e.f := hcomm.symm
    obtain ⟨Q, hQ⟩ := (g.primeOver hz E).exists
    obtain ⟨j, hj⟩ : ∃ j, f.f Q.val ∉ support (D i j) := by
      by_contra! hbad
      have hle := (Finset.single_le_sum (f := fun i => ((Finset.univ : Finset (Fin r)).filter
          fun j => f.f Q.val ∈ support (D i j)).card) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans (hinc (f.f Q.val))
      exact hr'.not_ge (by simpa [hbad] using hle)
    have hcl : IsClosed (support (D i j)) :=
      isClosed_biUnion_finset fun _ _ => isClosed_closure
    have hd : PullbackCoeff f (D i j) Q 0 := by
      refine ⟨⟨_, hcl.isOpen_compl⟩, 0, 0, 0, hj, fun i => Fin.elim0 i, fun P hp' => ?_, by simp⟩
      rw [Fin.sum_univ_zero]
      exact Finsupp.notMem_support_iff.mp fun hP =>
        hp' (Set.mem_iUnion₂.mpr ⟨P, hP, subset_closure (Set.mem_singleton _)⟩)
    obtain ⟨t, ht⟩ := (pullbackCoeffUnique R.base.1 hW f Q _ (R.rep i).1).exists
    refine ⟨j, t, orderBelow hx hz hW he hQ ((R.rep i).2 W hW f e rfl Q _ ht), ?_⟩
    have hc := (hA i j).2.2.1
    obtain ⟨u, hu⟩ := (pullbackCoeffUnique hx hz c E _ hc).exists
    have h' := (pullCoeffComposite (a := R.a) (b := f) (c := e) rfl hx R.base.1
      hc (hA i j).2.2.2 Q t).mp (by simpa using coeffAdd ht hd)
    rwa [(pullbackCoeffUnique hx hW e Q _ hc).unique h' (abovePrime hx hz hW he hQ hc hu)]
  obtain ⟨W, f, g, hW, hcomm⟩ := commonModel hx R.a c
  let e := Resolution.compose R.a f
  have he : g.f ≫ c.f = e.f := hcomm.symm
  obtain ⟨Q, hQ⟩ := (g.primeOver hz E).exists
  have hv' (i) : PullbackCoeff f (R.F i) Q (v i) := by
    obtain ⟨t, ht⟩ := (pullbackCoeffUnique R.base.1 hW f Q _ (R.rep i).1).exists
    have hte := orderBelow hx hz hW he hQ ((R.rep i).2 W hW f e rfl Q _ ht)
    rwa [(hv i).unique hx hz hte]
  have hy' (i j) : PullbackCoeff f (D i j) Q (y i j - v i) := by
    have hc := (hA i j).2.2.1
    have ha' := (pullCoeffComposite (a := R.a) (b := f) (c := e) rfl hx R.base.1
      hc (hA i j).2.2.2 Q _).mpr (abovePrime hx hz hW he hQ hc (hy i j))
    simpa [sub_eq_add_neg] using coeffLinear ha' (hv' i) (-1)
  obtain ⟨u, _, hu⟩ := discPositive h.1 hW e Q
  have hd := (crepantDiscrepancy R.a f e rfl hW K B R.L R.G h.1.1 R.base
    R.pushes R.crepant Q u).mpr hu
  rw [discUnique h.1.1 hz (discrepancyBelow h.1.1 hz hW he hQ hu) hδ] at hd
  let C := R.G + ∑ i, w i • R.F i
  have hdc : LogDiscrepancy f R.L C Q (δ - ∑ i, w i*v i) :=
    discSub hd (coeffSum Finset.univ fun i => coeffSmul (hv' i) (w i))
  obtain ⟨z, hz'⟩ := (pullbackCoeffUnique R.base.1 hW f Q _ (hr.realCartier (T-C))).exists
  have hnn := coeffNonneg R.base.1 hW (hr.realCartier (T-C))
    (sub_nonneg.mpr (hbound w hw)) hz'
  have hdt : LogDiscrepancy f R.L T Q (δ - ∑ i, w i*v i - z) := by
    simpa using discSub hdc hz'
  exact (hsum W hW f Q _ _ hdt
    (coeffSum Finset.univ fun i => coeffSum Finset.univ (hy' i))).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ hnn) (Nat.cast_nonneg _))

/-- Every individual member has at least the minimum order. -/
theorem memberLower (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {a : Modification Y X} {E : Prime Y} {v y : ℝ} {J : Mark X} {D : Divisor X}
    (hv : MarkOrder a E J v) (hf : ∃ f ∈ J.V, Principal (D-J.G) f)
    (hD : RCartier D) (hy' : PullbackCoeff a D E y) : v ≤ y := by
  obtain ⟨z, hz, hm⟩ := hv
  obtain ⟨f, hf, hp⟩ := hf
  have hd := coeffAdd hz (coeffPrincipal (a := a) (E := E) hp)
  have hd' : PullbackCoeff a D E (z + ord E (a.pull f)) := by simpa using hd
  rw [(pullbackCoeffUnique hx hy a E _ hD).unique hy' hd']
  exact hm.2 ⟨f, hf, hp.1, rfl⟩

private theorem averageEstimate {b r : ℕ} (hb : 0 < (b : ℝ)) (hr : 0 < (r : ℝ))
    {w v : Fin n → ℝ} {y : Fin n → Fin r → ℝ} {δ : ℝ}
    (hw : ∀ i, w i * b ≤ r) (hy : ∀ i j, v i ≤ y i j)
    (he : ∑ i, ∑ j, (y i j - v i) ≤ b * (δ - ∑ i, w i * v i)) :
    ∑ i, (w i / r) * ∑ j, y i j ≤ δ := by
  have hadd (i) :
      w i / r * ∑ j, y i j = w i * v i + w i / r * ∑ j, (y i j - v i) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, div_mul_cancel₀ _ hr.ne']
    ring
  simp_rw [hadd]
  rw [Finset.sum_add_distrib]
  rw [add_comm, ← le_sub_iff_add_le]
  calc
    _ ≤ ∑ i, (1/(b:ℝ)) * ∑ j, (y i j - v i) := by
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        ((div_le_div_iff₀ hr hb).mpr (by rw [one_mul]; exact hw i))
        (Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hy i j))
    _ ≤ _ := by
      rw [← Finset.mul_sum, one_div, inv_mul_le_iff₀ hb]
      exact he

/-- In a long enough average all the rows remain lc. For each equality
place every single member attains its column minimum. -/
theorem averageList [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (h : RationalPair K B) (M : Fin n → Mark X) {m : ℕ}
    (w : Fin m → Fin n → ℚ) (hw : ∀ i j, 0 ≤ w i j)
    (hlc : ∀ j, TestSystems K B M (fun i => (w j i : ℝ)) false) (N : ℕ) :
    ∃ (r : ℕ) (A : Fin n → Fin r → Divisor X), N < r ∧
      (∀ i j, 0 ≤ A i j ∧ (∃ f ∈ (M i).V, Principal (A i j - (M i).G) f) ∧
        RCartier (A i j)) ∧
      (∀ (Z : Variety k), IsNormal Z.S → ∀ (c : Modification Z X) (E : Prime Z)
        (i : Fin n), ∃ j v, MarkOrder c E (M i) v ∧ PullbackCoeff c (A i j) E v) ∧
      (∀ j, LC K (B + ∑ i, ((w j i : ℝ)/r) • ∑ a, A i a)) ∧
      ∀ j (Y : Variety k), IsNormal Y.S → ∀ (a : Modification Y X) (E : Prime Y)
        (δ : ℝ) (v : Fin n → ℝ), LogDiscrepancy a K B E δ →
        (∀ i, MarkOrder a E (M i) (v i)) → (∑ i, (w j i : ℝ) * v i = δ) →
        ∀ i l, PullbackCoeff a (A i l) E (v i) := by
  obtain ⟨b, d, hb, hA⟩ := memberError hp h M
  obtain ⟨z, hz⟩ := (Set.finite_range (fun i : Fin m × Fin n => (w i.1 i.2 : ℝ) * b)).bddAbove
  obtain ⟨r, hr⟩ := exists_nat_gt (max ((max N d):ℝ) z)
  have hnr' : max N d < r := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hr
  have hnr : N < r := (le_max_left _ _).trans_lt hnr'
  have hr' : 0 < (r:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hnr
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  obtain ⟨A, ha, hgen, he⟩ := hA r ((le_max_right _ _).trans_lt hnr')
  have hm (Y : Variety k) (hy : IsNormal Y.S) (a : Modification Y X) (E : Prime Y)
      (v : Fin n → ℝ) (hv : ∀ i, MarkOrder a E (M i) (v i)) :
      ∃ y : Fin n → Fin r → ℝ, (∀ i j, PullbackCoeff a (A i j) E (y i j)) ∧
        (∀ i j, v i ≤ y i j) := by
    choose y hy' using fun i j => (pullbackCoeffUnique h.1.1.1 hy a E _
      (ha i j).2.2).exists
    exact ⟨y, hy', fun i j => memberLower h.1.1.1 hy (hv i) (ha i j).2.1
      (ha i j).2.2 (hy' i j)⟩
  refine ⟨r, A, hnr, ha, hgen, fun j => ?_, fun j Y hy a E δ v hd hv heq i l => ?_⟩
  · refine ⟨add_nonneg h.1.2.1 (Finset.sum_nonneg fun i _ => smul_nonneg
      (div_nonneg (Rat.cast_nonneg.mpr (hw j i)) hr'.le) (Finset.sum_nonneg
        fun l _ => (ha i l).1)), ⟨h.1.1.1, h.1.1.2.1, ?_⟩, fun Y hy a E => ?_⟩
    · rw [← add_assoc]
      exact Session1.realAdd h.1.1.2.2 (Session1.realSum _ _ fun i => Session1.realSmul
        (Session1.realSum _ _ fun l => (ha i l).2.2) _)
    · obtain ⟨δ, v, hd, hv, _⟩ := hlc j Y hy a E
      obtain ⟨y, hy', hmin⟩ := hm Y hy a E v hv
      have hle (i) : (w j i : ℝ) * b ≤ r :=
        (hz (Set.mem_range_self (f := fun i : Fin m × Fin n => (w i.1 i.2 : ℝ) * b)
          (j,i))).trans ((le_max_right _ _).trans hr.le)
      exact ⟨_, discSub hd (coeffSum Finset.univ fun i =>
        coeffSmul (coeffSum Finset.univ (hy' i)) ((w j i : ℝ)/r)), sub_nonneg.mpr
        (averageEstimate hb' hr' hle hmin (he _ (hlc j) Y hy a E δ v y hd hv hy'))⟩
  · obtain ⟨y, hy', hmin⟩ := hm Y hy a E v hv
    have hle := he _ (hlc j) Y hy a E δ v y hd hv hy'
    rw [heq, sub_self, mul_zero] at hle
    have hnn (i l) := sub_nonneg.mpr (hmin i l)
    have hli : y i l - v i ≤ 0 :=
      (Finset.single_le_sum (f := fun l => y i l - v i) (fun l _ => hnn i l)
        (Finset.mem_univ l)).trans ((Finset.single_le_sum
        (f := fun i => ∑ l, (y i l - v i))
        (fun i _ => Finset.sum_nonneg fun l _ => hnn i l) (Finset.mem_univ i)).trans hle)
    rw [← le_antisymm (sub_nonpos.mp hli) (hmin i l)]
    exact hy' i l

end BCHM.Bounded
end
end

/-! Leading columns. Once the strict row has been chosen, the chart
inequality forces every member of an lc average to attain both minima. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded

attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {n m p : ℕ}
    {K B : Divisor X} {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]
    {C : LeadingChart K B A} {M : Fin n → Mark X}

theorem testPositiveRow [IsAlgClosed k] (h : RationalPair K B)
    {M : Fin (m+1) → Mark X} {e : ℕ → ℕ → ℚ}
    (hlc : ∀ i, TestSystems K B M (rowWeights e i) false)
    (v t : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i) (hs : ∑ i, v i = 1)
    (ht : ∀ i, (t i : ℝ) = ∑ j, (v j : ℝ)*rowWeights e j i) :
    TestSystems K B M (fun i => (t i : ℝ)) false := by
  intro Y hy a E
  obtain ⟨d, u, hd, hu, _⟩ := hlc 0 Y hy a E
  have hle (j) : ∑ i, rowWeights e j i * u i ≤ d := by
    obtain ⟨δ, w, hδ, hw, hle⟩ := hlc j Y hy a E
    have he : w = u := funext fun i => (hw i).unique h.1.1.1 hy (hu i)
    rwa [discUnique h.1.1 hy hδ hd, he] at hle
  refine ⟨d, u, hd, hu, ?_⟩
  change ∑ i, (t i : ℝ) * u i ≤ d
  simp only [ht, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ ∑ j, (v j : ℝ)*d := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hle j) (Rat.cast_pos.mpr (hv j)).le
    _ = d := by rw [← Finset.sum_mul, ← Rat.cast_sum, hs, Rat.cast_one, one_mul]

private theorem liftMember {J : Mark X} {d : ℤ} {t : ℚ} (hc : LeadingColumn C J d t)
    {D : Divisor X} (hD : ∃ s ∈ J.V, Principal (D - J.G) s) :
    ∃ f : A, f ≠ 0 ∧ C.a f = d ∧ (t:ℝ) ≤ C.u f ∧ C.G f = D := by
  obtain ⟨V,L,_,he,ha,hu,hL⟩ := hc
  rw [← he] at hD
  obtain ⟨_, ⟨f, hf, rfl⟩, hpr⟩ := hD
  have hf' : f ≠ 0 := fun h => hpr.1 (by rw [h, map_zero])
  have hd : C.a f = d := le_antisymm
    (le_of_not_gt (fun hg => hpr.1 ((hL f hf hf').1.mpr hg)))
    (ha.2 ⟨f, hf, hf', rfl⟩)
  have hp : C.G f - J.G = D - J.G :=
    Finsupp.ext fun P => (((hL f hf hf').2 hd).2 P).trans (hpr.2 P).symm
  exact ⟨f, hf', hd, hu.2 ⟨f, hf, hf', rfl⟩, sub_left_inj.mp hp⟩

private theorem repeatSum {L : Type} [Field L] [CharZero L] {r l : ℕ}
    (hr : 0 < r) (e : Fin l ≃ (Fin n × Fin r)) (t d : Fin n → L) :
    ∑ i, (t (e i).1 / r) * d (e i).1 = ∑ j, t j * d j := by
  rw [e.sum_comp (fun i => t i.1 / r * d i.1), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_div_cancel₀ _ (show (r:L) ≠ 0 by exact_mod_cast hr.ne')]

theorem leadingAverage [IsAlgClosed k] [CharP k p] (hp : p.Prime) (h : RationalPair K B)
    (C : LeadingChart K B A) (M : Fin n → Mark X) (t s : Fin n → ℚ) (d : Fin n → ℤ)
    (hc : ∀ i, LeadingColumn C (M i) (d i) (s i)) (ht : ∀ i, 0 < t i)
    (htot : ∑ i, t i * s i = 1) (hq : C.q < ∑ i, (t i : ℝ) * d i)
    (hlc : TestSystems K B M (fun i => (t i : ℝ)) false) :
    ∃ l : ℕ, ∃ (f : Fin l → A) (j : Fin l → Fin n) (w : Fin l → ℚ),
      (∀ i, f i ≠ 0) ∧ (∀ i, C.u (f i) = s (j i)) ∧ (∀ i, 0 < w i) ∧
      ∑ i, w i * s (j i) = 1 ∧ C.q < ∑ i, (w i : ℝ) * C.a (f i) ∧
      LC K (B + ∑ i, (w i : ℝ) • C.G (f i)) ∧
      ∀ (Y : Variety k), IsNormal Y.S → ∀ (a : Modification Y X) (E : Prime Y)
        (i : Fin n) (v : ℝ), MarkOrder a E (M i) v ↔
          IsLeast {z : ℝ | ∃ c, j c = i ∧ PullbackCoeff a (C.G (f c)) E z} v := by
  obtain ⟨r, D, hr, hD, hgen, hl, _⟩ := averageList hp h M (fun _ : Fin 1 => t)
    (fun _ i => (ht i).le) (fun _ => hlc) 0
  choose F hne ha hu hg using fun i c => liftMember (hc i) (hD i c).2.1
  let l := Fintype.card (Fin n × Fin r)
  let e : Fin l ≃ (Fin n × Fin r) := (Fintype.equivFin _).symm
  let f := fun c => F (e c).1 (e c).2
  let j := fun c => (e c).1
  let w := fun c => t (j c) / r
  have hf (c) : f c ≠ 0 := hne _ _
  have hw (c) : 0 < w c := div_pos (ht _) (Nat.cast_pos.mpr hr)
  have hs : ∑ c, w c * s (j c) = 1 := (repeatSum hr e t s).trans htot
  have hq' : C.q < ∑ c, (w c : ℝ) * C.a (f c) := by
    simp only [f, w, j, ha, Rat.cast_div, Rat.cast_natCast]
    rwa [repeatSum hr e (fun i => (t i : ℝ)) (fun i => (d i : ℝ))]
  have hl' : LC K (B + ∑ c, (w c : ℝ) • C.G (f c)) := by
    simp only [f, w, j, hg, Rat.cast_div, Rat.cast_natCast]
    rw [e.sum_comp (fun i => ((t i.1 : ℝ)/r) • D i.1 i.2), Fintype.sum_prod_type]
    simpa only [Finset.smul_sum] using hl 0
  have hb := C.bound l f w (fun c => ⟨hf c, (hw c).le⟩) hq' hl'
  have hle (c) : (w c:ℝ) * s (j c) ≤ (w c:ℝ) * C.u (f c) :=
    mul_le_mul_of_nonneg_left (hu _ _) (Rat.cast_pos.mpr (hw c)).le
  have he : ∑ c, (w c:ℝ) * s (j c) = ∑ c, (w c:ℝ) * C.u (f c) :=
    le_antisymm (Finset.sum_le_sum (fun c _ => hle c))
      (hb.trans (by exact_mod_cast hs.ge))
  have hv (c) : C.u (f c) = s (j c) :=
    (mul_left_cancel₀ (Rat.cast_pos.mpr (hw c)).ne'
      ((Finset.sum_eq_sum_iff_of_le fun c _ => hle c).mp he c (Finset.mem_univ c))).symm
  refine ⟨l, f, j, w, hf, hv, hw, hs, hq', hl', fun Y hy a E i v => ?_⟩
  obtain ⟨a', v', hv', hd⟩ := hgen Y hy a E i
  have hm : IsLeast {z : ℝ | ∃ c, j c = i ∧ PullbackCoeff a (C.G (f c)) E z} v' := by
    refine ⟨⟨e.symm (i,a'), by simp [j], by simpa [f, hg] using hd⟩, ?_⟩
    rintro z ⟨c, heq, hz⟩
    rw [← heq] at hv'
    rw [show C.G (f c) = D (j c) (e c).2 from hg _ _] at hz
    exact memberLower h.1.1.1 hy hv' (hD _ _).2.1 (hD _ _).2.2 hz
  exact ⟨fun h' => (hv'.unique h.1.1.1 hy h') ▸ hm, fun h' => (hm.unique h') ▸ hv'⟩

end BCHM.Bounded
end
end

/-! A section meeting the order of a system at every lc place of a
specified ordinary pair. A zero-weight column in the simultaneous
estimate suffices. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded

attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {n p : ℕ}
    {K B D : Divisor X}

theorem generalMember [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (h : RationalPair K B) (hD : 0 ≤ D ∧ QCartier D) (hlc : LC K (B+D)) (M : Mark X) :
    ∃ G : Divisor X, 0 ≤ G ∧ (∃ f ∈ M.V, Principal (G-M.G) f) ∧
      ∀ (Y : Variety k), IsNormal Y.S → ∀ (a : Modification Y X) (E : Prime Y),
        LogDiscrepancy a K (B+D) E 0 → ∃ v, MarkOrder a E M v ∧ PullbackCoeff a G E v := by
  let J : Fin 2 → Mark X := ![divisorMark hD, M]
  let w : Fin 2 → ℝ := ![1, 0]
  obtain ⟨b, d, _, hA⟩ := memberError hp h J
  obtain ⟨A, ha, hg, he⟩ := hA (d+1) (Nat.lt_succ_self _)
  have hx := h.1.1.1
  have hm (Y : Variety k) (hy : IsNormal Y.S) (a : Modification Y X) (E : Prime Y) :
      ∃ (δ : ℝ) (v : Fin 2 → ℝ),
        LogDiscrepancy a K B E δ ∧ (∀ i, MarkOrder a E (J i) (v i)) ∧
        LogDiscrepancy a K (B+D) E (δ - ∑ i, w i * v i) := by
    obtain ⟨δ, _, hd⟩ := discPositive h.1 hy a E
    choose j v hv _ using fun i => hg Y hy a E i
    obtain ⟨u, hu⟩ := (pullbackCoeffUnique hx hy a E _ (qCartierReal hD.2)).exists
    have heq : v 0 = u := (hv 0).unique hx hy (divisorOrder hx hy hD hu)
    refine ⟨δ, v, hd, hv, ?_⟩
    simpa [w, Fin.sum_univ_two, heq] using discSub hd hu
  have ht : TestSystems K B J w false := by
    intro Y hy a E
    obtain ⟨δ, v, hd, hv, hz⟩ := hm Y hy a E
    obtain ⟨z, hz', hz0⟩ := hlc.2.2 Y hy a E
    rw [discUnique hlc.2.1 hy hz' hz] at hz0
    exact ⟨δ, v, hd, hv, sub_nonneg.mp hz0⟩
  refine ⟨A 1 0, (ha 1 0).1, (ha 1 0).2.1, fun Y hy a E hd0 => ?_⟩
  obtain ⟨δ, v, hd, hv, hz⟩ := hm Y hy a E
  choose y hy' using fun i j => (pullbackCoeffUnique hx hy a E _ (ha i j).2.2).exists
  have hnn (i j) := sub_nonneg.mpr (memberLower hx hy (hv i) (ha i j).2.1
    (ha i j).2.2 (hy' i j))
  have hle := he w ht Y hy a E δ v y hd hv hy'
  rw [discUnique hlc.2.1 hy hz hd0, mul_zero] at hle
  have hli : y 1 0 - v 1 ≤ 0 :=
    (Finset.single_le_sum (f := fun l => y 1 l - v 1) (fun l _ => hnn 1 l)
      (Finset.mem_univ 0)).trans ((Finset.single_le_sum
      (f := fun i => ∑ l, (y i l - v i))
      (fun i _ => Finset.sum_nonneg fun l _ => hnn i l) (Finset.mem_univ 1)).trans hle)
  exact ⟨v 1, hv 1, (sub_eq_zero.mp (le_antisymm hli (hnn 1 0))) ▸ hy' 1 0⟩

end BCHM.Bounded
end
end

/-! Pole degrees and valuations on products of actual leading sections. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded

attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {p : ℕ} {ι : Type}
    {K B D : Divisor X} {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]
    {C : LeadingChart K B A}

private theorem valuationSpan {R : Type} [AddCommGroup R] [LinearOrder R] {v : A → R}
    (h : ValuationOn k A v) (f : ι → A) {d : R} (hf : ∀ i, d ≤ v (f i))
    {x : A} (hx : x ∈ Submodule.span k (Set.range f)) :
    x ≠ 0 → d ≤ v x := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact fun _ => hf i
  | zero => exact fun hn => (hn rfl).elim
  | add x y _ _ ih ih' =>
    intro hxy
    by_cases h₁ : x = 0
    · rw [h₁, zero_add] at hxy ⊢
      exact ih' hxy
    by_cases h₂ : y = 0
    · rw [h₂, add_zero] at hxy ⊢
      exact ih hxy
    exact (le_min (ih h₁) (ih' h₂)).trans (h.2.2 x y h₁ h₂ hxy)
  | smul c x _ ih =>
    rw [Algebra.smul_def]
    intro hn
    obtain ⟨hc, hx⟩ := mul_ne_zero_iff.mp hn
    have hc' : c ≠ 0 := fun he => hc (by rw [he, map_zero])
    rw [h.1 _ _ hc hx, h.2.1 c hc', zero_add]
    exact ih hx

/-- A general leading section of common pole degree retains a given
lower bound on u and has order no larger than each generator at all
the lc places simultaneously. -/
theorem leadingCombination [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (h : RationalPair K B) (hD : 0 ≤ D ∧ QCartier D) (hlc : LC K (B+D))
    [Fintype ι] [Nonempty ι] (f : ι → A) {m : ℕ} (hm : 0 < m) (hper : C.period ∣ m)
    (hf : ∀ i, f i ≠ 0) (ha : ∀ i, C.a (f i) = -(m:ℤ)) {r : ℝ}
    (hu : ∀ i, r ≤ C.u (f i)) :
    ∃ g : A, g ≠ 0 ∧ r ≤ C.u g ∧
      ∀ (Y : Variety k), IsNormal Y.S → ∀ (a : Modification Y X) (E : Prime Y),
      LogDiscrepancy a K (B+D) E 0 → ∀ (i : ι) (x y : ℝ),
      PullbackCoeff a (C.G g) E x → PullbackCoeff a (C.G (f i)) E y → x ≤ y := by
  obtain ⟨hc, hs⟩ := C.sections m hm hper
  let V := Submodule.span k (Set.range f)
  let L := C.lead m
  have hV : Module.Finite k V :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range f))
  have hfi (i) : L (f i) ∈ V.map L :=
    Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self i))
  have hpr (i) : Principal (C.G (f i) - m • C.H) (L (f i)) :=
    (hs _ (hf i) (ha i).ge).2 (ha i)
  have he (g) (hg : g ∈ V) (hne : L g ≠ 0) :
      g ≠ 0 ∧ r ≤ C.u g ∧ Principal (C.G g - m • C.H) (L g) := by
    have hg' : g ≠ 0 := fun h => hne (by rw [h, map_zero])
    have hav := valuationSpan C.order f (fun i => (ha i).ge) hg hg'
    have ht := hs g hg' hav
    have heq : C.a g = -(m:ℤ) := le_antisymm
      (le_of_not_gt fun h => hne (ht.1.mpr h)) hav
    exact ⟨hg', valuationSpan C.value f hu hg hg', ht.2 heq⟩
  let M : Mark X := {
    G := m • C.H
    V := V.map L
    finite := inferInstance
    ne := by
      intro hbot
      let i := Classical.arbitrary ι
      exact (hpr i).1 (by simpa [hbot] using hfi i)
    rational := ⟨1, one_pos, by simpa using hc⟩
    effective := by
      rintro _ ⟨g, hg, rfl⟩ hne P
      obtain ⟨hg', _, hpr⟩ := he _ hg hne
      rw [← hpr.2, Finsupp.sub_apply]
      simpa using (C.shifts g hg').1 P }
  obtain ⟨G, _, ⟨s, ⟨g, hg, rfl⟩, hpr'⟩, hgen⟩ := generalMember hp h hD hlc M
  obtain ⟨hg', hu', hG⟩ := he _ hg hpr'.1
  have heq : G - m • C.H = C.G g - m • C.H :=
    Finsupp.ext fun P => (hpr'.2 P).trans (hG.2 P).symm
  obtain rfl := sub_left_inj.mp heq
  refine ⟨g, hg', hu', fun Y hy a E hz i x y hx hy' => ?_⟩
  obtain ⟨v, hv, hvg⟩ := hgen Y hy a E hz
  rw [(pullbackCoeffUnique h.1.1.1 hy a E _ (qCartierReal (C.shifts g hg').2)).unique hx hvg]
  exact memberLower h.1.1.1 hy hv ⟨_, hfi i, hpr i⟩
    (qCartierReal (C.shifts _ (hf i)).2) hy'

private theorem productPower (C : LeadingChart K B A) (f : A) (hf : f ≠ 0) (r : ℕ) :
    C.a (f^r) = (r:ℤ)*C.a f ∧ C.u (f^r) = (r:ℝ)*C.u f ∧ C.G (f^r) = r • C.G f := by
  induction r with
  | zero =>
    have he := C.add 1 1 one_ne_zero one_ne_zero
    have he' : C.G 1 = 0 := by
      simpa using he
    simp [he', show C.a 1 = 0 from by simpa using C.order.2.1 1 one_ne_zero,
      show C.u 1 = 0 from by simpa using C.value.2.1 1 one_ne_zero]
  | succ r ih =>
    rw [pow_succ, C.order.1 _ _ (pow_ne_zero r hf) hf, C.value.1 _ _ (pow_ne_zero r hf) hf,
      C.add _ _ (pow_ne_zero r hf) hf, ih.1, ih.2.1, ih.2.2, succ_nsmul]
    simp [add_mul]

/-- Integral exponents and a common sufficiently negative pole order. -/
private theorem poleDegrees [Fintype ι] (t : ι → ℚ) (ht : ∀ i, 0 < t i)
    (a : ι → ℤ) (b : ℕ) (hb : 0 < b) (m₀ N : ℕ) :
    ∃ (M m : ℕ) (r z : ι → ℕ), N < M ∧ 0 < m ∧ b ∣ m ∧ ∀ i,
      (r i:ℝ) * (t i:ℝ) = M ∧ m₀ ≤ z i ∧ b ∣ z i ∧
      (r i : ℤ) * a i - z i = -(m:ℤ) := by
  let L := (N+1) * ∏ i, (t i).num.toNat
  have ht' (i) : 0 < (t i).num := Rat.num_pos.mpr (ht i)
  have hpos : 0 < ∏ i, (t i).num.toNat :=
    Finset.prod_pos fun i _ => by have := ht' i; omega
  let M := b * L
  have hM : N < M := (Nat.lt_succ_self N).trans_le
    ((Nat.le_mul_of_pos_right _ hpos).trans (Nat.le_mul_of_pos_left _ hb))
  have hmul (i) : ∃ r : ℕ, (r:ℝ) * (t i:ℝ) = L := by
    obtain ⟨k,hk⟩ := (show (t i).num.toNat ∣ L from dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _)
    refine ⟨k * (t i).den, ?_⟩
    have heq : ((t i).num.toNat : ℝ) = ((t i).num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (ht' i).le
    rw [hk, Nat.cast_mul, Nat.cast_mul, heq, Rat.cast_def, mul_assoc,
      mul_div_cancel₀ _ (by exact_mod_cast (t i).den_ne_zero : ((t i).den:ℝ) ≠ 0),
      mul_comm]
  choose r hr using hmul
  obtain ⟨l,hl⟩ := (Set.finite_range (fun i => ((r i:ℤ)*a i).natAbs)).bddAbove
  let d := l + m₀ + 1
  let w := fun i => (d + (r i : ℤ)*a i).toNat
  have hd : 0 < d := Nat.succ_pos _
  have hw (i) : (w i:ℤ) = d + (r i:ℤ)*a i ∧ m₀ ≤ w i := by
    have hl' : ((r i:ℤ)*a i).natAbs ≤ l := hl (Set.mem_range_self i)
    unfold w d
    omega
  refine ⟨M,b*d,fun i => b*r i,fun i => b*w i,hM,Nat.mul_pos hb hd,dvd_mul_right _ _,
    fun i => ⟨?_,(hw i).2.trans (Nat.le_mul_of_pos_left _ hb),dvd_mul_right _ _,?_⟩⟩
  · rw [Nat.cast_mul, mul_assoc, hr]
    exact (Nat.cast_mul b L).symm
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, (hw i).1]
    ring

/-- A common leading combination of the products, whose order is
bounded above by each individual product order on all lc places. -/
theorem leadingProducts [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (h : RationalPair K B) (hD : 0 ≤ D ∧ QCartier D) (hlc : LC K (B+D))
    [Fintype ι] [Nonempty ι] (f : ι → A) (t : ι → ℚ) (ht : ∀ i, 0 < t i)
    (hf : ∀ i, f i ≠ 0) (hu : ∀ i, C.u (f i) = t i)
    (b m₀ N : ℕ) (hb : 0 < b) (hper : C.period ∣ b)
    (L : A → Prop)
    (hlift : ∀ m ≥ m₀, b ∣ m → ∃ g : A, g ≠ 0 ∧ C.a g = -(m:ℤ) ∧ L g) :
    ∃ (M : ℕ) (g : A), N < M ∧ g ≠ 0 ∧ (M:ℝ) ≤ C.u g ∧
      ∀ (Y : Variety k), IsNormal Y.S → ∀ (a : Modification Y X) (E : Prime Y),
      LogDiscrepancy a K (B+D) E 0 → ∀ (i : ι) (x y z : ℝ),
      PullbackCoeff a (C.G g) E x → PullbackCoeff a (C.G (f i)) E (y * (t i:ℝ)) →
      (∀ g, L g → PullbackCoeff a (C.G g) E z) → x ≤ z + M*y := by
  obtain ⟨M, m, r, w, hM, hm, hd, hw⟩ :=
    poleDegrees t ht (fun i => C.a (f i)) b hb m₀ N
  choose u hne ha hL using fun i => hlift (w i) (hw i).2.1 (hw i).2.2.1
  let F := fun i => (f i)^(r i) * u i
  have hF (i) : F i ≠ 0 := mul_ne_zero (pow_ne_zero _ (hf i)) (hne i)
  have hpw (i) := productPower C (f i) (hf i) (r i)
  have hfa (i) : C.a (F i) = -(m:ℤ) := by
    unfold F
    rw [C.order.1 _ _ (pow_ne_zero _ (hf i)) (hne i),
      (hpw i).1, ha, ← sub_eq_add_neg]
    exact (hw i).2.2.2
  have hfu (i) : (M:ℝ) ≤ C.u (F i) := by
    unfold F
    rw [C.value.1 _ _ (pow_ne_zero _ (hf i)) (hne i), (hpw i).2.1, hu, (hw i).1]
    exact le_add_of_nonneg_right (C.nonneg _ (hne i))
  obtain ⟨g,hg,hgu,hle⟩ := leadingCombination hp h hD hlc F hm (hper.trans hd) hF hfa hfu
  refine ⟨M,g,hM,hg,hgu,fun Y hy a E hz i x y z hx hy' hLG => ?_⟩
  apply hle Y hy a E hz i x _ hx
  unfold F
  rw [C.add _ _ (pow_ne_zero _ (hf i)) (hne i), (hpw i).2.2, ← Nat.cast_smul_eq_nsmul ℝ]
  convert coeffAdd (coeffSmul hy' (r i:ℝ)) (hLG _ (hL i)) using 1
  rw [← (hw i).1]
  ring

end BCHM.Bounded
end
end

/-! Producing leading sections in a nonzero ideal. Shrink one ample
affine open away from the support, then clear poles and raise to a
sufficient power. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace BCHM.Session1
open scoped Classical
universe u
namespace BCHM.Bounded

variable {k : Type u} [Field k] {X Z : Variety k} {p : ℕ} {π : X.S ⟶ Z.S}
  {K B D H : Divisor X} {I : X.S.IdealSheafData}

/-- A section whose nonvanishing locus is disjoint from the support. -/
private theorem awaySection [IsAffine Z.S] (hx : IsNormal X.S)
    (ha : AmpleCartier π H) (hI : I.support ≠ ⊤) :
    ∃ (m : ℕ) (s : X.F), 0 < m ∧ s ≠ 0 ∧ (∀ P, 0 ≤ (ord P s : ℝ) + m * H P) ∧
    ∀ x : X.S, GeneratesAt H m s x → x ∉ I.support := by
  obtain ⟨x,hxI⟩ : ∃ x : X.S, x ∉ I.support := by
    by_contra! h
    exact hI (top_unique (fun x _ => h x))
  obtain ⟨m,u,W,hm,hu,hxW,hW,hgen⟩ := ha.2 ⟨⊤, isAffineOpen_top _⟩ x trivial
  have hu0 := ((hgen x).mp hxW).2.1
  obtain ⟨q,hq,hxq⟩ := hW.exists_basicOpen_le
    (V := ⟨_, I.support.isClosed.isOpen_compl⟩) ⟨x,hxI⟩ hxW
  have : Nonempty W := ⟨⟨x,hxW⟩⟩
  let g : X.F := X.S.germToFunctionField W q
  have hg : g ≠ 0 := by
    unfold g
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hxW]
    exact Scheme.algebraMap_functionField_ne_zero ((X.S.mem_basicOpen q x hxW).mp hxq).ne_zero
  have h₁ (P : Prime X) (hp : P.val ∈ W) : 0 ≤ (ord P g : ℝ) + (0 : Divisor X) P := by
    rw [Finsupp.zero_apply, add_zero]
    exact Int.cast_nonneg (Scheme.ord_algebraMap_section_nonneg
      (⟨P.val,hp⟩ : W) (show q ≠ 0 from fun h => hg (by simp [g, h])))
  have h₂ (P : Prime X) (hp : P.val ∈ W) : (ord P u : ℝ) + (m • H) P = 0 := by
    obtain ⟨_, V, hV, he⟩ := ((hgen _).mp hp).2
    simpa only [Finsupp.smul_apply, nsmul_eq_mul] using he P hV
  have h₃ (P : Prime X) (_ : P.val ∈ (⊤ : X.S.Opens)) (hp : P.val ∉ W) :
      0 < (ord P u : ℝ) + (m • H) P := by
    rw [Finsupp.smul_apply, nsmul_eq_mul]
    exact generator_boundary hu0 hu P trivial (fun h => hp ((hgen _).mpr ⟨trivial,h⟩))
  obtain ⟨l,hl⟩ := clear_poles 0 (m • H) _ u hg hu0 h₁ h₂ h₃
  let s := g * u ^ l
  have hs : s ≠ 0 := mul_ne_zero hg (pow_ne_zero l hu0)
  have he (P : Prime X) : (ord P (s*u) : ℝ) + ((l+1)*m : ℕ)*H P =
      ((ord P s : ℝ) + (0 + l • (m • H)) P) + ((ord P u : ℝ) + (m • H) P) := by
    simp only [ord, Scheme.ord_mul hs hu0, Int.cast_add, Finsupp.smul_apply, nsmul_eq_mul,
      zero_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨(l+1)*m,s*u,Nat.mul_pos (Nat.succ_pos _) hm,mul_ne_zero hs hu0,
    fun P => ?_,fun x hv => ?_⟩
  · rw [he]
    refine add_nonneg (hl P trivial) ?_
    by_cases hp : P.val ∈ W
    · exact (h₂ P hp).ge
    exact (h₃ P trivial hp).le
  · obtain ⟨_,V,hV,hv⟩ := hv
    have hzero (P : Prime X) (hp : P.val ∈ V) : (ord P u : ℝ) + (m • H) P = 0 := by
      by_cases h : P.val ∈ W
      · exact h₂ P h
      exact False.elim ((ne_of_gt (add_pos_of_nonneg_of_pos (hl P trivial) (h₃ P trivial h)))
        ((he P).symm.trans (hv P hp)))
    have hxW' : x ∈ W := (hgen x).mpr ⟨trivial, hu0, V, hV, fun P hp => by
      simpa only [Finsupp.smul_apply, nsmul_eq_mul] using hzero P hp⟩
    have hq' (P : Prime X) (hp : P.val ∈ V ⊓ W) : ord P g = 0 := by
      have h := hv P hp.1
      rw [he, hzero P hp.1, add_zero, zero_add, Finsupp.smul_apply, nsmul_eq_mul] at h
      have hu' := hzero P hp.1
      unfold s ord at h
      rw [Scheme.ord_mul hg (pow_ne_zero l hu0), Scheme.ord_pow, Int.cast_add, Int.cast_mul,
        Int.cast_natCast] at h
      unfold ord at hu'
      have hreal : (Scheme.ord g P.val : ℝ) = 0 := by
        linarith [congrArg (fun z : ℝ => l*z) hu']
      exact_mod_cast hreal
    have : Nonempty (V ⊓ W : X.S.Opens) := ⟨⟨x,hV,hxW'⟩⟩
    obtain ⟨t, ht⟩ := (regularInCodimensionOne hx (V ⊓ W) g⁻¹ fun P hp => by
      simp [ord, show Scheme.ord g P.val = 0 from hq' P hp]).exists
    apply hq
    apply (X.S.mem_basicOpen q x hxW').mpr
    rw [isUnit_iff_exists_inv]
    have hxVW : x ∈ V ⊓ W := ⟨hV,hxW'⟩
    refine ⟨X.S.presheaf.germ (V ⊓ W) x hxVW t, ?_⟩
    apply IsFractionRing.injective _ X.S.functionField
    rw [map_mul, map_one]
    exact (congrArg₂ (· * ·) (X.S.algebraMap_germ_eq_germToFunctionField hxW' q)
      ((X.S.algebraMap_germ_eq_germToFunctionField hxVW t).trans ht)).trans
      (mul_inv_cancel₀ hg)

private theorem framedSections (hx : IsNormal X.S) (hc : Cartier H) (I : X.S.IdealSheafData)
    {m : ℕ} {s t : X.F} (hs : s ≠ 0) (ht : t ≠ 0)
    (hs' : ∀ P, 0 ≤ (ord P s : ℝ) + m * H P)
    (ht' : ∀ P, 0 ≤ (ord P t : ℝ) + H P)
    (haway : ∀ x : X.S, GeneratesAt H m s x → x ∉ I.support) (x : X.S) :
    ∃ (U : X.S.affineOpens) (_ : x ∈ U.val) (z : X.F),
      EquationOn H U.val z ∧ ∃ (f g : Γ(X.S,U.val)) (_ : Nonempty U.val),
        f ∈ (I.ideal U).radical ∧ X.S.germToFunctionField U.val f = z^m * s ∧
        X.S.germToFunctionField U.val g = z * t := by
  obtain ⟨V,z,hxV,hz,he⟩ := hc x
  obtain ⟨U,hU,hxU,hle⟩ := exists_isAffineOpen_mem_and_subset hxV
  let W : X.S.affineOpens := ⟨U,hU⟩
  have : Nonempty U := ⟨⟨x,hxU⟩⟩
  have hsz (P : Prime X) (hp : P.val ∈ U) :
      (ord P (z^m * s) : ℝ) = (ord P s : ℝ) + m * H P := by
    rw [he P (hle hp),ord,Scheme.ord_mul (pow_ne_zero _ hz) hs,Scheme.ord_pow,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,add_comm]
    rfl
  obtain ⟨f,hf⟩ := (regularInCodimensionOne hx U (z^m*s) fun P hp => by
    have hnn : 0 ≤ (ord P (z^m*s) : ℝ) := by rw [hsz P hp]; exact hs' P
    exact_mod_cast hnn).exists
  obtain ⟨g,hg⟩ := (regularInCodimensionOne hx U (z*t) fun P hp => by
    have hnn : 0 ≤ (ord P (z*t) : ℝ) := by
      rw [ord, Scheme.ord_mul hz ht, Int.cast_add, add_comm]
      simpa [ord, he P (hle hp)] using ht' P
    exact_mod_cast hnn).exists
  refine ⟨W,hxU,z,⟨hz,fun P hp => he P (hle hp)⟩,f,g,this,?_,hf,hg⟩
  change f ∈ I.radical.ideal W
  rw [← Scheme.IdealSheafData.vanishingIdeal_support,
    Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
  intro q hq
  by_contra hne
  have hm : hU.fromSpec q ∈ X.S.basicOpen f :=
    (hU.fromSpec_preimage_basicOpen f).ge (show q ∈ PrimeSpectrum.basicOpen f from hne)
  refine haway _ ⟨hs,X.S.basicOpen f,hm,fun P hp => ?_⟩ hq
  rw [← hsz P (X.S.basicOpen_le f hp), ← hf, ord,
    ← X.S.algebraMap_germ_eq_germToFunctionField (X.S.basicOpen_le f hp),
    Scheme.ord_algebraMap_eq_zero_of_isUnit ((X.S.mem_basicOpen f P.val _).mp hp), Int.cast_zero]

private theorem idealTwists [IsAffine Z.S] (hx : IsNormal X.S)
    (ha : AmpleCartier π H) (hI : I.support ≠ ⊤) {t : X.F} (ht : t ≠ 0)
    (ht' : ∀ P, 0 ≤ (ord P t : ℝ) + H P) (N : ℕ) :
    ∃ (m : ℕ) (s : X.F), N < m ∧ s ≠ 0 ∧
      ∀ l : ℕ, inIdeal I ((m+l) • H) (s*t^l) := by
  obtain ⟨m,s,hm,hs,hs',haway⟩ := awaySection hx ha hI
  choose U hxU z hz f g hne hf he he' using
    framedSections hx ha.1 I hs ht hs' ht' haway
  have hund (x) : ∃ n : ℕ, f x ^ n ∈ I.ideal (U x) := hf x
  choose n hn using hund
  have := X.compact
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover
    (fun x => ((U x).val : Set X.S)) (fun x => (U x).val.isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hxU x⟩)
  let r := max (N+1) (S.sup n)
  have hr : N < m*r := ((Nat.lt_succ_self N).trans_le (le_max_left _ _)).trans_le
    (Nat.le_mul_of_pos_left _ hm)
  refine ⟨m*r,s^r,hr,pow_ne_zero r hs,fun l x => ?_⟩
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
  have hm' : n y ≤ r := (Finset.le_sup hy).trans (le_max_right _ _)
  refine ⟨U y,hxy,z y ^ (m*r+l),⟨pow_ne_zero _ (hz y).1,fun P hp => ?_⟩,
    f y ^ r * g y ^ l, hne y, ?_, ?_⟩
  · simp [ord,(hz y).2 P hp,nsmul_eq_mul]
  · apply Ideal.mul_mem_right
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hm'
    rw [hb,pow_add]
    exact Ideal.mul_mem_right _ _ (hn y)
  · rw [map_mul,map_pow,map_pow,he,he',mul_pow,mul_pow,pow_add,pow_mul]
    ring

private theorem avoidingTwist [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (h : RationalPair K B) (hD : 0 ≤ D ∧ QCartier D) (hlc : LC K (B+D))
    [IsAffine Z.S] (ha : Ample π H) (hr : QCartier H) (r : ℕ) (hr' : 0 < r) :
    ∃ (b : ℕ) (t : X.F) (G : Divisor X), 0 < b ∧ r ∣ b ∧ AmpleCartier π (b • H) ∧
      0 ≤ G ∧ Principal (G-b • H) t ∧
      ∀ (Y : Variety k), IsNormal Y.S → ∀ (a : Modification Y X) (E : Prime Y),
        LogDiscrepancy a K (B+D) E 0 → PullbackCoeff a G E 0 := by
  obtain ⟨m,hm,hA⟩ := Session5.ampleMultiple (Session5.ratOfQC hr) ha
  have hA' := Session5.natAmpleCartier hA hr'
  have h0 : Cartier (0 : Divisor X) := fun x =>
    ⟨⊤,1,trivial,one_ne_zero,by simp [ord, Scheme.ord_one]⟩
  obtain ⟨M,⟨u,hu,he⟩,hM⟩ := minimumMarkOver h.1.1.1 hA' (fun _ : Fin 1 => 0)
    (fun _ => h0) (fun _ => le_rfl)
  obtain ⟨G,hG,⟨t,_,ht⟩,hg⟩ := generalMember hp h hD hlc M
  rw [he] at ht
  refine ⟨u*(r*m),t,G,Nat.mul_pos hu (Nat.mul_pos hr' hm),
    dvd_mul_of_dvd_right (dvd_mul_right _ _) _, ?_, hG, ?_, fun Y hy a E hz => ?_⟩
  · rw [mul_smul,mul_smul]
    exact Session5.natAmpleCartier hA' hu
  · rwa [mul_smul,mul_smul]
  · obtain ⟨v,hv,hv'⟩ := hg Y hy a E hz
    have hzero := hM Y hy a E (fun _ => 0) (fun _ => coeffZero a E) 0 (fun _ => le_rfl)
    rw [← hv.unique h.1.1.1 hy hzero]
    exact hv'

variable {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]

theorem liftWithoutNewOrders [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (h : RationalPair K B) (hD : 0 ≤ D ∧ QCartier D) (hlc : LC K (B+D))
    (C : LeadingChart K B A) :
    ∃ (b m₀ : ℕ) (f : A), 0 < b ∧ C.period ∣ b ∧ f ≠ 0 ∧ C.a f = -(m₀ : ℤ) ∧
      ∀ m ≥ m₀, b ∣ m → ∃ g : A, g ≠ 0 ∧ C.a g = -(m : ℤ) ∧
        ∀ (Y : Variety k), IsNormal Y.S → ∀ (a : Modification Y X) (E : Prime Y),
          LogDiscrepancy a K (B+D) E 0 →
          ∀ v, PullbackCoeff a (C.G g) E v ↔ PullbackCoeff a (C.G f) E v := by
  have := C.affine
  obtain ⟨b,t,G,hb,hper,ha,hG,ht,hz⟩ :=
    avoidingTwist hp h hD hlc C.ample C.rational C.period C.pos
  have htn (P) : 0 ≤ (ord P t : ℝ) + (b • C.H) P := by
    rw [← ht.2, Finsupp.sub_apply, sub_add_cancel]
    exact hG P
  obtain ⟨N,hR⟩ := C.realize
  obtain ⟨m,s,hm,hs,hI⟩ := idealTwists h.1.1.1 ha C.nonzero ht.1 htn N
  have hu (l : ℕ) : ∃ f : A, f ≠ 0 ∧ C.a f = -((↑((m+l)*b) : ℤ)) ∧
      Principal (C.G f - (m+l) • (b • C.H)) (s*t^l) := by
    have hml : N < (m+l)*b :=
      (hm.trans_le (Nat.le_add_right _ _)).trans_le (Nat.le_mul_of_pos_right _ hb)
    have hd : C.period ∣ (m+l)*b := hper.trans (dvd_mul_left _ _)
    obtain ⟨f,hf,haf,hf'⟩ := hR _ hml.le hd _ (mul_ne_zero hs (pow_ne_zero _ ht.1))
      (by rw [mul_smul]; exact hI l)
    have hh := ((C.sections _ (Nat.zero_lt_of_lt hml) hd).2 f hf haf.ge).2 haf
    rw [hf',mul_smul] at hh
    exact ⟨f,hf,haf,hh⟩
  obtain ⟨f,hf,haf,hf'⟩ := hu 0
  simp only [Nat.add_zero, pow_zero, mul_one] at haf hf'
  refine ⟨b,m*b,f,hb,hper,hf,haf,fun m' hm' hd => ?_⟩
  obtain ⟨r,hr⟩ := hd
  rw [Nat.mul_comm] at hr
  rw [hr] at hm' ⊢
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.mul_le_mul_right_iff hb).mp hm')
  obtain ⟨g,hg,hag,hg'⟩ := hu l
  have he : C.G g = C.G f + l • G := by
    ext P
    have h₁ := hf'.2 P
    have h₂ := hg'.2 P
    have h₃ := ht.2 P
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul,
      ord, Scheme.ord_mul hs (pow_ne_zero l ht.1), Scheme.ord_pow, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Nat.cast_add] at h₁ h₂ h₃ ⊢
    linarith [congrArg (fun z : ℝ => l*z) h₃]
  refine ⟨g,hg,hag,fun Y hy a E hE v => ?_⟩
  have hzero := coeffSmul (hz Y hy a E hE) (l : ℝ)
  rw [Nat.cast_smul_eq_nsmul, mul_zero] at hzero
  rw [he]
  constructor
  · intro hv
    simpa using coeffLinear hv hzero (-1)
  · intro hv
    simpa using coeffAdd hv hzero

end BCHM.Bounded
end
end
