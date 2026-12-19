module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.DirGeography
public import BCHM.DirectedSteps
public import BCHM.Session4.DirSafe
public import BCHM.Types.Strata
public import BCHM.Session4.DirAllChar
public import BCHM.Session4.DirUnitModel
import BCHM.Session4.DirIterate
import BCHM.Session4.DirRepresentative
import BCHM.Session4.DirLow
import Mathlib.Algebra.Group.Submonoid.Pointwise
import BCHM.Session2.ResolutionStalk
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

namespace Strata

private theorem wf_of_dcc {I : Set ℝ} (h : DCC I) : I.IsWF :=
  Set.isWF_iff_no_descending_seq.mpr fun f hanti hf => h.2 f hf hanti

private theorem dcc_of_wf {I : Set ℝ} (hb : I ⊆ Set.Icc 0 1) (hw : I.IsWF) : DCC I :=
  ⟨hb, fun f hf hanti => Set.isWF_iff_no_descending_seq.mp hw f hanti hf⟩

/-- The finite sums are well-quasi-ordered by Higman's lemma. On sums at most
one the different is increasing in both the sum and the positive index. -/
private theorem different_dcc {I : Set ℝ} (hi : DCC I) : DCC (differences I) := by
  let S : Set ℝ := (AddSubmonoid.closure I : Set ℝ) ∩ Set.Iic 1
  let f : ℝ × ℕ → ℝ := fun x => 1 - (1 - x.1) / x.2
  have hS : S.IsPWO := ((wf_of_dcc hi).isPWO.addSubmonoid_closure
    (fun _ h => (hi.1 h).1)).mono Set.inter_subset_left
  have hf : MonotoneOn f (S ×ˢ Set.Ici 1) := by
    intro a ha b hb hab
    have hpos : (0 : ℝ) < a.2 := Nat.cast_pos.mpr ha.2
    exact sub_le_sub_left (div_le_div₀ (sub_nonneg.mpr ha.1.2)
      (sub_le_sub_left hab.1 1) hpos (Nat.cast_le.mpr hab.2)) 1
  apply dcc_of_wf
  · rintro t (ht | ⟨m, n, b, hm, hb, hs, rfl⟩)
    · exact ht.symm ▸ Set.right_mem_Icc.mpr zero_le_one
    have hn : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ => (hi.1 (hb i)).1
    have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hp : (0 : ℝ) < m := zero_lt_one.trans_le hm'
    exact ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by
      rw [one_mul]
      exact (sub_le_self _ hn).trans hm')),
      sub_le_self _ (div_nonneg (sub_nonneg.mpr hs) hp.le)⟩
  · apply ((hS.prod (Set.isPWO_of_wellQuasiOrderedLE (Set.Ici (1 : ℕ)))).image_of_monotoneOn
      hf).isWF.insert 1 |>.mono
    rintro t (ht | ⟨m, n, b, hm, hb, hs, rfl⟩)
    · exact Or.inl ht
    exact Or.inr ⟨(∑ i, b i, m), ⟨⟨(AddSubmonoid.closure I).sum_mem
      (fun i _ => AddSubmonoid.subset_closure (hb i)), hs⟩, hm⟩, rfl⟩

-- @proof adj:realDCC | 553 | hard
/-- Taking the possible coefficients of the different a bounded number of
times preserves the descending chain condition for real coefficients. -/
theorem iteratedDCC (I : Set ℝ) (hi : DCC I) (d : ℕ) :
    DCC (⋃ j ≤ d, (differences^[j]) I) := by
  have hiter : ∀ n, DCC ((differences^[n]) I) := by
    intro n
    induction n with
    | zero => exact hi
    | succ n ih => rw [Function.iterate_succ_apply']; exact different_dcc ih
  refine dcc_of_wf (Set.iUnion_subset fun i => Set.iUnion_subset fun _ => (hiter i).1) ?_
  induction d with
  | zero => simpa using wf_of_dcc hi
  | succ d ih =>
    rw [Set.biUnion_le_succ (fun i => (differences^[i]) I)]
    exact ih.union (wf_of_dcc (hiter _))

-- @proof dir:weightCount | 882 | standard
/-- Finitely many fixed positive discrepancy weights allow only finitely
many nonnegative integral vectors with weighted sum at most one. -/
theorem finiteWeights (m : ℕ) (w : Fin m → ℝ) (h : ∀ i, 0 < w i) :
    {a : Fin m → ℕ | ∑ i, (a i : ℝ) * w i ≤ 1}.Finite := by
  refine (Set.Finite.pi' (fun i => Set.finite_Iic ⌊1 / w i⌋₊)).subset ?_
  intro a ha i
  apply Nat.le_floor
  apply (le_div_iff₀ (h i)).mpr
  exact (Finset.single_le_sum (f := fun j => (a j : ℝ) * w j)
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) (h j).le) (Finset.mem_univ i)).trans ha

variable [alg : IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [ch : CharP k p] (hp : p.Prime)
include alg ch hp

-- @proof dir:adjunction | 857 | frontier
/-- Iterated normalized adjunction on a dlt stratum gives a dlt pair with
rational Cartier floor. Its strata correspond to the proper substrata and
its coefficients are obtained by iterating the different formula. -/
theorem iteratedAdjunction (hr : InScope p X) (hf : QFactorial X)
    (K B : Divisor X) (h : Dlt K B) (d : ℕ) (hd : topologicalKrullDim X.S = d)
    (Z : Set X.S) (hz : Stratum B Z) (N : Normalization Z) :
    ∃ L G, Dlt L G ∧ Restricts N.map (K+B) (L+G) ∧ QCartier (G - Fraction G) ∧
      (∀ T : Set N.T.S, Stratum G T ↔ Stratum B (N.map '' T) ∧ N.map '' T ⊂ Z) ∧
      ∀ Q : Prime N.T, G Q ∈ ⋃ j ≤ d, (differences^[j]) (insert 0 (Set.range B)) := by
  obtain ⟨L,G,hG,hcoeff⟩ := Directed.normalized_all hp hr hf h d hd hz N
  exact ⟨L,G,hG.pair,hG.restrict,hG.rational,hG.strata,hcoeff⟩

-- @proof dir:low | 869 | research
/-- On the klt open of a dlt pair only finitely many normalized divisorial
valuations centred there have log discrepancy strictly below one. -/
theorem lowDiscrepancies (hr : InScope p X) (K B : Divisor X) (h : Dlt K B) :
    (Place.value '' {v : Place X | v.center ∉ FloorLocus B ∧
      ∃ d, LogDiscrepancy v.a K B v.E d ∧ d < 1}).Finite := by
  exact Directed.low_on_dlt hp hr.inRange h fun hY L H hLH => finiteLowPlaces hp hY L H hLH

-- @proof dir:kltStratum | 891 | research
/-- When the dlt boundary has an ample fractional summand, its restriction
as an adjoint to the normalization of a stratum has a klt representative
with big boundary over the base. -/
theorem bigRepresentative (hr : InScope p X) (π : X.S ⟶ U.S)
    (hπ : ProjectiveOver π) (hf : QFactorial X) (K B : Divisor X)
    (h : Dlt K B) (ha : AmpleFraction π B) (Z : Set X.S)
    (hz : Stratum B Z) (N : Normalization Z) :
    ∃ L G, KltPair L G ∧ Big (N.map ≫ π) G ∧
      ∃ D, Restricts N.map (K+B) D ∧ RelLinEq (N.map ≫ π) D (L+G) := by
  obtain ⟨D,hD,ha,hZ,hmin⟩ := Directed.lower_away hπ hf h ha Z hz
  obtain ⟨d,hd,_⟩ := h.1.2.1.2.1
  obtain ⟨L,G,hg,hr',_,hstr,_⟩ := iteratedAdjunction hp hr hf K D hD d hd Z hZ N
  have hfloor (P : Prime N.T) : G P ≠ 1 := by
    intro hP
    have hs : Stratum G P.locus := by
      refine ⟨{P},Finset.singleton_nonempty P,?_,isIrreducible_singleton.closure,?_,?_⟩
      · simpa using hP
      · simp
      · exact fun _ _ hs _ => hs P (Finset.mem_singleton_self P)
    obtain ⟨hT,hsub⟩ := (hstr P.locus).mp hs
    exact hmin _ hT hsub
  have := N.closed
  have := N.finite
  have : IsAffineHom N.map := by unfold Normalization.map; infer_instance
  obtain ⟨H,hH,hamp⟩ := Directed.ample_finite h.1.2.1.1 N.normal N.map ha
  obtain ⟨G',hk,hb,hl⟩ := Directed.add_ample_klt hp
    (Directed.Normalization_proj N hπ) hg hfloor H hamp
  refine ⟨L,G',hk,hb,L+G+H,?_,hl⟩
  simpa only [one_smul,add_assoc,add_sub_cancel] using Session1.restrictLinear hr' hH 1

omit alg ch hp in
private theorem same_at_primes {s t : Stage U} {v : ℝ} (w : Wall s t v)
    {D : Divisor s.X} {G : Divisor t.X} (ht : SameTransform w.a w.b D G)
    (P : Prime s.X) (Q : Prime t.X) (h : w.f.f P.val = w.g.f Q.val) : G Q = D P := by
  obtain ⟨E, hE, _⟩ := w.a.primeOver s.pair.1.2.1.1 P
  have he : w.g.f (w.b.f E.val) = w.g.f Q.val := by
    change (w.b.f ≫ w.g.f) E.val = _
    rw [← w.comm, Scheme.Hom.comp_apply, hE, h]
  have hq := w.small Q
  let R : Prime w.Z := ⟨w.g.f Q.val, hq⟩
  let Q' : Prime t.X :=
    ⟨w.b.f E.val, Resolution.coheight_one w.g w.cg.2.1 _ (he.symm ▸ hq)⟩
  have hQQ : Q' = Q := (w.g.primeOver w.cg.2.1 R).unique he rfl
  exact ht E P Q hE (congrArg Subtype.val hQQ)

omit alg ch hp in
private theorem transport_transform {s t : Stage U} {v : ℝ} (w : Wall s t v)
    (a : Modification W s.X) (b : Modification W t.X) (h : a.f ≫ w.f.f = b.f ≫ w.g.f)
    {D : Divisor s.X} {G : Divisor t.X} (ht : SameTransform w.a w.b D G) :
    SameTransform a b D G := by
  intro E P Q hP hQ
  apply same_at_primes w ht
  rw [← hP, ← hQ, ← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]

omit alg ch hp in
private theorem ord_pull_nonneg (a : Modification W X) (hx : IsNormal X.S)
    {u : X.F} (hu : u ≠ 0) (hn : ∀ P : Prime X, 0 ≤ ord P u) :
    ∀ E : Prime W, 0 ≤ ord E (a.pull u) := by
  intro E
  obtain ⟨g, hg⟩ := pullRegularGerm a hx ⊤ E.val trivial u (fun P _ => hn P)
  have hne : g ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hg
    exact hu (a.pull.injective (hg.symm.trans (map_zero _).symm))
  rw [ord, ← hg]
  exact Scheme.ord_algebraMap_nonneg hne

/- A principal divisor on a two-step modification that vanishes over every
prime of the normal base is zero. Apply regularity downstairs to the rational
function and its inverse and then pull back. -/
omit alg ch hp in
private theorem principal_zero {Z : Variety k} (a : Modification W X) (f : Modification X Z)
    (hx : IsNormal X.S) (hz : IsNormal Z.S) {F : Divisor W} {g : W.F} (hg : Principal F g)
    (h : ∀ E : Prime W, Order.coheight (f.f (a.f E.val)) = 1 → F E = 0) : F = 0 := by
  obtain ⟨u, rfl⟩ := (f.pull.trans a.pull).surjective g
  change Principal F (a.pull (f.pull u)) at hg
  have hu : u ≠ 0 := fun e => hg.1 (by simp [e])
  have hu' (Q : Prime Z) : ord Q u = 0 := by
    obtain ⟨P, hp, _⟩ := f.primeOver hz Q
    obtain ⟨E, he, _⟩ := a.primeOver hx P
    have hc : Order.coheight (a.f E.val) = 1 := by rw [he, P.property]
    have hd : Order.coheight (f.f P.val) = 1 := by rw [hp, Q.property]
    have hzero := h E (by rw [he]; exact hd)
    rw [hg.2 E, ord, Resolution.ord_pull a hx _ hc, he, Resolution.ord_pull f hz _ hd,
      hp, Int.cast_eq_zero] at hzero
    exact hzero
  have hnon (z : Z.F) (hne : z ≠ 0) (hn : ∀ Q : Prime Z, 0 ≤ ord Q z) :=
    ord_pull_nonneg a hx (show f.pull z ≠ 0 by simpa using hne)
      (ord_pull_nonneg f hz hne hn)
  apply Finsupp.ext
  intro E
  have h₁ := hnon u hu (fun Q => (hu' Q).ge) E
  have h₂ := hnon u⁻¹ (inv_ne_zero hu) (fun Q => by
    rw [ord, Scheme.ord_inv, show Z.S.ord u Q.val = 0 from hu' Q, neg_zero]) E
  simp only [ord, map_inv₀, Scheme.ord_inv, neg_nonneg] at h₂
  rw [hg.2 E, ord, le_antisymm h₂ h₁, Int.cast_zero, Finsupp.zero_apply]

omit ch hp in
private theorem common_frame {s t : Stage U} {v : ℝ} (w : Wall s t v)
    (a : Modification W s.X) (b : Modification W t.X) (hw : IsNormal W.S)
    (h : a.f ≫ w.f.f = b.f ≫ w.g.f) (L M : Divisor W)
    (hl : IsCanonical L) (hm : IsCanonical M) (ha : PushesTo a L s.K)
    (hb : PushesTo b M t.K) : L = M := by
  obtain ⟨g, hg⟩ := canonicalFrames hw L M hl hm
  apply sub_eq_zero.mp
  apply principal_zero a w.f s.pair.1.2.1.1 w.cf.2.1 hg
  intro E hE
  have he : w.f.f (a.f E.val) = w.g.f (b.f E.val) :=
    congrArg (fun f : W.S ⟶ w.Z.S => f E.val) h
  let P : Prime s.X := ⟨a.f E.val, Resolution.coheight_one w.f w.cf.2.1 _ hE⟩
  let Q : Prime t.X := ⟨b.f E.val, Resolution.coheight_one w.g w.cg.2.1 _ (he ▸ hE)⟩
  obtain ⟨K, _, h₁, h₂⟩ := w.canonical
  have hK : SameTransform w.a w.b s.K t.K := fun F P Q hp hq =>
    (h₂ Q F hq).symm.trans (h₁ P F hp)
  rw [Finsupp.sub_apply, ha P E rfl, hb Q E rfl, same_at_primes w hK P Q he, sub_self]

-- @proof dir:improve | 866 | research
/-- On any normal refinement of a step graph the log discrepancy of every
divisorial place over a changing locus strictly increases. -/
theorem strictOverChange {s t : Stage U} {v : ℝ} (w : Wall s t v)
    (hr : InScope p s.X) (a : Modification W s.X) (b : Modification W t.X)
    (hw : IsNormal W.S) (h : a.f ≫ w.f.f = b.f ≫ w.g.f)
    (E : Prime W) (hc : ¬ IsoAt w.f.f (w.f.f (a.f E.val)) ∨
        ¬ IsoAt w.g.f (w.g.f (b.f E.val))) (d e : ℝ)
    (hd : LogDiscrepancy a s.K s.B E d) (he : LogDiscrepancy b t.K t.B E e) : d < e := by
  obtain ⟨L, hl, ha, hd⟩ := hd
  obtain ⟨M, hm, hb, he⟩ := he
  obtain rfl := common_frame w a b hw h L M hl hm ha hb
  let s' : Stage U := { s with C := v • s.C }
  let t' : Stage U := { t with C := v • t.C }
  let w' : Wall s' t' 1 :=
    { w with
      W := W, a := a, b := b, comm := h, normal := hw
      canonical := ⟨L, hl, ha, hb⟩
      boundary := transport_transform w a b h w.boundary
      scaling := by
        intro F P Q hp hq
        simp only [s', t', Finsupp.smul_apply,
          transport_transform w a b h w.scaling F P Q hp hq]
      nef := by rw [one_smul]; exact w.nef
      descent := by rw [one_smul, one_smul]; exact w.descent }
  obtain ⟨D, G, hD, hG, _, hlt⟩ := wallComparison hp w' hr.inRange 0 le_rfl zero_lt_one.le zero_lt_one
  rw [zero_smul, add_zero] at hD hG
  have h₁ := (pullbackCoeffUnique s.pair.1.2.1.1 hw a E _ s.pair.1.2.1.2.2).unique (hD E) hd
  have h₂ := (pullbackCoeffUnique t.pair.1.2.1.1 hw b E _ t.pair.1.2.1.2.2).unique (hG E) he
  have h₃ := hlt E zero_lt_one hc
  rw [h₁, h₂] at h₃
  exact (sub_lt_sub_iff_left _).mp h₃

end Strata

end BCHM
end
end
