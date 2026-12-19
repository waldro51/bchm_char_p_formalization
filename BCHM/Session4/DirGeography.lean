module

public import BCHM.Session4.InductionBound
public import BCHM.Directed
public import BCHM.Session4.DirCentre
import BCHM.Nonvanishing
public import BCHM.Session4.DirTermination
import BCHM.Session4.DirMovable
import BCHM.Session4.DirMarked
import BCHM.Session4.DirBox
public import BCHM.GeographySteps
public import BCHM.Types.Directed
import BCHM.Session4.DirTail
import BCHM.Session4.DirRestart
import BCHM.Session4.DirReplaced
import BCHM.Session4.DirRank
import Mathlib.Order.Filter.Finite

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

open Filter
open scoped Topology

namespace Geography
variable {π : X.S ⟶ U.S}

-- @supports lem:smallgeography
-- @proof geo:local | 769 | research
/-- Given geography in lower polytope dimension over every intermediate
base, obtain a finite set of models near one movable centre. -/
theorem nearCentre [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) (hr : InScope p X)
    (hπ : ProjectiveOver π) (hf : QFactorial X) (K B : Divisor X) (P : Finset (Divisor X))
    (h : ∀ D ∈ convexHull ℝ (P : Set (Divisor X)), KltPair K D ∧ Big π D)
    (hb : B ∈ convexHull ℝ (P : Set (Divisor X))) (hm : Movable π (K+B))
    (ih : ∀ (T V : Variety k) (f : T.S ⟶ V.S), ProjectiveOver f → QFactorial T →
      topologicalKrullDim T.S = topologicalKrullDim X.S → ∀ L (Q : Finset (Divisor T)),
      rank Q < rank P → (∀ G ∈ convexHull ℝ (Q : Set (Divisor T)), KltPair L G ∧ Big f G) →
      Covered f L (convexHull ℝ (Q : Set (Divisor T)))) :
    ∃ ε : ℝ, 0 < ε ∧ Covered π K {G | G ∈ convexHull ℝ (P : Set (Divisor X)) ∧ Near B G ε} := by
  have he := movable_pseudo hπ (h B hb).1.1.1 hf hm
  have hg := (NV.nonvanishing hp hr hπ hf K B (h B hb).1 (h B hb).2 he).2
  exact nearCentreOfGoodModel hp hr hπ hf K B P h hb hm ih hg

end Geography

variable [alg : IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [ch : CharP k p] (hp : p.Prime)
include alg ch hp

section
variable {π : X.S ⟶ U.S} (hπ : ProjectiveOver π) (hr : InScope p X) (hf : QFactorial X)
include hπ hr hf

-- @proof lem:smallgeography | 746 | frontier
/-- For a finite polytope of big klt boundaries finitely many small factorial
modifications suffice to make every movable adjoint in the polytope nef. -/
theorem smallGeography (K : Divisor X) (P : Finset (Divisor X))
    (h : ∀ B ∈ convexHull ℝ (P : Set (Divisor X)), KltPair K B ∧ Big π B) :
    ∃ S : Finset (BirationalContraction π), (∀ φ ∈ S, SmallFactorial φ) ∧
      ∀ B ∈ convexHull ℝ (P : Set (Divisor X)), Movable π (K+B) → ∃ φ ∈ S, NefOn φ (K+B) := by
  change Geography.Covered π K (convexHull ℝ (P : Set (Divisor X)))
  suffices ∀ n : ℕ, ∀ (T V : Variety k) (f : T.S ⟶ V.S), ProjectiveOver f → QFactorial T →
      InScope p T → ∀ L (Q : Finset (Divisor T)), Geography.rank Q = n →
      (∀ G ∈ convexHull ℝ (Q : Set (Divisor T)), KltPair L G ∧ Big f G) →
      Geography.Covered f L (convexHull ℝ (Q : Set (Divisor T))) from
    this _ X U π hπ hf hr K P rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T V f hproj hfac hdim L Q hn hQ
    by_cases he : (convexHull ℝ (Q : Set (Divisor T))).Nonempty
    · obtain ⟨B, hb⟩ := he
      apply Geography.finiteCover hproj (hQ _ hb).1.1.1 hfac L Q
      intro D hd hm
      apply Geography.nearCentre hp hdim hproj hfac L D Q hQ hd hm
      intro T' V' f' hf' hfac' heq L' Q' hlt hQ'
      exact ih _ (hlt.trans_eq hn) T' V' f' hf' hfac'
        ⟨hdim.1, heq.trans_lt hdim.2⟩ L' Q' rfl hQ'
    · exact ⟨∅, by simp, fun D hd => (he ⟨D, hd⟩).elim⟩

-- @proof cor:smallgeography | 810 | research
/-- Near the numerical class of a klt adjoint with big boundary only finitely
many marked small factorial models have a nef cone meeting the neighbourhood. -/
theorem localGeography (K B : Divisor X) (h : KltPair K B) (hb : Big π B)
    (c : CartierCoordinates π) :
    ∃ (V : Set (Fin c.rank → ℝ)) (S : Finset (BirationalContraction π)),
      IsOpen V ∧ c.coord (K+B) ∈ V ∧ (∀ ψ ∈ S, SmallFactorial ψ) ∧
      ∀ (φ : BirationalContraction π), SmallFactorial φ →
        ∀ D, c.coord D ∈ V → NefOn φ D → ∃ ψ ∈ S, SameMarking φ ψ := by
  obtain ⟨V,P,ho,hv,hP,hx⟩ := Directed.boundary_box hp hπ hf K B h hb c
  obtain ⟨S,hs,hS⟩ := smallGeography hp hπ hr hf K P hP
  refine ⟨V,S,ho,hv,hs,fun φ hφ D hd hn => ?_⟩
  obtain ⟨G,hG,hm,A,hA,ha⟩ :=
    Directed.ample_meeting hπ h.1.1 hf c V ho K P hx φ hφ D hd hn
  obtain ⟨ψ,hψ,hN⟩ := hS G hG hm
  obtain ⟨i,hi,T,a,b,he,hb⟩ := markedUnique hp hπ hr hf h.1.1 ψ φ (hs ψ hψ) hφ
    (K+G) hN A hA ha
  refine ⟨ψ,hψ,i.symm,?_,T,b,a,he.symm,?_⟩
  · rw [← hi, Iso.symm_hom, Iso.inv_hom_id_assoc]
  · rw [← Category.assoc, ← hb, Iso.symm_hom, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
end

omit alg ch hp
-- @supports dir:representative close:scaling
-- @proof dir:finiteTail | 913 | hard
/-- A convergent sequence of classes nef on marked small models is
eventually covered by finitely many markings near a big-boundary klt adjoint. -/
theorem Directed.finiteMarkings [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hr : InScope p X) {π : X.S ⟶ U.S} (hπ : ProjectiveOver π) (hf : QFactorial X)
    (c : CartierCoordinates π) (K B : Divisor X) (hk : KltPair K B) (hb : Big π B)
    (φ : ℕ → BirationalContraction π) (hs : ∀ i, SmallFactorial (φ i))
    (D : ℕ → Divisor X) (hn : ∀ i, NefOn (φ i) (D i))
    (hlim : Tendsto (fun i => c.coord (D i)) atTop (𝓝 (c.coord (K+B)))) :
    ∃ S : Finset (BirationalContraction π), ∀ᶠ i in atTop, ∃ ψ ∈ S, SameMarking (φ i) ψ := by
  obtain ⟨V, S, ho, hv, _, hs'⟩ := localGeography hp hπ hr hf K B hk hb c
  exact ⟨S, (hlim.eventually (ho.mem_nhds hv)).mono
    fun i hi => hs' (φ i) (hs i) (D i) hi (hn i)⟩

include alg ch hp
variable (r : Run U) (hr : InScope p (r.s 0).X)
include hr

/-- Finite marked geography excludes an infinite run whenever the
limiting class has a positive multiple represented by a big-boundary
klt adjoint. The original program itself may be dlt. -/
private theorem finite_tail_contradiction {u c : ℝ} (hu : 0 ≤ u)
    (hle : ∀ i, u ≤ r.u i) (hlim : Tendsto r.u atTop (𝓝 u)) (hc : 0 < c)
    {B : Divisor (r.s 0).X} (hk' : KltPair (r.s 0).K B) (hb' : Big (r.s 0).π B)
    (he : RelLinEq (r.s 0).π ((r.s 0).K+B) (c • ((r.s 0).D+u • (r.s 0).C))) :
    False := by
  have hstage (i : ℕ) : ∃ G, KltPair (r.s i).K G ∧ Big (r.s i).π G ∧
      RelLinEq (r.s i).π ((r.s i).K+G) (c • ((r.s i).D+u • (r.s i).C)) := by
    induction i with
    | zero => exact ⟨B,hk',hb',he⟩
    | succ i ih =>
      obtain ⟨G,hG,hbig,hlin⟩ := ih
      exact Directed.push_limit (r.w i) (r.pos i) (hle i) hc G hG hbig hlin
  obtain ⟨j,hj⟩ := eventually_atTop.mp (Directed.eventually_small r)
  obtain ⟨G,hG,hbig,hlin⟩ := hstage j
  obtain ⟨q,hq⟩ := Directed.tail_paths r j hj
  let s := r.s j
  obtain ⟨e⟩ := numericalLattice s.π s.proj hG.1.1
  let A (x : ℝ) := c • (s.D+x • s.C)
  have hcont : Continuous (fun x : ℝ => e.coord (A x)) := by
    refine continuous_pi fun i => ?_
    simp only [A,map_smul,map_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    exact continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))
  have heq : e.coord (s.K+G) = e.coord (A u) :=
    (e.detects _ _ hG.1.2.2 (realCartierOfFactorial s.fac _)).mp
      (numericalOfLinear _ s.proj hG.1.1 _ _ hlin)
  have hconv : Tendsto (fun n => e.coord (A (r.u (j+n)))) atTop (𝓝 (e.coord (s.K+G))) := by
    rw [heq]
    have hshift : Tendsto (fun n : ℕ => j+n) atTop atTop := by
      simpa only [Nat.add_comm _ j] using tendsto_add_atTop_nat j
    exact (hcont.tendsto u).comp (hlim.comp hshift)
  have hnef (n : ℕ) : NefOn (q n).mark (A (r.u (j+n))) := by
    let t := r.s (j+n)
    refine ⟨c • (t.D+r.u (j+n) • t.C),?_,?_⟩
    · intro E P Q hP hQ
      change c • (t.D Q + r.u (j+n) • t.C Q) = c • (s.D P + r.u (j+n) • s.C P)
      rw [show t.D Q = s.D P from (q n).adj E P Q hP hQ,
        show t.C Q = s.C P from (q n).scale E P Q hP hQ]
    · have hn := (r.w (j+n)).nef
      have hx := t.pair.1.2.1.1
      apply (nefCurveCriterion t.π t.proj hx _ (Session1.realSmul hn.1 c)).mpr
      intro C hv
      rw [Session1.degree_smul hx C hn.1]
      exact mul_nonneg hc.le ((nefCurveCriterion _ t.proj hx _ hn.1).mp hn C hv)
  obtain ⟨S,hS⟩ := Directed.finiteMarkings hp (Directed.stage_range hp r hr j) s.proj s.fac e
    s.K G hG hbig (fun n => (q n).mark) (fun n => (q n).small)
    (fun n => A (r.u (j+n))) hnef hconv
  obtain ⟨ψ,_,hf⟩ := S.frequently_exists.mp hS.frequently
  obtain ⟨n,hn⟩ := hf.exists
  obtain ⟨m,hm,hlt⟩ := (hf.and_eventually (eventually_gt_atTop n)).exists
  exact (hq n m hlt).no_repeat ψ hn hm


open Strata

-- @supports dir:restart
-- @proof dir:positiveRestart | 930 | research
/-- At a positive parameter the restricted adjoint has a big klt
representative. Here the hypotheses already require an infinite run.
After directed avoidance, ambient finite geography rules this out by
using the restart comparison at the actual limiting parameter. -/
theorem Directed.restartPositive (hc : r.Controlled) (v : ℝ) (hv : r.u 0 ≤ v)
    (h : Restart (r.s 0) v) (u : ℝ) (hu : 0 < u) (hle : u ≤ v)
    (Z : Set (r.s 0).X.S) (hz : Stratum (r.s 0).B Z) (N : Normalization Z) :
    ∃ L G, KltPair L G ∧ Big (N.map ≫ (r.s 0).π) G ∧
      ∃ D, Restricts N.map ((r.s 0).D + u • (r.s 0).C) D ∧
        RelLinEq (N.map ≫ (r.s 0).π) D (L+G) := by
  obtain ⟨t,ht,htle,hlim⟩ := Directed.limitExists hp r hr.inRange
  obtain ⟨F,hF,hbig,he⟩ := Directed.restart_limit hp (r.s 0) hc.1 ht ((htle 0).trans hv) h
  exact (finite_tail_contradiction hp r hr ht htle hlim one_pos hF hbig
    (by rwa [one_smul])).elim

-- @proof close:scaling | 12220 | frontier
/-- A klt program with ample scaling has no infinite run if the adjoint is
not pseudo-effective or the boundary or adjoint is big. -/
theorem ampleTermination (hk : KltPair (r.s 0).K (r.s 0).B)
    (ha : Ample (r.s 0).π (r.s 0).C)
    (h : ¬ PseudoEffective (r.s 0).π (r.s 0).D ∨
      Big (r.s 0).π (r.s 0).B ∨ Big (r.s 0).π (r.s 0).D) : False := by
  obtain ⟨u,hu,hle,hlim⟩ := Directed.limitExists hp r hr.inRange
  have hb : 0 < u ∨ Big (r.s 0).π (r.s 0).B ∨ Big (r.s 0).π (r.s 0).D := by
    rcases h with hn | hbig
    · obtain ⟨δ,hδ,hd⟩ := Directed.positive_limit r hk ha hn
      exact Or.inl (hδ.trans_le (ge_of_tendsto hlim (Eventually.of_forall hd)))
    exact Or.inr hbig
  obtain ⟨c,B,hc,hk',hb',he⟩ := Directed.bigLimit hp r hr.inRange hk ha u hu hb
  exact finite_tail_contradiction hp r hr hu hle hlim hc hk' hb' he

end BCHM
end
end
