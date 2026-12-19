module
import Mathlib.Logic.Equiv.Fin.Basic

public import BCHM.GraphsSteps
public import BCHM.Session3.MarkRemoval
public import BCHM.Session3.WideTower
public import BCHM.Session3.GStepsCluster
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Construction of the sequence of small marks. We record a strict lower
cutoff for each rounded row and ensure that it is nondecreasing. Removing
the last mark then preserves selection for the earlier rows. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open scoped Classical
universe u
namespace BCHM.Graphs.Marking
variable {k : Type u} [Field k] {T : Variety k} {Z Y : Chart T}

def top (Tree : Chart T → Chart T → Prop) (Z : Chart T) (B : (T.F → ℝ) → ℝ) :=
  sSup {s | ∃ Y, Tree Z Y ∧ s = threshold Y B}

/-- The threshold and selection results used in the recursion. -/
structure Inputs (T : Variety k) (Tree : Chart T → Chart T → Prop) : Prop where
  desc {Z X : Chart T} : Tree Z X → Descendant Z X
  lift {Z X : Chart T} : Descendant Z X → Tree X X → Tree Z X
  self {Z X : Chart T} : Tree Z X → Tree X X
  subtract {X : Variety k} {K B D : Divisor X} (hq : QFactorial X) (hb : 0 ≤ B)
      (hd : 0 ≤ D) (h : Plt K (B+D)) : Plt K B
  nonneg {Y : Chart T} {v : T.F → ℝ} {d : ℝ} (hq : Y.Q v d) : NonnegativeOn Y.A v
  fixed (Z : Chart T) : Z.PrimeOrder Z.v ∧ Z.Q Z.v Z.q ∧ 0 < Z.q
  restore (Z : Chart T) : Z.A = {f ∈ Z.C | 0 ≤ Z.v f} ∧ ∃ f ∈ Z.C, Z.v f = -1
  minimum (Z : Chart T) (B : Marks Z) (hb : Positive Z B.val Z.m 0) :
    ∃ r : ℚ, 0 < r ∧ IsLeast (Ratios Z B.val) (r : ℝ)
  mono (Z Y : Chart T) (ha : Descendant Z Y)
      (B : Marks Z) (hb : Positive Z B.val Z.m 0) :
    threshold Z B.val ≤ threshold Y B.val
  select {Z X : Chart T} (ha : Tree Z X) (B : Marks Z) (hb : Positive Z B.val Z.m 0)
      {c ρ : ℝ} (hc : ρ < c) (h : c-ρ < threshold X B.val)
      (R : Tower B X (top Tree X B.val)) :
    ∃ Y I t, Selected B X Y I t c ρ ∧ Tree Y Y ∧ I.Nonempty ∧ 0 < idealOrder I Y.v
  round (Z : Chart T) (hf : Z.Failed) (hZ : Tree Z Z) (B : Marks Z) (hb : Positive Z B.val Z.m 0)
      (c : ℝ) (hc : c = top Tree Z B.val) (hpos : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ (X Y : Chart T), Descendant Z X → Transition X Y →
      Y.Failed → Tree Y Y → ∀ (I : Finset T.F), GeneratesIdeal X I →
      ∀ t : ℚ, c-ρ < (t:ℝ) → (t:ℝ) < threshold X B.val → MarkedPair Y B I t →
      B.val Y.v + (t:ℝ) * idealOrder I Y.v < Y.q →
      FloorTest Y B I c ∧ Supports Y B.val I c ∧
        (Y.q:ℝ) ≤ B.val Y.v + c * idealOrder I Y.v
  persistent (Z : Chart T) (hf : Z.Failed) (hZ : Tree Z Z) (B : Marks Z) (hb : Positive Z B.val Z.m 0) :
    ∃ (c : ℚ) (X Y : Chart T), 0 < c ∧
      top Tree Z B.val = c ∧ Descendant Z X ∧ Transition X Y ∧ Y.Failed ∧ Tree Y Y ∧
      ∀ W, Tree Y W → top Tree W B.val = c
  bound (Z : Chart T) (hf : Z.Failed) (hZ : Tree Z Z) (B : Marks Z) (hb : Positive Z B.val Z.m 0) :
    0 < top Tree Z B.val ∧ ∀ X, Tree Z X → threshold X B.val ≤ top Tree Z B.val
  tower (Z : Chart T) (hf : Z.Failed) (hZ : Tree Z Z) (B : Marks Z) (hb : Positive Z B.val Z.m 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ X : Chart T, Tree Z X →
      top Tree Z B.val - ρ < threshold X B.val →
      ∃ R : Tower B X (top Tree X B.val), ∀ i, Tree (R.Y i) (R.Y i)
  compact (Z : Chart T) : IsCompact {v : T.F → ℝ | ∃ d ≤ 1, Z.Q v d}

variable {Tree : Chart T → Chart T → Prop}

private lemma transport (h : Descendant Z Y) :
    Z.A ⊆ Y.A ∧ Z.C ⊆ Y.C ∧ (∀ v, Y.PrimeOrder v → Z.PrimeOrder v) ∧
      ∀ v d, Y.Q v d → Z.Q v d := by
  induction h with
  | refl => exact ⟨Set.Subset.rfl,Set.Subset.rfl,fun _ h => h,fun _ _ h => h⟩
  | tail _ ht ih =>
    obtain ⟨hA,_,⟨s,_,_,_,_,hC⟩,_,hprime,hQ⟩ := ht.1
    refine ⟨ih.1.trans hA,?_,fun v h => ih.2.2.1 v (hprime v h),
      fun v d h => ih.2.2.2 v d (hQ v d h)⟩
    rw [hC]
    exact ih.2.1.trans fun f hf => ⟨0, by simpa⟩

private def rebase (h : Descendant Z Y) (B : Marks Z) : Marks Y :=
  ⟨B.count, B.f, fun i => ⟨(transport h).1 (B.regular i).1, (B.regular i).2⟩,
    B.e, B.effective⟩

private abbrev push (B : Marks Z) (f : T.F) (hf : f ∈ Z.A) (hz : f ≠ 0)
    (e : ℚ) (he : 0 < e) : Marks Z :=
  Graphs.MarkChange.push (Z := Z) B f hf hz e he

private lemma val_push (B : Marks Z) {f : T.F} (hf : f ∈ Z.A) (hz : f ≠ 0)
    {e : ℚ} (he : 0 < e) (v : T.F → ℝ) :
    (push B f hf hz e he).val v = B.val v + e * v f :=
  Graphs.MarkChange.val_push (Z := Z) B hf hz he v

private lemma remove (H : Inputs T Tree) {B : Marks Z} {f : T.F} {hf : f ∈ Z.A} {hz : f ≠ 0}
    {e : ℚ} {he : 0 < e} {I : Finset T.F} {t : ℚ} (ht : 0 < (t : ℝ))
    (h : MarkedPair Y (push B f hf hz e he) I t) : MarkedPair Y B I t :=
  Graphs.MarkChange.remove (Z := Z) (Y := Y) (B := B) (hf := hf) (hz := hz)
    (he := he) (fun {_ _ _ _} hq hb hd hp => H.subtract hq hb hd hp) ht h

private lemma scaled {v : T.F → ℝ} {d r : ℝ} (h : Z.Q v d) (hr : 0 < r) :
    Z.Q (fun f => r*v f) (r*d) := by
  obtain ⟨a,s,⟨K,ha⟩,hs,rfl⟩ := h
  exact ⟨_,_,⟨K,ha.rescale hr⟩,hs.rescale hr,by ring⟩

private lemma coord_bound (H : Inputs T Tree) (Z : Chart T) (f : T.F) :
    ∃ m : ℝ, 0 < m ∧ ∀ v d, Z.Q v d → d ≤ 1 → v f ≤ m := by
  obtain ⟨b,hb⟩ := ((H.compact Z).image (continuous_apply f)).bddAbove
  exact ⟨max b 1,lt_max_of_lt_right one_pos, fun v d hv hd =>
    (hb ⟨v,⟨d,hd,hv⟩,rfl⟩).trans (le_max_left _ _)⟩

private lemma positive (H : Inputs T Tree) {v : T.F → ℝ} {d : ℝ} (hv : Z.PrimeOrder v)
    (hd : Z.Q v d) : 0 < d := by
  obtain ⟨X,hX,a,E,r,hr,he⟩ := hv
  have := primeStalkDVR hX E
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk E.val)
  let f := Z.ι.symm (a.pull.symm (germ X E.val t))
  have hf : v f = r := by
    simpa [f,ord,germ,Scheme.ord_algebraMap_irreducible ht] using
      he (a.pull.symm (germ X E.val t))
  obtain ⟨m,hm,hbound⟩ := coord_bound H Z f
  by_contra! h
  have hr' : 0 < (m+1)/r := div_pos (by linarith) hr
  have hh := hbound _ _ (scaled hd hr') ((mul_nonpos_of_nonneg_of_nonpos hr'.le h).trans zero_le_one)
  change (m+1)/r * v f ≤ m at hh
  rw [hf,div_mul_cancel₀ _ hr.ne'] at hh
  linarith

private lemma small_mark (H : Inputs T Tree) (Z : Chart T) (f : T.F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ e : ℚ, 0 < e ∧ ∀ v d, Z.PrimeOrder v → Z.Q v d → (e:ℝ) * v f ≤ δ*d := by
  obtain ⟨m,hm,hbound⟩ := coord_bound H Z f
  obtain ⟨e,he,hsmall⟩ := exists_rat_btwn (div_pos hδ hm)
  refine ⟨e,by exact_mod_cast he,fun v d hv hd => ?_⟩
  have hpos := positive H hv hd
  have h := hbound _ _ (scaled hd (inv_pos.mpr hpos)) (inv_mul_cancel₀ hpos.ne').le
  change d⁻¹ * v f ≤ m at h
  rw [← div_eq_inv_mul,div_le_iff₀ hpos] at h
  refine (mul_le_mul_of_nonneg_left h he.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((lt_div_iff₀ hm).mp hsmall).le hpos.le

private def Budget (B : Marks Z) (b : ℝ) : Prop :=
  ∀ v d, Z.PrimeOrder v → Z.Q v d → B.val v ≤ b*d

private lemma admissible (H : Inputs T Tree) {B : Marks Z} {b : ℝ}
    (hc : b < 1/2) (hb : Budget B b) : Positive Z B.val Z.m 0 := by
  intro v hv d hd
  have h := (hb v d hv hd).trans_lt (mul_lt_mul_of_pos_right hc (positive H hv hd))
  rw [zero_mul,add_zero]
  linarith [positive H hv hd]

private lemma budget_rebase (h : Descendant Z Y) {B : Marks Z} {b : ℝ}
    (hb : Budget B b) : Budget (rebase h B) b :=
  fun v d hv hd => hb v d ((transport h).2.2.1 v hv) ((transport h).2.2.2 v d hd)

private lemma minimum_ratio (H : Inputs T Tree) (B : Marks Z) (hb : Positive Z B.val Z.m 0) :
    IsLeast (Ratios Z B.val) (threshold Z B.val) := by
  obtain ⟨r,-,hr⟩ := H.minimum Z B hb
  rwa [threshold,hr.csInf_eq]

/-- An interval missing system thresholds for each ordered list of positive
individual weights. -/
def HasGap (β : (r : ℕ) → (Fin r → ℚ) → ℝ → Prop) : Prop :=
  ∀ r (e : Fin r → ℚ) c, (∀ i, 0 < e i) → (0:ℝ) < c →
    ∃ δ > 0, ∀ s, β r e s → c-δ < s → c ≤ s

/-- Test and rounding information retained at every stage. -/
def Refined (R : WideTower Z) (β : (r : ℕ) → (Fin r → ℚ) → ℝ → Prop) : Prop :=
  ∀ m, (∀ i < m, R.f i ∈ (R.P m).A) ∧
    ∀ j ≤ m, ∃ (B : Marks (R.Y j)) (e : Fin B.count ≃ Fin j),
      (∀ i, B.f i = R.f (e i).val ∧ B.e i = R.e (e i).val) ∧
      (∀ u, B.val u = ∑ i ∈ Finset.range j, (R.e i:ℝ) * u (R.f i)) ∧
      (∀ u d, (R.P m).PrimeOrder u → (R.P m).Q u d → B.val u < d) ∧
      FloorTest (R.P m) B (R.I m) (R.c j) ∧
      ∃ t : ℚ, 0 < t ∧ MarkedPair (R.P m) B (R.I m) t ∧
        B.val (R.P m).v + (t:ℝ) * idealOrder (R.I m) (R.P m).v < (R.P m).q ∧
        ∀ s, β B.count B.e s → (t:ℝ) ≤ s → (R.c j:ℝ) ≤ s

private def Labels (B : Marks Z) (f : ℕ → T.F) (e : ℕ → ℚ) (n : ℕ) : Prop :=
  ∃ t : Fin B.count ≃ Fin n, ∀ i, B.f i = f (t i).val ∧ B.e i = e (t i).val

private lemma Labels.extend {B : Marks Z} {f : ℕ → T.F} {e : ℕ → ℚ} {n : ℕ}
    (h : Labels B f e n) (hf : f n ∈ Z.A) (hz : f n ≠ 0) (he : 0 < e n) :
    Labels (push B (f n) hf hz (e n) he) f e (n+1) := by
  obtain ⟨t,ht⟩ := h
  let u := ((finSuccEquiv _).trans (Equiv.optionCongr t)).trans
    (finSuccEquiv' (Fin.last n)).symm
  refine ⟨u,fun i => ?_⟩
  change (Fin.cons (f n) B.f : Fin (B.count+1) → T.F) i = f (u i).val ∧
    (Fin.cons (e n) B.e : Fin (B.count+1) → ℚ) i = e (u i).val
  cases i using Fin.cases with
  | zero => simp [u]
  | succ i => simpa [u] using ht i

variable {β : (r : ℕ) → (Fin r → ℚ) → ℝ → Prop}

private structure Stage (T : Variety k) (Tree : Chart T → Chart T → Prop)
    (β : (r : ℕ) → (Fin r → ℚ) → ℝ → Prop) where
  Y : Chart T
  P : Chart T
  B : Marks Y
  c : ℚ
  pos : 0 < c
  ρ : ℝ
  cutoff : 0 < (c : ℝ) - ρ
  b : ℝ
  small : b < 1/2
  bound : Budget B b
  I : Finset T.F
  t : ℚ
  selected : Selected B Y P I t c ρ
  support : Supports P B.val I c
  ready : Tree P P
  tower : ∃ R : Tower B P (top Tree P B.val), ∀ i, Tree (R.Y i) (R.Y i)
  gap : (∀ i, 0 < B.e i) → ∀ s, β B.count B.e s → (c:ℝ)-ρ < s → (c:ℝ) ≤ s
  upper : ∀ X W J u, Selected B X W J u c ρ → Tree W W →
    FloorTest W B J c ∧ (W.q:ℝ) ≤ B.val W.v + c*idealOrder J W.v

private lemma choose_stage (H : Inputs T Tree) (hβ : HasGap β) (hf : Z.Failed) (hZ : Tree Z Z) (B : Marks Z)
    {b : ℝ} (hsmall : b < 1/2) (hb : Budget B b) {a : ℝ} (ha : a < top Tree Z B.val) :
    ∃ S : Stage T Tree β, ∃ h : Descendant Z S.Y, S.B = rebase h B ∧ a ≤ S.c - S.ρ := by
  have hpos := admissible H hsmall hb
  obtain ⟨c,X₀,P₀,hc,hce,hX₀,hstep,hP₀,hr₀,hconst⟩ := H.persistent Z hf hZ B hpos
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  obtain ⟨r,hr,hrc,hround⟩ := H.round Z hf hZ B hpos c hce.symm hc'
  obtain ⟨s,hs,htower⟩ := H.tower Z hf hZ B hpos
  have hgap : ∃ d > 0, (∀ i, 0 < B.e i) → ∀ u, β B.count B.e u → (c:ℝ)-d < u → (c:ℝ) ≤ u := by
    by_cases hb : ∀ i, 0 < B.e i
    · obtain ⟨d,hd,h⟩ := hβ B.count B.e c hb hc'
      exact ⟨d,hd,fun _ => h⟩
    exact ⟨1,one_pos,fun h => (hb h).elim⟩
  obtain ⟨d,hd,hg⟩ := hgap
  let ρ := min r (min s (min ((c:ℝ)-a) d))
  have hρ : 0 < ρ := lt_min hr (lt_min hs (lt_min (sub_pos.mpr (ha.trans_eq hce)) hd))
  have hρr : ρ ≤ r := min_le_left ..
  have hρs : ρ ≤ s := (min_le_right ..).trans (min_le_left ..)
  have hρm : ρ ≤ min ((c:ℝ)-a) d := (min_le_right ..).trans (min_le_right ..)
  have hρa : ρ ≤ (c:ℝ)-a := hρm.trans (min_le_left ..)
  have hρd : ρ ≤ d := hρm.trans (min_le_right ..)
  have hρc : ρ < (c:ℝ) := hρr.trans_lt hrc
  let L : Set ℝ := {u | ∃ X, Tree P₀ X ∧ u = threshold X B.val}
  have hne : L.Nonempty := ⟨_,P₀,hr₀,rfl⟩
  have hlt : (c:ℝ) - ρ < sSup L := (sub_lt_self _ hρ).trans_eq (hconst P₀ hr₀).symm
  obtain ⟨_,⟨Y,hY,rfl⟩,hnear⟩ := exists_lt_of_lt_csSup hne hlt
  have haY : Descendant Z Y := (hX₀.tail ⟨hstep,hP₀⟩).trans (H.desc hY)
  have hready := H.lift haY (H.self hY)
  have hnear' : top Tree Z B.val - s < threshold Y B.val := by
    rw [hce]
    exact (sub_le_sub_left hρs _).trans_lt hnear
  obtain ⟨R,-⟩ := htower _ hready hnear'
  obtain ⟨P,I,t,hsel,hP',-,-⟩ := H.select hready B hpos hρc hnear R
  let M := rebase haY B
  have hM : Budget M b := budget_rebase haY hb
  have hround' (X W : Chart T) (J : Finset T.F) (u : ℚ) (h : Selected M X W J u c ρ) (hLive : Tree W W) :
      FloorTest W M J c ∧ Supports W M.val J c ∧ (W.q:ℝ) ≤ M.val W.v + c*idealOrder J W.v := by
    obtain ⟨haX,he,hw,hJ,hu,hl,hm,hq⟩ := h
    exact (hround X W (haY.trans haX) he hw hLive J hJ u
      ((sub_le_sub_left hρr _).trans_lt hu) hl hm hq)
  obtain ⟨-,he,hP,hi,ht,hl,hm,hq⟩ := hsel
  have hsel' : Selected M Y P I t c ρ := ⟨.refl,he,hP,hi,ht,hl,hm,hq⟩
  have hyP : Descendant Y P := Relation.ReflTransGen.single ⟨he,hP⟩
  have hnearP : top Tree Z B.val - s < threshold P B.val :=
    hnear'.trans_le (H.mono Y P hyP M (admissible H hsmall hM))
  obtain ⟨U,hU⟩ := htower P (H.lift (haY.trans hyP) hP') hnearP
  have hU' : ∃ R : Tower M P (top Tree P M.val), ∀ i, Tree (R.Y i) (R.Y i) :=
    ⟨⟨U.Y,U.start,U.step,U.failed,U.pole,U.upper⟩,hU⟩
  refine ⟨⟨Y,P,M,c,hc,ρ,sub_pos.mpr hρc,b,hsmall,hM,I,t,hsel',
    (hround' _ _ _ _ hsel' hP').2.1,hP',hU',
    fun h u hu hlt => hg h u hu ((sub_le_sub_left hρd _).trans_lt hlt),
    fun X W J u h l => ⟨(hround' X W J u h l).1,(hround' X W J u h l).2.2⟩⟩,haY,rfl,?_⟩
  change a ≤ (c:ℝ) - ρ
  linarith

private structure Extends (S S' : Stage T Tree β) (f : T.F) (e : ℚ) : Prop where
  between : Descendant S.P S'.Y
  regular : f ∈ S'.Y.A
  pos : 0 < e
  values : ∀ v, S'.B.val v = S.B.val v + e*v f
  labels : ∀ (g : ℕ → T.F) (t : ℕ → ℚ) (n : ℕ), Labels S.B g t n →
    g n = f → t n = e → Labels S'.B g t (n+1)
  valid : ∀ X W I t, Selected S'.B X W I t S'.c S'.ρ → Selected S.B X W I t S.c S.ρ

private lemma Stage.desc (S : Stage T Tree β) : Descendant S.Y S.P :=
  Relation.ReflTransGen.single ⟨S.selected.2.1,S.selected.2.2.1⟩

private lemma acquire (S : Stage T Tree β) {f : T.F} (hf : f ∈ S.Y.C) :
    ∃ W : Chart T, Descendant S.P W ∧ f ∈ W.A ∧ W.Failed ∧ Tree W W := by
  obtain ⟨R,hR⟩ := S.tower
  obtain ⟨i,hi⟩ := exists_nat_gt (-S.P.v f)
  have h (j : ℕ) : Descendant S.P (R.Y j) := by
    induction j with
    | zero => rw [R.start]; exact .refl
    | succ j ih => exact ih.tail ⟨R.step j,R.failed _⟩
  exact ⟨R.Y (i+1),h _,R.pole i f ((transport S.desc).2.1 hf) (by linarith),R.failed _,hR _⟩

/-- Adding an effective mark decreases the threshold. -/
private lemma threshold_drop (H : Inputs T Tree) {B D : Marks Z}
    (hb : Positive Z B.val Z.m 0) (hd : Positive Z D.val Z.m 0)
    (h : ∀ v d, Z.Q v d → B.val v ≤ D.val v) :
    threshold Z D.val ≤ threshold Z B.val := by
  obtain ⟨v,d,hv,hq,hpos,he⟩ := (minimum_ratio H B hb).1
  rw [he]
  exact ((minimum_ratio H D hd).2 (show (d-D.val v)/idealOrder Z.m v ∈ Ratios Z D.val from
    ⟨v,d,hv,hq,hpos,rfl⟩)).trans
      (div_le_div_of_nonneg_right (sub_le_sub_left (h v d hq) d) hpos.le)

private lemma threshold_lower (H : Inputs T Tree) {B D : Marks Z} {b δ a t : ℝ}
    (hb : Budget B b) (hs : b < 1/2) (hd : Positive Z D.val Z.m 0)
    (hδ : 0 < δ) (ha : a < (1-2*δ)*t) (hp : 0 < a) (ht : 0 < t)
    (ht' : t ≤ threshold Z B.val)
    (h : ∀ v d, Z.PrimeOrder v → Z.Q v d → D.val v ≤ B.val v + δ*d) :
    a < threshold Z D.val := by
  obtain ⟨v,d,hv,hq,hpos,he⟩ := (minimum_ratio H D hd).1
  have ht'' := ht'.trans ((minimum_ratio H B (admissible H hs hb)).2
    (show (d-B.val v)/idealOrder Z.m v ∈ Ratios Z B.val from ⟨v,d,hv,hq,hpos,rfl⟩))
  have hbd := (hb v d hv hq).trans_lt (mul_lt_mul_of_pos_right hs (positive H hv hq))
  have hfac : 0 < 1-2*δ := pos_of_mul_pos_left (hp.trans ha) ht.le
  rw [he,lt_div_iff₀ hpos]
  calc
    _ < (1-2*δ)*(t*idealOrder Z.m v) := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right ha hpos
    _ ≤ (1-2*δ)*(d-B.val v) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hpos).mp ht'') hfac.le
    _ ≤ _ := by linarith [h v d hv hq,mul_lt_mul_of_pos_left hbd hδ]

private lemma admissible_slack (S : Stage T Tree β) :
    ∃ δ > (0:ℝ), S.b + δ < 1/2 ∧ S.c - S.ρ < (1-2*δ)*(S.t:ℝ) := by
  have ht := S.selected.2.2.2.2.1
  have ht' : 0 < (S.t : ℝ) := S.cutoff.trans ht
  have hpos := div_pos (sub_pos.mpr ht) (mul_pos (show (0:ℝ) < 2 by norm_num) ht')
  obtain ⟨δ,hδ,hsmall⟩ := exists_between (lt_min (sub_pos.mpr S.small) hpos)
  obtain ⟨hb,h⟩ := lt_min_iff.mp hsmall
  exact ⟨δ,hδ,by linarith,by linarith [(lt_div_iff₀ (by linarith : 0 < 2 * (S.t:ℝ))).mp h]⟩

private lemma advance_with (H : Inputs T Tree) (hβ : HasGap β) (S : Stage T Tree β) {f : T.F} (hz : f ≠ 0)
    {W : Chart T} (hW : Descendant S.P W) (hfW : f ∈ W.A) (hfail : W.Failed) (hr : Tree W W)
    {δ : ℝ} (hδ : 0 < δ) (hbδ : S.b + δ < 1/2) (hgap : S.c - S.ρ < (1-2*δ)*(S.t:ℝ))
    (e : ℚ) (he : 0 < e) (hmark : ∀ v d, W.PrimeOrder v → W.Q v d → (e:ℝ)*v f ≤ δ*d) :
    ∃ S' : Stage T Tree β, Extends S S' f e := by
  have hY := S.desc.trans hW
  let B := rebase hY S.B
  have hb : Budget B S.b := budget_rebase hY S.bound
  let D := push B f hfW hz e he
  have hD (v d) (hv : W.PrimeOrder v) (hq : W.Q v d) : D.val v ≤ B.val v + δ*d := by
    rw [show D.val v = _ from val_push B hfW hz he v]
    exact add_le_add le_rfl (hmark v d hv hq)
  have hbd : Budget D (S.b+δ) := by
    intro v d hv hq
    rw [add_mul]
    exact (hD v d hv hq).trans (add_le_add (hb v d hv hq) le_rfl)
  have hpos := admissible H hbδ hbd
  have ht := S.selected.2.2.2.2.1
  have hmono := H.mono S.Y W hY S.B (admissible H S.small S.bound)
  have htW : (S.t:ℝ) ≤ threshold W B.val := S.selected.2.2.2.2.2.1.le.trans hmono
  have hnear := threshold_lower H hb S.small hpos hδ hgap S.cutoff (S.cutoff.trans ht) htW hD
  have hceil := hnear.trans_le ((H.bound W hfail hr D hpos).2 W hr)
  obtain ⟨S',hW',heq,hcut⟩ := choose_stage H hβ hfail hr D hbδ hbd hceil
  refine ⟨S',hW.trans hW',(transport hW').1 hfW,he,?_,?_,?_⟩
  · intro v
    rw [heq]
    exact val_push B hfW hz he v
  · rintro g t n hl rfl rfl
    rw [heq]
    exact Labels.extend (B := B) hl hfW hz he
  intro X P I t hsel
  rw [heq] at hsel
  obtain ⟨hx,hp,hfail',hi,ht',hlt,hm,hq⟩ := hsel
  have hX := hW'.trans hx
  have hP : Descendant W P := hX.tail ⟨hp,hfail'⟩
  have he' : 0 ≤ (e:ℝ) := by exact_mod_cast he.le
  have hle (v d) (h : W.Q v d) : B.val v ≤ D.val v := by
    rw [show D.val v = _ from val_push B hfW hz he v]
    exact le_add_of_nonneg_right (mul_nonneg he' (H.nonneg h _ hfW))
  have hmono' := threshold_drop H (admissible H S.small (budget_rebase hX hb))
    (admissible H hbδ (budget_rebase hX hbd))
    (fun v d h => hle v d ((transport hX).2.2.2 _ _ h))
  have hfix := (H.fixed P).2.1
  have hval : S.B.val P.v ≤ D.val P.v := hle _ _ ((transport hP).2.2.2 _ _ hfix)
  refine ⟨hY.trans hX,hp,hfail',hi,hcut.trans_lt ht',hlt.trans_le hmono',?_,
    (add_le_add hval le_rfl).trans_lt hq⟩
  exact remove H (B := B) (hf := hfW) (hz := hz) (he := he) (S'.cutoff.trans ht') hm

private lemma advance (H : Inputs T Tree) (hβ : HasGap β) (S : Stage T Tree β) {f : T.F} (hf : f ∈ S.Y.C) (hz : f ≠ 0) :
    ∃ (S' : Stage T Tree β) (e : ℚ), Extends S S' f e := by
  obtain ⟨W,hW,hfW,hfail,hr⟩ := acquire S hf
  obtain ⟨δ,hδ,hbδ,hgap⟩ := admissible_slack S
  obtain ⟨e,he,hmark⟩ := small_mark H W f hδ
  obtain ⟨S',hs⟩ := advance_with H hβ S hz hW hfW hfail hr hδ hbδ hgap e he hmark
  exact ⟨S',e,hs⟩

private lemma list_functions [Countable k] (H : Inputs T Tree) (Z : Chart T) :
    ∃ f : ℕ → T.F, Set.range f = Z.C \ {0} := by
  obtain ⟨⟨E,hE⟩,hfrac⟩ := chartBase Z
  let U := Set.range (scalar T) ∪ (E : Set T.F)
  have : Countable U := ((Set.countable_range _).union E.countable_toSet).to_subtype
  let r := (aeval (fun x : U => x.val) : MvPolynomial U ℤ →ₐ[ℤ] T.F).toRingHom
  have hsub : Subring.closure U ≤ r.range := by
    refine Subring.closure_le.mpr fun x hx => ⟨MvPolynomial.X ⟨x,hx⟩,?_⟩
    exact aeval_X _ _
  let φ (t : MvPolynomial U ℤ × MvPolynomial U ℤ) := r t.1 / r t.2
  have hcount : (Z.C \ {0}).Countable := by
    refine (Set.countable_range φ).mono fun f _ => ?_
    obtain ⟨y,hy,z,hz,rfl⟩ := hfrac f
    rw [hE] at hy hz
    obtain ⟨p,rfl⟩ := hsub hy
    obtain ⟨q,rfl⟩ := hsub hz
    exact ⟨(p,q),rfl⟩
  obtain ⟨g,hg,hpole⟩ := (H.restore Z).2
  have hg0 : g ≠ 0 := fun h => by simp [h,Chart.v,ord] at hpole
  obtain ⟨f,hf⟩ := hcount.exists_eq_range ⟨g,hg,hg0⟩
  exact ⟨f,hf.symm⟩

private lemma run (H : Inputs T Tree) (hβ : HasGap β) (S₀ : Stage T Tree β) (f : ℕ → T.F)
    (hf : ∀ i, f i ∈ S₀.Y.C \ {0}) :
    ∃ (S : ℕ → Stage T Tree β) (e : ℕ → ℚ), S 0 = S₀ ∧ ∀ i, Extends (S i) (S (i+1)) (f i) (e i) := by
  let A := {R : Stage T Tree β // Descendant S₀.Y R.Y}
  have step (i : ℕ) (R : A) : ∃ (R' : A) (e : ℚ), Extends R.val R'.val (f i) e := by
    have hi : f i ∈ S₀.Y.C \ {0} := hf i
    have hm : f i ∈ R.val.Y.C := (transport R.property).2.1 hi.1
    obtain ⟨S,e,h⟩ := advance H hβ R.val hm hi.2
    exact ⟨⟨S,R.property.trans (R.val.desc.trans h.between)⟩,e,h⟩
  choose next e hnext using step
  let R : ℕ → A := Nat.rec ⟨S₀,.refl⟩ next
  exact ⟨fun i => (R i).val,fun i => e i (R i),rfl,fun i => hnext i (R i)⟩

private lemma selected_earlier {S : ℕ → Stage T Tree β} {e : ℕ → ℚ} {f : ℕ → T.F}
    (h : ∀ i, Extends (S i) (S (i+1)) (f i) (e i)) (j l : ℕ) (hl : j ≤ l) :
    Selected (S j).B (S l).Y (S l).P (S l).I (S l).t (S j).c (S j).ρ := by
  have hold (X W : Chart T) (I : Finset T.F) (t : ℚ)
      (hsel : Selected (S l).B X W I t (S l).c (S l).ρ) :
      Selected (S j).B X W I t (S j).c (S j).ρ := by
    induction l, hl using Nat.le_induction with
    | base => exact hsel
    | succ l _ ih => exact ih ((h l).valid _ _ _ _ hsel)
  exact hold _ _ _ _ (S l).selected

/-- A prescribed mark can be inserted immediately after a fixed finite
prefix, keeping all earlier thresholds and chosen charts. -/
def Restartable (R : WideTower Z) : Prop :=
  (∀ i, (R.P i).Failed) ∧ ∀ n, ∃ δ : ℝ, 0 < δ ∧ ∀ (g : T.F) (t : ℚ), g ∈ (R.Y 0).C → g ≠ 0 → 0 < t →
    ∀ W, Descendant (R.P n) W → W.Failed → (∃ j, R.P j = W) → g ∈ W.A →
      (∀ v d, W.PrimeOrder v → W.Q v d → (t:ℝ)*v g ≤ δ*d) →
      ∃ D : WideTower Z, (∀ i ≤ n, D.Y i = R.Y i ∧ D.P i = R.P i ∧
        D.I i = R.I i ∧ D.c i = R.c i) ∧
        (∀ i < n, D.f i = R.f i ∧ D.e i = R.e i) ∧ D.f n = g ∧ D.e n = t

private lemma assemble (H : Inputs T Tree) (Z : Chart T) (S : ℕ → Stage T Tree β) (e : ℕ → ℚ) (f : ℕ → T.F)
    (hR : Descendant Z (S 0).Y) (hB : ∀ v, (S 0).B.val v = 0)
    (hf' : Wide.Spans (S 0).Y.C f) (h : ∀ i, Extends (S i) (S (i+1)) (f i) (e i)) :
    ∃ D : WideTower Z, D.Y = (fun i => (S i).Y) ∧ D.P = (fun i => (S i).P) ∧
      D.I = (fun i => (S i).I) ∧ D.c = (fun i => (S i).c) ∧ D.f = f ∧ D.e = e := by
  have heq (i : ℕ) : (fun v => ∑ j ∈ Finset.range i, (e j:ℝ) * v (f j)) = (S i).B.val := by
    funext v
    induction i with
    | zero => rw [hB,Finset.sum_range_zero]
    | succ i ih =>
      rw [Finset.sum_range_succ,ih,(h i).values]
  refine ⟨⟨fun i => (S i).Y,hR,
    fun i => (S i).desc.trans (h i).between, f,hf',
    e,fun i => (h i).pos,fun i => (S i).c,fun i => (S i).pos,
    fun i => (S i).I,fun i => (S i).selected.2.2.2.1,
    fun i => (S i).P,fun i => ⟨(S i).selected.2.1,(h i).between⟩,
    ?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro j
    rw [heq]
    exact (S j).support
  · intro j l hl
    rw [show (∑ i ∈ Finset.range j, (e i:ℝ)*(S l).P.v (f i)) = _ from
      congrFun (heq j) (S l).P.v]
    exact ((S j).upper _ _ _ _ (selected_earlier h j l hl) (S l).ready).2
  · apply hf'.cofinal (fun i => (S i).Y) _ (fun i => (h i).regular)
    refine monotone_nat_of_le_succ ?_
    exact fun i => (transport ((S i).desc.trans (h i).between)).1
  · intro l
    obtain ⟨hp,hq,hpos⟩ := H.fixed (S l).P
    have hpos' : 0 < ((S l).P.q:ℝ) := by exact_mod_cast hpos
    have hbd := (S l).bound _ _ ((transport (S l).desc).2.2.1 _ hp)
      ((transport (S l).desc).2.2.2 _ _ hq)
    rw [show (∑ i ∈ Finset.range l, (e i:ℝ)*(S l).P.v (f i)) = _ from
      congrFun (heq l) (S l).P.v]
    exact hbd.trans ((mul_le_mul_of_nonneg_right (S l).small.le hpos'.le).trans (by linarith))

private lemma splice (H : Inputs T Tree) (hβ : HasGap β) (Z : Chart T) (S : ℕ → Stage T Tree β) (e : ℕ → ℚ) (f : ℕ → T.F)
    (hR : Descendant Z (S 0).Y) (hB : ∀ v, (S 0).B.val v = 0)
    (hf' : Wide.Spans (S 0).Y.C f) (h : ∀ i, Extends (S i) (S (i+1)) (f i) (e i))
    (n : ℕ) (U : Stage T Tree β) (g : T.F) (t : ℚ) (hg : g ∈ (S 0).Y.C \ {0})
    (ht : Extends (S n) U g t) :
    ∃ D : WideTower Z, (∀ i ≤ n, D.Y i = (S i).Y ∧ D.P i = (S i).P ∧
        D.I i = (S i).I ∧ D.c i = (S i).c) ∧
        (∀ i < n, D.f i = f i ∧ D.e i = e i) ∧ D.f n = g ∧ D.e n = t := by
  have hl (i : ℕ) : Descendant (S 0).Y (S i).Y := by
    induction i with
    | zero => exact .refl
    | succ i ih => exact ih.trans ((S i).desc.trans (h i).between)
  have hu := (hl n).trans ((S n).desc.trans ht.between)
  have hmem (i) : f i ∈ (S 0).Y.C \ {0} := hf'.1 (Set.mem_range_self i)
  obtain ⟨A,a,ha,hA⟩ := run H hβ U f
    (fun i => ⟨(transport hu).2.1 (hmem i).1,(hmem i).2⟩)
  let D (i : ℕ) := if i ≤ n then S i else A (i-(n+1))
  let F (i : ℕ) := if i < n then f i else if i = n then g else f (i-(n+1))
  let E (i : ℕ) := if i < n then e i else if i = n then t else a (i-(n+1))
  have step (i) : Extends (D i) (D (i+1)) (F i) (E i) := by
    rcases lt_trichotomy i n with hi|hi|hi
    · simpa [D,F,E,hi,hi.le,Nat.succ_le_of_lt hi] using h i
    · subst i
      simpa [D,F,E,ha] using ht
    · have he : i+1-(n+1) = i-(n+1)+1 := by omega
      simpa only [D,F,E,ite_eq_right (not_le.mpr hi),
        ite_eq_right (show ¬i+1 ≤ n by omega),ite_eq_right (not_lt.mpr hi.le),
        ite_eq_right hi.ne',he] using hA (i-(n+1))
  have hd0 : D 0 = S 0 := by simp [D]
  have hF : Wide.Spans (D 0).Y.C F := by
    rw [hd0]
    refine ⟨?_,?_⟩
    · rintro _ ⟨i,rfl⟩
      unfold F
      split
      · exact hmem _
      split
      · exact hg
      · exact hmem _
    · letI := T.scalars
      have sub : Set.range f ⊆ Set.range F := by
        rintro _ ⟨i,rfl⟩
        refine ⟨i+(n+1),?_⟩
        simp [F,show ¬ i+(n+1) < n by omega,show i+(n+1) ≠ n by omega]
      exact fun _ hx => Submodule.span_mono sub (hf'.2 hx)
  obtain ⟨R,hY,hP,hI,hc,hf,he⟩ := assemble H Z D E F (hd0.symm ▸ hR) (hd0.symm ▸ hB) hF step
  refine ⟨R,fun i hi => ?_,fun i hi => ?_,?_,?_⟩
  · simp [hY,hP,hI,hc,D,hi]
  · simp [hf,he,E,F,hi]
  · simp [hf,F]
  · simp [he,E]

/-- Make the choices of advances deterministic before enumerating the
functions. The order at stage i only depends on the first i advances. -/
private lemma adaptive (H : Inputs T Tree) (hβ : HasGap β) (R : Stage T Tree β) :
    ∃ (S : ℕ → Stage T Tree β) (e : ℕ → ℚ) (f : ℕ → T.F),
      S 0 = R ∧ (∀ i, Extends (S i) (S (i+1)) (f i) (e i)) ∧
      Wide.Complete (S 0).Y f (fun i x => (S i).P.v x / (S i).P.q) := by
  let A := {U : Stage T Tree β // Descendant R.Y U.Y}
  have step (U : A) (x : T.F) : ∃ (V : A) (e : ℚ), x ∈ R.Y.C \ {0} →
      Extends U.val V.val x e := by
    by_cases hx : x ∈ R.Y.C \ {0}
    · obtain ⟨V,e,hv⟩ := advance H hβ U.val ((transport U.property).2.1 hx.1) hx.2
      exact ⟨⟨V,U.property.trans (U.val.desc.trans hv.between)⟩,e,fun _ => hv⟩
    exact ⟨U,0,fun h => (hx h).elim⟩
  choose next coeff ext using step
  let stages (f : ℕ → T.F) : ℕ → A := Nat.rec ⟨R,.refl⟩ (fun n U => next U (f n))
  let orders (f : ℕ → T.F) (i : ℕ) (x : T.F) :=
    (stages f i).val.P.v x / (stages f i).val.P.q
  have stable (f g : ℕ → T.F) (i : ℕ) (he : ∀ j < i, f j = g j) : orders f i = orders g i := by
    have hh : stages f i = stages g i := by
      induction i with
      | zero => rfl
      | succ j ih =>
        change next (stages f j) (f j) = next (stages g j) (g j)
        rw [ih (fun l hl => he l (Nat.lt_succ_of_lt hl)),he j (Nat.lt_succ_self j)]
    unfold orders
    rw [hh]
  obtain ⟨S,hS,hne,hm,hspan⟩ := Wide.chart_basis R.Y
  obtain ⟨f,hf⟩ := Wide.choose_list R.Y S hS hne hm hspan orders stable
  exact ⟨fun i => (stages f i).val,fun i => coeff (stages f i) (f i),f,rfl,
    fun i => ext _ _ (hf.span.1 (Set.mem_range_self i)),hf⟩

set_option maxHeartbeats 600000 in
theorem construct_restartable (H : Inputs T Tree) (hβ : HasGap β) (Z : Chart T) (hf : Z.Failed)
    (hZ : Tree Z Z) :
    ∃ R : WideTower Z, Refined R β ∧ R.Complete ∧ Restartable R := by
  let B : Marks Z := ⟨0,Fin.elim0,fun i => Fin.elim0 i,Fin.elim0,fun i => Fin.elim0 i⟩
  have hb : Budget B 0 := by intro v d hv hd; simp [B,Marks.val]
  have hs : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨R,hR,hB,-⟩ := choose_stage H hβ hf hZ B hs hb (H.bound Z hf hZ B (admissible H hs hb)).1
  obtain ⟨S,e,f,h0,h,hfull⟩ := adaptive H hβ R
  have hR' : Descendant Z (S 0).Y := by rw [h0];exact hR
  have hB' (v) : (S 0).B.val v = 0 := by
    rw [h0,hB]
    change (∑ i : Fin 0, ((Fin.elim0 i : ℚ) : ℝ) * v (Fin.elim0 i)) = 0
    exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
  have hf'' := hfull.span
  obtain ⟨D,hY,hP,hI,hc,hf,he⟩ := assemble H Z S e f hR' hB' hf'' h
  refine ⟨D,?_,?_,?_,fun n => ?_⟩
  · have label (j : ℕ) : Labels (S j).B f e j := by
      induction j with
      | zero =>
        rw [h0,hB]
        exact ⟨Equiv.refl (Fin 0),fun i => Fin.elim0 i⟩
      | succ j ih => exact (h j).labels f e j ih rfl rfl
    have hval (j : ℕ) (u : T.F → ℝ) : (S j).B.val u = ∑ i ∈ Finset.range j, (e i:ℝ)*u (f i) := by
      induction j with
      | zero => rw [hB',Finset.sum_range_zero]
      | succ j ih => rw [Finset.sum_range_succ,(h j).values,ih]
    unfold Refined
    rw [hY,hP,hI,hc,hf,he]
    intro m
    refine ⟨?_,fun j hj => ?_⟩
    · intro i hi
      have hd : Descendant (S (i+1)).Y (S m).Y := by
        have h' := D.next
        rw [hY] at h'
        induction m, hi using Nat.le_induction with
        | base => exact .refl
        | succ m _ ih => exact ih.trans (h' m)
      exact (transport (hd.trans (S m).desc)).1 (h i).regular
    obtain ⟨u,hu⟩ := label j
    have hsel := selected_earlier h j m hj
    have hpos (i) : 0 < (S j).B.e i := by rw [(hu i).2];exact (h _).pos
    have hcut := hsel.2.2.2.2.1
    refine ⟨(S j).B,u,hu,hval j,?_,((S j).upper _ _ _ _ hsel (S m).ready).1,
      (S m).t,by exact_mod_cast (S j).cutoff.trans hcut,
      hsel.2.2.2.2.2.2.1,hsel.2.2.2.2.2.2.2,fun s hs hts =>
        (S j).gap hpos s hs (hcut.trans_le hts)⟩
    intro v d hv hq
    have ht := transport (hsel.1.trans (S m).desc)
    simpa using admissible H (S j).small (S j).bound v (ht.2.2.1 _ hv) d (ht.2.2.2 _ _ hq)
  · unfold WideTower.Complete WideTower.orderAt
    rw [hY,hf,hP]
    exact hfull
  · rw [hP]
    exact fun i => (S i).selected.2.2.1
  obtain ⟨δ,hδ,hbδ,hgap⟩ := admissible_slack (S n)
  refine ⟨δ,hδ,fun g t hg hg' ht W hW hfail hJ hreg hmark => ?_⟩
  rw [hY] at hg
  rw [hP] at hW hJ
  have hr : Tree W W := by
    obtain ⟨j,rfl⟩ := hJ
    exact (S j).ready
  obtain ⟨U,hU⟩ := advance_with H hβ (S n) hg' hW hreg hfail hr hδ hbδ hgap t ht hmark
  rw [hY,hP,hI,hc,hf,he]
  exact splice H hβ Z S e f hR' hB' hf'' h n U g t ⟨hg,hg'⟩ hU

theorem construct [Countable k] (H : Inputs T Descendant) (Z : Chart T) (hf : Z.Failed) :
    Nonempty (MarkingTower Z) := by
  let β := fun (r : ℕ) (_ : Fin r → ℚ) (_ : ℝ) => False
  have hβ : HasGap β := fun _ _ _ _ _ => ⟨1,one_pos,fun _ h => h.elim⟩
  let B : Marks Z := ⟨0,Fin.elim0,fun i => Fin.elim0 i,Fin.elim0,fun i => Fin.elim0 i⟩
  have hb : Budget B 0 := by intro v d hv hd; simp [B,Marks.val]
  have hs : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨R,hR,hB,-⟩ := choose_stage H hβ hf .refl B hs hb
    (H.bound Z hf .refl B (admissible H hs hb)).1
  obtain ⟨f,hf'⟩ := list_functions H R.Y
  obtain ⟨S,e,h0,h⟩ := run H hβ R f (fun i => hf' ▸ Set.mem_range_self i)
  have hR' : Descendant Z (S 0).Y := by rw [h0];exact hR
  have hB' (v) : (S 0).B.val v = 0 := by
    rw [h0,hB]
    change (∑ i : Fin 0, ((Fin.elim0 i : ℚ) : ℝ) * v (Fin.elim0 i)) = 0
    exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
  have heq : Set.range f = (S 0).Y.C \ {0} := by rw [h0];exact hf'
  obtain ⟨D,hY,_,_,_,hd,_⟩ := assemble H Z S e f hR' hB' (Wide.Spans.of_list heq) h
  exact ⟨D.toMarking (by rw [hd,hY];exact heq)⟩

end BCHM.Graphs.Marking
end

