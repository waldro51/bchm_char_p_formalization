module

public import BCHM.Session4.FiniteLow
import BCHM.Session4.Places
import BCHM.Session4.NonLocus
import BCHM.Session4.ExPullback
import BCHM.Session1.Linear
import Mathlib.Order.Filter.Finite
import Mathlib.Order.WellFoundedSet
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Finitely many extractions on a sequence of klt cuts

Keep the function fields marked even when the maps between successive
cuts extract prime divisors. At an extraction the discrepancy of that
normalized order strictly increases. Its initial discrepancy is less
than one. There are only finitely many such orders, including the ones
coming from the support on the initial model.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session4 Session1
variable {k : Type u} [Field k]

structure Pair (k : Type u) [Field k] where
  X : Variety k
  K : Divisor X
  B : Divisor X
  pair : KltPair K B

structure Diagram (X Y : Pair k) where
  W : Variety k
  a : Modification W X.X
  b : Modification W Y.X
  normal : IsNormal W.S
  L : Divisor W
  canon : IsCanonical L
  left : PushesTo a L X.K
  right : PushesTo b L Y.K
  M : Divisor W
  N : Divisor W
  source : PullsTo a (X.K + X.B) M
  target : PullsTo b (Y.K + Y.B) N
  le : N ≤ M
  lt : ∀ E, Exceptional a E → Order.coheight (b.f E.val) = 1 → N E < M E

variable {X Y : Pair k}

def Diagram.mark (g : Diagram X Y) : X.X.F ≃+* Y.X.F := g.a.pull.trans g.b.pull.symm

def Diagram.raises (g : Diagram X Y) (Q : Prime Y.X) : Prop :=
  ∃ E, g.N E < g.M E ∧ g.b.f E.val = Q.val

def Pair.Seen (X : Pair k) (v : X.X.F → ℤ) (d : ℝ) : Prop :=
  ∃ w : Place X.X, w.value = v ∧ LogDiscrepancy w.a X.K X.B w.E d

theorem Pair.prime {d : ℝ} (w : Place X.X) (P : Prime X.X) (hc : w.center = P.val)
    (hd : LogDiscrepancy w.a X.K X.B w.E d) : d = 1 - X.B P := by
  obtain ⟨L,hl,hk,hd⟩ := hd
  obtain ⟨M,hm,_,hh⟩ := pullbackExists X.pair.1.1 w.normal w.a _ X.pair.1.2.2
  have he := hd.unique (hm w.E) X.pair.1.1
  rw [hk _ _ hc,hh _ _ hc,Finsupp.add_apply] at he
  linarith only [he]

theorem Pair.at_order {d : ℝ} {P : Prime X.X} (h : X.Seen (ord P) d) :
    d = 1-X.B P := by
  obtain ⟨w,hw,hd⟩ := h
  exact Pair.prime w P (centreOfEqualOrder X.pair.1.1 w P (congrFun hw)) hd

variable [IsAlgClosed k]

theorem Pair.low {p : ℕ} [CharP k p] (hp : p.Prime) (X : Pair k) :
    Set.Finite {v | ∃ d < 1, X.Seen v d} := by
  apply ((finiteLow hp X.pair).union
    (X.B.support.finite_toSet.image (fun Q => ord Q))).subset
  rintro _ ⟨d,hlt,w,rfl,hd⟩
  by_cases he : Exceptional w.a w.E
  · exact .inl ⟨w,⟨he,d,hd,hlt.le⟩,rfl⟩
  let P : Prime X.X := ⟨w.center,not_not.mp he⟩
  have hc := Pair.prime (X := X) w P rfl hd
  exact .inr ⟨P,Finsupp.mem_support_iff.mpr (by linarith only [hlt,hc]),
    funext fun z => (w.a.ord_pull X.pair.1.1 w.normal w.E P rfl z).symm⟩

theorem Diagram.appears (g : Diagram X Y) (Q : Prime Y.X) (h : g.raises Q) :
    ∃ d < 1-Y.B Q, X.Seen (ord Q ∘ g.mark) d := by
  obtain ⟨E,hl,hq⟩ := h
  let w : Place X.X := ⟨g.W,g.normal,g.a,E⟩
  have hval : w.value = ord Q ∘ g.mark := by
    funext z
    rw [Function.comp_apply,← g.b.ord_pull Y.pair.1.1 g.normal E Q hq]
    simp [Place.value,w,Diagram.mark]
  rw [pullPush g.b Y.pair.1.1 g.normal Y.pair.1.2.2 g.target _ _ hq,Finsupp.add_apply] at hl
  refine ⟨1+g.L E-g.M E,?_,w,hval,g.L,g.canon,g.left,?_⟩
  · rw [g.right _ _ hq]
    linarith only [hl]
  · rw [sub_sub_cancel]
    exact g.source E

theorem Diagram.before (g : Diagram X Y) {v : Y.X.F → ℤ} {d : ℝ} (h : Y.Seen v d) :
    ∃ e ≤ d, X.Seen (v ∘ g.mark) e := by
  obtain ⟨w,rfl,hd⟩ := h
  obtain ⟨T,r,s,ht,he⟩ := commonModel Y.pair.1.1 g.b w.a
  obtain ⟨F,hF⟩ := (s.primeOver w.normal w.E).exists
  let z : Place X.X := ⟨T,ht,composeModification r g.a,F⟩
  have hv : z.value = w.value ∘ g.mark := by
    funext t
    change ord F (r.pull (g.a.pull t)) = ord w.E (w.a.pull (g.mark t))
    rw [← s.ord_pull w.normal ht F w.E hF]
    change _ = ord F ((composeModification s w.a).pull (g.mark t))
    rw [← g.b.pull_comp r (composeModification s w.a) he]
    simp [Diagram.mark]
  have hm := pullRCartier _ X.pair.1.1 g.normal X.pair.1.2.2 g.source
  have hn := pullRCartier _ Y.pair.1.1 g.normal Y.pair.1.2.2 g.target
  have sub (D : Divisor g.W) (hr : RCartier D) : SubPair g.L (D-g.L) :=
    ⟨g.normal,g.canon,by simpa using hr⟩
  obtain ⟨L,hL,hpush,hc⟩ := (crepantDiscrepancy g.b r (composeModification s w.a)
    he ht Y.K Y.B g.L _ Y.pair.1 (sub g.N hn) g.right (by simpa using g.target) F d).mpr
    (discrepancyOver Y.pair.1 hd s ht F hF)
  obtain ⟨x,hx,_⟩ := pullbackCoeffUnique g.normal ht r F (g.M-g.N) (realSub hm hn)
  refine ⟨d-x,sub_le_self _ (hx.nonneg g.normal (sub_nonneg.mpr g.le)),z,hv,?_⟩
  refine (crepantDiscrepancy g.a r (composeModification r g.a) rfl ht X.K X.B g.L _
    X.pair.1 (sub g.M hm) g.left (by simpa using g.source) F _).mp ⟨L,hL,hpush,?_⟩
  rw [add_sub_cancel,show 1 + L F - (d - x) = 1 + L F - d + x by abel]
  rw [add_sub_cancel] at hc
  simpa only [one_smul,add_sub_cancel,one_mul] using hc.add_smul hx 1

/-- The two discrepancy comparisons used in the argument also hold
when an open immersion precedes a diagram. -/
structure Rise (X Y : Pair k) where
  mark : X.X.F ≃+* Y.X.F
  raises : Prime Y.X → Prop
  appears : ∀ Q, raises Q → ∃ d < 1-Y.B Q, X.Seen (ord Q ∘ mark) d
  before : ∀ {v : Y.X.F → ℤ} {d : ℝ}, Y.Seen v d → ∃ e ≤ d, X.Seen (v ∘ mark) e

def Diagram.rise (g : Diagram X Y) : Rise X Y :=
  ⟨g.mark,g.raises,g.appears,fun h => g.before h⟩

section
variable (A : ℕ → Pair k) (g : ∀ i, Rise (A i) (A (i+1)))

def marking (i : ℕ) : (A 0).X.F ≃+* (A i).X.F :=
  Nat.rec (motive := fun i => (A 0).X.F ≃+* (A i).X.F)
    (RingEquiv.refl _) (fun j e => e.trans (g j).mark) i

def Occurs (i : ℕ) (v : (A 0).X.F → ℤ) (b : ℝ) : Prop :=
  ∃ Q, (g i).raises Q ∧ ord Q ∘ marking A g (i+1) = v ∧ (A (i+1)).B Q = b

theorem earlier {v : (A 0).X.F → ℤ} {d : ℝ} {i j : ℕ} (hij : i ≤ j)
    (h : (A j).Seen (v ∘ (marking A g j).symm) d) :
    ∃ e ≤ d, (A i).Seen (v ∘ (marking A g i).symm) e := by
  induction j, hij using Nat.le_induction generalizing d with
  | base => exact ⟨d,le_rfl,h⟩
  | succ j _ ih =>
    obtain ⟨e,he,h'⟩ := (g j).before h
    have hv : (v ∘ (marking A g (j+1)).symm) ∘ (g j).mark =
        v ∘ (marking A g j).symm := by
      change (v ∘ ((marking A g j).trans (g j).mark).symm) ∘ (g j).mark = _
      ext t
      simp
    rw [hv] at h'
    obtain ⟨q,hq,hq'⟩ := ih h'
    exact ⟨q,hq.trans he,hq'⟩

theorem Occurs.strict {v : (A 0).X.F → ℤ} {b : ℝ} {i j : ℕ} (hij : i ≤ j)
    (h : Occurs A g j v b) : ∃ d < 1-b, (A i).Seen (v ∘ (marking A g i).symm) d := by
  obtain ⟨Q,hQ,rfl,rfl⟩ := h
  obtain ⟨d,hd,h'⟩ := (g j).appears Q hQ
  have hv : (ord Q ∘ marking A g (j+1)) ∘ (marking A g j).symm = ord Q ∘ (g j).mark := by
    change ord Q ∘ ((marking A g j).trans (g j).mark) ∘ (marking A g j).symm = _
    ext t
    simp
  obtain ⟨e,he,he'⟩ := earlier A g (v := ord Q ∘ marking A g (j+1)) hij
    (show (A j).Seen _ d by rw [hv]; exact h')
  exact ⟨e,he.trans_lt hd,he'⟩

/-- The discrepancy conditions are entirely on the normalized cuts.
The cuts need not be factorial, and no common resolution for all
steps is assumed. -/
theorem eventually_no_rise {p : ℕ} [CharP k p] (hp : p.Prime)
    (wf : {b | ∃ i, ∃ Q : Prime (A i).X, (A i).B Q = b}.IsWF) :
    ∀ᶠ i in atTop, ∀ Q, ¬(g i).raises Q := by
  by_contra hbad
  let S := ((A 0).low hp).toFinset
  have freq : ∃ᶠ i in atTop, ∃ v ∈ S, ∃ b, Occurs A g i v b := by
    refine (not_eventually.mp hbad).mono ?_
    intro i hi
    push Not at hi
    obtain ⟨Q,hq⟩ := hi
    let v := ord Q ∘ marking A g (i+1)
    have hv : Occurs A g i v ((A (i+1)).B Q) :=
      ⟨Q,hq,rfl,rfl⟩
    obtain ⟨d,hd,hd'⟩ := Occurs.strict A g (Nat.zero_le i) hv
    exact ⟨v,((A 0).low hp).mem_toFinset.mpr
      ⟨d,hd.trans_le (sub_le_self _ ((A (i+1)).pair.2.1 Q)),hd'⟩,_,hv⟩
  obtain ⟨v,_,h⟩ := S.frequently_exists.mp freq
  have hunb (n : ℕ) : ∃ j > n, ∃ b, Occurs A g j v b := by
    obtain ⟨j,hj,hn⟩ := (h.and_eventually (eventually_gt_atTop n)).exists
    exact ⟨j,hn,hj⟩
  obtain ⟨φ,hφ,hm⟩ := Nat.exists_strictMono_subsequence hunb
  choose b hb using hm
  apply Set.isWF_iff_no_descending_seq.mp wf b
  · intro i j hij
    obtain ⟨d,hd,hd'⟩ := Occurs.strict A g (Nat.succ_le_of_lt (hφ hij)) (hb j)
    obtain ⟨Q,_,hv,hq⟩ := hb i
    have he : v ∘ (marking A g (φ i+1)).symm = ord Q := by
      rw [← hv]
      ext t
      simp
    rw [he] at hd'
    rw [Pair.at_order hd',hq] at hd
    exact (sub_lt_sub_iff_left (1:ℝ)).mp hd
  · intro i
    obtain ⟨Q,_,_,hq⟩ := hb i
    exact ⟨_,Q,hq⟩

end

variable (A : ℕ → Pair k) (g : ∀ i, Diagram (A i) (A (i+1)))

theorem eventually_equal {p : ℕ} [CharP k p] (hp : p.Prime)
    (wf : {b | ∃ i, ∃ Q : Prime (A i).X, (A i).B Q = b}.IsWF) :
    ∀ᶠ i in atTop, ∀ E : Prime (g i).W, Order.coheight ((g i).b.f E.val) = 1 →
      (g i).N E = (g i).M E := by
  filter_upwards [eventually_no_rise A (fun i => (g i).rise) hp wf] with i hi
  intro E hE
  by_contra h
  exact hi ⟨_,hE⟩ ⟨E,lt_of_le_of_ne ((g i).le E) h,rfl⟩

theorem eventually_no_extraction {p : ℕ} [CharP k p] (hp : p.Prime)
    (wf : {b | ∃ i, ∃ Q : Prime (A i).X, (A i).B Q = b}.IsWF) :
    ∀ᶠ i in atTop, ∀ E : Prime (g i).W, Order.coheight ((g i).b.f E.val) = 1 →
      Order.coheight ((g i).a.f E.val) = 1 := by
  refine (eventually_equal A g hp wf).mono fun i hi E hE => ?_
  by_contra he
  exact ((g i).lt E he hE).ne (hi E hE)

end BCHM.Graphs.Cuts
end
