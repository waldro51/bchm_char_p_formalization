module
public import BCHM.Session3.GenericLimit
public import BCHM.Session3.GMainSaturation
import BCHM.Session3.ValPrime
import BCHM.Session3.ValValue
import BCHM.Resolution
public import BCHM.Session2.ResolutionProduct
import BCHM.Session3.ValOperators
import BCHM.Session3.ValCanonical
import BCHM.Session3.ValShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finiteness of discrepancy under arbitrary identifications of the
function field. A bounded loss for the Frobenius coordinates on one
smooth model bounds every trace test on a second model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
  {M X Y T : Variety k} {Z : Chart T}

private lemma pull_chart_weight {v : X.F → ℝ} (e : Y.F ≃+* X.F)
    (he : ∀ c, e (scalar Y c) = scalar X c)
    (hw : Weight X v) : Weight Y (v ∘ e) := by
  refine ⟨by simp [hw.1],fun c => ?_,fun a b ha hb => ?_,fun a b ha hb hab => ?_⟩
  · change v (e (scalar Y c)) = 0
    rw [he]
    exact hw.2.1 c
  · rw [Function.comp_apply,map_mul]
    exact hw.2.2.1 _ _ (by simpa) (by simpa)
  · rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,map_add]
    exact hw.2.2.2 _ _ (by simpa) (by simpa) (by simpa [← map_add])
theorem WideTower.discrepancy (hp : p.Prime) (hx : Regular X) (R : WideTower Z)
    (e : T.F ≃+* X.F) (he : ∀ c, e (scalar T c) = scalar X c)
    (v : X.F → ℝ) {d : ℝ} (hd : Discrepancy X v d) {r : ℝ}
    (hr : (R.Y 0).Q (v ∘ e) r) (hA : ∀ i, (R.P i).AtPoint (v ∘ e)) (i : ℕ) :
    (R.P i).Q (v ∘ e) r := by
  obtain ⟨s,hs⟩ := (R.P i).base.discrepancy_exists hp hx e he v hd (hA i).1
  have h := (R.later (Nat.zero_le i)).rings.2.2 _ _ ((R.selected i).1.2.2.2.2.2 _ _ hs)
  have heq : s = r := (((R.Y 0).q_iff _ _).mp h).2.2.unique (((R.Y 0).q_iff _ _).mp hr).2.2
  exact heq ▸ hs

/-- Store the isolated profiles on a smooth model, keeping the prefix
and all of its test functions available for the later perturbation. -/
theorem WideTower.profile_data (hp : p.Prime) (R : WideTower Z) {v : T.F → ℝ}
    (hv : (R.Y 0).PrimeOrder v) (hq : (R.Y 0).Q v 1)
    (hC : NonnegativeOn (R.Y 0).C v)
    (hi : ∀ i, idealOrder (R.I i) v = 1/(R.c 0:ℝ))
    (hf : ∀ i, v (R.f i) = ((R.c i:ℝ)-R.c (i+1)) / ((R.e i:ℝ)*R.c 0))
    (hc : ∀ i, (R.P i).AtPoint v) (hrec : R.Recorded v) :
    ∃ (X : Variety k) (b : Modification X (R.Y 0).Y)
      (J : Prime X) (L Θ : Divisor X)
      (H : Profiles J Θ (Complement (Resolution.compose (R.Y 0).a b) (R.Y 0).D))
      (n : ℕ) (G : Finset T.F), Regular X ∧ SmoothPrime J ∧ IsCanonical L ∧
      PushesTo b L (R.Y 0).K ∧
      PullsTo b ((R.Y 0).K+(R.Y 0).bareBoundary) (L+Θ) ∧
      (∀ f, primeWeight J Θ (b.pull ((R.Y 0).ι f)) = v f) ∧
      (∃ z ∈ R.I 0, H.b = b.pull ((R.Y 0).ι z)) ∧
      (∀ w l, Scores J Θ w 1 l → (∀ i < n, w (b.pull ((R.Y 0).ι (R.f i))) = v (R.f i)) →
        Proportional w (primeWeight J Θ)) ∧
      Isolates H ∧ H.c = R.c 0 ∧ G.Nonempty ∧ 0 ∉ G ∧
      (∀ g ∈ G, v g = 1/(R.c 0:ℝ) ∧ g ∈ spanOf T (R.I n)) ∧
      ∀ i, ∃ j ≤ n, ∃ g ∈ G, H.P i = R.rowOn ((R.Y 0).ι.trans b.pull) j g := by
  let Y := R.Y 0
  obtain ⟨X,b,J,L,Θ,hx,hj,hl,hpush,hθ,ht,hv'⟩ := Y.base.display hp hv hq
  let a := Resolution.compose Y.a b
  let e := Y.ι.trans b.pull
  have he (c) : e (scalar T c) = scalar X c := by
    change b.pull (Y.ι (scalar T c)) = _
    rw [Y.const,pull_scalar]
  have hmem (f) : e f ∈ Complement a Y.D ↔ f ∈ Y.C := by
    change (b.pull (Y.ι f) = 0 ∨ ∀ P : Prime Y.W, P ≠ Y.D →
      0 ≤ ord P (Y.a.pull.symm (b.pull.symm (b.pull (Y.ι f))))) ↔
      (Y.ι f = 0 ∨ ∀ P : Prime Y.W, P ≠ Y.D → 0 ≤ ord P (Y.a.pull.symm (Y.ι f)))
    simp
  have hW : Weight T v := by
    have hw := ((Y.q_iff _ _).mp hq).2.1.1
    have hw' := pull_chart_weight Y.ι Y.const hw
    simpa only [Function.comp_def,Y.ι.symm_apply_apply] using hw'
  have hbase := Y.data.2.2.2.2.2.2.1.2.1
  have hq' (w l) (hr : SameResidue (Complement a Y.D) (primeWeight J Θ) w)
      (hs : Scores J Θ w 1 l) : Weight T (w ∘ e) ∧ ∀ i, (R.P i).Q (w ∘ e) 1 := by
    obtain ⟨d,t,j,hd,hvΘ,_,hrt,_⟩ := hs
    have hu := pull_chart_weight e he hd.choose_spec.2.1.1
    have hr' : SameResidue Y.C v (w ∘ e) :=
      ⟨fun f h => hr.1 _ ((hmem _).mpr h),fun f h => by
        rw [← hv' f];exact hr.2 _ ((hmem _).mpr h)⟩
    refine ⟨hu,R.discrepancy hp hx e he w hd ?_ (fun i => (R.centres hW hu hc hr' i).1)⟩
    have h0 : SubPair L 0 := ⟨hx.normal,hl,hx.realCartier _⟩
    have h' : PairDiscrepancy L Θ w 1 := by
      rw [hrt]
      exact (hd.pair_zero h0).subtract hx (by simpa using hvΘ)
    apply (Y.q_iff _ _).mpr
    apply (crepantChange hp hx.normal b Y.K Y.bareBoundary L Θ Y.barePair h'.1 hpush hθ _ _).mpr
    have hh : ((w ∘ e) ∘ Y.ι.symm) ∘ b.pull.symm = w := by
      ext f
      simp [e]
    rwa [hh]
  have hscores (w : X.F → ℝ) : Y.Q (w ∘ e) 1 ↔ ∃ l, Scores J Θ w 1 l := by
    have hh : ((w ∘ e) ∘ Y.ι.symm) ∘ b.pull.symm = w := by
      ext f
      simp [e]
    have hpair : SubPair L Θ := ⟨hx.normal,hl,hx.realCartier _⟩
    have h0 : SubPair L 0 := ⟨hx.normal,hl,hx.realCartier _⟩
    rw [Y.q_iff,crepantChange hp hx.normal b Y.K Y.bareBoundary L Θ Y.barePair
      hpair hpush hθ _ _,hh]
    constructor
    · intro hp'
      obtain ⟨d,hd⟩ := hp'.ordinary_exists hx
      obtain ⟨j,hj'⟩ := RCartier.value_exists J.divisor (hx.realCartier _) hp'.2.1
      obtain ⟨t,ht'⟩ := RCartier.value_exists Θ (hx.realCartier _) hp'.2.1
      exact ⟨_,d,t,j,hd,ht',hj',hp'.2.2.unique
        ((hd.pair_zero h0).subtract hx (by simpa using ht')).2.2,rfl⟩
    rintro ⟨l,d,t,j,hd,hvΘ,_,hrt,_⟩
    rw [hrt]
    exact (hd.pair_zero h0).subtract hx (by simpa using hvΘ)
  obtain ⟨H,n,G,h⟩ := R.isolate hp hW hi hf hc hC a Y.D hx hbase Y.affine J hj Θ ht
    e hmem hv' hrec hscores hq'
  exact ⟨X,b,J,L,Θ,H,n,G,hx,hj,hl,hpush,hθ,hv',h⟩

end BCHM.Graphs.Generic
end
