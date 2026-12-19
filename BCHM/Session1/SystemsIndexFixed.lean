module

public import BCHM.Session1.SystemsIndexReduction
public import BCHM.Session1.SystemsIndexCosts
import BCHM.Session1.SystemsIndexSection
import BCHM.Session1.BoundedFixed
import BCHM.Session1.BoundedHilbert
import BCHM.Session1.SystemsOrders
import BCHM.Session3.Frames
import BCHM.Divisors
import Mathlib.Tactic.Linarith

/-!
On the common graph, a section of K + P + (d+1)J avoiding P bounds
its log discrepancy by (d+1) times the fixed part. This controls
both the exceptional primes and the mixed adjoint degree on the model.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Index
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X T W : Variety k}
    {n N p : ℕ} [CharP k p] {b : Modification T W} {a : Modification T X}
    {K M : Divisor X} {S J U P : Divisor T}
    {H : Divisor W} {s : Fin N → W.F} {ε : ℝ}

theorem order_comparison (hp : p.Prime) (hx : IsNormal X.S)
    (ht : Graphs.Regular T) (hw : Graphs.Regular W) (hW : IsHProjective W.toSpec)
    (hd : topologicalKrullDim W.S = n+2)
    (hs : Embedding H s) (hj : PullsTo b H J) (hc : Cartier J)
    (hk : QCartier K) (hm : QCartier M) (hS : IsCanonical S) (hK : PushesTo a S K)
    (hu : PullsTo a K U) (hP : PullsTo a M P) (hle : J ≤ P)
    (Q : Prime T) (hQ : ¬Exceptional b Q) (hQ' : Exceptional a Q) :
    1 + S Q - U Q ≤ ((n+3:ℕ):ℝ) * (P-J) Q := by
  let R : Prime W := ⟨_,not_not.mp hQ⟩
  obtain ⟨z,hz,hz',V,hV,he⟩ := graph_log_section hp hw.normal ht hd hS hs
    (GrowthBound.ample hW hs) hc hj (P := Q) (E := R) rfl
  refine fixedOrder a hx ht.normal K M hk hm S P J hK hS hP hle Q hQ' _
    (by rw [sub_sub_cancel];exact hu Q) (n+3) z hz hz' ?_ (fun E => ?_)
  · rw [add_comm];simpa only [Nat.cast_one,one_mul] using he Q hV
  obtain ⟨A,f,hA,_,he⟩ := hc E.val
  exact ⟨_,he E hA⟩

def costBound (n C : ℕ) (V ε : ℝ) :=
  max C (max ⌈((n+3:ℕ):ℝ)*V⌉₊ ⌈((n+3:ℕ):ℝ)*V/ε⌉₊)

/-- Descend the chosen frame from the graph by comparing it with a
lifted frame. This keeps the two pushforwards of S compatible. -/
private theorem descend_frame (ht : IsNormal T.S) (hw : IsNormal W.S)
    (b : Modification T W) (hS : IsCanonical S) :
    ∃ D, IsCanonical D ∧ PushesTo b S D := by
  obtain ⟨K,hK⟩ := canonicalExists W hw
  obtain ⟨L,⟨hL,hp⟩,_⟩ := canonicalLift b hw ht K hK
  obtain ⟨u,hu,he⟩ := canonicalFrames ht S L hS hL
  obtain ⟨f,rfl⟩ := b.pull.surjective u
  obtain ⟨G,hG,_⟩ := principalExists f ((map_ne_zero_iff _ b.pull.injective).mp hu)
  refine ⟨K+G,hK.changeFrame hG,fun P Q hQ => ?_⟩
  rw [Finsupp.add_apply,hG.2,← b.ord_pull hw ht Q P hQ,← he Q,
    Finsupp.sub_apply,hp P Q hQ,add_comm (K P),sub_add_cancel]

set_option maxHeartbeats 1600000 in
theorem build_numerical_data {C r : ℕ} {V : ℝ}
    (hp : p.Prime) (hx : IsNormal X.S) (ht : Graphs.Regular T) (hw : Graphs.Regular W)
    (hW : IsHProjective W.toSpec) (hT : IsHProjective T.toSpec)
    (I : IntersectionForm W (n+2)) (L : IntersectionForm T (n+2))
    (hs : Embedding H s) (hv : I.value (fun _ => H) ≤ C)
    (hj : PullsTo b H J) (hc : Cartier J)
    (hk : QCartier K) (hm : QCartier M) (hne : AbsNef (-K))
    (he : 0 < ε) (hbare : BareMargin K ε)
    (hr : 0 < r) (hr' : r ≤ C) (hM : LinEq M (r • (-K)))
    (hP : PullsTo a M P) (hle : J ≤ P)
    (hn : AbsNef P) (hvol : L.value (fun _ => P) ≤ V) :
    Nonempty (NumericalData K n (costBound n C V ε)) := by
  obtain ⟨S,hS,hK,hbare'⟩ := hbare T ht.normal a
  obtain ⟨D,hcan,hD⟩ := descend_frame ht.normal hw.normal b hS
  obtain ⟨U,hu,_,hu'⟩ := pullbackExists hx ht.normal a K (qCartierReal hk)
  obtain ⟨Z,π,hz,_,_⟩ := GrowthBound.ample hW hs
  have hJ := pull_nef hw.normal ht.normal hz π (embedding_nef hw.normal hs) hj
  have hπ : X.S ⟶ Z.S := X.toSpec ≫ inv Z.toSpec
  have hU := pull_nef hx ht.normal hz hπ hne
    (show PullsTo a (-K) (-U) from fun Q => by
      simpa using coeffSmul (hu Q) (-1))
  have hmix : slice ht L J P ≤ V := by
    have he' : ∃ (l : ℕ) (D : Divisor T), 0 < l ∧ 0 ≤ D ∧ LinEq (l • (1 • P - J)) D :=
      ⟨1,P-J,one_pos,sub_nonneg.mpr hle,by
        rw [one_smul,one_smul];exact ⟨1,one_ne_zero,fun _ => by simp [ord]⟩⟩
    have h := boundedMixedDegree ht.normal hT L P J (perturbation ht.normal hn)
      (perturbation ht.normal hJ) (c := 1) one_pos he' V hvol
    change L.value (Fin.cons P (fun _ => J)) ≤ V
    simpa only [Nat.cast_one,one_pow,one_mul] using h
  have hJ0 : 0 ≤ slice ht L J J :=
    mixedNef ht.normal hT L (Fin.cons J (fun _ => J))
      (by simp [Fin.forall_fin_succ,hJ])
  let d : ℝ := ((n+3:ℕ):ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  let B := costBound n C V ε
  have hco (Q : Prime T) (hQ : ¬Exceptional b Q) (hQ' : Exceptional a Q) :=
    order_comparison hp hx ht hw hW I.dimension hs hj hc hk hm hS hK hu hP hle Q hQ hQ'
  have hdis (Q : Prime T) : ε ≤ 1 + S Q - U Q := by
    obtain ⟨v,hv,h⟩ := hbare' Q
    rwa [← hv.unique (hu Q) hx]
  obtain ⟨E,hE,hcost⟩ := exceptional_cost (a := a) ht hw hW hT hs hj hc I L hJ
    (smul_nonneg hd (sub_nonneg.mpr hle)) he (fun Q hQ hQ' => (hdis Q).trans (hco Q hQ hQ'))
  have hbase : C ≤ B := le_max_left _ _
  refine ⟨⟨W,T,hw,ht.normal,hW,a,b,S,D,hS,hcan,hK,hD,E,hE,H,⟨N,s,hs⟩,I,
    hv.trans (Nat.cast_le.mpr hbase),?_,?_,
    r,M,P,J,hr,hr'.trans hbase,hM,hP.pushesTo hx ht.normal,hj,hle⟩⟩
  · apply le_trans (b := d * V) _ ((Nat.le_ceil (d*V)).trans
      (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _))))
    refine (adjoint_cost ht hw hW hT hs hj hc I L hJ hS hcan hD hU ?_).trans
      (mul_le_mul_of_nonneg_left hmix hd)
    intro Q hQ
    by_cases hQ' : Exceptional a Q
    · have hh := hco Q hQ hQ'
      rw [Finsupp.sub_apply,mul_sub] at hh
      linarith only [hh]
    let R : Prime X := ⟨_,not_not.mp hQ'⟩
    rw [hK R Q rfl,hu' R Q rfl]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hle Q) hd)
  apply le_trans (b := d*V/ε) _ ((Nat.le_ceil (d*V/ε)).trans
    (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _))))
  rw [le_div_iff₀' he]
  rw [map_smul,map_sub,smul_eq_mul] at hcost
  exact hcost.trans (mul_le_mul_of_nonneg_left ((sub_le_self _ hJ0).trans hmix) hd)

end BCHM.Bounded.Index
end
