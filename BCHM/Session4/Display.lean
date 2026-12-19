module

public import BCHM.Session4.Places
public import BCHM.Session4.Lower
public import BCHM.Session4.NonLocus
public import BCHM.Session3.ValRegular
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {K B : Divisor X}
  {a : Modification W X} {L G : Divisor W}

/-- Displaying a low place supplies a prime with nonnegative coefficient
in the crepant boundary. Use the strict transform of the given place on a
common model to compare discrepancies. -/
private theorem displayedPrime (h : SubPair K B) (hw : SubPair L G)
    (hl : PushesTo a L K) (hg : PullsTo a (K+B) (L+G))
    (v : Place X) (hv : LowPlace K B v) (hd : Displays a v) :
    ∃ P : Prime W, 0 ≤ G P ∧ (∀ t, ord P (a.pull t) = v.value t) := by
  obtain ⟨E,hE⟩ := hd
  obtain ⟨_,d,hlog,hd⟩ := hv
  obtain ⟨T,r,s,ht,hcomm⟩ := commonModel h.1 a v.a
  obtain ⟨F,hF⟩ := (s.primeOver v.normal v.E).exists
  have he (t) : ord F (r.pull (a.pull t)) = v.value t := by
    rw [a.pull_comp r (composeModification s v.a) hcomm]
    exact s.ord_pull v.normal ht F v.E hF _
  have hprime : Order.coheight (r.f F.val) = 1 := by
    by_contra hex
    apply exceptionalOrder hw.1 ⟨T,ht,r,F⟩ hex E
    intro u
    obtain ⟨t,rfl⟩ := a.pull.surjective u
    exact (he t).trans (hE t).symm
  let P : Prime W := ⟨_,hprime⟩
  refine ⟨P,?_,fun t => (r.ord_pull hw.1 ht F P rfl _).symm.trans (he t)⟩
  obtain ⟨M,_,hm,hc⟩ := (crepantDiscrepancy a r (composeModification s v.a) hcomm ht
    K B L G h hw hl hg F d).mpr (discrepancyOver h hlog s ht F hF)
  obtain ⟨D,hD,_,hp⟩ := pullbackExists hw.1 ht r _ hw.2.2
  have hval := hc.unique (hD F) hw.1
  rw [hm P F rfl,hp P F rfl,Finsupp.add_apply] at hval
  linarith

private theorem displayBoundaryWith {p : ℕ} [CharP k p] (hp : p.Prime) (h : KltPair K B)
    (F : Finset (Place X)) (hlow : ∀ v ∈ F, LowPlace K B v) (onFloor : Bool) :
    ∃ (W : Variety k) (a : Modification W X) (L G H J : Divisor W),
      QFactorial W ∧ Dlt L H ∧ (onFloor = false → KltPair L H) ∧
      PushesTo a L K ∧ PushesTo a H B ∧ PullsTo a (K+B) (L+G) ∧ G ≤ H ∧
      (∀ P, G P < H P → onFloor = true → H P = 1) ∧
      (∀ v ∈ F, ∃ P : Prime W, H P = G P ∧ ∀ t, ord P (a.pull t) = v.value t) ∧
      (∀ P, Exceptional a P → H P = G P → ∃ v ∈ F, ∀ t, ord P (a.pull t) = v.value t) ∧
      Cartier J ∧ 0 ≤ J ∧ Ample a.f (-J) ∧ (∀ P, J P ≠ 0 ↔ Exceptional a P) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let Z : Closeds X.S := ⟨support B,supportClosed B⟩
  have hz : Z ≠ ⊤ := fun he => genericOutside B (show genericPoint X.S ∈ Z by rw [he]; trivial)
  let m : Markings X := ⟨{Z},fun z h => (Finset.mem_singleton.mp h).symm ▸ hz,∅,by simp,∅,
    F,fun v hv => (hlow v hv).1⟩
  have hm : m.GoodOn ⊥ := by simp [Markings.GoodOn,m]
  obtain ⟨W,a,_,hw,_,hv,_,⟨T,hT,hbad,hstrict⟩,D,hDc,hDe,hDa,hD⟩ :=
    simultaneousResolution hfrob h.1.1 m ⊥ hm
  have hreg : Graphs.Regular W := fun x => (hstrict x).1
  have hf : QFactorial W := fun A hA => ⟨1,one_pos,by simpa using hreg.integralCartier A hA⟩
  obtain ⟨L,⟨hL,hl⟩,_⟩ := canonicalLift a h.1.1 hw K h.1.2.1
  obtain ⟨J,hJ,_,hj⟩ := pullbackExists h.1.1 hw a (K+B) h.1.2.2
  let G := J-L
  have hg : PullsTo a (K+B) (L+G) := by simpa [G] using hJ
  have hs : SubPair L G := ⟨hw,hL,realCartierOfFactorial hf _⟩
  have hpush : PushesTo a G B := by
    intro P Q he
    simp [G,hj P Q he,hl P Q he]
  have hsnc (A : Divisor W) (ha : PushesTo a A B) (x : W.S) : SNCAt A x := by
    apply sncAtOfStrictAt hw T _ _ x (hstrict x)
    simp only [support,Set.iUnion_subset_iff]
    intro Q hQ
    apply closure_minimal _ T.isClosed
    rw [Set.singleton_subset_iff]
    by_contra hn
    have hi : IsoAt a.f (a.f Q.val) := not_not.mp fun h' => hn (hbad _ h')
    let P : Prime X := ⟨_,primeOfIso a Q hi⟩
    apply hn
    apply hT
    rw [show m.closedUnion = Z by simp [m,Markings.closedUnion]]
    exact Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr (by rw [← ha P Q rfl]; exact Finsupp.mem_support_iff.mp hQ),
      subset_closure rfl⟩
  have hlt := (kltOnResolution K B h.1 a hw L G hL hl hg (hsnc G hpush)).mp h.2.2
  let chosen (P : Prime W) := 0 ≤ G P ∧ ∃ v ∈ F, ∀ t, ord P (a.pull t) = v.value t
  let raise (P : Prime W) := Exceptional a P ∧ ¬ chosen P
  let c (P : Prime W) := if raise P then (if onFloor then 1 else (1+max (G P) 0)/2) else G P
  let H : Divisor W := Finsupp.onFinset (G.support ∪ D.support) c (by
    intro P hP
    by_cases he : Exceptional a P
    · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr ((hD P).mpr he))
    · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr (by simpa [c,raise,he] using hP)))
  have hval (P) : H P = c P := rfl
  have same (P) (hn : ¬ Exceptional a P) : H P = G P := by simp [hval,c,raise,hn]
  have hH : PushesTo a H B := by
    intro P Q he
    rw [same Q (fun h' => h' (by rw [he]; exact P.property)),hpush P Q he]
  have hbounds (P : Prime W) : 0 ≤ H P ∧ G P ≤ H P ∧ H P ≤ 1 ∧
      (onFloor = false → H P < 1) ∧ (raise P → G P < H P) := by
    rw [hval]
    unfold c
    split
    · by_cases hh : onFloor = true
      · rw [if_pos hh]
        exact ⟨zero_le_one,(hlt P).le,le_rfl,fun he => by simp [hh] at he,fun _ => hlt P⟩
      · rw [if_neg hh]
        have := max_lt (hlt P) zero_lt_one
        have hm := le_max_left (G P) 0
        have hn := le_max_right (G P) 0
        exact ⟨by linarith,by linarith,by linarith,fun _ => by linarith,fun _ => by linarith⟩
    · rename_i hn
      refine ⟨?_,le_rfl,(hlt P).le,fun _ => hlt P,fun h' => (hn h').elim⟩
      by_cases he : Exceptional a P
      · exact (not_not.mp fun h' => hn ⟨he,h'⟩ : chosen P).1
      let Q : Prime X := ⟨_,not_not.mp he⟩
      rw [hpush Q P rfl]
      exact h.2.1 Q
  have hsub : SubPair L H := ⟨hw,hL,realCartierOfFactorial hf _⟩
  have hSNC := hsnc H hH
  have hLC : LC L H := ⟨fun P => (hbounds P).1,
    (sncSubLC L H hsub hSNC).mpr (fun P => (hbounds P).2.2.1)⟩
  have hKL (hh : onFloor = false) : KltPair L H := by
    have hid : PullsTo (Modification.identity W) (L+H) (L+H) := by
      obtain ⟨R,hR,_,hr⟩ := pullbackExists hw hw (Modification.identity W) _ hsub.2.2
      rwa [show R = L+H from Finsupp.ext fun P => hr P P rfl] at hR
    exact ⟨hsub,hLC.1,(kltOnResolution L H hsub _ hw L H hL
      (fun _ _ he => congrArg L (Subtype.ext he)) hid hSNC).mpr (fun P => (hbounds P).2.2.2.1 hh)⟩
  refine ⟨W,a,L,G,H,D,hf,⟨hLC,⊤,fun x _ => hSNC x,by simp⟩,hKL,hl,hH,hg,
    fun P => (hbounds P).2.1,?_,?_,?_,hDc,hDe,hDa,hD⟩
  · intro P hp' hh
    have hr : raise P := by
      by_contra hh'
      exact hp'.ne (by simp [hval,c,hh'])
    simp [hval,c,hr,hh]
  · intro v hF
    obtain ⟨P,hP,hval'⟩ := displayedPrime h.1 hs hl hg v (hlow v hF) (hv v hF)
    have hc : chosen P := ⟨hP,v,hF,hval'⟩
    exact ⟨P,by simp [hval,c,raise,hc],hval'⟩
  · intro P he heq
    have hc : chosen P := not_not.mp fun hn => ((hbounds P).2.2.2.2 ⟨he,hn⟩).ne heq.symm
    exact hc.2

/-- Display the prescribed places with a klt perturbation on the resolution. -/
theorem displayBoundary {p : ℕ} [CharP k p] (hp : p.Prime) (h : KltPair K B)
    (F : Finset (Place X)) (hlow : ∀ v ∈ F, LowPlace K B v) :
    ∃ (W : Variety k) (a : Modification W X) (L G H : Divisor W),
      QFactorial W ∧ KltPair L H ∧ PushesTo a L K ∧ PushesTo a H B ∧
      PullsTo a (K+B) (L+G) ∧ G ≤ H ∧
      (∀ v ∈ F, ∃ P : Prime W, H P = G P ∧ ∀ t, ord P (a.pull t) = v.value t) ∧
      ∀ P, Exceptional a P → H P = G P → ∃ v ∈ F, ∀ t, ord P (a.pull t) = v.value t := by
  obtain ⟨W,a,L,G,H,_,hf,_,hk,hl,hH,hg,hle,_,hkeep,honly,_,_,_,_⟩ :=
    displayBoundaryWith hp h F hlow false
  exact ⟨W,a,L,G,H,hf,hk rfl,hl,hH,hg,hle,hkeep,honly⟩

/-- Display the prescribed places and put the other exceptional primes on
the floor. The graph error is effective and supported on these unit primes. -/
theorem displayBoundaryOnFloor {p : ℕ} [CharP k p] (hp : p.Prime) (h : KltPair K B)
    (F : Finset (Place X)) (hlow : ∀ v ∈ F, LowPlace K B v) :
    ∃ (W : Variety k) (a : Modification W X) (L G H J : Divisor W),
      QFactorial W ∧ Dlt L H ∧ PushesTo a L K ∧ PushesTo a H B ∧
      PullsTo a (K+B) (L+G) ∧ G ≤ H ∧ (∀ P, G P < H P → H P = 1) ∧
      (∀ v ∈ F, ∃ P : Prime W, H P = G P ∧ ∀ t, ord P (a.pull t) = v.value t) ∧
      (∀ P, Exceptional a P → H P = G P → ∃ v ∈ F, ∀ t, ord P (a.pull t) = v.value t) ∧
      Cartier J ∧ 0 ≤ J ∧ Ample a.f (-J) ∧ (∀ P, J P ≠ 0 ↔ Exceptional a P) := by
  obtain ⟨W,a,L,G,H,J,hf,hd,_,hl,hH,hg,hle,hfloor,hkeep,honly,hJ,hJe,hJa,hJs⟩ :=
    displayBoundaryWith hp h F hlow true
  exact ⟨W,a,L,G,H,J,hf,hd,hl,hH,hg,hle,fun P hp' => hfloor P hp' rfl,hkeep,honly,hJ,hJe,hJa,hJs⟩

end BCHM.Session4
end
end
