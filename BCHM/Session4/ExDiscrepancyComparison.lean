module

public import BCHM.Session4.NonLocus
public import BCHM.Session4.ExDimension
import BCHM.Session4.ExGraph
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X U T : Variety k} {π : X.S ⟶ U.S}

/-- Decreasing an effective boundary preserves log canonicity as soon as
the new adjoint is real Cartier. -/
theorem lcLower {K B B' : Divisor X} (h : LC K B) (hcart : RCartier (K+B'))
    (heff : 0 ≤ B') (hle : B' ≤ B) : LC K B' := by
  have hs := h.2.1
  refine ⟨heff, ⟨hs.1, hs.2.1, hcart⟩, ?_⟩
  intro W hw a E
  obtain ⟨d, ⟨L,hL,hLp,hc⟩, hd⟩ := h.2.2 W hw a E
  obtain ⟨M,hM,_,_⟩ := pullbackExists hs.1 hw a _ (Session1.realSub hs.2.2 hcart)
  have hM₀ := (hM E).nonneg hs.1 (sub_nonneg.mpr (add_le_add_right hle K))
  refine ⟨d+M E,⟨L,hL,hLp,?_⟩,add_nonneg hd hM₀⟩
  have he := hc.add_smul (hM E) (-1)
  rw [neg_one_smul,← sub_eq_add_neg,sub_sub_cancel,neg_one_mul,← sub_eq_add_neg,sub_sub] at he
  exact he

/-- A zero discrepancy on the target lifts to a comparison graph with
zero discrepancy on the source and equal pullback coefficients. -/
theorem zeroDiscrepancyGraphLift (φ : BirationalContraction π) {K B : Divisor X}
    {L G : Divisor φ.Y} (h : SubLC K B) (h' : SubPair L G) (ht : TransformsTo φ K L)
    {M N : Divisor φ.W} (hM : PullsTo φ.a (K+B) M) (hN : PullsTo φ.b (L+G) N)
    (hle : N ≤ M) (g : Modification T φ.Y) (hT : IsNormal T.S) (E : Prime T)
    (hzero : LogDiscrepancy g L G E 0) :
    ∃ (R : Variety k) (r : Modification R φ.W) (s : Modification R T),
      IsNormal R.S ∧ r.f ≫ φ.b.f = s.f ≫ g.f ∧
      ∃ (F : Prime R) (A J : Divisor R), s.f F.val = E.val ∧
        PullsTo (composeModification r φ.a) (K+B) A ∧
        PullsTo (composeModification r φ.b) (L+G) J ∧ J ≤ A ∧ J F = A F ∧
        LogDiscrepancy (composeModification r φ.a) K B F 0 := by
  obtain ⟨R, r, s, hR, hcomm⟩ := commonModel φ.normal φ.b g
  let a := composeModification r φ.a
  let b := composeModification r φ.b
  let b' := composeModification s g
  obtain ⟨F, hF⟩ := (s.primeOver hT E).exists
  have hzero' : LogDiscrepancy b' L G F 0 :=
    discrepancyOver h' (v := ⟨T, hT, g, E⟩) hzero s hR F hF
  rw [← modificationEqOfMap b b' hcomm] at hzero'
  obtain ⟨Q, ⟨hQ, hQa⟩, _⟩ := canonicalLift φ.a h.1.1 φ.normalW K h.1.2.1
  have hQb : PushesTo φ.b Q L := by
    intro P D hD
    let P₀ : Prime X := ⟨φ.a.f D.val, φ.noExtraction D (by rw [hD]; exact P.property)⟩
    exact (hQa P₀ D rfl).trans (ht D P₀ P rfl hD).symm
  obtain ⟨Q', ⟨hQ', hQr⟩, _⟩ := canonicalLift r φ.normalW hR Q hQ
  have hQ'a : PushesTo a Q' K := pushesComposite r φ.a h.1.1 hQr hQa
  have hQ'b : PushesTo b Q' L := pushesComposite r φ.b h'.1 hQr hQb
  have hMr := pullRCartier φ.a h.1.1 φ.normalW h.1.2.2 hM
  have hNr := pullRCartier φ.b h'.1 φ.normalW h'.2.2 hN
  obtain ⟨A, hA, _, _⟩ := pullbackExists φ.normalW hR r M hMr
  obtain ⟨J, hJ, _, _⟩ := pullbackExists φ.normalW hR r N hNr
  have hAa : PullsTo a (K+B) A :=
    pullbackComposite φ.a r a rfl h.1.1 φ.normalW hR _ _ _ h.1.2.2 hM hA
  have hJb : PullsTo b (L+G) J :=
    pullbackComposite φ.b r b rfl h'.1 φ.normalW hR _ _ _ h'.2.2 hN hJ
  have hJA : J ≤ A := sub_nonneg.mp (effectivePullback r φ.normalW hR (M-N) (A-J)
    (Session1.realSub hMr hNr) (sub_nonneg.mpr hle) (pullsSub r hA hJ))
  obtain ⟨Qb, hQb', hQb'', hcoef⟩ := hzero'
  have hb : Qb = Q' := (canonicalLift b h'.1 hR L h'.2.1).unique
    ⟨hQb', hQb''⟩ ⟨hQ', hQ'b⟩
  have hJF := (hJb F).unique hcoef h'.1
  rw [hb, sub_zero] at hJF
  obtain ⟨d, ⟨Qa, hQa', hQa'', hcoefa⟩, hd⟩ := h.2 R hR a F
  have ha : Qa = Q' := (canonicalLift a h.1.1 hR K h.1.2.1).unique
    ⟨hQa', hQa''⟩ ⟨hQ', hQ'a⟩
  have hAF := (hAa F).unique hcoefa h.1.1
  rw [ha] at hAF
  have heq : J F = A F := le_antisymm (hJA F) (by linarith only [hJF, hAF, hd])
  refine ⟨R, r, s, hR, hcomm, F, A, J, hF, hAa, hJb, hJA, heq, Q', hQ', hQ'a, ?_⟩
  rw [sub_zero, ← hJF, heq]
  exact hAa F

end BCHM.Session4
end
end
