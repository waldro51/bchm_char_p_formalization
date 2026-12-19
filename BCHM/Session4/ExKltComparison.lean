module

public import BCHM.Session4.ExGraph
public import BCHM.Session4.ExDimension

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}

theorem kltFromComparison (φ : BirationalContraction π) (K B : Divisor X)
    (h : KltPair K B) (L G : Divisor φ.Y) (hL : IsCanonical L)
    (ht : TransformsTo φ K L) (hLG : RCartier (L+G))
    (M N : Divisor φ.W) (hM : PullsTo φ.a (K+B) M)
    (hN : PullsTo φ.b (L+G) N) (hle : N ≤ M) : Klt L G := by
  have hx := h.1.1
  have hd := h.1.2.2
  obtain ⟨Q, ⟨hQ, hQa⟩, _⟩ := canonicalLift φ.a hx φ.normalW K h.1.2.1
  have hbQ : PushesTo φ.b Q L := by
    intro P E hE
    let R : Prime X := ⟨φ.a.f E.val, φ.noExtraction E (by rw [hE]; exact P.property)⟩
    exact (hQa R E rfl).trans (ht E R P rfl hE).symm
  have hm := pullRCartier φ.a hx φ.normalW hd hM
  have hn := pullRCartier φ.b φ.normal φ.normalW hLG hN
  intro T hT g
  obtain ⟨Q', ⟨hQ', hpush⟩, _⟩ := canonicalLift g φ.normal hT L hL
  refine ⟨Q', hQ', hpush, ?_⟩
  obtain ⟨R, r, s, hR, hcomm⟩ := commonModel φ.normal φ.b g
  let b := composeModification r φ.b
  let a := composeModification r φ.a
  let b' := composeModification s g
  have hab : b.f = b'.f := hcomm
  obtain ⟨Q_R, ⟨hQR, hQ_r⟩, _⟩ := canonicalLift r φ.normalW hR Q hQ
  have hQa' := pushesComposite r φ.a hx hQ_r hQa
  have hQb := pushesComposite r φ.b φ.normal hQ_r hbQ
  have hQb' : PushesTo b' Q_R L := by simpa only [PushesTo, ← hab] using hQb
  obtain ⟨Q_s, ⟨hQs, hQ_s⟩, _⟩ := canonicalLift s hT hR Q' hQ'
  have hQb'' := pushesComposite s g φ.normal hQ_s hpush
  have hQRs : Q_R = Q_s := (canonicalLift b' φ.normal hR L hL).unique
    ⟨hQR, hQb'⟩ ⟨hQs, hQb''⟩
  have hQ_Rs : PushesTo s Q_R Q' := by rwa [hQRs]
  obtain ⟨A, hA, _, _⟩ := pullbackExists hx hR a (K+B) hd
  obtain ⟨N', hN', _, _⟩ := pullbackExists φ.normal hT g (L+G) hLG
  obtain ⟨J, hJ, _, hsJ⟩ := pullbackExists hT hR s N' (pullRCartier g φ.normal hT hLG hN')
  have hJb' : PullsTo b' (L+G) J :=
    pullbackComposite g s b' rfl φ.normal hT hR _ _ _ hLG hN' hJ
  have hJb : PullsTo b (L+G) J := by
    rw [modificationEqOfMap b b' hab]
    exact hJb'
  obtain ⟨A', hA', _, _⟩ := pullbackExists φ.normalW hR r M hm
  obtain ⟨J', hJ', _, _⟩ := pullbackExists φ.normalW hR r N hn
  have ha' := pullbackComposite φ.a r a rfl hx φ.normalW hR _ _ _ hd hM hA'
  have hb' := pullbackComposite φ.b r b rfl φ.normal φ.normalW hR _ _ _ hLG hN hJ'
  have hAA' := samePullback a hx hR hd hA ha'
  have hJJ' := samePullback b φ.normal hR hLG hJb hb'
  have heff := effectivePullback r φ.normalW hR (M-N) (A'-J') (Session1.realSub hm hn)
    (sub_nonneg.mpr hle) (pullsSub r hA' hJ')
  have hcomp : J ≤ A := by rw [hAA', hJJ']; exact sub_nonneg.mp heff
  obtain ⟨L_R, hcan_R, hpus_R, hdis⟩ := h.2.2 R hR a
  have hl0 : L_R = Q_R :=
    (canonicalLift a hx hR K h.1.2.1).unique ⟨hcan_R, hpus_R⟩ ⟨hQR, hQa'⟩
  intro E
  obtain ⟨F, hF⟩ := (s.primeOver hT E).exists
  obtain ⟨d, hd', hp⟩ := hdis F
  obtain ⟨c, _, huc⟩ := pullbackCoeffUnique hx hR a F (K+B) hd
  have hAd : A F = d := (huc _ (hA F)).trans (huc _ hd').symm
  have hp' : N' E < 1 + Q' E := by
    rw [← hsJ E F hF, ← hQ_Rs E F hF]
    exact (hcomp F).trans_lt (by rwa [hAd, ← hl0])
  exact ⟨N' E, hN' E, hp'⟩

end BCHM.Session4
end
end
