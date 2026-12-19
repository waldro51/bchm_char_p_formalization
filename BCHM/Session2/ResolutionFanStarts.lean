module

public import BCHM.Session2.ResolutionFanPrime
public import BCHM.Session2.ResolutionFanZeros
import BCHM.Session4.ExDimension
import BCHM.Session1.Linear

/-! Passing from the geometric realization to the initial fan model.
The exceptional-prime clause in `Starts` follows after the auxiliary
contraction, even when it was not given in the realization. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FanBase
open Session4
variable {k : Type u} [Field k] {X Y Z W : Variety k} {m : ℕ} {D : TwoFloors X W}

theorem starts [IsAlgClosed k] {l : ℕ} [CharP k l] (hp : l.Prime)
    (C : Crossing D) (F : Fan m) (p : Modification Y X) (E : Fin (m+1) → Prime Y)
    (K B : Divisor Y) (hY : QFactorial Y) (hinj : Function.Injective E) (hsep : separated E)
    (h0 : p.f (E 0).val = D.S.val) (hLast : p.f (E (Fin.last m)).val = D.A.val)
    (hCent : ∀ i, i ≠ 0 → i ≠ Fin.last m → p.f (E i).val = C.x)
    (hs : PullsTo p D.S.divisor (first F E)) (ha : PullsTo p D.A.divisor (second F E))
    (hK : PushesTo p K D.K) (hB : PushesTo p B D.B) (hZ : ∀ i, B (E i) = 0)
    (hdlt : Dlt K ((∑ i, (E i).divisor) + B))
    (hpull : PullsTo p (D.K + D.S.divisor + D.A.divisor + D.B)
      (K + (∑ i, (E i).divisor) + B)) :
    ∃ T : FanModel F W, Starts C T := by
  have hx := D.dlt.1.2.1.1
  have hy := hdlt.1.2.1.1
  obtain ⟨Z,g,q,hz,he,hD,ho⟩ := contract F E hsep p hx hy hY D.factorial D.S D.A hs ha
  choose J hj hr hJ using fun i => Desc.prime hy hz (E i) (hD i)
  have hq (i) : q.f (J i).val = p.f (E i).val := by
    rw [← hj,← Scheme.Hom.comp_apply,he]
  have hji : Function.Injective J := by
    intro i j h
    exact hinj ((g.primeOver hz (J j)).unique ((hj i).trans (congrArg Subtype.val h)) (hj j))
  have hex (Q : Prime Z) (h : Exceptional q Q) : ∃ i, J i = Q := by
    obtain ⟨P,hP⟩ := (g.primeOver hz Q).exists
    by_cases hpe : P ∈ Set.range E
    · obtain ⟨i,rfl⟩ := hpe
      exact ⟨i,Subtype.ext ((hj i).symm.trans hP)⟩
    have hi := ho P hpe
    rw [← he,Scheme.Hom.comp_apply,hP] at hi
    exact (h (isoCoheight Q hi)).elim
  have hfac := factorial hx hz D.factorial J hji hr hex
  let T : FanModel F W := ⟨Z,composeModification q D.f,hfac,J,hji,disjoint hy hz hsep hr hJ⟩
  have hs' := (pushPull hx hy hz he (pushWeighted hz hj (fun i => (F.v i).1))
    hs (realCartierOfFactorial D.factorial _)).1
  have ha' := (pushPull hx hy hz he (pushWeighted hz hj (fun i => (F.v i).2))
    ha (realCartierOfFactorial D.factorial _)).1
  obtain ⟨L,⟨hL,hL'⟩,_⟩ := canonicalLift q hx hz D.K D.dlt.1.2.1.2.1
  have hk : PushesTo g K L := by
    obtain ⟨M,⟨hM,hm⟩,_⟩ := canonicalLift g hz hy L hL
    have hpm := pushesComposite g q hx hm hL'
    rw [modificationEqOfMap (composeModification g q) p he] at hpm
    rw [(canonicalLift p hx hy D.K D.dlt.1.2.1.2.1).unique ⟨hdlt.1.2.1.2.1,hK⟩ ⟨hM,hpm⟩]
    exact hm
  obtain ⟨G,hG,_⟩ := pushforwardUnique g hz hy B
  have hb : PushesTo q G D.B := by
    intro R Q hQ
    obtain ⟨P,hP⟩ := (g.primeOver hz Q).exists
    rw [← hG Q P hP]
    exact hB R P (by rw [← he,Scheme.Hom.comp_apply,hP,hQ])
  have hz' (i) : G (J i) = 0 := (hG _ _ (hj i)).symm.trans (hZ i)
  have hW : PushesTo g (∑ i, (E i).divisor) (∑ i, (J i).divisor) := by
    simpa only [one_smul] using pushWeighted hz hj (fun _ => 1)
  have hG' : PushesTo g ((∑ i, (E i).divisor) + B) ((∑ i, (J i).divisor) + G) := by
    intro Q P hP
    rw [Finsupp.add_apply,Finsupp.add_apply,hW Q P hP,hG Q P hP]
  have hk' : PushesTo g (K+((∑ i, (E i).divisor)+B)) (L+((∑ i, (J i).divisor)+G)) := by
    intro Q P hP
    exact congrArg₂ (·+·) (hk Q P hP) (hG' Q P hP)
  rw [add_assoc K,add_assoc D.K,add_assoc D.K] at hpull
  obtain ⟨hlg,hkg⟩ := pushPull hx hy hz he hk' hpull D.dlt.1.2.1.2.2
  have hSub : SubPair L ((∑ i, (J i).divisor)+G) :=
    ⟨hz,hL,realCartierOfFactorial hfac _⟩
  have hj' (i) : ¬ Exceptional g (E i) := by
    unfold Exceptional
    rw [hj]
    exact not_not.mpr (J i).property
  have hd := dltDescends g hdlt hSub hk hG' hkg
    (near hp D F E p g q he hfac hj' hdlt hK hpull hs ha hSub hL' hlg)
  exact ⟨T,q,L,G,rfl,(hq 0).trans h0,(hq _).trans hLast,
    fun i hi hi' => (hq i).trans (hCent i hi hi'),hex,hs',ha',hL',hb,hz',hd,
    by simpa only [add_assoc] using hlg⟩

end BCHM.Comparison.FanBase
end
end
