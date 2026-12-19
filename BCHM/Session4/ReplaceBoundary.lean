module

public import BCHM.Session4.ReplaceCompare
public import BCHM.Session4.ReplaceTestKlt
public import BCHM.Session4.ReplaceAdjoint
public import BCHM.Session2.Subboundary
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Patch
open Session1 Session3.Open Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z W O U : Variety k}
    {π : X.S ⟶ U.S} {K Θ L : Divisor X} {R : Quotient π L} {A : LocalStart R}
    {T : LocalReplacement A} {S D : Divisor Y}

set_option maxHeartbeats 1500000 in
theorem boundary (P : ReplacementGraph T) (h : CompatiblePlace A K Θ)
    {v : Place X} (honly : OnlyPlace K Θ v) {m : ℕ} (hlin : QLin (K+Θ) (m • L))
    (g : Modification W X) (l : P.W.S ⟶ W.S) [IsOpenImmersion l]
    (hl : l ≫ g.f = (composeModification P.a A.extract).f ≫ A.i)
    (hw : IsNormal W.S) (hz : IsNormal Z.S) (hy : IsNormal Y.S) (ho : IsNormal O.S)
    (c : Modification Z W) (b : Modification Z Y)
    (i : O.S ⟶ X.S) (j : O.S ⟶ Y.S) (t : T.T.S ⟶ Y.S)
    [IsOpenImmersion i] [IsOpenImmersion j] [IsOpenImmersion t]
    (hi : i ≫ X.toSpec = O.toSpec) (hj : j ≫ Y.toSpec = O.toSpec)
    (ht : t ≫ Y.toSpec = T.T.toSpec) (hc : Set.range j ∪ Set.range t = Set.univ)
    (hout : v.center ∉ Set.range i)
    (hold : ∀ z x, (composeModification c g).f z = i x → b.f z = j x)
    (hnew : ∀ z x, c.f z = l x → b.f z = t (P.b.f x))
    (hs : Set.range j = (support S)ᶜ) (hs' : divisor t S = T.S)
    (hr : RCartier S) (hd : RCartier D) {H : Divisor Z}
    (hH : PullsTo (composeModification c g) L H) (hb : PullsTo b D H) :
    ∃ K' B', KltPair K' B' ∧ QLin (K'+B') (m • D - (1/2 : ℝ) • S) := by
  have hx := honly.1.2.1.1
  have hK := honly.1.2.1.2.1
  have hreal := honly.1.2.1.2.2
  have := A.openSource.1
  obtain ⟨M,⟨hm,hM⟩,_⟩ := canonicalLift g hx hw K hK
  obtain ⟨N,⟨hn,hN⟩,_⟩ := canonicalLift c hw hz M hm
  obtain ⟨K',hk',_⟩ := pushforwardUnique b hy hz N
  have hk := Comparison.canonicalPush b hz hy hn hk'
  obtain ⟨F,hF,hFr,_⟩ := pullbackExists hx hw g (K+Θ) hreal
  obtain ⟨J,hJ,_,_⟩ := pullbackExists hw hz c F hFr
  obtain ⟨E,hE,_⟩ := pushforwardUnique b hy hz J
  let r := composeModification c g
  have hJ' : PullsTo r (K+Θ) J := PullsTo.compose rfl hx hw hF hJ hreal
  have hN' : PushesTo r N K := pushesComposite c g hx hN hM
  let B' := E - (1/2 : ℝ) • S - K'
  have he : K' + B' = E - (1/2 : ℝ) • S := by dsimp [B']; abel
  have hq : QLin (K'+B') (m • D - (1/2 : ℝ) • S) := by
    rw [he]
    exact samePrincipal r b hx hy hz hH hb hJ' hE hlin
  have hr' : RCartier (m • D - (1/2 : ℝ) • S) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact realSub (realSmul hd _) (realSmul hr _)
  refine ⟨K',B',kltCharts hy hk (realFromEquivalence hr' hq) j t hj ht hc ?_ ?_,hq⟩
  · have hk₁ := onOld r b i j hx hold hN' hk'
    have he₁ := onOld r b i j hx hold (hJ'.pushesTo hx hz) hE
    have hb₁ : divisor j B' = divisor i Θ := by
      rw [show divisor j B' = divisor j E - (1/2 : ℝ) • divisor j S - divisor j K' by ext; rfl,
        he₁,zeroOff j hs,hk₁,smul_zero,sub_zero]
      rw [show divisor i (K+Θ) = divisor i K + divisor i Θ by ext; rfl]
      abel
    rw [hk₁,hb₁]
    exact away i hi ho honly hout
  · obtain ⟨hk₂,he₂⟩ := onNew P h hK (onOpenReal A.i hreal) g l hl hw hz c b t hnew
      hm hM hF hN hJ hk' hE
    have hb₂ : divisor t B' = T.B := by
      rw [show divisor t B' = divisor t E - (1/2 : ℝ) • divisor t S - divisor t K' by ext; rfl,
        he₂,hs',hk₂]
      abel
    rw [hk₂,hb₂]
    exact T.pair.1

end BCHM.BPF.Patch
end
