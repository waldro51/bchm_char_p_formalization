module

public import BCHM.Session1.SystemsProgram
public import BCHM.Session1.SystemsOrders
import BCHM.Session1.SystemsTwists
import BCHM.Session4.ExDimension
import BCHM.Session2.ResolutionProduct
import BCHM.Session3.GStepsCenter
import BCHM.Session5.MovContractions
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Turning a small bare discrepancy into a horizontal coefficient. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded
open Graphs
variable {k : Type u} [Field k] {X Y Z W T : Variety k}

theorem primeCenter (a : Modification W X) (hn : IsNormal W.S)
    (E : Prime W) : Center X (fun t => (ord E (a.pull t) : ℝ)) (a.f E.val) := by
  have := primeStalkDVR hn E
  intro z hz
  have hne : a.f.stalkMap E.val z ≠ 0 := by
    intro h
    have e := a.pull_stalk E.val z
    rw [h,map_zero] at e
    exact (map_ne_zero a.pull).mpr (Scheme.algebraMap_functionField_ne_zero hz) e.symm
  simp only [germ,ord,← a.pull_stalk,Int.cast_pos]
  refine ⟨by exact_mod_cast Scheme.ord_algebraMap_nonneg hne,?_⟩
  rw [Int.lt_iff_add_one_le,zero_add,← Scheme.mem_maximalIdeal_iff_one_le_ord hne,
    IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,isUnit_map_iff (a.f.stalkMap E.val).hom]

theorem onSource {K B : Divisor X} (h : SubPair K B)
    {a : Modification W X} {P : Prime W} (hw : IsNormal W.S)
    {δ : ℝ} (hδ : LogDiscrepancy a K B P δ) (Q : Prime X)
    (hq : a.f P.val = Q.val) : B Q = 1 - δ := by
  obtain ⟨L,_,hL,he⟩ := hδ
  have e := coeffSource h.1 hw h.2.2 he Q hq
  rw [hL Q P hq,Finsupp.add_apply] at e
  linarith

theorem onHigher [IsAlgClosed k] {K B : Divisor X} (h : SubPair K B)
    {a : Modification W X} {P : Prime W} (hw : IsNormal W.S)
    {δ : ℝ} (hδ : LogDiscrepancy a K B P δ) (ht : IsNormal T.S)
    (c : Modification T W) (F : Prime T) (hF : c.f F.val = P.val) :
    LogDiscrepancy (Resolution.compose a c) K B F δ := by
  obtain ⟨L,hL,hp,he⟩ := hδ
  obtain ⟨M,hM,hc,_⟩ := pullbackExists h.1 hw a (K+B) h.2.2
  obtain ⟨J,⟨hJ,hj⟩,_⟩ := canonicalLift c hw ht L hL
  refine ⟨J,hJ,PushesTo.compose (a := a) (b := c) (c := Resolution.compose a c) rfl h.1 hw hp hj,
    (pullCoeffComposite (a := a) (b := c) (c := Resolution.compose a c) rfl h.1 hw h.2.2 hM F _).mp ?_⟩
  obtain ⟨d,hd,_⟩ := pullbackCoeffUnique hw ht c F M hc
  have heq := (coeffSource hw ht hc hd P hF).trans ((hM P).unique he h.1)
  rw [hj P F hF,← heq]
  exact hd

theorem onExtraction [IsAlgClosed k] {K B : Divisor X} (h : SubPair K B)
    {a : Modification W X} {P : Prime W} (hw : IsNormal W.S)
    {δ : ℝ} (hδ : LogDiscrepancy a K B P δ)
    {b : Modification Y X} {L G : Divisor Y} (hg : SubPair L G)
    (hk : PushesTo b L K) (hp : PullsTo b (K+B) (L+G))
    (Q : Prime Y) (hQ : ∀ f, ord Q (b.pull f) = ord P (a.pull f)) : G Q = 1 - δ := by
  obtain ⟨T,c,d,ht,he⟩ := commonModel h.1 a b
  obtain ⟨F,hF,_⟩ := c.primeOver hw P
  let e := Resolution.compose a c
  have hde : d.f ≫ b.f = e.f := he.symm
  have ho (t : Y.F) : ord F (d.pull t) = ord Q t := by
    obtain ⟨f,rfl⟩ := b.pull.surjective t
    rw [b.pull_comp d e hde, ← a.pull_comp c e rfl, c.ord_pull hw ht F P hF, hQ]
  have hf : d.f F.val = Q.val := by
    have hv : Divisorial Y (fun t => (ord F (d.pull t) : ℝ)) :=
      ⟨T,ht,d,F,1,zero_lt_one,fun f => (one_mul _).symm⟩
    exact hv.center_unique (primeCenter d ht F)
      (center_of_prime_order hg.1 Q zero_lt_one (fun t => by rw [ho,one_mul]))
  exact onSource hg ht ((crepantDiscrepancy b d e hde ht K B L G h hg hk hp F δ).mpr
    (onHigher h hw hδ ht c F hF)) Q hf

private theorem baseSubsingleton (hz : IsIso Z.toSpec) (x y : Z.S) : x = y :=
  Z.toSpec.homeomorph.injective (Subsingleton.elim (α := PrimeSpectrum k) _ _)

theorem absolutePull {π : X.S ⟶ Z.S} (hz : IsIso Z.toSpec)
    {D : Divisor X} (h : QRel π D 0) (hx : IsNormal X.S)
    {b : Modification Y X} {H : Divisor Y} (hb : PullsTo b D H) :
    QRel (b.f ≫ π) H 0 := by
  obtain ⟨m,hm,_,I,U,s,hcov,he,_⟩ := h
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp
    (show genericPoint Z.S ∈ iSup U by rw [hcov]; trivial)
  have hpr : Principal (m • D) (s i) := by
    rw [sub_zero] at he
    exact ⟨(he i).1,fun P => (he i).2 P (by change π P.val ∈ U i; rw [baseSubsingleton hz (π P.val) (genericPoint Z.S)]; exact hi)⟩
  have hn := (map_ne_zero_iff _ b.pull.injective).mpr hpr.1
  have hH (Q : Prime Y) : (m • H) Q = (ord Q (b.pull (s i)) : ℝ) := by
    have ha := coeffSmul (hb Q) (m : ℝ)
    rw [Nat.cast_smul_eq_nsmul] at ha
    rw [Finsupp.smul_apply,nsmul_eq_mul]
    exact ha.unique (coeffPrincipal hpr) hx
  refine ⟨m,hm,?_⟩
  rw [sub_zero]
  refine ⟨fun _ => ⟨⊤, b.pull (s i), trivial, hn, fun Q _ => hH Q⟩,
    PUnit, fun _ => ⊤, fun _ => b.pull (s i), by simp, fun _ => ⟨hn,fun Q _ => hH Q⟩,
    fun _ _ => 1, ?_, ?_⟩
  · intro i j x h l hl
    simp
  · intro i j _
    simp only [Units.val_one, map_one, div_self hn]

theorem completionRational {π : X.S ⟶ Z.S} {K B : Divisor X}
    (hk : KltPair K B) (hr : QRel π (K+B) 0) : Completion π K B := by
  refine ⟨?_, kltSubLC hk, hr⟩
  obtain ⟨m,hm,hc,_⟩ := hr
  rw [sub_zero] at hc
  have hq : QCartier (K+B) := ⟨m,hm,hc⟩
  obtain ⟨_,_,_,_,hk'⟩ := hk.1.2.1
  intro P
  obtain ⟨q,hq⟩ := rationalOfQCartier hq P
  obtain ⟨z,hz,_⟩ := hk' P
  refine ⟨q-z,?_⟩
  rw [Rat.cast_sub, Rat.cast_intCast, ← hz, ← hq,Finsupp.add_apply,add_sub_cancel_left]

set_option maxHeartbeats 800000 in
theorem extractCoefficient [IsAlgClosed k] {p : ℕ} [CharP k p]
    (hp : p.Prime) (hr : InRange p X)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim X.S ≤ n₀) {π : X.S ⟶ Z.S}
    {K B : Divisor X} {I : Set ℚ} (h : RankOneCompletion π K B I)
    (hw : IsNormal W.S) (a : Modification W X) (P : Prime W) {δ : ℝ}
    (hδ : LogDiscrepancy a K B P δ) (hle : δ < 1) :
    ∃ (Y : Variety k) (ρ : Y.S ⟶ Z.S) (L G : Divisor Y) (Q : Prime Y),
      topologicalKrullDim Y.S = topologicalKrullDim X.S ∧
      Contraction ρ ∧ Completion ρ L G ∧ Horizontal ρ Q ∧ G Q = 1 - δ ∧
      ∀ R, G R ≠ 0 → G R = 1-δ ∨ ∃ q ∈ I, G R = q := by
  obtain ⟨hz,hπ,_,_,_,hk,hi,hq⟩ := h
  by_cases he : Order.coheight (a.f P.val) = 1
  · let Q : Prime X := ⟨a.f P.val,he⟩
    exact ⟨X,π,K,B,Q,rfl,hπ,completionRational hk hq,baseSubsingleton hz _ _,
      onSource hk.1 hw hδ Q rfl,fun R hn => Or.inr (hi R hn)⟩
  let v : Place X := ⟨W,hw,a,P⟩
  obtain ⟨Y,b,L,G,_,hg,hl,hB,hg',hF⟩ := markedExtraction pr hd₀ K B hk {v}
    (by simp only [Finset.mem_singleton]; rintro _ rfl; exact ⟨he,δ,hδ,hle.le⟩)
  obtain ⟨Q,hQ⟩ := hF.1 v (Finset.mem_singleton_self _)
  have hcoeff := onExtraction hk.1 hw hδ hg.1 hl hg'
  have hdim : topologicalKrullDim Y.S = topologicalKrullDim X.S := by
    obtain ⟨n,hn,ω,hω,_⟩ := hk.1.2.1
    exact (b.liftFrame hk.1.1 hg.1.1 hn ω hω).1.trans hn.symm
  refine ⟨Y,b.f ≫ π,L,G,Q,hdim,
    NV.contractionComp (NV.contractionOfModification b hk.1.1) hπ,
    completionRational hg (absolutePull hz hq hk.1.1 hg'),baseSubsingleton hz _ _,
    hcoeff Q hQ,fun R hn => ?_⟩
  by_cases hR : Order.coheight (b.f R.val) = 1
  · right
    rw [hB ⟨b.f R.val,hR⟩ R rfl] at hn ⊢
    exact hi _ hn
  obtain ⟨v',hv',hR'⟩ := hF.2 R hR
  obtain rfl := Finset.mem_singleton.mp hv'
  exact Or.inl (hcoeff R hR')

end BCHM.Bounded
end
