module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.StageExtractOpen
public import BCHM.Session4.StageExtractBig
import BCHM.Session4.DirRepresentative
import BCHM.Session4.PointBlowup
import BCHM.Session5.Vertices
import BCHM.Session5.MovThreshold
import BCHM.Session4.FibreLift
import BCHM.Session4.StageFibreOrder
import BCHM.Session4.ExPullback

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 NV.MovingPlace
variable {k : Type u} [Field k] [IsAlgClosed k] {X U W : Variety k} {π : X.S ⟶ U.S}
variable {K Δ L : Divisor X}

set_option maxHeartbeats 1600000 in
theorem extractFromFibrePlaceWithData {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (h : ReducedSetting π K Δ L) (R : Quotient π L)
    (a : Modification W X) (hw : IsNormal W.S) (E : Prime W)
    (hE : Exceptional a E) (hc : a.f E.val ∈ R.I.support)
    {Θ N : Divisor X} (hΘ : RationalDiv Θ)
    (hplace : OnlyPlace K Θ ⟨W,hw,a,E⟩) (m : ℕ)
    (hlin : QLin (K+Θ) ((m+1) • L))
    {J : Divisor W} (hJ : Ample (a.f ≫ π) J) (hJE : J E = 0)
    (hN : PushesTo a J N) (hNΘ : N ≤ Θ) : ∃ A : LocalStart R, Patch.CompatiblePlace A K Θ := by
  obtain ⟨_,hπ,hfac,hklt,_,hL,hnef,_⟩ := h
  have hx := hklt.1.1
  have hk0 : Klt K 0 :=
    kltLe ⟨hx,hklt.1.2.1,realCartierOfFactorial hfac (K+0)⟩ hklt.2.2 hklt.2.1
  obtain ⟨A⟩ := extract hp hd hfac hplace hk0
  obtain ⟨K',⟨hK',hKp⟩,_⟩ := canonicalLift A.a hx A.normal K hklt.1.2.1
  have hQΘ := Session5.qcOfRat hfac (Session5.ratAdd (Session5.ratOfCanonical hklt.1.2.1) hΘ)
  obtain ⟨D,hD,_,_⟩ := pullbackExists hx A.normal A.a (K+Θ) hplace.1.2.1.2.2
  let G := D-K'
  have hG : PullsTo A.a (K+Θ) (K'+G) := by
    rw [show K'+G = D by dsimp [G]; abel]
    exact hD
  obtain ⟨hxc,hG1,hplt,hGlt,hGp⟩ := A.restore hplace hK' hKp hG
  have hS (F : Prime A.Y) : Exceptional A.a F ↔ F = A.S := by
    refine ⟨A.unique F,?_⟩
    rintro rfl
    change Order.coheight (A.a.f A.S.val) ≠ 1
    rw [hxc]
    exact hE
  have hrD := Session5.ratOfQC (qCartierOfPull A.a hx A.normal hQΘ hD)
  have hrG : RationalDiv G := by
    intro P
    obtain ⟨x,hx⟩ := hrD P
    obtain ⟨y,hy⟩ := Session5.ratOfCanonical hK' P
    exact ⟨x-y,by rw [Rat.cast_sub]; simp only [G,Finsupp.sub_apply,hx,hy]⟩
  have hbig := bigExtractedBoundary hx hπ.1 a hw E A hJ hJE hN hNΘ hGp hG1
  obtain ⟨M,hM⟩ := pullsReal A.a hx hnef.1
  have hM' : PullsTo A.a ((m+1) • L) ((m+1) • M) := by
    simpa only [Nat.cast_smul_eq_nsmul ℝ]
      using pullsSmul A.a hM ((m+1 : ℕ) : ℝ)
  have hzero : QLin ((K+Θ) - (m+1) • L) 0 := by
    obtain ⟨n,hn,t,ht⟩ := hlin
    exact ⟨n,hn,t,by simpa only [smul_sub,smul_zero,sub_zero] using ht⟩
  have hlin' : QLin (K'+G) ((m+1) • M) := by
    obtain ⟨n,hn,t,ht⟩ := qLinZeroAfterPull A.a hx (pullsSub A.a hG hM') hzero
    exact ⟨n,hn,t,by simpa only [smul_sub,smul_zero,sub_zero] using ht⟩
  obtain ⟨Q⟩ := localQuotientData R hx
  obtain ⟨A₀,hA₀⟩ := localizeExtractedPlaceWithData R Q A.a A.normal A.qfact A.S hS (hxc.symm ▸ hc)
    hplt hG1 hGlt hrG hbig hM (m+1) hlin'
  exact ⟨A₀,hA₀ K Θ hKp hG⟩

theorem extractFromFibrePlace {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (h : ReducedSetting π K Δ L) (R : Quotient π L)
    (a : Modification W X) (hw : IsNormal W.S) (E : Prime W)
    (hE : Exceptional a E) (hc : a.f E.val ∈ R.I.support)
    {Θ N : Divisor X} (hΘ : RationalDiv Θ)
    (hplace : OnlyPlace K Θ ⟨W,hw,a,E⟩) (m : ℕ)
    (hlin : QLin (K+Θ) ((m+1) • L))
    {J : Divisor W} (hJ : Ample (a.f ≫ π) J) (hJE : J E = 0)
    (hN : PushesTo a J N) (hNΘ : N ≤ Θ) : Nonempty (LocalStart R) := by
  obtain ⟨A,_⟩ := extractFromFibrePlaceWithData hp hd h R a hw E hE hc hΘ hplace m hlin hJ hJE hN hNΘ
  exact ⟨A⟩

theorem extractPlaceWithData {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (h : ReducedSetting π K Δ L) (R : Quotient π L)
    (hy : 2 ≤ topologicalKrullDim R.Y.S) :
    ∃ (A : LocalStart R) (Θ : Divisor X) (v : Place X) (m : ℕ),
      Patch.CompatiblePlace A K Θ ∧ OnlyPlace K Θ v ∧ v.center ∈ R.I.support ∧
      QLin (K+Θ) ((m+1) • L) := by
  obtain ⟨Y⟩ := uniqueMinimum hp hd h R hy
  obtain ⟨hw,m,Θ,J,N,_,hΘ,hsole,hE,hc,hlin,hJ,hJE,hN,hNΘ⟩ :=
    Session4.fibrePlaceWithAmple hp h R hy Y
  obtain ⟨A,hA⟩ := extractFromFibrePlaceWithData hp hd h R Y.a hw Y.E hE hc hΘ hsole m hlin hJ hJE hN hNΘ
  exact ⟨A,Θ,⟨Y.W,hw,Y.a,Y.E⟩,m,hA,hsole,hc,hlin⟩

-- @supports bpf:replace
-- @proof bpf:extractPlace | 10082 | research
/-- After shrinking the proper open and trivializing the weight there,
the sole lc place can be extracted on a factorial model. Lowering its
coefficient gives a klt adjoint with big boundary. -/
theorem extractPlace [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (h : ReducedSetting π K Δ L) (R : Quotient π L)
    (hy : 2 ≤ topologicalKrullDim R.Y.S) : Nonempty (LocalStart R) := by
  obtain ⟨Y⟩ := uniqueMinimum hp hd h R hy
  obtain ⟨hw,m,Θ,J,N,_,hΘ,hsole,hE,hc,hlin,hJ,hJE,hN,hNΘ⟩ :=
    Session4.fibrePlaceWithAmple hp h R hy Y
  exact extractFromFibrePlace hp hd h R Y.a hw Y.E hE hc hΘ hsole m hlin hJ hJE hN hNΘ

end BCHM.BPF
end
