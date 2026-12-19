module

public import BCHM.Session2.WallPuncture
import BCHM.Session2.ResolutionPencilTransfer
import BCHM.Session2.ResolutionPencilDlt
import BCHM.Session2.ResolutionLocalDlt
import BCHM.Session2.Subboundary
import BCHM.Session3.LocalFlips
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session4.ExDltComparison
import BCHM.Session4.DirRestart
import BCHM.Session4.Lines
import BCHM.Session5.AmpleSums
import BCHM.Session5.Relative
public import BCHM.Session3.FlipOpen
import BCHM.Session3.OpenModel
import Mathlib.Tactic.Abel
import BCHM.Session5.MovContractions
public import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The small ample model on the open complementary to the second
component. The trace of the old adjoint is a positive multiple of the new
polarization, so the dlt condition persists. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
open Session1 Session3 Session4 PencilReturn
variable {k : Type u} [Field k] {X W Y Z : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {U : Puncture D}

structure SmallModel (U : Puncture D) where
  V : Variety k
  j : V.S ⟶ W.S
  hj : IsOpenImmersion j
  base : j ≫ W.toSpec = V.toSpec
  range : Set.range j = (U.O : Set W.S)
  normalV : IsNormal V.S
  affine : IsAffine V.S
  Z : Variety k
  a : Modification Z V
  normal : IsNormal Z.S
  small : Small a
  F : Prime Z
  floor : D.f.f D.S.val = j (a.f F.val)
  ample : Ample a.f F.divisor

theorem model [IsAlgClosed k] (U : Puncture D) (off : OffSecond D) :
    Nonempty (SmallModel U) := by
  have h' : (U.O : Set W.S).Nonempty := ⟨_,U.contains _ D.distinct⟩
  let V := Open.openPart W U.O h'
  let j : V.S ⟶ W.S := U.O.ι
  have hv : IsNormal V.S := Open.normalOpenPart W D.contr.2.1 _
  have : IsAffine V.S := U.affine
  have hr : Set.range j = (U.O : Set W.S) := U.O.range_ι
  obtain ⟨Y,a,M,hy,hs,hA,_,hc⟩ := affineModel D.f D.contr.2.1 D.small D.S.divisor
    (primeIntegral _) off j hv (hr.le.trans U.off)
  obtain ⟨x,hx⟩ : D.f.f D.S.val ∈ Set.range j := by rw [hr];exact U.contains _ D.distinct
  let P : Prime V := ⟨x,by rw [← coheight_eq_of_isOpenImmersion j,hx];exact D.small D.S⟩
  obtain ⟨Q,hQ⟩ := (a.primeOver hv P).exists
  have hm : M = Q.divisor := by
    ext L
    obtain ⟨R,hR⟩ := (D.f.primeOver D.contr.2.1 (Open.prime j ⟨_,hs L⟩)).exists
    change D.f.f R.val = j (a.f L.val) at hR
    rw [← hc R L hR]
    have he : D.S = R ↔ Q = L := by
      constructor
      · rintro rfl
        exact (a.primeOver hv P).unique hQ (j.isOpenEmbedding.injective (hR.symm.trans hx.symm))
      rintro rfl
      exact (D.f.primeOver D.contr.2.1 ⟨_,D.small D.S⟩).unique rfl
        (by rw [hR,hQ];exact hx)
    simp only [Prime.divisor,Finsupp.single_apply,he]
  exact ⟨⟨V,j,inferInstance,rfl,hr,hv,inferInstance,Y,a,hy,hs,Q,
    by rw [hQ];exact hx.symm,hm ▸ hA⟩⟩

namespace SmallModel
variable (R : SmallModel U)
attribute [local instance] hj affine

def field : X.F ≃+* R.Z.F := by
  have := Open.dominant R.j
  exact D.f.pull.symm.trans ((functionFieldEquiv_openImmersion R.j).trans R.a.pull)

def Match (A : Divisor X) (M : Divisor R.Z) : Prop :=
  ∀ (P : Prime X) (Q : Prime R.Z), D.f.f P.val = R.j (R.a.f Q.val) → A P = M Q

theorem ord_eq (P : Prime X) (Q : Prime R.Z) (he : D.f.f P.val = R.j (R.a.f Q.val))
    (s : X.F) : ord Q (R.field s) = ord P s := by
  have := Open.dominant R.j
  let V : Prime R.V := ⟨_,R.small Q⟩
  let L := Open.prime R.j V
  change ord Q (R.a.pull (dominantFunctionFieldMap R.j (D.f.pull.symm s))) = _
  rw [R.a.ord_pull R.normalV R.normal Q V rfl,← D.f.pull.apply_symm_apply s,
    D.f.ord_pull D.contr.2.1 D.dlt.1.2.1.1 P L he,D.f.pull.symm_apply_apply]
  exact ord_dominantFunctionFieldMap_of_isOpenImmersion R.j (D.f.pull.symm s) V.val

theorem tracePrincipal {A : Divisor X} {M : Divisor R.Z} (hm : R.Match A M)
    (h : QPrincipal A) : QPrincipal M := by
  obtain ⟨n,s,hn,hs⟩ := h
  refine ⟨n,R.field s,hn,(map_ne_zero _).mpr hs.1,fun Q => ?_⟩
  obtain ⟨P,hP⟩ := (D.f.primeOver D.contr.2.1 (Open.prime R.j ⟨_,R.small Q⟩)).exists
  rw [R.ord_eq P Q hP,← hs.2,Finsupp.nsmul_apply,Finsupp.nsmul_apply,hm P Q hP]

theorem matchedFloor : R.Match D.S.divisor R.F.divisor := by
  intro P Q he
  have h : D.S = P ↔ R.F = Q := by
    constructor
    · rintro rfl
      exact (R.a.primeOver R.normalV ⟨_,R.small R.F⟩).unique rfl
        (R.j.isOpenEmbedding.injective (he.symm.trans R.floor))
    rintro rfl
    exact (D.f.primeOver D.contr.2.1 ⟨_,D.small D.S⟩).unique rfl (he.trans R.floor.symm)
  simp only [Prime.divisor,Finsupp.single_apply,h]

theorem matched (A : Divisor X) : ∃ G, R.Match A G := by
  obtain ⟨H,hH,_⟩ := pushforwardUnique D.f D.contr.2.1 D.dlt.1.2.1.1 A
  let c (Q : Prime R.Z) : Prime R.V := ⟨_,R.small Q⟩
  have hi : Function.Injective c := fun Q Q' he =>
    (R.a.primeOver R.normalV (c Q')).unique (congrArg Subtype.val he) rfl
  exact ⟨(Open.divisor R.j H).comapDomain c hi.injOn,
    fun P Q e => hH (Open.prime R.j (c Q)) P e⟩

theorem matchedCanonical [IsAlgClosed k] : ∃ L, IsCanonical L ∧ R.Match D.K L := by
  obtain ⟨G,hG,_⟩ := pushforwardUnique D.f D.contr.2.1 D.dlt.1.2.1.1 D.K
  obtain ⟨L,⟨hL,hL'⟩,_⟩ := canonicalLift R.a R.normalV R.normal (Open.divisor R.j G)
    (Open.canonical R.j R.base (canonicalPush D.f D.dlt.1.2.1.1 D.contr.2.1 D.dlt.1.2.1.2.1 hG))
  exact ⟨L,hL,fun P Q e => (hG (Open.prime R.j ⟨_,R.small Q⟩) P e).trans
    (hL' ⟨_,R.small Q⟩ Q rfl).symm⟩

theorem boundary [IsAlgClosed k] : ∃ L G, Dlt L G ∧ G R.F = 1 := by
  let Θ := D.S.divisor + D.A.divisor + D.B
  have h : Dlt D.K Θ := D.dlt
  obtain ⟨L,hL,hK⟩ := R.matchedCanonical
  obtain ⟨G,hG⟩ := R.matched Θ
  have hk : (0 : ℝ) < (D.κ : ℝ) := by exact_mod_cast D.pos
  have ho : QPrincipal (D.K + Θ - (D.κ:ℝ) • D.S.divisor) := by
    simpa only [Θ,add_assoc] using D.adjoint
  have hneg : Ample D.f.f (-(D.K+Θ)) := by
    apply ampleOfRelation D.f D.dlt.1.2.1.1 D.negative hk
    have h' := (qpRel ho D.f.f).symm
    apply h'.congrDiff
    rw [smul_neg]
    abel
  have hpos : Ample R.a.f (L+G) := by
    apply ampleOfRelation R.a R.normal R.ample hk
    have hq : QPrincipal (L + G - (D.κ:ℝ) • R.F.divisor) := by
      refine R.tracePrincipal ?_ ho
      intro P Q he
      simp only [Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,hK _ _ he,
        hG _ _ he,R.matchedFloor _ _ he]
    exact (qpRel hq R.a.f).congrDiff (by simp)
  obtain ⟨Y,b,i,hi,hb',hy,he,hr⟩ := Glue.base_open D.f D.dlt.1.2.1.1 R.j R.base
  have h' := CrossingLocal.dlt_on_open i hb' hy h
  refine ⟨L,G,dltOfSmall b R.a R.normalV hy R.normal
    (Glue.small D.f b i R.j he D.small) R.small (Open.factorial i D.factorial)
    h' hL ?_ ?_ ?_ hpos,?_⟩
  · intro P Q h
    apply hK (Open.prime i P) Q
    change (i ≫ D.f.f) P.val = _
    rw [he,Scheme.Hom.comp_apply,h]
  · intro P Q h
    apply hG (Open.prime i P) Q
    change (i ≫ D.f.f) P.val = _
    rw [he,Scheme.Hom.comp_apply,h]
  · rw [show -(Open.divisor i D.K + Open.divisor i Θ) = Open.divisor i (-(D.K+Θ)) by ext; rfl]
    exact Open.ample i R.j he hr hneg
  rw [← hG _ _ R.floor]
  simp [Θ,Prime.divisor,D.distinct.symm,D.floor.2.1]

end SmallModel
end BCHM.Comparison.WallChart
end
