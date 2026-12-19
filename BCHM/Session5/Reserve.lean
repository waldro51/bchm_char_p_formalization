module

public import BCHM.Types.Nonvanishing
public import BCHM.Session5.Box
public import BCHM.Session5.BigEffective
public import BCHM.Session5.MovContractions
public import BCHM.Session5.DimCurve
import BCHM.Session5.DropProjective
import BCHM.Session1.ProjectiveAmple
import BCHM.Session1.BBVeryAmple
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! A boundary reserve on a variety admitting a very ample system
in the sense of NV.VeryAmple. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

theorem reserveBoundary [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hπ : ProjectiveOver π) (hx : QFactorial X) (K B A : Divisor X)
    (hk : KltPair K B) (hb : Big π B) (ha : 0 ≤ A) :
    ∃ (G : Divisor X) (η : ℝ), KltPair K G ∧ RelLinEq π (K+G) (K+B) ∧
      0 < η ∧ (3*η) • A ≤ G ∧ Big π (G - (3*η) • A) := by
  obtain ⟨D,hD,hle⟩ := hb
  obtain ⟨ε,hε,hopen⟩ := ampleOpen π hπ hk.1.1 D A hD (realCartierOfFactorial hx A)
  obtain ⟨δ,hδ,hδε⟩ := exists_between hε
  have hb' : Big π (B - δ • A) := by
    refine ⟨D - δ • A,?_,sub_le_sub hle le_rfl⟩
    simpa only [neg_smul,← sub_eq_add_neg] using hopen (-δ) (by
      rw [abs_neg,abs_of_pos hδ]
      exact hδε)
  obtain ⟨E,hE,he⟩ := Session5.bigEffective hk.1.1 hb'
  let F := E + δ • A
  have hf : 0 ≤ F := add_nonneg hE (smul_nonneg hδ.le ha)
  obtain ⟨s,hs,hs'⟩ := kltSmallAddition hp K B F hk (realCartierOfFactorial hx _) hf
  obtain ⟨t,ht,hlt⟩ := exists_between (lt_min hs one_pos)
  have ht1 := (lt_min_iff.mp hlt).2
  have hpos := sub_pos.mpr ht1
  let G := (1-t) • B + t • F
  have hG : KltPair K G := by
    refine Session5.kltDown hx (hs' t ht.le (lt_min_iff.mp hlt).1.le)
      (add_nonneg (smul_nonneg hpos.le hk.2.1) (smul_nonneg ht.le hf)) ?_
    exact add_le_add (by simpa using
      smul_le_smul_of_nonneg_right (sub_le_self (1:ℝ) ht.le) hk.2.1) le_rfl
  have hlin : RelLinEq π F B := by
    unfold F
    exact he.symm.congrDiff (by abel)
  have hkg : RelLinEq π (K+G) (K+B) := by
    refine (hlin.smul t).congrDiff ?_
    unfold G
    rw [sub_smul,one_smul]
    abel
  refine ⟨G,t*δ/3,hG,hkg,by positivity,?_⟩
  rw [show 3*(t*δ/3) = t*δ by ring]
  have heq : G - (t*δ) • A = (1-t) • B + t • E := by
    unfold G F
    rw [smul_add,smul_smul,← add_assoc,add_sub_cancel_right]
  refine ⟨sub_nonneg.mp ?_,_,Session5.scaleAmple hD hpos,?_⟩
  · rw [heq]
    exact add_nonneg (smul_nonneg hpos.le hk.2.1) (smul_nonneg ht.le hE)
  rw [heq]
  exact (smul_le_smul_of_nonneg_left hle hpos.le).trans
    (le_add_of_nonneg_right (smul_nonneg ht.le hE))

private theorem idRestriction (A : Divisor X) (ha : RCartier A) :
    Restricts (𝟙 X.S) A A := by
  obtain ⟨n,c,D,hD,rfl⟩ := ha
  exact ⟨n,c,D,D,fun i => Dimension.CurveTheory.identityRestriction _ (hD i),rfl,rfl⟩

theorem identityProblemWithReserve [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hπ : ProjectiveOver π) (hx : QFactorial X) (K B : Divisor X)
    (hk : KltPair K B) (hb : Big π B) (hd : PseudoEffective π (K+B))
    (A : Divisor X) (ha : VeryAmple A) (he : 0 ≤ A) :
    ∃ P : LimitProblem π π, P.f = 𝟙 X.S ∧ RelLinEq π (P.K+P.B) (K+B) := by
  obtain ⟨G,η,hG,hlin,hη,hle,hb'⟩ := reserveBoundary hp hπ hx K B A hk hb he
  obtain ⟨D,hD,hd'⟩ := hb'
  have hbig : Big π G := ⟨D,hD,hd'.trans
    (sub_le_self _ (smul_nonneg (by positivity) he))⟩
  exact ⟨⟨𝟙 _,contractionOfModification (Modification.identity X) hk.1.1,Category.id_comp _,
    hπ,hk.1.1,hx,K,G,hG,hbig,K+B,hd,K+B,idRestriction _ hd.1,hlin,A,ha,he,A,
    idRestriction _ (realCartier ha.1),he,η,hη,hle,D,hD,hd'⟩,rfl,hlin⟩

theorem identityProblemProjective [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hπ : ProjectiveOver π) (hx : QFactorial X) (K B : Divisor X)
    (hk : KltPair K B) (hb : Big π B) (hd : PseudoEffective π (K+B))
    (hproj : IsHProjective X.toSpec) :
    ∃ P : LimitProblem π π, P.f = 𝟙 X.S ∧ RelLinEq π (P.K+P.B) (K+B) := by
  let S := Dimension.CurveTheory.point k
  have ht : ProjectiveOver (U := S) X.toSpec := ⟨hproj,Category.comp_id _⟩
  obtain ⟨D,hD,he⟩ := effectiveAmple hk.1.1 ht
  have hu : IsIso S.toSpec := inferInstanceAs (IsIso (𝟙 _))
  obtain ⟨n,_,ha⟩ := BB.veryAmplePower hk.1.1 hproj (BB.affinePower hu hD)
  exact identityProblemWithReserve hp hπ hx K B hk hb hd _ ha (nsmul_nonneg he n)

/-- The global very ample system in a limit problem forces the total
space to be projective over the ground field. -/
theorem identityProblemIff [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (_hr : InRange p X)
    (hπ : ProjectiveOver π) (hx : QFactorial X) (K B : Divisor X)
    (hk : KltPair K B) (hb : Big π B) (hd : PseudoEffective π (K+B)) :
    (∃ P : LimitProblem π π, P.f = 𝟙 X.S ∧ RelLinEq π (P.K+P.B) (K+B)) ↔
      IsHProjective X.toSpec := by
  constructor
  · rintro ⟨P,_,_⟩
    exact P.totalProjective
  · exact identityProblemProjective hp hπ hx K B hk hb hd

end BCHM.NV
end
