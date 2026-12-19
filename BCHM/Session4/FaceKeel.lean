module

public import BCHM.Session4.FacePull
public import BCHM.Session4.FaceFactor
public import BCHM.Session4.FaceDivisor
public import BCHM.Session4.FaceSupport
public import BCHM.Session4.KeelOpen
import BCHM.Session5.Principal
import BCHM.Session5.Relative
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U Z : Variety k}
  {π : X.S ⟶ U.S} {f : X.S ⟶ Y.S} {q : Y.S ⟶ U.S}
  {K Δ M C : Divisor X} {P : Divisor Y} {p : ℕ} [CharP k p]

private theorem relativeOfLinear {A B : Divisor X} (π : X.S ⟶ U.S)
    (h : QLin A B) : RelLinEq π A B := by
  obtain ⟨m,hm,t,ht⟩ := h
  have hl := (RelLinEq.ofTwist (Session5.principalTwist ht π)).smul (m : ℝ)⁻¹
  rw [smul_zero,← smul_sub,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')] at hl
  exact hl.congrDiff (by rw [sub_zero])

private theorem adjustRemainder {c : ℕ} {r : X.S ⟶ Z.S} {v : Z.S ⟶ U.S}
    {B H : Divisor Z} (hx : IsNormal X.S) (hc : Contraction r)
    (he : r ≫ v = π) (hr : QRel π (K+Δ) (M-C)) (hC : 0 ≤ C)
    (hM : QPull r M B) (hD : QPull r (K+Δ+c • M) H) :
    ∃ E : Divisor Z, QCartier E ∧ 0 ≤ E ∧ support C = r ⁻¹' support E ∧
      RelLinEq v E ((c+1) • B - H) := by
  have hpull := (hM.multiple (c+1)).difference hD
  have ht : QRel (r ≫ v) C ((c+1) • M - (K+Δ+c • M)) := by
    rw [he,qRelIffTwist,show C - ((c+1) • M - (K+Δ+c • M)) = K+Δ-(M-C) by
      rw [succ_nsmul]; abel]
    exact qRelIffTwist.mp hr
  obtain ⟨Q,_,hq,hpull'⟩ := twistQuotient hc hpull ht
  obtain ⟨E,hE,hE',hlin,hs⟩ := effectiveImage hc hx hC hpull'
  exact ⟨E,hE,hE',hs,(relativeOfLinear v hlin).trans hq⟩

private theorem weightOnTarget {c : ℕ} {j : Z.S ⟶ Y.S} {r : X.S ⟶ Z.S}
    {B H : Divisor Z} (hp : p.Prime) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hπ : ProjectiveOver π) (hc : Contraction r) (hj : ProjectiveOver j) (hsur : Function.Surjective j)
    (hq : ProjectiveOver q) (he : r ≫ j ≫ q = π)
    (hn : Nef π M) (hr : QRel π (K+Δ) (M-C)) (hC : 0 ≤ C)
    (hs : SemiOn π M (support C)) (ha : Ample q P) (hjH : QPull j H P)
    (hb : QCartier B) (hB : Ample j B) (hm : QPull r M B)
    (hd : QPull r (K+Δ+c • M) H) : SemiampleQ (j ≫ q) B := by
  have hz := hc.2.1
  have hv : ProjectiveOver (j ≫ q) :=
    ⟨IsProjectiveMorphism.comp hj.1 hq.1,by rw [Category.assoc,hq.2,hj.2]⟩
  have hnef := NV.MovingPlace.reflectsNef hπ hx hv hz hc.1 hc.2.2.1 he
    (realOfQ hb) hm.asReal hn
  have ha' := NV.MovingPlace.ampleAfterBase hv hz hq hy hj hsur rfl ha hjH.asReal hB hnef
  obtain ⟨E,hE,hpos,hsupp,hlin⟩ := adjustRemainder hx hc he hr hC hm hd
  have hsB := semiOnDescends hp hx hv r hc he hm _ _ (isClosedDivisorSupport E) hsupp.ge hs
  have hk := (hm.multiple (c+2)).exact
  obtain ⟨m,hpos',hres⟩ := hk
  have hkQ : QCartier ((c+2) • B) := ⟨m,hpos',hres.1⟩
  have hkn : Nef (j ≫ q) ((c+2) • B) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    refine (nefCurveCriterion _ hv hz _ (realSmul hnef.1 _)).mpr fun T ht => ?_
    rw [degree_smul hz T hnef.1]
    exact mul_nonneg (Nat.cast_nonneg _) ((nefCurveCriterion _ hv hz _ hnef.1).mp hnef T ht)
  have hA : Ample (j ≫ q) ((c+2) • B - E) := by
    refine ampleOfRealEquivalent hz hv (realSub hkn.1 (realOfQ hE)) ha' (hlin.symm.congrDiff ?_)
    rw [show (c+2) • B = (c+1) • B + B from succ_nsmul B (c+1)]
    abel
  obtain ⟨l,hl,hl'⟩ := relativeKeel hp hz hv hkQ hkn hE hpos hA (hsB.multiple hz (c+2))
  exact ⟨l*(c+2),Nat.mul_pos hl (by omega),by rwa [mul_smul]⟩

/-- The first polarization and the second weight add to an ample class.
Use the integral multiple c + 2 to avoid introducing another denominator. -/
theorem keelEndpoint (hp : p.Prime) (h : FaceConditions π K Δ M C) (c : ℕ)
    (hs : Stein π (K+Δ+c • M) f) (hm : SemiampleQ f M) : SemiampleQ π M := by
  obtain ⟨hπ,hpair,_,_,hmQ,hn,_,hC,he,hr,hgen⟩ := h
  rw [← he] at hgen
  have hx := hpair.1.2.1.1
  obtain ⟨hf,q,P,hq,heq,_,ha,hpull⟩ := hs
  obtain ⟨Z,r,hstein⟩ := steinOfSemi hx hf.1 hmQ hm
  obtain ⟨hc,j,B,hj,hej,hB,hB',hm'⟩ := hstein
  obtain ⟨H,hjH,hrH⟩ := QPull.intermediate hf.2.1 hej hpull
  have he' : r ≫ j ≫ q = π := by rw [← Category.assoc,hej,heq]
  have hj' : Function.Surjective j := by
    intro y
    obtain ⟨x,hx⟩ := hf.2.2.1 y
    exact ⟨r x,by rw [← Scheme.Hom.comp_apply,hej,hx]⟩
  have ht := weightOnTarget hp hx hf.2.1 hπ hc hj hj' hq he' hn hr hC hgen ha hjH hB hB' hm' hrH
  rw [← he']
  exact hm'.pullSemi hc hx ht

end BCHM.BPF.Face
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {X Y U : Variety k}
    {π : X.S ⟶ U.S} {K Δ : Divisor X}

-- @supports bpf:face
-- @proof bpf:faceKeel | 9621 | hard
/-- After the two Stein contractions, the effective remainder descends by
its canonical section. The relative Keel argument then gives semiampleness
on the original nef endpoint. -/
theorem faceKeel [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (M C : Divisor X) (h : FaceConditions π K Δ M C) (c : ℕ) (f : X.S ⟶ Y.S)
    (hs : Stein π (K+Δ+c • M) f) (hm : SemiampleQ f M) : SemiampleQ π M := by
  exact Face.keelEndpoint hp h c hs hm

end BCHM.BPF
end
