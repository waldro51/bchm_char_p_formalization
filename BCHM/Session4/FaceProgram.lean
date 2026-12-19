module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.DirFace
public import BCHM.Session4.StageFaceMori
public import BCHM.Session4.FaceStart
public import BCHM.Session4.FaceReverse
public import BCHM.Session4.ExDimension
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {U : Variety k}
  {p : ℕ} [InductionBound.{u} p] [CharP k p]

/-- A step preserves the dimension bound by the two proper birational maps. -/
theorem range {S T : FaceModel U} {t : ℝ} (w : FaceStep S T t)
    (hd : InScope p S.s.X) : InScope p T.s.X :=
  ⟨hd.1,by rw [dimensionOfModification w.g,← dimensionOfModification w.f]; exact hd.2⟩

/-- Retain the data of each stage, including the upper wall parameter. -/
structure State (p : ℕ) [InductionBound.{u} p] (U : Variety k) where
  S : FaceModel U
  upper : ℝ
  pos : 0 < upper
  dim : InScope p S.s.X
  upperNef : NefOnZero S.s.π S.M (S.s.D+upper • S.s.C)

/-- A rank-one Mori contraction over the ground base, with rational
descent of the weight, is an endpoint. -/
def Mori (S : FaceModel U) : Prop :=
  ∃ (Z : Variety k) (g : S.s.X.S ⟶ Z.S) (q : Z.S ⟶ U.S) (P : Divisor Z),
    Contraction g ∧ ProjectiveOver q ∧ g ≫ q = S.s.π ∧ RankOne g ∧
    topologicalKrullDim Z.S < topologicalKrullDim S.s.X.S ∧
    Ample g (-S.s.D) ∧ QCartier P ∧ QPull g S.M P

theorem moriEnd (hp : p.Prime) {S : FaceModel U} (h : Mori S) :
    SemiampleQ S.s.π S.M := by
  obtain ⟨Z,g,q,P,hc,hq,he,hr,hd,ha,hP,hg⟩ := h
  exact (faceMori hp S g q hc hq he hr hd ha P hP hg).2

/-- Reduction to the geometric construction at a single negative threshold.
The invariant may contain a comparison with the original marked model. -/
theorem finiteProgram (hp : p.Prime) (I : State p U → Prop)
    (R : State p U) (hI : I R) (ha : Ample R.S.s.π R.S.s.C)
    (hc : ∃ δ : ℝ, 0 < δ ∧ δ • R.S.s.C ≤ Fraction R.S.s.B)
    (hdlt : ∀ t : ℝ, 0 ≤ t → t ≤ R.upper → Dlt R.S.s.K (R.S.s.B+t • R.S.s.C))
    (endNef : ∀ A, I A → NefOnZero A.S.s.π A.S.M A.S.s.D → SemiampleQ A.S.s.π A.S.M)
    (step : ∀ A, I A → ∀ (t : ℚ) (C : Curve A.S.s.X), 0 < t → (t : ℝ) ≤ A.upper →
      Ray A.S.s.π C → degree C A.S.M = 0 → degree C A.S.s.D < 0 →
      degree C (A.S.s.D + (t : ℝ) • A.S.s.C) = 0 →
      NefOnZero A.S.s.π A.S.M (A.S.s.D + (t : ℝ) • A.S.s.C) →
      Mori A.S ∨ ∃ B, I B ∧ B.upper = (t : ℝ) ∧ Nonempty (FaceStep A.S B.S t)) :
    SemiampleQ R.S.s.π R.S.M := by
  by_contra hbad
  let Bad := {A : State p U // I A ∧ ¬ SemiampleQ A.S.s.π A.S.M}
  have next (A : Bad) : ∃ B : Bad, B.val.upper ≤ A.val.upper ∧
      Nonempty (FaceStep A.val.S B.val.S B.val.upper) := by
    have hn := mt (endNef A.val A.property.1) A.property.2
    obtain ⟨t,C,ht,hle,hr,hz,hneg,hw,hf⟩ := faceThreshold hp A.val.S A.val.dim _
      A.val.pos A.val.upperNef hn
    rcases step A.val A.property.1 t C ht hle hr hz hneg hw hf with hm|⟨B,hB,he,⟨w⟩⟩
    · exact (A.property.2 (moriEnd hp hm)).elim
    have hb := mt w.semiIff.mpr A.property.2
    refine ⟨⟨B,hB,hb⟩,he.le.trans hle,?_⟩
    change Nonempty (FaceStep A.val.S B.S B.upper)
    rw [he]
    exact ⟨w⟩
  choose F le wall using next
  let seq : ℕ → Bad := Nat.rec ⟨R,hI,hbad⟩ (fun _ A => F A)
  exact faceTermination hp (fun i => (seq i).val.S) R.dim
    (fun i => (seq (i+1)).val.upper)
    (antitone_nat_of_succ_le (fun i => le (seq (i+1))))
    (fun i => (seq (i+1)).val.pos) ha hc
    (hdlt _ (seq 1).val.pos.le (le (seq 0))) (fun i => (wall (seq i)).some)

end BCHM.BPF.Face
end
