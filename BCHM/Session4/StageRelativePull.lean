module

public import BCHM.Session1.SystemsTwists

public import BCHM.Session4.ExPullback
public import BCHM.Session4.StageEquivalence
public import BCHM.Session5.Principal
public import BCHM.Session5.Twists
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4
variable {k : Type u} [Field k] {W X U : Variety k} {π : X.S ⟶ U.S}
variable {A B : Divisor X} {A' B' : Divisor W}

/-- Relative rational equivalence yields an equality with real weights
on the same base twists. -/
theorem realOfQRel (h : QRel π A B) : RelLinEq π A B := by
  obtain ⟨m,T,hm,hT,f,hf⟩ := h
  have hm' : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let D := m • A - (m • B + T)
  have hD : BaseTwist π D := Session5.principalTwist hf π
  refine ⟨1,fun _ => (m:ℝ)⁻¹,fun _ => D+T,fun _ => Bounded.twistAdd hD hT,?_⟩
  rw [Fin.sum_univ_one,show D+T = (m:ℝ) • (A-B) by
    dsimp [D]; simp only [Nat.cast_smul_eq_nsmul ℝ,smul_sub]; abel,smul_smul,inv_mul_cancel₀ hm',one_smul]

theorem pullRelative (a : Modification W X) (hx : IsNormal X.S) (hw : IsNormal W.S)
    (hA : RCartier A) (hB : RCartier B) (hp : PullsTo a A A') (hq : PullsTo a B B')
    (h : RelLinEq π A B) : RelLinEq (a.f ≫ π) A' B' := by
  obtain ⟨n,c,T,hT,he⟩ := h
  choose S hS hSp using fun i => Session5.upTwist a hx hw (hT i)
  refine ⟨n,c,S,hS,?_⟩
  have hsum := Session5.sumPull Finset.univ c hSp
  rw [← he] at hsum
  exact samePullback a hx hw (realSub hA hB) (pullsSub a hp hq) hsum

theorem nefOfEquivalent [IsAlgClosed k] (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    {A D : Divisor X} (hA : Nef π A) (hD : RCartier D) (he : RelLinEq π A D) :
    Nef π D := by
  apply (nefCurveCriterion π hπ hx D hD).mpr
  intro C hC
  rw [← degree_eq hx hA.1 hD (numericalOfLinear π hπ hx A D he) hC]
  exact (nefCurveCriterion π hπ hx A hA.1).mp hA C hC

end BCHM.BPF
end
