module

public import BCHM.BasePointFreeStages
public import BCHM.Session4.DirFrame
public import BCHM.Session4.ExFloorWall
public import BCHM.Session4.Lengths
import BCHM.Session4.ExPullback
import BCHM.Session5.MovNef

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 Session4 Scaling
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z U : Variety k}

/-- Lift the pushforward of the test class to the old model. This compares
the whole closed face, including classes which are limits of curves. -/
theorem transfer {π : X.S ⟶ U.S} {ρ : Y.S ⟶ U.S} {q : Z.S ⟶ U.S}
    (f : Modification X Z) (g : Modification Y Z)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hz : IsNormal Z.S)
    (hq : ProjectiveOver q) (hl : f.f ≫ q = π) (hr : g.f ≫ q = ρ)
    {D M : Divisor X} {D' M' : Divisor Y} {H P : Divisor Z}
    (hD : Restricts f.f H D) (hD' : Restricts g.f H D')
    (hM : Restricts f.f P M) (hM' : Restricts g.f P M')
    (hn : NefOnZero π M D) : NefOnZero ρ M' D' := by
  intro β hb he
  rw [← hr] at hb
  obtain ⟨α,hα,hp⟩ := push_exists hz hy g.projective hb
  have hc : α ∈ ConeOn q (Set.range f.f) := by
    rw [Set.range_eq_univ.mpr (Resolution.surjective f)]
    exact hα
  obtain ⟨γ,hγ,hg⟩ := pushClosedCone hz hx q hq f.f f.projective α hc
  rw [hl] at hγ
  rw [hp H _ hD',← hg H _ hD]
  apply hn γ hγ
  rwa [hg P _ hM,← hp P _ hM']

/-- Clear the frame of a rational numerical descent once and for all.
The weight on the base then pulls back as an actual divisor. -/
theorem normalizeWeight (f : Modification X Z) {M : Divisor X} (hm : QCartier M)
    (h : BCHM.Descent f.f M) : ∃ P, QCartier P ∧ PullsTo f P M := by
  obtain ⟨n,H,hn,hH⟩ := h.2 hm
  obtain ⟨J,hJ,hf⟩ := normalize_frame f hH
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨(n : ℝ)⁻¹ • J,⟨n,hn,?_⟩,?_⟩
  · rwa [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ hn']
  · rw [← Nat.cast_smul_eq_nsmul ℝ] at hf
    simpa only [inv_smul_smul₀ hn'] using pullsSmul f hf (n : ℝ)⁻¹

theorem pullWeight (f : Modification X Z) (hx : IsNormal X.S) (hz : IsNormal Z.S)
    {P : Divisor Z} {M : Divisor X} (hp : QCartier P) (h : PullsTo f P M) :
    QPull f.f M P := by
  obtain ⟨m,hm,hc⟩ := hp
  refine ⟨m,m • M,hm,restrictsCartierOfPull f hz hx hc ?_,1,one_ne_zero,fun Q => by simp [ord]⟩
  simpa only [Nat.cast_smul_eq_nsmul ℝ] using pullsSmul f h (m : ℝ)

end BCHM.BPF.Face
end
