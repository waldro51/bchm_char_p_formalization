module
public import BCHM.Session3.GraphAdjoint
public import BCHM.Session3.GStepsCompletion
import BCHM.Session3.ZeroSlopes
import BCHM.Session5.Vertices
import BCHM.Session2.DilutionDlt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Moving ample and generated divisors with a fixed rational principal
correction. The second system can be diluted for any specified finite
range of scaling parameters. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison Dilution Session1 Session3.Zero Session5
variable {k : Type u} [Field k] {X W : Variety k} {D H K B : Divisor X}

theorem qprincipal_sum (hd : QPrincipal D) (hh : QPrincipal H) :
    QPrincipal (D+H) := by
  obtain ⟨m,f,hm,hf,he⟩ := hd
  obtain ⟨n,g,hn,hg,hg'⟩ := hh
  refine ⟨m*n,f^n*g^m,Nat.mul_pos hm hn,mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ hg),
    fun P => ?_⟩
  have h₁ := he P
  have h₂ := hg' P
  simp only [ord,Finsupp.nsmul_apply,nsmul_eq_mul] at h₁ h₂
  simp only [Finsupp.nsmul_apply,Finsupp.add_apply,nsmul_eq_mul,ord,
    Scheme.ord_mul (pow_ne_zero _ hf) (pow_ne_zero _ hg),Scheme.ord_pow]
  push_cast
  rw [← h₁,← h₂]
  ring

theorem qprincipal_scale (hd : QPrincipal D) (q : ℚ) : QPrincipal ((q:ℝ) • D) := by
  obtain ⟨m,f,hm,hf,he⟩ := hd
  refine ⟨m*q.den,f^q.num,Nat.mul_pos hm q.den_pos,zpow_ne_zero _ hf,fun P => ?_⟩
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  specialize he P
  simp only [ord,Finsupp.nsmul_apply,nsmul_eq_mul] at he
  simp only [Finsupp.nsmul_apply,nsmul_eq_mul,Finsupp.smul_apply,smul_eq_mul,
    ord,Scheme.ord_zpow,Rat.cast_def]
  push_cast
  rw [← he]
  field_simp

theorem qprincipal_ample [IsAlgClosed k] (π : X.S ⟶ W.S)
    (hπ : ProjectiveOver π) (hx : IsNormal X.S) (hf : QFactorial X)
    (hd : Ample π D) (hh : QPrincipal (H-D)) : Ample π H := by
  have he := num_of_qprincipal hx hf π H D hh
  have rc := realCartierOfFactorial hf
  apply (ampleConeCriterion π hπ hx H (rc _)).mpr
  intro α hα hne
  rw [cone_eq (rc _) (rc _) (fun _ hv => degree_eq hx (rc _) (rc _) he hv) hα]
  exact (ampleConeCriterion _ hπ hx _ (rc _)).mp hd _ hα hne

variable [IsAlgClosed k] {p : ℕ} [CharP k p]

theorem graph_perturbation (hp : p.Prime) (hf : QFactorial X) (h : Dlt K B)
    (hh : FreeRational H) :
    ∃ G : Divisor X, 0 ≤ G ∧ RationalDiv G ∧ QPrincipal (G-H) ∧
      ∀ t : ℝ, 0 ≤ t → t < 2 → Dlt K (B+t • G) ∧
        (∀ P : Prime X, (B+t • G) P = 1 ↔ B P = 1) := by
  obtain ⟨J,hJ,hq,⟨m,hm,z,hz⟩,hLC⟩ := Completion.twice hp h.1.2 hh
  have hl : QPrincipal (J-(2:ℝ) • H) := ⟨m,z,hm,by rwa [smul_sub]⟩
  let G := ((1:ℝ)/2) • J
  have hr : RationalDiv G := by simpa [G] using rat_scale hq (1/2)
  have he : QPrincipal (G-H) := by
    have h' := qprincipal_scale hl (1/2)
    simpa [smul_sub,smul_smul,G] using h'
  refine ⟨G,smul_nonneg (by norm_num) hJ,hr,he,fun t ht ht' => ?_⟩
  obtain ⟨hd,_,hfl⟩ := interpolate K B J h hJ (realCartierOfFactorial hf _)
    ⟨add_nonneg h.1.1 hJ,hLC⟩ (.inl (qcOfRat hf hq)) (t*(1/2)) (by positivity) (by linarith)
  rw [show t • G = (t*(1/2)) • J from smul_smul _ _ _]
  exact ⟨hd,hfl⟩

end BCHM.Graphs
end
