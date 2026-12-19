module

public import BCHM.ComparisonStages
import BCHM.Session2.AmbientWeight
import BCHM.Session1.Linear
import BCHM.Session5.Principal
import BCHM.Numerical
import BCHM.Divisors
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Principal parts of the two shifts on a common chart. Only the
polarization carries a numerical class. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
open Session1
variable {k : Type u} [Field k] {X Y W : Variety k} {n : ℕ} {A : Setup k n}
  {M : Envelope A} {D : Divisor M.V}

theorem Chart.field_eq (V : Chart M D) (s : A.S.F) : V.π.pull (M.field s) = V.r.pull s := by
  rw [← M.r.pull_comp V.μ V.r V.cr.symm,← M.μ.pull_comp V.h V.μ V.cm.symm,
    ← M.π.pull_comp V.h V.π V.cp.symm]
  simp [Envelope.field]

theorem Chart.correction (V : Chart M D) {J : Divisor A.X} {G : Divisor M.T} {c : ℚ}
    (h : M.transfer J c G) :
    ∃ (R : Divisor A.S) (Z : Divisor V.Y),
      ProperRestriction A.ν.ι (J - (c:ℝ) • A.P) R ∧ RCartier R ∧
      PullsTo V.r R Z ∧ PullsTo V.π (G - (c:ℝ) • M.H) Z := by
  obtain ⟨d,b,s,hd,hb,hs,hg⟩ := h
  change Principal _ (M.field s) at hg
  have hd' := (Nat.cast_pos.mpr hd : (0:ℝ) < d).ne'
  obtain ⟨R,hR,_⟩ := principalExists s ((map_ne_zero _).mp hg.1)
  obtain ⟨Z,hZ,_⟩ := principalExists (V.r.pull s) ((map_ne_zero _).mpr hR.1)
  have hc : Cartier R := fun _ => ⟨⊤,_,trivial,hR.1,fun P _ => hR.2 P⟩
  refine ⟨(d:ℝ)⁻¹ • R,(d:ℝ)⁻¹ • Z,?_,realSmul (realCartier hc) _,?_,?_⟩
  · refine ⟨1,fun _ => (d:ℝ)⁻¹,fun _ => d • (J - (c:ℝ) • A.P),
      fun _ _ => ⟨⊤,_,trivial,hb.1,fun P _ => hb.2 P⟩,?_,fun Q => ?_⟩
    · rw [Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hd']
    exact ⟨fun _ => b,fun _ => s,fun _ => ⟨⟨⊤,trivial,hb.1,fun P _ => hb.2 P⟩,hs,hR.1⟩,
      by rw [Fin.sum_univ_one,Finsupp.smul_apply,hR.2,smul_eq_mul]⟩
  · intro E
    rw [Finsupp.smul_apply,smul_eq_mul,hZ.2]
    exact coeffSmul ((show EquationOn R ⊤ s from ⟨hR.1,fun P _ => hR.2 P⟩).pullCoeff V.r E trivial) _
  intro E
  have he : EquationOn (d • (G - (c:ℝ) • M.H)) ⊤ (M.field s) := ⟨hg.1,fun P _ => hg.2 P⟩
  have ht := coeffSmul (he.pullCoeff V.π E trivial) (d:ℝ)⁻¹
  rw [V.field_eq,← hZ.2,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hd'] at ht
  rw [Finsupp.smul_apply,smul_eq_mul]
  exact ht

theorem Chart.pushFrame [PerfectField k] (V : Chart M D) (S : ShiftTest M) :
    PushesTo V.π V.K.K S.K.K := by
  obtain ⟨F,hF,hm,hp⟩ := S.frame
  obtain ⟨L,⟨hL,hl⟩,_⟩ := canonicalLift V.h M.normalV V.normal F hF
  have hz := M.crepant.2.2.2.1.1
  have hi : V.K.K = L := (canonicalLift V.μ hz V.normal M.KZ M.crepant.1).unique
    ⟨⟨n,V.K.dim,V.K.ω,V.K.nz,V.K.coeff⟩,V.crepant.1⟩
    ⟨hL,PushesTo.compose V.cm.symm hz M.normalV hm hl⟩
  rw [hi]
  exact PushesTo.compose V.cp.symm M.normal M.normalV hp hl

namespace ShiftTest

theorem neutral [IsAlgClosed k] (π : X.S ⟶ W.S) (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    {J : Divisor X} (h : QPrincipal J) (t : ℚ) :
    QCartier ((t:ℝ) • J) ∧ Nef π ((t:ℝ) • J) := by
  obtain ⟨d,f,hd,hf⟩ := h
  have hq : QCartier J := ⟨d,hd,fun _ => ⟨⊤,_,trivial,hf.1,fun P _ => hf.2 P⟩⟩
  have hq' := Ambient.scaleIndex hq t
  have hl : RelLinEq π ((t:ℝ) • J) 0 := by
    refine ⟨1,fun _ => (t:ℝ)*(d:ℝ)⁻¹,fun _ => d • J,fun _ => Session5.principalTwist hf _,?_⟩
    rw [sub_zero,Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ,mul_smul,
      inv_smul_smul₀ (Nat.cast_pos.mpr hd).ne']
  have hn := numericalOfLinear _ hπ hx _ _ hl
  exact ⟨hq',(nefCurveCriterion _ hπ hx _ (Ambient.realIndex hq')).mpr
    fun C h => le_of_eq (by simpa using (hn.2 C h).symm)⟩

def twist (S : ShiftTest M) (η : ℚ) : Divisor A.X :=
  (S.J.J - (S.J.θ:ℝ) • A.P) - (A.K.K + A.L.divisor + S.B - (S.c:ℝ) • A.P) - (η:ℝ) • A.P

theorem ample [IsAlgClosed k] (S : ShiftTest M) {η : ℚ} (hη : 0 < η) :
    Ample A.smallMap.f (S.twist η) ∧ QCartier (S.twist η) ∧ S.twist η A.L = 0 := by
  have hx := A.normalX
  have hp := A.smallMap.projective
  have ha := Ambient.scaleAmple A.ample (show 0 < (η:ℝ) by exact_mod_cast hη)
  have hq := Ambient.scaleIndex A.index (-η)
  obtain ⟨h₁,n₁⟩ := neutral A.smallMap.f hp hx S.J.rel 1
  obtain ⟨h₂,n₂⟩ := neutral A.smallMap.f hp hx S.lowered.2.2.2 (-1)
  have hl := ampleAddNef _ hp hx _ _ (ampleAddNef _ hp hx _ _ ha n₁) n₂
  have hc := Ambient.addIndex (Ambient.addIndex hq h₁) h₂
  simp only [Rat.cast_one,Rat.cast_neg,one_smul,neg_one_smul,neg_smul,smul_neg] at hl hc
  have hz := le_antisymm ((S.lowered.2.1 A.L).trans_eq A.adj.2.1) (S.lowered.1 A.L)
  refine ⟨?_,?_,by simp [twist,hz,A.Pavoids,A.adj.1.1,Prime.divisor,S.J.avoids]⟩
  · convert hl using 1
    unfold twist
    abel
  convert hc using 1
  unfold twist
  abel

end ShiftTest
end BCHM.Comparison
end
