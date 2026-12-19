module

public import BCHM.Session4.PatchTransfer
public import BCHM.Session2.ResolutionComposite
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {k : Type u} [Field k] {X U W : Variety k}
    {π : X.S ⟶ U.S} {L : Divisor X} {R : Quotient π L} {A : LocalStart R}

theorem localIndex (T : LocalReplacement A) {m : ℕ} (hm : 0 < m) (hc : Cartier (m • L))
    {V : A.U.S.Opens} {u : X.F} (hu : u ≠ 0)
    (h : ∀ x ∈ A.f ⁻¹ᵁ V, LocalEquation (m • L) (A.i x) u) :
    ∃ (d : ℕ) (s : X.F), 0 < d ∧ Cartier (d • L) ∧ Cartier (d • T.H') ∧ Cartier (d • T.S) ∧
      s ≠ 0 ∧ ∀ x ∈ A.f ⁻¹ᵁ V, LocalEquation (d • L) (A.i x) s := by
  obtain ⟨i,hi,hci⟩ := T.pol.2.1
  obtain ⟨j,hj,hcj⟩ := T.fibre.1
  refine ⟨i*j*m,u^(i*j),Nat.mul_pos (Nat.mul_pos hi hj) hm,?_,?_,?_,pow_ne_zero _ hu,?_⟩
  · rw [mul_smul]
    exact Comparison.cartierNat hc _
  · rw [show i*j*m = j*m*i by ring,mul_smul]
    exact Comparison.cartierNat hci _
  · rw [show i*j*m = i*m*j by ring,mul_smul]
    exact Comparison.cartierNat hcj _
  · intro x hx
    rw [mul_smul]
    exact framePower (h x hx) _

theorem localPolarization (T : LocalReplacement A) {d : ℕ} (hd : 0 < d)
    (hh : Cartier (d • T.H')) (hs : Cartier (d • T.S)) (b : ℕ)
    (ha : Ample T.v (T.H'-b • T.S)) :
    AmpleCartier T.v (d • T.H'-b • (d • T.S)) := by
  have : IsProper T.v := isProper_of_isProjectiveMorphism _ T.proper.1.1
  refine Resolution.ample_cartier _ (Resolution.cartier_sub hh (Comparison.cartierNat hs b)) ?_
  have h : Ample T.v ((d:ℝ) • (T.H'-b • T.S)) := by
    obtain ⟨r,c,F,hF,h⟩ := ha
    rw [h]
    exact ⟨r,fun i => d*c i,F,fun i => ⟨mul_pos (by positivity) (hF i).1,(hF i).2⟩,
      by simp only [Finset.smul_sum,mul_smul]⟩
  rwa [Nat.cast_smul_eq_nsmul ℝ,smul_sub,smul_comm d b] at h

/-- First fix the polarization on the new model. Once that is fixed,
choose the jet order on the old model, reserving a further copy of S. -/
theorem chooseComparisons (hx : IsNormal X.S) (hw : IsNormal W.S)
    (T : LocalReplacement A) (r : Modification W X) (V : A.U.S.Opens) (hv : A.z ∈ V)
    {d : ℕ} (hd : 0 < d) (hh : Cartier (d • T.H')) (hs : Cartier (d • T.S))
    {E F : Divisor W} (hc : Cartier E) (hn : 0 ≤ E)
    (he : support E = r.f ⁻¹' (R.I.support : Set X.S))
    (hiso : ∀ x, x ∉ R.I.support → IsoAt r.f x)
    (hf : Cartier F) (hF : PushesTo r F (d • T.H)) :
    ∃ (D : Divisor T.T) (c : ℕ), AmpleCartier T.v D ∧ 0 < c ∧
      (∀ n : ℕ, ∀ t : T.T.F, IsSection (n • D) ⊤ 1 t →
        IsSection (n • F) (nearFibre A r V) 1 (across T r t)) ∧
      ∀ n : ℕ, ∀ s : W.F, IsSection (n • (F-c • (d • E))) (nearFibre A r V) 1 s →
        IsSection (n • (D-d • T.S)) (T.v ⁻¹ᵁ V) 1 ((across T r).symm s) := by
  have ht := T.pair.1.1.1
  have hs0 : 0 ≤ d • T.S := nsmul_nonneg T.fibre.2.1 d
  obtain ⟨b₁,hb₁⟩ := compareSections hw ht (across T r) (nearFibre A r V) ⊤
    E F (d • T.H') (d • T.S) hh hs hs0 (by
      intro P hp
      rw [he] at hp
      obtain ⟨y,hy,hc⟩ := newCentre T r hw P hp
      exact ⟨y,trivial,by rwa [scaleSupport hd],hc⟩)
    (fun P hp hp' => forwardOff T r hx hF he V P hp hp' hiso)
  obtain ⟨b₀,hb₀⟩ := T.pol.2.2.2
  let b := max b₀ b₁
  let D := d • T.H' - b • (d • T.S)
  have ha : AmpleCartier T.v D :=
    localPolarization T hd hh hs b (hb₀ b (le_max_left _ _))
  obtain ⟨c₀,hc₀⟩ := compareSections ht hw (across T r).symm (T.v ⁻¹ᵁ V) (nearFibre A r V)
    T.S (d • T.H' - (b+1) • (d • T.S)) F (d • E) hf
    (Comparison.cartierNat hc d) (nsmul_nonneg hn d) (by
      intro P hp
      obtain ⟨w,x,hx,hz,hw⟩ := oldCentre T r P hp
      have hE : w ∈ support E := by
        rw [he]
        change r.f w ∈ R.I.support
        rw [hx]
        exact (centreIff A x).mpr hz
      exact ⟨w,nearContains A r hv he hE,by rwa [scaleSupport hd],hw⟩)
    (reverseOff T r hx hF he V (b+1))
  refine ⟨D,c₀+1,ha,Nat.succ_pos _,hb₁ b (le_max_right _ _),?_⟩
  have hd' : D - d • T.S = d • T.H' - (b+1) • (d • T.S) := by
    rw [succ_nsmul,← sub_sub]
  rw [hd']
  exact hc₀ _ (Nat.le_succ _)

end BCHM.BPF.Patch
end
