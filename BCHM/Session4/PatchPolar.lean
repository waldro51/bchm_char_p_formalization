module

public import BCHM.Session4.PatchChoice
public import BCHM.Session4.FibreDimensions
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Patch
open Session4
variable {k : Type u} [Field k] {X U W : Variety k}
    {π : X.S ⟶ U.S} {L : Divisor X} {R : Quotient π L} {A : LocalStart R}

/-- Clear the index in the jet estimate without changing the prescribed
polarization on the local model. -/
theorem jetPolarization (hx : IsNormal X.S) (hw : IsNormal W.S)
    (r : Modification W X) (hπ : ProjectiveOver π) {H : Divisor X} {E : Divisor W}
    (he : Cartier E) (c : ℕ) {d : ℕ} (hd : 0 < d) (h : Cartier (d • H))
    {m : ℕ} (hm : 0 < m) (hj : ∀ F, PullsTo r (m • H) F →
      AmpleCartier (r.f ≫ π) (F-(m*c) • E)) :
    ∃ G : Divisor W, PullsTo r (d • H) G ∧ AmpleCartier (r.f ≫ π) (G-c • (d • E)) := by
  have hr : RCartier H := by
    have ht := Session1.realSmul (Session1.realCartier h) (d:ℝ)⁻¹
    rwa [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hd.ne')] at ht
  obtain ⟨F,hF,_,_⟩ := pullbackExists hx hw r H hr
  have hp (n : ℕ) : PullsTo r (n • H) (n • F) := by
    simpa only [Nat.cast_smul_eq_nsmul] using pullsSmul r hF (n:ℝ)
  have : IsProper (r.f ≫ π) :=
    isProper_of_isProjectiveMorphism _ (IsProjectiveMorphism.comp r.projective.1 hπ.1)
  refine ⟨d • F,hp d,Resolution.ample_of_nat
    (Resolution.cartier_sub (cartierPull r hx hw h (hp d))
      (Comparison.cartierNat (Comparison.cartierNat he d) c)) hm ?_⟩
  have ha := Resolution.ample_nat (hj _ (hp m)) hd
  rw [smul_sub,smul_comm d m,smul_comm d (m*c),mul_smul] at ha
  rw [smul_sub]
  exact ha

theorem transfersForJets (hx : IsNormal X.S) (hw : IsNormal W.S)
    (T : LocalReplacement A) (r : Modification W X) (hπ : ProjectiveOver π)
    (V : A.U.S.Opens) (hv : A.z ∈ V)
    {d : ℕ} (hd : 0 < d) (hl : Cartier (d • L)) (hh : Cartier (d • T.H'))
    (hs : Cartier (d • T.S)) {u : X.F} (hu : u ≠ 0)
    (hf : ∀ x ∈ A.f ⁻¹ᵁ V, LocalEquation (d • L) (A.i x) u)
    {E : Divisor W} (hc : Cartier E) (hn : 0 ≤ E)
    (he : support E = r.f ⁻¹' (R.I.support : Set X.S))
    (hiso : ∀ x, x ∉ R.I.support → IsoAt r.f x)
    (hj : ∀ c : ℕ, 0 < c → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ m : ℕ, 0 < m ∧ Cartier (m • (T.H+n • L)) ∧
      ∀ F, PullsTo r (m • (T.H+n • L)) F → AmpleCartier (r.f ≫ π) (F-(m*c) • E)) :
    ∃ (B : Divisor X) (D : Divisor T.T) (G J : Divisor W) (q : W.F),
      Cartier B ∧ AmpleCartier T.v D ∧ PullsTo r B G ∧
      AmpleCartier (r.f ≫ π) (G-J) ∧ 0 ≤ J ∧ support J = support E ∧
      Transfers (across T r) q (nearFibre A r V) (T.v ⁻¹ᵁ V) G J D (d • T.S) := by
  have h₀ := Comparison.cartierNat T.pol.1.1 d
  obtain ⟨F,hF,_,hF'⟩ := pullbackExists hx hw r _ (Session1.realCartier h₀)
  obtain ⟨D,c,hD,hc',h₁,h₂⟩ :=
    chooseComparisons hx hw T r V hv hd hh hs hc hn he hiso (cartierPull r hx hw h₀ hF) hF'
  obtain ⟨n,hn'⟩ := hj c hc'
  obtain ⟨m,hm,_,hjet⟩ := hn' n le_rfl
  have hB : Cartier (d • (T.H+n • L)) := by
    rw [smul_add,smul_comm d n]
    exact Comparison.cartierAdd h₀ (Comparison.cartierNat hl _)
  obtain ⟨G,hG,ha⟩ := jetPolarization hx hw r hπ hc c hd hB hm hjet
  refine ⟨_,D,G,_,r.pull (u^n),hB,hD,hG,ha,nsmul_nonneg (nsmul_nonneg hn d) c,
    by rw [scaleSupport hc',scaleSupport hd],?_⟩
  exact transferOfTwist ((map_ne_zero _).mpr (pow_ne_zero _ hu))
    (nearTwistOrder hx hw r A hf h₀ hF n hB hG) h₁ h₂

end BCHM.BPF.Patch
end
