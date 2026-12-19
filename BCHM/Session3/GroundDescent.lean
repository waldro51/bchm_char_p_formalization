module
public import BCHM.Session3.GroundPrimes
public import BCHM.Session3.ValGround
import BCHM.Session2.ResolutionBlowup
import BCHM.Session4.GroundPositive
import BCHM.Session5.FieldGeometry
import BCHM.Session5.FieldLift
import Mathlib.Tactic.Linarith

/-! Descent of a small ample model. Use the normalized blowup of a
single degree over the original field. The absence of exceptional
divisors can be tested after extension, where finite generation controls
every degree. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session3.Ground
open Session4.Ground NV.ScalarExtension Models
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [IsAlgClosed Ω]
  {X W : Variety k}

theorem extend_modification (C : Change W (extend Ω W)) (hc : C.f = proj Ω W)
    (R : Change X (extend Ω X)) (hr : R.f = proj Ω X) (a : Modification X W) :
    ∃ b : Modification (extend Ω X) (extend Ω W), IsPullback R.f b.f a.f C.f := by
  obtain ⟨g,hg,hs,hpb⟩ := projectiveExtend Ω a.f a.projective (Resolution.surjective a)
  rw [← hr,← hc] at hpb
  obtain ⟨b,hb⟩ := Resolution.modification_of_birational (T := extend Ω X) (X := extend Ω W)
    g hg (birational a g hg hs C R hpb)
  exact ⟨b,by rw [hb];exact hpb⟩

theorem integral_pull {Z : Variety Ω} (C : Change W Z) {D : Divisor W} (hd : IntegralDiv D) :
    IntegralDiv (C.pull D) := by
  intro P
  rcases C.primeImage P with h|h
  · exact ⟨0,by rw [C.divisors.generic _ P h,Int.cast_zero]⟩
  rw [C.divisors.prime _ P ⟨_,h⟩ rfl]
  exact hd _

theorem integral_mul {D : Divisor W} (hd : IntegralDiv D) (m : ℕ) :
    IntegralDiv (m • D) := by
  intro P
  obtain ⟨z,hz⟩ := hd P
  exact ⟨(m : ℤ)*z,by simp [Finsupp.nsmul_apply,nsmul_eq_mul,hz]⟩

set_option maxHeartbeats 1200000 in
theorem descend_model [IsAffine W.S] (C : Change W (extend Ω W)) (hc : C.f = proj Ω W)
    (a : Modification X W) (hx : IsNormal X.S) (hs : Small a)
    {D : Divisor W} {G : Divisor X} (hd : IntegralDiv D) (hg : Cartier G)
    (hp : PushesTo a G D)
    {Z : Variety Ω} (d : Modification Z (extend Ω W)) {L : Divisor Z}
    (hz : IsNormal Z.S) (hs' : Small d) (hl : PushesTo d L (C.pull D)) (ha : Ample d.f L) :
    ∃ (Y : Variety k) (b : Modification Y W) (H : Divisor Y),
      IsNormal Y.S ∧ Small b ∧ Cartier H ∧ AmpleCartier b.f H ∧
        ∃ r : ℕ, 0 < r ∧ PushesTo b H (r • D) := by
  have : IsAffineHom C.f := MorphismProperty.of_isPullback C.square.flip inferInstance
  have := isAffine_of_isAffineHom C.f
  obtain ⟨m,hm,hfg⟩ := modelGeneration C.normal _ (integral_pull C hd) d L hz hs' hl ha
  obtain ⟨N,hN,htrans⟩ := transfer_all C.normal _ hfg
  obtain ⟨Y,b,H,hy,hA,hb,hpush⟩ := blowup_sections C.sourceNormal _ (integral_mul hd m) N
  obtain ⟨R,hr⟩ := extension Ω hy
  obtain ⟨b',hb'⟩ := extend_modification C hc R hr b
  obtain ⟨A,hA'⟩ := extension Ω hx
  obtain ⟨a',ha'⟩ := extend_modification C hc A hA' a
  have hpm : PushesTo a (m • G) (m • D) := by
    intro P Q hq
    rw [Finsupp.nsmul_apply,Finsupp.nsmul_apply,hp P Q hq]
  have hcG : Cartier (m • G) := by
    intro x
    obtain ⟨V,f,hx,hf,hV⟩ := hg x
    exact ⟨V,f^m,hx,pow_ne_zero m hf,fun P hp => by simp [hV P hp,ord,nsmul_eq_mul]⟩
  have hsec := pulls_ground A C R a a' b b' ha'.w hb'.w hs
    ((small_iff A C a a' ha').mpr hs) hpm hcG hb
  rw [map_nsmul] at hsec
  have hpush' := push C R b b' hb'.w hpush
  rw [map_nsmul,map_nsmul] at hpush'
  have : IsAffineHom R.f := MorphismProperty.of_isPullback R.square.flip inferInstance
  have := R.flat
  have := R.surj
  have hA'' := amplePull R.sourceNormal R.normal R.generic R.divisors (R.frames H)
    R.unramified hb'.w hA
  refine ⟨Y,b,H,hy,(small_iff R C b b' hb').mp ?_,hA.1,hA,N*m,Nat.mul_pos hN hm,?_⟩
  · apply no_exceptional C.normal R.normal b' _ _ hA'' hpush'
    intro n s h
    have h' : IsSection (m • C.pull D) ⊤ (n*N) s := by
      simpa only [IsSection,Nat.cast_mul,mul_assoc,Finsupp.nsmul_apply,nsmul_eq_mul] using h
    have hu := htrans _ b' R.normal _ hsec (n*N) s h'
    have he (E : Prime (extend Ω Y)) :
        ((n*N : ℕ) : ℝ) * ((N : ℝ)⁻¹ • R.pull H) E = (n : ℝ) * R.pull H E := by
      rw [Nat.cast_mul,Finsupp.smul_apply,smul_eq_mul,mul_assoc,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne')]
    simpa only [IsSection,he] using hu
  · rw [mul_smul]
    exact hpush

end BCHM.Session3.Ground
end
