module

public import BCHM.Session4.FibreGenericSystem
public import BCHM.Session4.FibreGenericTrivial
public import BCHM.Session4.SemiFactor
import BCHM.Session2.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The fixed divisor obtained from the complete linear system is
vertical if the system generates on the generic fibre. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4
variable {k : Type u} [Field k] {X Y Z : Variety k}
  {D : Divisor X} {L : Line X.S} {π : X.S ⟶ Y.S}

theorem fixedPartVertical (hx : IsNormal X.S) (hD : Cartier D)
    (R : NV.Parts D) (hg : ∀ x : X.S, π x = genericPoint Y.S →
      ∃ s : X.F, IsSection D ⊤ R.m s ∧ GeneratesAt D R.m s x)
    (P : Prime R.Y) (hP : (R.a.f ≫ π) P.val = genericPoint Y.S) : R.F P = 0 := by
  obtain ⟨s,hs,hs',V,hV,hg⟩ := hg (R.a.f P.val) hP
  have hm : 0 < (R.m : ℝ) := Nat.cast_pos.mpr R.pos
  have hc : PullbackCoeff R.a D P (-(R.m : ℝ)⁻¹ * ord P (R.a.pull s)) := by
    refine ⟨V,1,fun _ => -(R.m : ℝ)⁻¹,fun _ => s,hV,fun _ => hs',?_,by simp⟩
    intro Q hQ
    rw [Fin.sum_univ_one]
    have hz := hg Q hQ
    field_simp
    linarith
  obtain ⟨_,_,huniq⟩ := pullbackCoeffUnique hx R.normal R.a P D (realCartier hD)
  have he := (huniq _ (R.total P)).trans (huniq _ hc).symm
  rw [Finsupp.add_apply] at he
  have h := (unroundedSectionTest _ _ _ _ ((map_ne_zero R.a.pull).mpr hs')).mp
    (R.allSections s hs) P trivial
  have hpos : 0 ≤ R.F P := R.effective P
  have hh : (R.Q P + R.F P) * R.m = -(ord P (R.a.pull s) : ℝ) := by
    rw [he]
    field_simp
  apply le_antisymm _ hpos
  by_contra! hhpos
  linarith [mul_pos hm hhpos]

theorem freePartGenerated (R : NV.Parts D) : SemiampleQ (R.a.f ≫ π) R.Q := by
  refine ⟨R.m,R.pos,R.freeCartier,fun V y _ => ?_⟩
  obtain ⟨s,hs,hne,O,hy,hO⟩ := R.gen y
  refine ⟨R.a.pull s,?_,hne,O,hy,fun P hP => ?_⟩
  · apply (unroundedSectionTest _ _ _ _ hne).mpr
    intro P _
    simpa only [Nat.cast_one,one_mul,Finsupp.smul_apply,nsmul_eq_mul] using
      (unroundedSectionTest _ _ _ _ hne).mp (R.allSections s hs) P trivial
  · simpa only [Nat.cast_one,one_mul,Finsupp.smul_apply,nsmul_eq_mul] using hO P hP

theorem freePartTrivial (hx : IsNormal X.S) (hD : Cartier D) (hL : Presents L D)
    (R : NV.Parts D) (hF : ∀ P : Prime R.Y,
      (R.a.f ≫ π) P.val = genericPoint Y.S → R.F P = 0)
    (f : R.Y.S ⟶ Z.S) (hc : Contraction f) (q : Z.S ⟶ Y.S)
    (hs : Function.Surjective q) (he : f ≫ q = R.a.f ≫ π)
    {n : ℕ} (hn : 0 < n) {H : Divisor Z} (hr : RestrictsCartier f H (n • R.Q)) :
    TrivialPower L (f.fiberι (genericPoint Z.S) ≫ R.a.f) := by
  have hq : QPull f R.Q ((n : ℝ)⁻¹ • H) := by
    refine ⟨n,n • R.Q,hn,?_,1,one_ne_zero,fun P => by simp [ord]⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ n ((n : ℝ)⁻¹ • H),smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn.ne')]
    exact hr
  obtain ⟨m,t,hm,ht,hg⟩ := genericTrivialOfQPull hc hq
  apply TrivialPower.fromPull
  apply trivialPowerOfGenericTrivial R.normal
    (hL.pull hx (Resolution.surjective R.a) (restrictsCartierOfPull R.a hx R.normal hD R.total))
  refine ⟨m,t,hm,ht,fun P hp => ?_⟩
  have hz : (R.a.f ≫ π) P.val = genericPoint Y.S := by
    rw [← he,Scheme.Hom.comp_apply,hp,genericImage q hs]
  rw [Finsupp.add_apply,hF P hz,add_zero,hg P hp]

end BCHM.BPF
end
