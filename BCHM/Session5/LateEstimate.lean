module

public import BCHM.Session5.DesFibreLimit
public import BCHM.Session5.DesGenerated
import BCHM.Session5.DesNef
import BCHM.Session2.Sections

/-! Trace comparison on a ℚ-factorial model. Clearing the index after
pushing forward makes the estimate for generated Cartier divisors apply. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.GeneralFibre
open Session1 Increment
variable {k : Type u} [Field k] [IsAlgClosed k] {Y Z W F T U : Variety k}
variable {b : Modification Y W} {c : Modification Y Z}
variable {a : Modification T F} {e : F.S ⟶ W.S} {r : T.S ⟶ Z.S}
variable {n : ℕ} {I : IntersectionForm T (n+1)} {J : IntersectionForm F (n+1)}
variable {H : Divisor F} {A : Divisor T} {D : Divisor Z} {π : Z.S ⟶ U.S}

lemma Estimate.generatedQ (h : Square b c a e r) (hw : IsNormal W.S) (hq : QFactorial W)
    (hy : IsNormal Y.S) (hz : IsNormal Z.S) (hf : IsNormal F.S) (ht : IsNormal T.S)
    (pf : IsHProjective F.toSpec) (pt : IsHProjective T.toSpec)
    (hh : AbsAmple H) (ch : Cartier H) (ha : PullsTo a H A) (hna : AbsNef A)
    (hv : ∀ x y, π (r x) = π (r y)) (hd : Generated π D) :
    Estimate b c e r I J A H D := by
  obtain ⟨L,hl,_,_⟩ := pullbackExists hz hy c _ (realCartier hd.1)
  obtain ⟨B,hB,_⟩ := pushforwardUnique b hw hy L
  have hL := pullCartier hz hy hd.1 hl
  have hint (P : Prime W) : ∃ m : ℤ, B P = m := by
    obtain ⟨Q,hQ⟩ := liftPrime b hw P
    rw [← hB P Q hQ]
    exact Comparison.integralOfCartier hL Q
  obtain ⟨m,hm,hc⟩ := hq B hint
  have hb : PushesTo b (m • L) (m • B) := by
    intro P Q hQ
    rw [Finsupp.smul_apply,Finsupp.smul_apply,hB P Q hQ]
  have h' := Estimate.generatedTrace (I:=I) (J:=J) h hw hy hz hf ht pf pt hh ch ha hna hv
    (generatedNat hd m) (pullsMultiple c hl m) hb hc
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have he := Estimate.scale hna.1 (realCartier ch) h' (inv_pos.mpr hm').le
  rwa [← Nat.cast_smul_eq_nsmul ℝ m D,inv_smul_smul₀ hm'.ne'] at he

lemma Estimate.semiampleQ (h : Square b c a e r) (hw : IsNormal W.S) (hq : QFactorial W)
    (hy : IsNormal Y.S) (hz : IsNormal Z.S) (hf : IsNormal F.S) (ht : IsNormal T.S)
    (pf : IsHProjective F.toSpec) (pt : IsHProjective T.toSpec)
    (hh : AbsAmple H) (ch : Cartier H) (ha : PullsTo a H A) (hna : AbsNef A)
    (hv : ∀ x y, π (r x) = π (r y)) (hd : Semiample π D) :
    Estimate b c e r I J A H D := by
  obtain ⟨m,s,M,hm,rfl⟩ := generatedPresentation hz hd
  refine Estimate.sum hna.1 (realCartier ch) (fun i => ?_) Finset.univ
  exact Estimate.scale hna.1 (realCartier ch)
    (Estimate.generatedQ h hw hq hy hz hf ht pf pt hh ch ha hna hv (hm i).2) (hm i).1

end BCHM.NV.GeneralFibre
end
