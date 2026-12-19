module

public import BCHM.Session5.DesIdealBound
import BCHM.Session1.FrameRelations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Independence of base ideals from the rational frame, and comparison
of their stalks using a uniform expansion of global sections. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {W V : Variety k} {f : W.S ⟶ V.S}

private lemma adjustFrame {D E A : Divisor W} {r : W.F} (hr : Principal (D-E) r)
    (x : W.S) : baseGenerators (D+A) x ⊆ baseGenerators (E+A) x := by
  rintro z ⟨q,s,hq,hs,he⟩
  have hr' : LocalEquation (D-E) x r := ⟨⊤,trivial,hr.1,fun P _ => hr.2 P⟩
  refine ⟨q*r⁻¹,r*s,?_,?_,by rw [he,← mul_assoc,mul_assoc q,inv_mul_cancel₀ hr.1,mul_one]⟩
  · rw [show E + A = D + A + -(D-E) by abel]
    exact frame_mul hq (frame_inv hr')
  by_cases hs0 : s = 0
  · exact Or.inl (by rw [hs0,mul_zero])
  refine (unroundedSectionTest _ _ _ _ (mul_ne_zero hr.1 hs0)).mpr fun P hp => ?_
  have h₁ := (unroundedSectionTest _ _ _ _ hs0).mp hs P hp
  have h₂ := hr.2 P
  simp only [Nat.cast_one,one_mul,Finsupp.add_apply,Finsupp.sub_apply,ord] at h₁ h₂ ⊢
  rw [Scheme.ord_mul hr.1 hs0,Int.cast_add]
  linarith

private lemma powerFrame {G : Divisor V} {x : V.S} {t : V.F}
    (h : LocalEquation G x t) (d : ℕ) : LocalEquation (d • G) x (t^d) := by
  induction d with
  | zero =>
    rw [zero_smul,pow_zero]
    exact ⟨⊤,trivial,one_ne_zero,fun P _ => by simp [ord]⟩
  | succ d ih =>
    rw [succ_nsmul,pow_succ]
    exact frame_mul ih h

set_option maxHeartbeats 1200000 in
lemma compareFromExpansion (hs : Function.Surjective f)
    (hw : IsNormal W.S) (hv : IsNormal V.S) {A : Divisor W} {G : Divisor V} {d₀ : ℕ}
    (hex : ∀ (L : Divisor V) (D : Divisor W), Cartier L → ProperRestriction f L D →
        ∀ d ≥ d₀, ∀ s, IsSection (D+d • A) ⊤ 1 s →
          ∃ (n : ℕ) (u : Fin n → W.F) (b : Fin n → V.F) (v : Fin n → W.F),
            (∀ i, IsSection A ⊤ d (u i) ∧ IsSection (L+d • G) ⊤ 1 (b i) ∧
              RestrictsFunction f (b i) (v i)) ∧ s = ∑ i, v i * u i) :
    IdealComparison f A G d₀ := by
  intro L D hL hD d hd x t ht z hz
  obtain ⟨E,_,hE⟩ := properCartierExists hs hv hL
  have hdiff := restrict_add hD (restrict_neg (properRestricts hs hv hE hL))
  rw [add_neg_cancel,← sub_eq_add_neg] at hdiff
  obtain ⟨r,hr⟩ := restrict_principal hv hdiff
  obtain ⟨q,s,hq,hsec,hz'⟩ := adjustFrame hr x hz
  obtain ⟨n,u,b,v,h,h'⟩ := hex L E hL hE d hd s hsec
  obtain ⟨φ,hφ,hmap⟩ := surjectiveFieldMap hs
  obtain ⟨a,ha⟩ := frames_of_cartier hL (f x)
  have ha0 : φ a ≠ 0 := by
    obtain ⟨_,_,ha0,_⟩ := ha
    exact (map_ne_zero φ).mpr ha0
  have hq' := frame_mul hq (frame_inv (properFrame hs hv hE φ hφ ha))
  rw [← sub_eq_add_neg,add_sub_cancel_left] at hq'
  choose y hy using fun i => multiplyGerm hw trivial hq' (h i).1
  have hat := frame_mul ha (powerFrame ht d)
  have hat' : LocalEquation (1 • (L+d • G)) (f x)
      (a * algebraMap (V.S.presheaf.stalk (f x)) V.S.functionField t ^ d) := by
    rw [one_smul]
    exact hat
  choose w hw' using fun i => multiplyGerm hv trivial hat' (h i).2.1
  have hzsum : (f.stalkMap x t)^d * z = ∑ i, y i * f.stalkMap x (w i) := by
    apply FaithfulSMul.algebraMap_injective _ W.S.functionField
    rw [map_mul,map_pow,hz',h',map_sum,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,hy,← hmap x (w i),hw',map_mul,map_mul,map_pow,hmap,(hφ _ _).mp (h i).2.2]
    field_simp
  rw [hzsum]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span
    ⟨w i,⟨_,b i,hat,(h i).2.1,hw' i⟩,rfl⟩)

end BCHM.NV
end
