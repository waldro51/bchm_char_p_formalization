module
public import BCHM.Session4.Contract
public import BCHM.Session4.ContractionIso
public import BCHM.Session4.SemiFactor

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k}
  {π : X.S ⟶ U.S} {L : Divisor X}

/-- The positive part of the Stein factorization has finite fibres for
a weight numerically trivial over the base. Its inverse identifies the
ample bundle with a bundle on the original base. -/
theorem numericalDescent (hx : IsNormal X.S) (hl : QCartier L) (hs : SemiampleQ π L) :
    BPF.Descent π L := by
  intro hc hn
  obtain ⟨Y,f,q,m,H,hf,hq,he,hm,hH,hres⟩ := semiFactor hx hc.1 hl hs
  rw [NumEq,sub_zero] at hn
  have : IsIso q := by
    refine isoOfVertical hc hf hq he fun T ht => ?_
    by_contra h
    have hpos := positiveOnImage hx hf he hH hres T ht h
    rw [← Nat.cast_smul_eq_nsmul ℝ,degree_smul hx T hn.1,hn.2 T ht,mul_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨P,hP⟩ := restrictCartier_exists hf.2.1 (inv q) hH.1
  have hr : RestrictsCartier (π ≫ inv q) H (m • L) := by
    rw [← he,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
    exact hres
  have hm' : m • ((m : ℝ)⁻¹ • P) = P := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ (Nat.cast_ne_zero.mpr hm.ne')]
  refine ⟨(m : ℝ)⁻¹ • P,⟨m,hm,by rw [hm']; exact hP.2.1⟩,m,m • L,hm,?_,
    1,one_ne_zero,fun Q => by simp [ord]⟩
  rw [hm']
  exact restrictCartierThrough hf.2.1 hP hr

end BCHM.Session4
end
end
