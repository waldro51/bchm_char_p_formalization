module
import BCHM.Session1.FrameRelations
public import BCHM.Session2.PencilRoot
import BCHM.Session2.Residues
import BCHM.Session1.Restriction
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transcendence of the primitive residue. Divide by the highest power
of the primitive monomial. At the intersection with the first axis the
leading coefficient is a unit and all other terms vanish. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilExpansion
open Primitive
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}
  {ν : Normalization B.E Y}

theorem restrictSum {ι : Type*} (s : Finset ι) {f : ι → X.F} {b : ι → Y.F}
    {π : Y.S ⟶ X.S} (h : ∀ i, RestrictsFunction π (f i) (b i)) :
    RestrictsFunction π (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0,map_zero _,map_zero (π.stalkMap _).hom⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact restrictAdd (h i) ih

theorem lowerTerm (A : Data B) {f : X.F} {s : G.G.F} (hf : G.reduces f s)
    {i n : ℕ} (hi : i < n) :
    B.r.pull f * (variableOn B^i / variableOn B^n) ∈ van A.y ⊔ van B.E.val := by
  have hg : 0 < J.g := Nat.gcd_pos_of_pos_left _ J.pos.1
  have hb : 0 < J.b := Nat.div_pos (Nat.le_of_dvd J.pos.1 (Nat.gcd_dvd_left _ _)) hg
  let m := n-i
  have hm : 0 < m := Nat.sub_pos_of_lt hi
  have he : variableOn B^i / variableOn B^n = term B (J.b*m) 0 / term B 0 (J.a*m) := by
    have h : n = i+m := (Nat.add_sub_of_le hi.le).symm
    rw [h,pow_add,← div_div,div_self (pow_ne_zero _ (variable_ne B))]
    simp [variableOn,term,map_div₀,div_pow,pow_mul]
  rw [he]
  exact other A _ _ _ _ (by apply le_of_eq;ring) hf (fun _ _ => Nat.mul_pos hb hm)

theorem Root.trans (L : Root G B ν) (hb : B.Properties) (p : Polynomial G.G.F)
    (hp : p.eval₂ L.ι L.t = 0) : p = 0 := by
  by_contra hp'
  obtain ⟨A⟩ := data B hb
  let n := p.natDegree
  choose v hv using fun i => G.onto (p.coeff i)
  let w (i : ℕ) := algebraMap (X.S.presheaf.stalk C.x) X.S.functionField (v i)
  have h (i : ℕ) : G.reduces (w i) (p.coeff i) := ⟨v i,rfl,hv i⟩
  let q (i : Fin (n+1)) := B.r.pull (w i.val) * (variableOn B^i.val / variableOn B^n)
  let j : Fin (n+1) := ⟨n,by omega⟩
  have he : q j = B.r.pull (w n) := by
    simp [q,j,div_self (pow_ne_zero _ (variable_ne B))]
  have hr := Primitive.residue B.r A.base (h n)
  have hq (i : Fin (n+1)) (hi : i ≠ j) : q i ∈ van A.y ⊔ van B.E.val := by
    have hne : i.val ≠ n := fun e => hi (Fin.ext e)
    exact lowerTerm A (h i.val) (by omega)
  obtain ⟨hn,ho⟩ := uniqueMinimum B.gx.1 A.exc q j (by rw [he];exact hr.1)
    (by rw [he,hr.2];exact Polynomial.leadingCoeff_ne_zero.mpr hp') hq
  have hs : RestrictsFunction ν.ι (∑ i, q i)
      (∑ i : Fin (n+1), L.ι (p.coeff i.val) * (L.t^i.val / L.t^n)) := by
    apply restrictSum
    intro i
    unfold q
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact restrictMul (L.res (h i.val)) (restrictMul (restrictPow L.root _)
      (Session1.restrict_inv (restrictPow L.root _) (pow_ne_zero _ L.nz)))
  simp only [← mul_div_assoc,← Finset.sum_div] at hs
  rw [Polynomial.eval₂_eq_sum_range,← Fin.sum_univ_eq_sum_range] at hp
  rw [show (∑ i : Fin (n+1), L.ι (p.coeff i.val) * L.t^i.val) = 0 from hp,zero_div] at hs
  have hbad := (restrictZeroIff B.gx.1 ν hn).mp hs
  omega

end BCHM.Comparison.PencilExpansion
end
