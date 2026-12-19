module

public import BCHM.Session2.Uniform
import BCHM.Divisors
import BCHM.Session2.LocalOrders
import BCHM.Session4.ExDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Applying the shifted trace inclusion at the generic point of a divisor. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X Y : Variety k} {n : ℕ} {A : Setup k n}

theorem modificationDim (a : Modification Y X) :
    topologicalKrullDim Y.S = topologicalKrullDim X.S := by
  exact Session4.dimensionOfModification a

theorem frameOfCanonical (K : Divisor X) (hk : IsCanonical K)
    (hd : topologicalKrullDim X.S = n) : ∃ F : Frame X n, F.K = K := by
  obtain ⟨m, hm, w, hw, h⟩ := hk
  have eq : m = n := by exact_mod_cast hm.symm.trans hd
  subst m
  exact ⟨⟨hd, w, hw, K, h⟩, rfl⟩

theorem localSumAtPrime (hx : IsNormal X.S) (x : X.S) (D : Divisor X) {r : ℕ}
    (a : Fin r → X.F) (h : ∀ i, Local D x (a i)) (s : Finset (Fin r)) :
    Local D x (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .inl rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hn : Local D x (-(a i)) := by
      simpa [Local, ord] using h i
    simpa only [sub_neg_eq_add, add_comm] using localSub hx ih hn

theorem generatedBound (hx : IsNormal X.S) (E : Prime X)
    (I : X.S.IdealSheafData) (hI : E.val ∉ I.support) (D G : Divisor X)
    (hc : Cartier D) (hg : GeneratedProduct I D) (hsub : IdealSections I D ⊆ Sections G) :
    D E ≤ G E := by
  rw [Scheme.IdealSheafData.mem_support_iff] at hI
  push Not at hI
  obtain ⟨U, hu⟩ := hI
  rw [Scheme.mem_zeroLocus_iff] at hu
  push Not at hu
  obtain ⟨f, hf, hf'⟩ := hu
  obtain ⟨hE, hunit⟩ := (X.S.mem_basicOpen'' f E.val).mp hf'
  let b := algebraMap (X.S.presheaf.stalk E.val) X.S.functionField
    (X.S.presheaf.germ U.val E.val hE f)
  have hb : InIdeal I E.val b := ⟨U, hE, f, hf, rfl⟩
  have hb0 : b ≠ 0 := Scheme.algebraMap_functionField_ne_zero hunit.ne_zero
  have ho : ord E b = 0 := Scheme.ord_algebraMap_eq_zero_of_isUnit hunit
  obtain ⟨W, t, hw, ht, he⟩ := hc E.val
  have hloc : Local D E.val t⁻¹ := .inr fun P hP => by
    simp [he P (hP.mem_open W.isOpen hw), ord]
  have hp : ProductAt I D E.val (b*t⁻¹) :=
    ⟨1, fun _ => b, fun _ => t⁻¹, fun _ => ⟨hb, hloc⟩, by simp⟩
  obtain ⟨r, a, z, ha, heq⟩ := hg E.val _ hp
  have hsum : Local G E.val (b*t⁻¹) := by
    rw [heq]
    apply localSumAtPrime hx
    intro i
    have hr : Local 0 E.val (a i) := by
      by_cases hn : a i = 0
      · exact .inl hn
      refine .inr fun P hP => ?_
      obtain ⟨u, hu⟩ := (ha i).1
      have hreg : Reg P.val (a i) := by
        refine ⟨X.S.presheaf.stalkSpecializes hP u, ?_⟩
        have hη : genericPoint X.S ⤳ P.val := (genericPoint_spec X.S).specializes trivial
        exact (congrArg (fun g => (g : X.S.presheaf.stalk E.val ⟶ X.S.functionField) u)
          (X.S.presheaf.stalkSpecializes_comp hη hP)).trans hu
      have := primeDVR hx P
      simpa [ord] using (Int.cast_nonneg (R := ℝ)
        ((Scheme.exists_algebraMap_eq_iff_ord_nonneg (a i)).mp hreg))
    simpa only [zero_add] using localMul hr (hsub (ha i).2 E.val)
  have hle := hsum.resolve_left (mul_ne_zero hb0 (inv_ne_zero ht)) E (specializes_refl _)
  rw [he E hw]
  unfold ord at ho hle ⊢
  rw [Scheme.ord_mul hb0 (inv_ne_zero ht), ho, Scheme.ord_inv] at hle
  push_cast at hle
  linarith

theorem someChart [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : 2 ≤ n) (range : InRange p A.X) (M : Envelope A) :
    ∃ (D : Divisor M.V) (V : Chart M D), Approximable A V.r V.B V.H := by
  obtain ⟨D, hc, _, ⟨V⟩, ha⟩ := baseApproximation hp hd range M
  obtain ⟨H, hh, hr, _⟩ := pullbackExists M.normal M.normalV M.π M.H (Session1.ampleReal M.ample)
  refine ⟨D, V, fun ε hε => ?_⟩
  obtain ⟨m, hm, hb⟩ := ha H hh ε hε
  exact ⟨m, hm, belowAlong M.normalV V.normal V.h V.r V.over
    (Session1.realSub hr (Session1.realSmul (Session1.realCartier hc) ε)) (V.shift hh ε) hb⟩

end BCHM.Comparison
end
end

