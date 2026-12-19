module

public import BCHM.Session3.ValNodal
public import BCHM.Session2.Sections
import BCHM.Session2.TraceParameters
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The order defined by length at a singular point need not satisfy
the valuation inequality. This issue already occurs for a jet of length
zero on two copies of one affine open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open scoped Classical
universe u
namespace BCHM.Comparison.JetExample
open Graphs.Nodal
variable (k : Type u) [Field k]

private theorem through (a : A k) (ha : a ≠ 0) (h : ¬ IsUnit a) :
    ∃ P : Prime (curve k), a ∈ idealOf (.of (A k)) P.val := by
  obtain ⟨q,hq⟩ := Ideal.nonempty_minimalPrimes
    (show Ideal.span {a} ≠ ⊤ from mt Ideal.span_singleton_eq_top.mp h)
  let Q : Spec (.of (A k)) := ⟨q,hq.isPrime⟩
  have he : Order.coheight Q = 1 := by
    rw [← idealHeight_eq_coheight]
    exact le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hq)
      ((Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero ha)).trans (Ideal.height_mono hq.le))
  exact ⟨⟨Q,he⟩,hq.le (Ideal.mem_span_singleton_self _)⟩

private theorem positive (P : Prime (curve k)) (a : A k) (ha : a ≠ 0)
    (h : a ∈ idealOf (.of (A k)) P.val) : 0 < ord P (down k a) := by
  let R := (curve k).S.presheaf.stalk P.val
  let t : R := atPoint (.of (A k)) P.val a
  have ht : t ≠ 0 := fun e => field_ne (.of (A k)) ha
    ((to_generic (.of (A k)) P.val a).symm.trans (by change algebraMap R _ t = 0;rw [e,map_zero]))
  have hu : ¬ IsUnit t := fun e => (is_unit_iff (.of (A k)) P.val a).mp e h
  have : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le P.property.le
  rw [ord,← to_generic (.of (A k)) P.val a]
  refine lt_of_le_of_ne (Scheme.ord_algebraMap_nonneg (x := P.val) ht) fun e => hu ?_
  have he := (Scheme.ord_eq_iff P.property (Scheme.algebraMap_functionField_ne_zero ht)).mp e.symm
  change Ring.ordFrac R (algebraMap R (curve k).F t) = 1 at he
  have ht' := mem_nonZeroDivisors_of_ne_zero ht
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top ht')
  rw [Ring.ordFrac_eq_ord,Ring.ordMonoidWithZeroHom_eq_coe _ ht' hn.symm] at he
  have hn' : n = 0 := by
    have hh : Multiplicative.ofAdd (n : ℤ) = 1 := WithZero.coe_injective he
    simpa using congrArg Multiplicative.toAdd hh
  rw [hn',Nat.cast_zero] at hn
  exact Ideal.span_singleton_eq_top.mp (Ideal.Quotient.subsingleton_iff.mp
    (Module.length_eq_zero_iff.mp hn.symm))

private theorem product : y k * z k = x k ^ 3 := by
  apply Subtype.ext
  change Polynomial.X*(1-Polynomial.X)*Polynomial.X*(Polynomial.X*(1-Polynomial.X)*(1-Polynomial.X)) =
    (Polynomial.X*(1-Polynomial.X) : k[X])^3
  ring

private theorem sum : y k + z k = x k := by
  apply Subtype.ext
  change (x k).val * Polynomial.X + (x k).val * (1-Polynomial.X) = (x k).val
  ring

abbrev g := fraction k - (-1 : (curve k).F)

private theorem xne : x k ≠ 0 := fun h => nz k (congrArg Subtype.val h)

private theorem geq : g k = down k (x k) / down k (z k) := by
  have hz : down k (z k) ≠ 0 := field_ne (.of (A k)) (z_ne k)
  rw [g,fraction,← sum,map_add,add_div,div_self hz,sub_neg_eq_add]

private theorem gne : g k ≠ 0 := by
  rw [geq]
  exact div_ne_zero (field_ne (.of (A k)) (xne k)) (field_ne (.of (A k)) (z_ne k))

private theorem bad : ∃ P : Prime (curve k), ord P (g k) < 0 := by
  have hn : ¬ IsUnit (x k) := by
    intro h
    have hu := (h.map (ring k).val).map (evalRingHom (0:k))
    change IsUnit ((x k).val.eval 0) at hu
    simp [x] at hu
  obtain ⟨P,hP⟩ := through k _ (xne k) hn
  let I := idealOf (.of (A k)) P.val
  have hzI : z k ∈ I := by
    have he : z k ^ 2 = x k * mulX k ((1-Polynomial.X)^2) := by
      apply Subtype.ext
      change ((x k).val * (1-Polynomial.X))^2 = (x k).val * ((x k).val * (1-Polynomial.X)^2)
      ring
    exact Ideal.IsPrime.mem_of_pow_mem (inferInstance : I.IsPrime) 2
      (he.symm ▸ I.mul_mem_right _ hP)
  have hy : down k (y k) ≠ 0 := field_ne (.of (A k)) (y_ne k)
  have hz : down k (z k) ≠ 0 := field_ne (.of (A k)) (z_ne k)
  have hx : down k (x k) ≠ 0 := field_ne (.of (A k)) (xne k)
  have he : ord P (down k (z k)) = ord P (down k (y k)) := by
    rw [← reflects]
    exact order_invariant (.of (A k)) P.val P.property (reflection k) (stable k _ hzI) (y k)
  have hm := congrArg (fun a => ord P (down k a)) (product k)
  have hp := positive k P _ (xne k) hP
  refine ⟨P,?_⟩
  rw [geq]
  simp only [ord,map_mul,map_pow,Scheme.ord_mul hy hz,Scheme.ord_pow,Scheme.ord_div _ hx hz]
    at hm he hp ⊢
  norm_num at hm
  omega

private theorem good [CharZero k] : ∃ E : Prime (curve k), 0 ≤ ord E (g k) := by
  let a := x k + 1 + 1
  have hu : ¬ IsUnit a := by
    intro h
    have hh := (h.map (ring k).val).map (evalRingHom (2:k))
    change IsUnit (((x k).val + 1 + 1).eval 2) at hh
    norm_num [x] at hh
  have ha : a ≠ 0 := by
    intro e
    have hh := congrArg (fun b : A k => b.val.eval 0) e
    change ((x k).val + 1 + 1).eval 0 = (0:k[X]).eval 0 at hh
    norm_num [x] at hh
  obtain ⟨E,hE⟩ := through k _ ha hu
  let I := idealOf (.of (A k)) E.val
  have h : z k ∉ I := by
    intro hz
    have hx : x k ∈ I := Ideal.IsPrime.mem_of_pow_mem (inferInstance : I.IsPrime)
      3 ((product k) ▸ I.mul_mem_left (y k) hz)
    have htwo : algebraMap k (A k) 2 ∈ I := by
      rw [map_ofNat,← one_add_one_eq_two]
      simpa only [a,add_assoc,add_sub_cancel_left] using I.sub_mem hE hx
    exact (inferInstance : I.IsPrime).ne_top (I.eq_top_of_isUnit_mem htwo
      ((isUnit_iff_ne_zero.mpr (by norm_num : (2:k) ≠ 0)).map _))
  refine ⟨E,?_⟩
  have hz : down k (z k) ≠ 0 := field_ne (.of (A k)) (z_ne k)
  have hx : down k (x k) ≠ 0 := field_ne (.of (A k)) (xne k)
  rw [geq,ord,Scheme.ord_div _ hx hz,sub_nonneg]
  exact regular_order (.of (A k)) E.val (xne k) h

/-- Two sections of the zero divisor on the same affine open satisfy the
jet condition at one prime, but fail the conclusion at the node. -/
theorem counterexample [CharZero k] :
    ∃ (U : BigOpen (curve k) 2) (E : Prime (curve k))
      (f : Fin 2 → (curve k).F),
      (∀ i, IsSection (0 : Divisor (curve k)) (U.V i).1 1 (f i)) ∧
      (∀ i j, E.val ∈ (U.V i).1 → E.val ∈ (U.V j).1 →
        Local (1 • (0 : Divisor (curve k)) - (0:ℕ) • E.divisor) E.val (f i - f j)) ∧
      ¬ Jet U 0 E 1 0 f := by
  have : IsAffine (curve k).S := inferInstanceAs (IsAffine (Spec (.of (A k))))
  let U : BigOpen (curve k) 2 := {
    V := fun _ => ⟨⊤,isAffineOpen_top _⟩
    nonempty := fun _ => ⟨⟨genericPoint (curve k).S,trivial⟩⟩
    large := fun _ _ => ⟨0,trivial⟩ }
  obtain ⟨E,he⟩ := good k
  let f (i : Fin 2) : (curve k).F := if i = 0 then fraction k else -1
  refine ⟨U,E,f,fun i => ?_,fun i j _ _ => ?_,fun hj => ?_⟩
  · unfold f
    split
    · exact downstairs k
    · exact .inr fun _ _ => by simp [ord]
  · have hg : Local (0 : Divisor (curve k)) E.val (g k) := by
      refine .inr fun P hp => ?_
      rw [samePrime hp,Finsupp.zero_apply,add_zero]
      exact Int.cast_nonneg he
    simp only [one_smul,zero_smul,sub_zero,f]
    split <;> split
    · exact .inl (sub_self _)
    · exact hg
    · rw [← neg_sub]
      simpa only [Local,g,ord,Scheme.ord_neg,neg_eq_zero] using hg
    · exact .inl (sub_self _)
  · obtain ⟨P,hp⟩ := bad k
    have ht := hj.2 0 1 P.val trivial trivial
    change Local (1 • (0 : Divisor (curve k)) - (0:ℕ) • E.divisor) P.val (g k) at ht
    have hh := ht.resolve_left (gne k) P (specializes_refl _)
    simp only [one_smul,zero_smul,sub_zero,Finsupp.zero_apply,add_zero] at hh
    exact hp.not_ge (by exact_mod_cast hh)

end BCHM.Comparison.JetExample
end
