module

public import BCHM.Session2.Residues
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A remainder of strictly larger central weight still has nonnegative
weight at a sufficiently distant regular neighbour. The bound is the
old pole along the second axis, independent of the chosen subdivision. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}

theorem neighbour {l r i j a b c d : ℕ} (ha : 0 < a) (h : det (a,b) (c,d) = 1)
    (hc : r ≤ c) (hi : a*l+b*r < a*i+b*j) : c*l+d*r ≤ c*i+d*j := by
  change (a:ℤ)*d-b*c = 1 at h
  have he : (a:ℤ)*((c:ℤ)*i+d*j-(c*l+d*r)) =
      (c:ℤ)*(a*i+b*j-(a*l+b*r))+j-r := by
    linear_combination ((j:ℤ)-r)*h
  have h₁ : (1:ℤ) ≤ (a:ℤ)*i+b*j-(a*l+b*r) := by
    have : (a:ℤ)*l+b*r < (a:ℤ)*i+b*j := by exact_mod_cast hi
    omega
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg c)
  rw [mul_one] at h₂
  have h₃ : (0:ℤ) ≤ (a:ℤ)*((c:ℤ)*i+d*j-(c*l+d*r)) := by rw [he];omega
  have h₄ := nonneg_of_mul_nonneg_right h₃ (show (0:ℤ) < a by exact_mod_cast ha)
  exact_mod_cast sub_nonneg.mp h₄

variable {f : X.F} {l r d : ℕ} {c : ℕ → ℕ → G.G.F} {q : Modification Y X} {E : Prime Y}

theorem pullRegular (a : X.F) (ha : Reg C.x a) (he : q.f E.val ⤳ C.x) :
    Reg E.val (q.pull a) := by
  obtain ⟨u,hu⟩ := ha
  let v := X.S.presheaf.stalkSpecializes he u
  have hv : algebraMap _ X.S.functionField v = a := by
    have hη : genericPoint X.S ⤳ q.f E.val := (genericPoint_spec X.S).specializes trivial
    exact (congrArg (fun g => (g : X.S.presheaf.stalk C.x ⟶ X.S.functionField) u)
      (X.S.presheaf.stalkSpecializes_comp hη he)).trans hu
  exact ⟨_,(q.pull_stalk E.val v).trans (congrArg q.pull hv)⟩

private theorem order_term (hY : IsNormal Y.S) (he : q.f E.val ⤳ C.x)
    (a : X.F) (ha : Reg C.x a) (ha' : a ≠ 0) (i j : ℕ)
    {u v : ℕ} (ht : ord E (q.pull C.t) = u) (hu : ord E (q.pull C.u) = v)
    (hi : u*l+v*r+d ≤ u*i+v*j) :
    (d:ℤ) ≤ ord E (q.pull (a*C.t^i*C.u^j)/(q.pull C.t^l*q.pull C.u^r)) := by
  have := primeDVR hY E
  have h₀ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp (pullRegular a ha he)
  have ht' : q.pull C.t ≠ 0 := (map_ne_zero _).mpr C.divt.1
  have hu' : q.pull C.u ≠ 0 := (map_ne_zero _).mpr C.divu.1
  have h₁ : q.pull a ≠ 0 := (map_ne_zero _).mpr ha'
  unfold ord at ht hu
  rw [map_mul,map_mul,map_pow,map_pow,ord,
    Scheme.ord_div _ (mul_ne_zero (mul_ne_zero h₁ (pow_ne_zero _ ht')) (pow_ne_zero _ hu'))
      (mul_ne_zero (pow_ne_zero _ ht') (pow_ne_zero _ hu')),
    Scheme.ord_mul (mul_ne_zero h₁ (pow_ne_zero _ ht')) (pow_ne_zero _ hu'),
    Scheme.ord_mul h₁ (pow_ne_zero _ ht'),Scheme.ord_mul (pow_ne_zero _ ht') (pow_ne_zero _ hu'),
    Scheme.ord_pow,Scheme.ord_pow,Scheme.ord_pow,Scheme.ord_pow,ht,hu]
  have h₂ : (u:ℤ)*l+v*r+d ≤ (u:ℤ)*i+v*j := by exact_mod_cast hi
  linarith

private theorem expansion (hY : IsNormal Y.S) (he : q.f E.val ⤳ C.x)
    (hf : Initial G J.a J.b (J.a*l+J.b*r+1) (f*(C.t^l*C.u^r)) c)
    {u v : ℕ} (ht : ord E (q.pull C.t) = u) (hu : ord E (q.pull C.u) = v)
    (hh : ∀ i j, J.a*l+J.b*r < J.a*i+J.b*j → u*l+v*r+d ≤ u*i+v*j)
    (S : AddSubgroup Y.F) (hs : ∀ a : Y.F, a ≠ 0 → (d:ℤ) ≤ ord E a → a ∈ S) :
    q.pull f ∈ S := by
  obtain ⟨M,w,_,hw,hf⟩ := hf
  have hn : q.pull C.t^l*q.pull C.u^r ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).mpr C.divt.1))
      (pow_ne_zero _ ((map_ne_zero _).mpr C.divu.1))
  have hd : q.pull f = q.pull (f*(C.t^l*C.u^r))/(q.pull C.t^l*q.pull C.u^r) := by
    rw [map_mul,map_mul,map_pow,map_pow,mul_div_cancel_right₀ _ hn]
  rw [hd,hf,map_sum,Finset.sum_div]
  refine S.sum_mem fun i _ => ?_
  rw [map_sum,Finset.sum_div]
  refine S.sum_mem fun j _ => ?_
  by_cases hz : w i j = 0
  · rw [hz,zero_mul,zero_mul,map_zero,zero_div]
    exact S.zero_mem
  obtain ⟨a,ha,_⟩ := (hw i j).1
  exact hs _ (div_ne_zero ((map_ne_zero _).mpr (mul_ne_zero (mul_ne_zero hz
    (pow_ne_zero _ C.divt.1)) (pow_ne_zero _ C.divu.1))) hn)
    (order_term hY he _ ⟨a,ha⟩ hz i j ht hu
      (hh i j (not_lt.mp (fun h => hz ((hw i j).2 h)))))

theorem near (hY : IsNormal Y.S) (he : q.f E.val ⤳ C.x)
    (hf : Initial G J.a J.b (J.a*l+J.b*r+1) (f*(C.t^l*C.u^r)) c)
    {u v : ℕ} (ht : ord E (q.pull C.t) = u) (hu : ord E (q.pull C.u) = v)
    (hd : det (J.a,J.b) (u,v) = 1) (hr : r ≤ u) : Reg E.val (q.pull f) := by
  have := primeDVR hY E
  have ha : 0 < J.a := Nat.div_pos (Nat.le_of_dvd J.pos.2 (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_left _ J.pos.1)
  exact expansion (d := 0) hY he hf ht hu (fun _ _ hi => neighbour ha hd hr hi)
    (algebraMap (Y.S.presheaf.stalk E.val) Y.S.functionField).range.toAddSubgroup
    (fun a _ h => (Scheme.exists_algebraMap_eq_iff_ord_nonneg a).mpr h)

theorem centre {Z : Variety k} (hY : IsNormal Y.S) (he : q.f E.val ⤳ C.x)
    (hf : Initial G J.a J.b (J.a*l+J.b*r+1) (f*(C.t^l*C.u^r)) c)
    (ht : ord E (q.pull C.t) = J.a) (hu : ord E (q.pull C.u) = J.b)
    (ν : Normalization E Z) : RestrictsFunction ν.ι (q.pull f) 0 := by
  let S : AddSubgroup Y.F := {
    carrier := {a | RestrictsFunction ν.ι a 0}
    zero_mem' := ⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩
    add_mem' := fun h h' => by simpa only [Set.mem_ofPred_eq,zero_add] using restrictAdd h h'
    neg_mem' := fun h => by
      obtain ⟨b,hb,hb'⟩ := h
      exact ⟨-b,by rw [map_neg,hb],by rw [map_neg,hb',neg_zero]⟩ }
  exact expansion (d := 1) hY he hf ht hu (fun _ _ h => h) S
    (fun _ hn h => (restrictZeroIff hY ν hn).mpr h)

end BCHM.Comparison.Sector
end
