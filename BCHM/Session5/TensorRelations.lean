module

public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-! Finite fields of definition for relations between two embedded fields.
We choose coefficients in a set of ideal generators, so that even in
positive characteristic the argument works with arbitrary linear maps. -/
@[expose] public noncomputable section
open scoped TensorProduct Classical
universe u
namespace BCHM.NR.TensorRelations
variable {k A E Ω : Type u} [Field k] [Field A] [Field E] [Field Ω]
  [Algebra k A] [Algebra k E] [Algebra k Ω]

def Good (f : A →ₗ[k] A) (x : A ⊗[k] E) : Prop :=
  ∀ y, f.rTensor E (y*x) = f.rTensor E y * x

variable {f : A →ₗ[k] A} {x y : A ⊗[k] E}

theorem goodPure (a : A) (e : E) (h : ∀ b, f (b*a) = f b*a) : Good f (a ⊗ₜ[k] e) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [add_mul,map_add,hx,hy,map_add,add_mul]
  | tmul b c => rw [Algebra.TensorProduct.tmul_mul_tmul,LinearMap.rTensor_tmul,h,
      LinearMap.rTensor_tmul,Algebra.TensorProduct.tmul_mul_tmul]

theorem goodOne (f : A →ₗ[k] A) : Good f (1 : A ⊗[k] E) := fun y => by rw [mul_one,mul_one]

theorem Good.add (hx : Good f x) (hy : Good f y) : Good f (x+y) := by
  intro z
  rw [mul_add,map_add,hx,hy,mul_add]

theorem Good.mul (hx : Good f x) (hy : Good f y) : Good f (x*y) := by
  intro z
  rw [← mul_assoc,hy,hx,mul_assoc]

private theorem coefficients (x : A ⊗[k] E) :
    ∃ s : Finset A, ∀ f : A →ₗ[k] A, (∀ a ∈ s, ∀ b, f (b*a) = f b*a) → Good f x := by
  induction x using TensorProduct.inductionOn with
  | tmul a e =>
    exact ⟨{a},fun f h => goodPure a e (h _ (Finset.mem_singleton_self a))⟩
  | add x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    exact ⟨s ∪ t,fun f h => (hs f fun a ha => h a (Finset.mem_union_left _ ha)).add
      (ht f fun a ha => h a (Finset.mem_union_right _ ha))⟩

theorem finiteRelations [Algebra.EssFiniteType k E] (v : A ⊗[k] E →ₐ[k] Ω) :
    ∃ s : Finset A, ∀ f : A →ₗ[k] A, (∀ a ∈ s, ∀ b, f (b*a) = f b*a) →
      ∀ x, v x = 0 → v (f.rTensor E x) = 0 := by
  have := Algebra.EssFiniteType.isNoetherianRing A (A ⊗[k] E)
  obtain ⟨F,hF⟩ := IsNoetherian.noetherian (RingHom.ker v.toRingHom)
  choose s hs using coefficients (k := k) (A := A) (E := E)
  refine ⟨F.biUnion s,fun f hf x hx => ?_⟩
  have hm : x ∈ Submodule.span (A ⊗[k] E) (F : Set (A ⊗[k] E)) := by
    rw [hF]
    exact RingHom.mem_ker.mpr hx
  suffices ∀ y, v (f.rTensor E (y*x)) = 0 by simpa using this 1
  clear hx
  induction hm using Submodule.span_induction with
  | mem z hz =>
    have hg : Good f z := hs z f fun a ha => hf _ (Finset.mem_biUnion.mpr ⟨z,hz,ha⟩)
    have he : v z = 0 := RingHom.mem_ker.mp (show z ∈ RingHom.ker v.toRingHom by
      rw [← hF]
      exact Submodule.subset_span hz)
    intro y
    rw [hg,map_mul,he,mul_zero]
  | zero => intro y; rw [mul_zero,map_zero,map_zero]
  | add x y _ _ ih jh => intro z; rw [mul_add,map_add,map_add,ih,jh,zero_add]
  | smul a x _ ih => intro z; rw [smul_eq_mul,← mul_assoc,ih]

variable (v : A ⊗[k] E →ₐ[k] Ω) (f : A →ₗ[k] A)

def Ratio (t : Ω) : Prop :=
  ∃ p q : A ⊗[k] E, Good f p ∧ Good f q ∧ v q ≠ 0 ∧ v p = t * v q

theorem ratioOfGood (p : A ⊗[k] E) (hp : Good f p) : Ratio v f (v p) :=
  ⟨p,1,hp,goodOne _,by simp,by simp⟩

variable {v f} {t u : Ω}

theorem Ratio.add (ht : Ratio v f t) (hu : Ratio v f u) : Ratio v f (t+u) := by
  obtain ⟨a,b,ha,hb,hb',he⟩ := ht
  obtain ⟨c,d,hc,hd,hd',he'⟩ := hu
  refine ⟨a*d+c*b,b*d,(ha.mul hd).add (hc.mul hb),hb.mul hd,?_,?_⟩
  · rw [map_mul]
    exact mul_ne_zero hb' hd'
  rw [map_add,map_mul,map_mul,map_mul,he,he']
  ring

theorem Ratio.mul (ht : Ratio v f t) (hu : Ratio v f u) : Ratio v f (t*u) := by
  obtain ⟨a,b,ha,hb,hb',he⟩ := ht
  obtain ⟨c,d,hc,hd,hd',he'⟩ := hu
  refine ⟨a*c,b*d,ha.mul hc,hb.mul hd,?_,?_⟩
  · rw [map_mul]
    exact mul_ne_zero hb' hd'
  rw [map_mul,map_mul,he,he']
  ring

theorem Ratio.inv (ht : Ratio v f t) : Ratio v f t⁻¹ := by
  obtain ⟨a,b,ha,hb,hb',he⟩ := ht
  by_cases h : t = 0
  · rw [h,inv_zero]
    exact ⟨a,b,ha,hb,hb',h ▸ he⟩
  refine ⟨b,a,hb,ha,by rw [he]; exact mul_ne_zero h hb',?_⟩
  rw [he,inv_mul_cancel_left₀ h]

theorem commonDenominator {n : ℕ} {w : Fin n → Ω}
    (h : ∀ i, Ratio v f (w i)) (s : Finset (Fin n)) :
    ∃ q, Good f q ∧ v q ≠ 0 ∧ ∀ i ∈ s, ∃ p, Good f p ∧ v p = w i * v q := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,goodOne _,by simp,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨a,b,ha,hb,hb',he⟩ := h i
    obtain ⟨q,hq,hq',hh⟩ := ih
    refine ⟨b*q,hb.mul hq,by rw [map_mul]; exact mul_ne_zero hb' hq',fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨a*q,ha.mul hq,by rw [map_mul,he,map_mul,mul_assoc]⟩
    obtain ⟨c,hc,hc'⟩ := hh _ hj
    exact ⟨c*b,hc.mul hb,by rw [map_mul,hc',map_mul,mul_assoc,mul_comm (v q)]⟩

theorem transfer (a : A →ₐ[k] Ω) (hv : ∀ z : A, v (z ⊗ₜ[k] (1:E)) = a z)
    (h : ∀ x, v x = 0 → v (f.rTensor E x) = 0)
    {n : ℕ} {w : Fin n → Ω} (hw : ∀ i, Ratio v f (w i))
    (d : Fin n → A) (he : ∑ i, a (d i) * w i = 0) :
    ∑ i, a (f (d i)) * w i = 0 := by
  obtain ⟨q,_,hq,hh⟩ := commonDenominator hw Finset.univ
  choose p hp hpe using fun i => hh i (Finset.mem_univ _)
  have hz := h (∑ i, (d i ⊗ₜ[k] (1:E)) * p i) (by
    simp only [map_sum,map_mul,hv,hpe,← mul_assoc,← Finset.sum_mul,he,zero_mul])
  unfold Good at hp
  simp only [map_sum,hp,LinearMap.rTensor_tmul,map_mul,hv,hpe,← mul_assoc,
    ← Finset.sum_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_right hq

/-- After adjoining finitely many coefficients, scalar extension from L
to A preserves independence in the compositum of L with E. -/
theorem finiteDefinition [Algebra.EssFiniteType k E] (a : A →ₐ[k] Ω) (e : E →ₐ[k] Ω) :
    ∃ s : Finset A, ∀ L : IntermediateField k Ω, L ≤ a.fieldRange →
      (∀ z ∈ s, a z ∈ L) → ∀ (n : ℕ) (w : Fin n → Ω),
      (∀ i, w i ∈ IntermediateField.adjoin L (Set.range e)) →
      (∀ c : Fin n → L, ∑ i, (c i).val * w i = 0 → ∀ i, c i = 0) →
      ∀ d : Fin n → A, ∑ i, a (d i) * w i = 0 → ∀ i, d i = 0 := by
  let v : A ⊗[k] E →ₐ[k] Ω := Algebra.TensorProduct.lift a e fun _ _ => mul_comm _ _
  have hv (z : A) : v (z ⊗ₜ[k] (1:E)) = a z := by
    change a z * e 1 = _
    rw [map_one,mul_one]
  obtain ⟨s,hs⟩ := finiteRelations v
  refine ⟨s,fun L hL hl n w hw hi d he i => ?_⟩
  let B := L.comap a
  by_contra hn
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one B hn
  let f : A →ₗ[k] A := (B.val.toLinearMap).comp (g.restrictScalars k)
  have hf (z : A) (hz : a z ∈ L) (b : A) : f (b*z) = f b*z := by
    let t : B := ⟨z,hz⟩
    rw [mul_comm,mul_comm (f b)]
    change (g (t • b)).val = (t * g b).val
    rw [map_smul,smul_eq_mul]
  have hr (z : Ω) (hz : z ∈ IntermediateField.adjoin L (Set.range e)) : Ratio v f z := by
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨x,rfl⟩ := hx
      have hh : v ((1:A) ⊗ₜ[k] x) = e x := by
        change a 1 * e x = _
        rw [map_one,one_mul]
      rw [← hh]
      exact ratioOfGood _ _ _ (goodPure _ _ fun b => by rw [mul_one,mul_one])
    | algebraMap x =>
      obtain ⟨t,ht⟩ := AlgHom.mem_fieldRange.mp (hL x.property)
      change Ratio v f x.val
      rw [← ht,← hv]
      exact ratioOfGood _ _ _ (goodPure _ _ (hf t (ht.symm ▸ x.property)))
    | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
    | inv _ _ h => exact h.inv
    | mul _ _ _ _ h₁ h₂ => exact h₁.mul h₂
  have h := transfer a hv (hs f fun z hz => hf z (hl z hz)) (fun j => hr _ (hw j)) d he
  let c : Fin n → L := fun j => ⟨a (g (d j)),(g (d j)).property⟩
  have hz : a (g (d i)) = 0 := congrArg Subtype.val (hi c h i)
  rw [hg,IntermediateField.coe_one,map_one] at hz
  exact one_ne_zero hz

end BCHM.NR.TensorRelations
end
