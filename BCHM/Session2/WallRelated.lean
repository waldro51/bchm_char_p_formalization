module

import BCHM.Session2.ResolutionPencilGeo
public import BCHM.Session2.WallLift
public import BCHM.Session2.WallFirst
import BCHM.Session2.RestrictedOrders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Comparison on a punctured ample model. Bounded cost on the old side
forces each generator to be regular in the restricted weight on the new
normalization. Only the prime valuations have to agree. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W Y Z : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {S : Side C D.S} {F : Prime Y} {M : Divisor Y}

structure Related (C : Crossing D) (F : Prime Y) (M : Divisor Y) where
  normal : IsNormal Y.S
  field : X.F ≃+* Y.F
  order : ∀ f : X.F, ord F (field f) = ord D.S f
  forward : ∀ (n : ℕ) (f : X.F), f ∈ Sections (n • C.P) → field f ∈ Sections (n • M)

namespace Related
variable (R : Related C F M) (ν : Normalization F Z)
variable {u v : S.U.F} {f g : X.F} {s t : Z.F}

def Pairs (S : Side C D.S) (u : S.U.F) (s : Z.F) : Prop :=
  ∃ f : X.F, RestrictsFunction S.ν.ι f u ∧ RestrictsFunction ν.ι (R.field f) s

theorem residue (h : RestrictsFunction S.ν.ι f u) :
    ∃ s : Z.F, RestrictsFunction ν.ι (R.field f) s := by
  have := primeDVR R.normal F
  have := primeDVR D.dlt.1.2.1.1 D.S
  apply restrictOfReg ν
  apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
  change 0 ≤ ord F (R.field f)
  rw [R.order]
  obtain ⟨a,ha,_⟩ := h
  have hr : Reg (S.ν.ι (genericPoint S.U.S)) f := ⟨a,ha⟩
  rw [S.ν.generic] at hr
  exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp hr

theorem paired (S : Side C D.S) (u : S.U.F) : ∃ s, R.Pairs ν S u s := by
  obtain ⟨f,hf⟩ := S.ν.birational u
  obtain ⟨s,hs⟩ := R.residue ν hf
  exact ⟨s,f,hf,hs⟩

theorem sameZero (hf : RestrictsFunction S.ν.ι f u)
    (hs : RestrictsFunction ν.ι (R.field f) s) : u = 0 ↔ s = 0 := by
  by_cases h : f = 0
  · subst f
    rw [map_zero] at hs
    have h₁ := restrictUnique hf (show RestrictsFunction S.ν.ι 0 0 from
      ⟨0,map_zero _,map_zero (S.ν.ι.stalkMap _).hom⟩)
    have h₂ := restrictUnique hs (show RestrictsFunction ν.ι 0 0 from
      ⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩)
    simp [h₁,h₂]
  have h₁ := restrictZeroIff D.dlt.1.2.1.1 S.ν h
  have h₂ := restrictZeroIff R.normal ν ((map_ne_zero R.field).mpr h)
  rw [R.order] at h₂
  constructor
  · rintro rfl
    exact restrictUnique hs (h₂.mpr (h₁.mp hf))
  rintro rfl
  exact restrictUnique hf (h₁.mpr (h₂.mp hs))

theorem same (hf : RestrictsFunction S.ν.ι f u) (hg : RestrictsFunction S.ν.ι g v)
    (hs : RestrictsFunction ν.ι (R.field f) s) (ht : RestrictsFunction ν.ι (R.field g) t) :
    u = v ↔ s = t := by
  have he : RestrictsFunction ν.ι (R.field (f-g)) (s-t) := by
    rw [map_sub];exact PencilRoots.restrictSub hs ht
  simpa only [sub_eq_zero] using R.sameZero ν (restrictSub hf hg) he

theorem backward (hs : R.Pairs ν S u s) (hf : RestrictsFunction ν.ι (R.field f) s) :
    RestrictsFunction S.ν.ι f u := by
  have := primeDVR R.normal F
  have := primeDVR D.dlt.1.2.1.1 D.S
  have hr : Reg D.S.val f := by
    apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
    change 0 ≤ ord D.S f
    rw [← R.order]
    obtain ⟨a,ha,_⟩ := hf
    have hr : Reg (ν.ι (genericPoint Z.S)) (R.field f) := ⟨a,ha⟩
    rw [ν.generic] at hr
    exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp hr
  obtain ⟨v,hv⟩ := restrictOfReg S.ν hr
  obtain ⟨g,hg,ht⟩ := hs
  rw [(R.same ν hv hg hf ht).mpr rfl] at hv
  exact hv

theorem powers (h : R.Pairs ν S u s) (n : ℕ) : R.Pairs ν S (u^n) (s^n) := by
  obtain ⟨f,hf,hs⟩ := h
  exact ⟨f^n,restrictPow hf n,by rw [map_pow];exact restrictPow hs n⟩

theorem times (h : R.Pairs ν S u s) (h' : R.Pairs ν S v t) :
    R.Pairs ν S (u*v) (s*t) := by
  obtain ⟨f,hf,hs⟩ := h
  obtain ⟨g,hg,ht⟩ := h'
  exact ⟨f*g,restrictMul hf hg,by rw [map_mul];exact restrictMul hs ht⟩

theorem nonzero (h : R.Pairs ν S u s) (hu : u ≠ 0) : s ≠ 0 := by
  obtain ⟨f,hf,hs⟩ := h
  exact (R.sameZero ν hf hs).not.mp hu

theorem image (h : R.Pairs ν S u s) (d : ℕ) (hu : u ∈ Image S.ν (d • C.P)) :
    s ∈ Image ν (d • M) := by
  obtain ⟨g,hg,ht⟩ := h
  obtain ⟨f,hf,hu⟩ := hu
  obtain ⟨v,hv⟩ := R.residue ν hu
  exact ⟨R.field f,R.forward d f hf,(R.same ν hu hg hv ht).mp rfl ▸ hv⟩

theorem transfers (h : R.Pairs ν S u s) (hs : S.Valid) {n : ℕ} (hn : 0 < n)
    (hu : S.field u ∈ Sections (n • S.H)) {H : Divisor Z} (hr : Restriction ν.ι M H) :
    s ∈ Sections (n • H) := by
  by_cases hs0 : s = 0
  · exact fun _ => .inl hs0
  obtain ⟨e,b,hb,hcost⟩ := boundedCost hs hn
  obtain ⟨t,ht⟩ := R.paired ν S b
  have ht0 := R.nonzero ν ht hb
  refine fun y => .inr fun Q _ => ?_
  have ho (l : ℕ) : 0 ≤ (l : ℝ)*ord Q s + ord Q t + ((l+e : ℕ)*n : ℕ)*H Q := by
    have h' := R.times ν (R.powers ν h l) ht
    obtain ⟨f,hf,hf'⟩ := R.image ν h' ((l+e)*n) (by rw [mul_smul]; exact hcost _ hu l)
    have hz := restrictionOrder R.normal ν.ι Q _ (mul_ne_zero (pow_ne_zero _ hs0) ht0)
      (hf _) hf' (restrictionNat hr _)
    rw [Finsupp.smul_apply,nsmul_eq_mul,ord,Scheme.ord_mul (pow_ne_zero _ hs0) ht0,
      Scheme.ord_pow] at hz
    push_cast at hz ⊢
    exact hz
  rw [Finsupp.smul_apply,nsmul_eq_mul]
  by_contra! hneg
  have hpos := neg_pos.mpr hneg
  obtain ⟨l,hl⟩ := exists_nat_gt ((ord Q t + (e:ℝ)*n*H Q)/ -((ord Q s:ℝ)+n*H Q))
  have hlt := (div_lt_iff₀ hpos).mp hl
  have hz := ho l
  push_cast at hz
  linarith only [hlt,hz]

end Related
end BCHM.Comparison.WallChart
end
