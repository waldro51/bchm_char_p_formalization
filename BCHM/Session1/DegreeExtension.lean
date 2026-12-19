module

public import BCHM.Session1.DegreeDiagonal
public import BCHM.Session1.IntersectionData
import BCHM.Session1.ProjectiveAmple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polarization on pairs and extension to real Cartier restrictions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Pointwise Topology
universe u
namespace BCHM.Session1.Degree
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y U : Variety k}
  {π : X.S ⟶ U.S} {D H : Divisor X} {G : Divisor Y}
  {f : Y.S ⟶ X.S} {e : X.F →+* Y.F}

variable {ρ : Y.S ⟶ U.S} {n : ℕ}
  {I : (Fin n → Divisor X) → ℝ} {J : (Fin n → Divisor Y) → ℝ}

private def Paired (π : X.S ⟶ U.S) (f : Y.S ⟶ X.S) (P : Divisor X × Divisor Y) : Prop :=
  IntegralAmple π P.1 ∧ RestrictsCartier f P.1 P.2

private lemma base_pair (hx : IsNormal X.S) (hπ : ProjectiveOver π) (f : Y.S ⟶ X.S) :
    ∃ P, Paired π f P := by
  obtain ⟨D,h,_⟩ := effectiveAmple hx hπ
  obtain ⟨G,hg⟩ := restrictCartier_exists hx f h.1
  exact ⟨(D,G),⟨h.1,ampleOfCartier h⟩,hg⟩

private lemma polar_pairs (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (hi : Normalized π I) (hj : Normalized ρ J) (d : ℝ)
    (h : ∀ D G, IntegralAmple π D → RestrictsCartier f D G →
      J (fun _ => G) = d * I (fun _ => D))
    (P : Fin n → Divisor X × Divisor Y) (hp : ∀ i, Paired π f (P i)) :
    J (Prod.snd ∘ P) = d * I (Prod.fst ∘ P) := by
  let V := fun A : Fin n → Divisor X × Divisor Y =>
    J (Prod.snd ∘ A) - d * I (Prod.fst ∘ A)
  have ha (a b : Divisor X × Divisor Y) (ha : Paired π f a) (hb : Paired π f b) :
      Paired π f (a+b) := ⟨ha.1.add hb.1,restrict_add ha.2 hb.2⟩
  have hl : Polar.Separate (Paired π f) V := by
    intro A hA i a b ha hb
    have e₁ := hi.linear (Prod.fst ∘ A) i a.1 b.1 1
      (fun j => realCartier (hA j).1.1) (realCartier ha.1.1) (realCartier hb.1.1)
    have e₂ := hj.linear (Prod.snd ∘ A) i a.2 b.2 1
      (fun j => realCartier (hA j).2.2.1) (realCartier ha.2.2.1) (realCartier hb.2.2.1)
    simp only [one_smul,one_mul] at e₁ e₂
    simp only [V,Function.comp_update,Prod.fst_add,Prod.snd_add,e₁,e₂]
    ring
  have hs (e : Equiv.Perm (Fin n)) : V (P ∘ e) = V P := by
    unfold V
    rw [← Function.comp_assoc,← Function.comp_assoc Prod.fst,hj.symmetric,hi.symmetric]
  obtain ⟨x,hx'⟩ := base_pair hx hπ f
  have hd (a : Divisor X × Divisor Y) (ha : Paired π f a) : V (fun _ => a) = 0 :=
    sub_eq_zero.mpr (h _ _ ha.1 ha.2)
  have he := diff_on (f := fun z => V (fun _ => z)) (g := fun _ => (0 : ℝ)) hd ha P hp hx'
  have hz (r : ℕ) (P : Fin r → Divisor X × Divisor Y) (x) :
      Polar.diff (fun _ => 0) P x = 0 := by
    induction r generalizing x with
    | zero => rfl
    | succ r ih => rw [Polar.diff,ih,ih,sub_zero]
  rw [Polar.diff_diagonal ha hl hp hx',Polar.symSum_eq hs,hz] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'))

private lemma extend_slot (hx : IsNormal X.S) (hu : IsIso U.toSpec) (hπ : ProjectiveOver π)
    (f : Y.S ⟶ X.S) (v : Divisor X → Divisor Y → ℝ)
    (hl : ∀ (A B : Divisor X) (C D : Divisor Y) (c : ℝ), RCartier A → RCartier B →
      RCartier C → RCartier D → v (A + c • B) (C + c • D) = v A C + c * v B D)
    (h : ∀ A B, IntegralAmple π A → RestrictsCartier f A B → v A B = 0)
    {D : Divisor X} {G : Divisor Y} (hd : Restricts f D G) :
    v D G = 0 := by
  obtain ⟨⟨M,N⟩,hm,hn⟩ := base_pair hx hπ f
  have hh (A : Divisor X) (B : Divisor Y) (hr : RestrictsCartier f A B) : v A B = 0 := by
    obtain ⟨m,hmp,ha⟩ := ((eventually_gt_atTop 0).and (ample_twists hx hu hm hr.1)).exists
    have ht := restrict_nat hn m
    have he := hl A _ B _ 1 (realCartier hr.1) (realCartier ht.1) (realCartier hr.2.1)
      (realCartier ht.2.1)
    rw [one_smul,one_smul,h _ _ ha (restrict_add hr ht),h _ _ (hm.multiple hmp) ht,
      mul_zero,add_zero] at he
    exact he.symm
  obtain ⟨r,c,A,B,hAB,rfl,rfl⟩ := hd
  have hs (s : Finset (Fin r)) : v (∑ i ∈ s, c i • A i) (∑ i ∈ s, c i • B i) = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using hh _ _ (restrict_zero f)
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm,add_comm (c i • B i),
        hl _ _ _ _ _ (realSum _ _ fun j => realSmul (realCartier (hAB j).1) _)
          (realCartier (hAB i).1) (realSum _ _ fun j => realSmul (realCartier (hAB j).2.1) _)
          (realCartier (hAB i).2.1),hh _ _ (hAB i),ih,mul_zero,add_zero]
  exact hs _

theorem projection [Algebra X.F Y.F] [IsScalarTower k X.F Y.F] [Module.Finite X.F Y.F]
    (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hpx : IsHProjective X.toSpec) (hpy : IsHProjective Y.toSpec)
    (hu : IsIso U.toSpec) (hπ : ProjectiveOver π) (hρ : ProjectiveOver ρ)
    (dx : topologicalKrullDim X.S = n) (dy : topologicalKrullDim Y.S = n)
    (hi : Normalized π I) (hj : Normalized ρ J)
    (he : Compatible f (algebraMap X.F Y.F))
    (D : Fin n → Divisor X) (G : Fin n → Divisor Y) (h : ∀ i, Restricts f (D i) (G i)) :
    J G = (Module.finrank X.F Y.F : ℝ) * I D := by
  let d : ℝ := Module.finrank X.F Y.F
  have aux (s : Finset (Fin n)) (A : Fin n → Divisor X) (B : Fin n → Divisor Y)
      (ha : ∀ i ∈ s, Restricts f (A i) (B i))
      (hb : ∀ i, i ∉ s → Paired π f (A i,B i)) :
      J B = d * I A := by
    induction s using Finset.induction_on generalizing A B with
    | empty =>
      exact polar_pairs hx hπ hi hj d
        (fun _ _ => diagonal hx hy hpx hpy hu hπ hρ dx dy hi hj he)
        (fun i => (A i,B i)) (fun i => hb i (by simp))
    | @insert i s hi' ih =>
      have hr (j) : RCartier (A j) ∧ RCartier (B j) := by
        by_cases hj : j ∈ insert i s
        · obtain ⟨r,c,M,N,h,e₁,e₂⟩ := ha j hj
          exact ⟨⟨r,c,M,fun l => (h l).1,e₁⟩,⟨r,c,N,fun l => (h l).2.1,e₂⟩⟩
        exact ⟨realCartier (hb j hj).1.1,realCartier (hb j hj).2.2.1⟩
      let v := fun a b => J (Function.update B i b) - d * I (Function.update A i a)
      have hv (a b : Divisor X) (u w : Divisor Y) (c : ℝ) (h₁ : RCartier a)
          (h₂ : RCartier b) (h₃ : RCartier u) (h₄ : RCartier w) :
          v (a + c • b) (u + c • w) = v a u + c * v b w := by
        unfold v
        rw [hj.linear B _ _ _ _ (fun j => (hr j).2) h₃ h₄,
          hi.linear A _ _ _ _ (fun j => (hr j).1) h₁ h₂]
        ring
      have hw (a b) (hm : IntegralAmple π a) (hn : RestrictsCartier f a b) : v a b = 0 := by
        apply sub_eq_zero.mpr
        apply ih
        · intro j hjs
          have hji : j ≠ i := fun e => hi' (e ▸ hjs)
          rw [Function.update_of_ne hji,Function.update_of_ne hji]
          exact ha j (Finset.mem_insert_of_mem hjs)
        · intro j hjs
          by_cases e : j = i
          · subst j
            rw [Function.update_self,Function.update_self]
            exact ⟨hm,hn⟩
          rw [Function.update_of_ne e,Function.update_of_ne e]
          exact hb j (by simp [e,hjs])
      have hv' := extend_slot hx hu hπ f v hv hw (ha i (Finset.mem_insert_self ..))
      simpa only [v,Function.update_eq_self,sub_eq_zero] using hv'
  exact aux Finset.univ D G (fun i _ => h i) (by simp)

end BCHM.Session1.Degree
end
