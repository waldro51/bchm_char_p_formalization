module

public import BCHM.Session2.ResolutionFanBase
import BCHM.Session1.Linear
import BCHM.Session4.ExRationalLC
import Mathlib.Tactic.Abel

/-! The adjacent determinant identities recover the individual boundary
divisors as pullbacks of real Cartier divisors. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FanBase
open Session1
variable {k : Type u} [Field k] {X Y Z W : Variety k} {m : ℕ}

def Desc (g : Modification Y Z) (D : Divisor Y) : Prop :=
  ∃ H, RCartier H ∧ PullsTo g H D

variable {g : Modification Y Z} {D G : Divisor Y}

theorem Desc.zero : Desc g 0 :=
  ⟨0,realZero,fun _ => ⟨⊤,0,Fin.elim0,Fin.elim0,trivial,fun i => i.elim0,
    fun P _ => by simp,by simp⟩⟩

theorem Desc.linear (h : Desc g D) (h' : Desc g G) (c : ℝ) : Desc g (D + c • G) := by
  obtain ⟨A,ha,ha'⟩ := h
  obtain ⟨B,hb,hb'⟩ := h'
  exact ⟨_,realAdd ha (realSmul hb c),pullbackLinear g _ _ _ _ ha' hb' c⟩

theorem Desc.add (h : Desc g D) (h' : Desc g G) : Desc g (D+G) := by
  simpa only [one_smul] using h.linear h' 1

theorem Desc.sub (h : Desc g D) (h' : Desc g G) : Desc g (D-G) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.linear h' (-1)

theorem Desc.nat (h : Desc g D) (c : ℕ) : Desc g (c • D) := by
  simpa only [zero_add,Nat.cast_smul_eq_nsmul] using Desc.zero.linear h (c:ℝ)

theorem Desc.int (h : Desc g D) (c : ℤ) : Desc g (c • D) := by
  simpa only [zero_add,Int.cast_smul_eq_zsmul] using Desc.zero.linear h (c:ℝ)

theorem Desc.sum {ι : Type*} {A : ι → Divisor Y} {s : Finset ι}
    (h : ∀ i ∈ s, Desc g (A i)) : Desc g (∑ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun _ e => h _ (Finset.mem_insert_of_mem e))

theorem Desc.over {p : Modification Y X} {q : Modification Z X}
    (hx : IsNormal X.S) (hz : IsNormal Z.S)
    (he : g.f ≫ q.f = p.f) {A : Divisor X} (ha : RCartier A) (hp : PullsTo p A D) :
    Desc g D := by
  obtain ⟨H,hH,hr,_⟩ := pullbackExists hx hz q A ha
  exact ⟨_,hr,fun P => (pullCoeffComposite he hx hz ha hH P _).mpr (hp P)⟩

theorem Desc.prime (hy : IsNormal Y.S) (hz : IsNormal Z.S)
    (P : Prime Y) (h : Desc g P.divisor) :
    ∃ Q : Prime Z, g.f P.val = Q.val ∧ RCartier Q.divisor ∧ PullsTo g Q.divisor P.divisor := by
  obtain ⟨M,hM,hp⟩ := h
  have he := hp.pushesTo hz hy
  have hc : Order.coheight (g.f P.val) = 1 := by
    by_contra h
    have hm : M = 0 := by
      ext Q
      obtain ⟨E,hE,_⟩ := g.primeOver hz Q
      have hne : P ≠ E := by rintro rfl; exact h (by rw [hE]; exact Q.property)
      rw [← he Q E hE]
      simp [Prime.divisor,hne]
    have h0 : PullbackCoeff g 0 P 0 :=
      ⟨⊤,0,Fin.elim0,Fin.elim0,trivial,fun i => i.elim0,fun _ _ => by simp,by simp⟩
    rw [hm] at hp
    have h1 := (hp P).unique h0 hz
    simp [Prime.divisor] at h1
  let Q : Prime Z := ⟨_,hc⟩
  have hq : M = Q.divisor := by
    ext R
    obtain ⟨E,hE,_⟩ := g.primeOver hz R
    have heq : P = E ↔ Q = R :=
      ⟨fun e => Subtype.ext ((congrArg (fun L : Prime Y => g.f L.val) e).trans hE),
       fun e => (g.primeOver hz R).unique (congrArg Subtype.val e) hE⟩
    rw [← he R E hE]
    simp [Prime.divisor,Finsupp.single_apply,heq]
  exact ⟨Q,rfl,hq ▸ hM,hq ▸ hp⟩

variable (F : Fan m) (E : Fin (m+1) → Prime Y)

theorem recover (hf : Desc g (first F E)) (hs : Desc g (second F E))
    (h : ∀ i, Desc g (part F E i)) (j : Fin (m+1)) : Desc g (E j).divisor := by
  have hleft (i : Fin (m+1)) : Desc g (left F E i) := by
    have he := h i
    rw [part_left] at he
    simpa only [sub_add_cancel] using he.add (hf.nat (F.v i).2)
  suffices he : ∀ n : ℕ, ∀ j : Fin (m+1), j.val = n → Desc g (E j).divisor from he _ j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro j hj
    by_cases hj' : j.val < m
    · let i : Fin m := ⟨_,hj'⟩
      have he := hleft i.succ
      unfold left at he
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at he
      have hlt : j < i.succ := Nat.lt_succ_self _
      rw [ite_eq_left hlt,show det (F.v j) (F.v i.succ) = 1 from F.regular i,one_smul] at he
      have he' : Desc g (∑ l ∈ Finset.univ.erase j, if l < i.succ then
          det (F.v l) (F.v i.succ) • (E l).divisor else 0) := by
        refine Desc.sum fun l hl => ?_
        split
        next he =>
          have hle : l.val ≤ j.val := Nat.le_of_lt_succ (show l.val < j.val+1 from he)
          have hlt := lt_of_le_of_ne hle (fun e => (Finset.mem_erase.mp hl).1 (Fin.ext e))
          exact (ih _ (hlt.trans_eq hj) l rfl).int _
        exact .zero
      simpa using he.sub he'
    · have heq : j = Fin.last m := Fin.ext (by simp; omega)
      have hd := hs
      unfold second at hd
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        show (F.v j).2 = 1 by rw [heq,F.last],one_smul] at hd
      have hd' : Desc g (∑ l ∈ Finset.univ.erase j, (F.v l).2 • (E l).divisor) := by
        refine Desc.sum fun l hl => ?_
        have hle : l.val ≤ j.val := by rw [heq]; exact Fin.le_last l
        have hlt := lt_of_le_of_ne hle (fun e => (Finset.mem_erase.mp hl).1 (Fin.ext e))
        exact (ih _ (hlt.trans_eq hj) l rfl).nat _
      simpa using hd.sub hd'

end BCHM.Comparison.FanBase
end
end
