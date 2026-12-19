module
public import BCHM.Session2.Primitive
import BCHM.Session2.ResolutionFanSurface
import BCHM.Session2.Lattice
import BCHM.Session2.LocalOrders
import BCHM.Divisors
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Expand a germ at the crossing to a specified weighted order. Each
step replaces the coefficients of the current weight by multiples of
the two parameters. The order test prevents any nonzero residue in a
weight strictly below the exceptional order. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilExpansion
open Lattice
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C}
  {a b d : ℕ} {f g : X.F}

theorem unitRatio {x : X.S} {L : Prime X} {M : Divisor X} (hx : IsNormal X.S)
    (he : LocalEquation L.divisor x f) (hm : x ∉ support M)
    (hg : Principal (L.divisor - M) g) : Reg x (f * g⁻¹) := by
  rw [mul_comm]
  apply regFromEquation hx _ _ he
  · refine .inr fun P hP => ?_
    have h0 : M P = 0 := by
      by_contra h
      exact hm (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr h,
        specializes_iff_mem_closure.mp hP⟩)
    have h := hg.2 P
    rw [Finsupp.sub_apply,h0,sub_zero] at h
    simp [h,ord]

theorem split (h : G.reduces f 0) :
    ∃ r s : X.F, Reg C.x r ∧ Reg C.x s ∧ f = r*C.t + s*C.u := by
  obtain ⟨x,y,hxy⟩ := FanBlowup.pair C
  obtain ⟨z,rfl,hz⟩ := h
  rw [← RingHom.mem_ker,G.ker,← hxy.span,Ideal.mem_span_pair] at hz
  obtain ⟨r,s,rfl⟩ := hz
  let v := algebraMap (X.S.presheaf.stalk C.x) X.S.functionField
  have hx := D.dlt.1.2.1.1
  obtain ⟨t,ht⟩ := unitRatio hx hxy.first C.avoids.1 C.divt
  obtain ⟨u,hu⟩ := unitRatio hx hxy.second C.avoids.2 C.divu
  refine ⟨v (r*t),v (s*u),⟨_,rfl⟩,⟨_,rfl⟩,?_⟩
  unfold v
  rw [map_add,map_mul,map_mul,map_mul,map_mul,ht,hu]
  simp only [mul_assoc,inv_mul_cancel₀ C.divt.1,inv_mul_cancel₀ C.divu.1,mul_one]

def Filtered (G : Cut C) (a b d : ℕ) (f : X.F) : Prop :=
  ∃ c, Initial G a b d f c

theorem mono (G : Cut C) (hf : Reg C.x f) (i j : ℕ) (h : d ≤ a*i+b*j) :
    Filtered G a b d (f*C.t^i*C.u^j) := by
  obtain ⟨r,rfl⟩ := hf
  let v := algebraMap (X.S.presheaf.stalk C.x) X.S.functionField
  let w (l m : ℕ) := if l = i ∧ m = j then r else 0
  refine ⟨fun l m => G.res (w l m),d+i+j+1,fun l m => v (w l m),by omega,
    fun l m => ⟨⟨_,rfl,rfl⟩,fun hl => ?_⟩,?_⟩
  · have hn : ¬(l = i ∧ m = j) := by rintro ⟨rfl,rfl⟩;omega
    simp [w,hn]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
    · simp [w,v]
    · intro k _ hk
      simp [w,hk]
  intro k _ hk
  simp [w,hk]

theorem wide (h : Filtered G a b d f) :
    ∃ N : ℕ, ∀ M ≥ N, ∃ w : ℕ → ℕ → X.F,
      (∀ i j, Reg C.x (w i j) ∧ (a*i+b*j < d → w i j = 0)) ∧
      f = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, w i j * C.t^i * C.u^j := by
  obtain ⟨_,N,w,_,hw,he⟩ := h
  refine ⟨N,fun M hM => ⟨fun i j => if i < N ∧ j < N then w i j else 0,fun i j => ?_,?_⟩⟩
  · dsimp only
    split
    · obtain ⟨r,hr,_⟩ := (hw i j).1
      exact ⟨⟨r,hr⟩,(hw i j).2⟩
    exact ⟨⟨0,map_zero _⟩,fun _ => rfl⟩
  rw [he]
  have hle : Finset.range N ⊆ Finset.range M := Finset.range_mono hM
  rw [← Finset.sum_subset hle (f := fun i => ∑ j ∈ Finset.range M,
    (if i < N ∧ j < N then w i j else 0) * C.t^i * C.u^j) (by
      intro i _ hi
      simp [Finset.mem_range] at hi
      simp [not_lt.mpr hi])]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_subset hle (f := fun j =>
    (if i < N ∧ j < N then w i j else 0) * C.t^i * C.u^j) (by
      intro j _ hj
      simp [Finset.mem_range] at hj
      simp [not_lt.mpr hj])]
  exact Finset.sum_congr rfl fun j hj => by
    rw [if_pos ⟨Finset.mem_range.mp hi,Finset.mem_range.mp hj⟩]

theorem add (hf : Filtered G a b d f) (hg : Filtered G a b d g) :
    Filtered G a b d (f+g) := by
  obtain ⟨m,hm⟩ := wide hf
  obtain ⟨n,hn⟩ := wide hg
  let N := m+n+d+1
  obtain ⟨u,hu,he⟩ := hm N (by omega)
  obtain ⟨v,hv,he'⟩ := hn N (by omega)
  choose z hz using fun i j => (show Reg C.x (u i j + v i j) from
    (InitialForm.germs C.x).add_mem (hu i j).1 (hv i j).1)
  refine ⟨fun i j => G.res (z i j),N,fun i j => u i j + v i j,by omega,
    fun i j => ⟨⟨_,hz i j,rfl⟩,fun h => by simp only [(hu i j).2 h,(hv i j).2 h,add_zero]⟩,?_⟩
  simp only [he,he',add_mul,Finset.sum_add_distrib]

theorem sum {ι : Type*} (s : Finset ι) {w : ι → X.F}
    (h : ∀ i ∈ s, Filtered G a b d (w i)) : Filtered G a b d (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨0,d+1,0,by omega,fun i j => ⟨⟨0,map_zero _,map_zero _⟩,fun _ => rfl⟩,by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem expand (B : Pencil J) (hb : B.Properties) (G : Cut C)
    (hf : Reg C.x f) (d : ℕ) (ho : (d:ℤ) ≤ ord B.E (B.r.pull f)) :
    ∃ c, Initial G J.a J.b d f c := by
  have hg : 0 < J.g := Nat.gcd_pos_of_pos_left _ J.pos.1
  have ha : 0 < J.a := Nat.div_pos (Nat.le_of_dvd J.pos.2 (Nat.gcd_dvd_right _ _)) hg
  have hb' : 0 < J.b := Nat.div_pos (Nat.le_of_dvd J.pos.1 (Nat.gcd_dvd_left _ _)) hg
  change Filtered G J.a J.b d f
  induction d with
  | zero => simpa using mono (a := J.a) (b := J.b) (d := 0) G hf 0 0 (by simp)
  | succ d ih =>
    obtain ⟨c,hc⟩ := ih (by omega)
    have hzero (i j : ℕ) (h : J.a*i+J.b*j = d) : c i j = 0 := by
      by_contra hu
      have := (Primitive.order B hb G d c hc ⟨i,j,h,hu⟩).2
      omega
    obtain ⟨M,w,_,hw,he⟩ := hc
    rw [he]
    refine sum _ fun i _ => sum _ fun j _ => ?_
    have hreg : Reg C.x (w i j) := by
      obtain ⟨z,hz,_⟩ := (hw i j).1
      exact ⟨_,hz⟩
    by_cases ht : d < J.a*i+J.b*j
    · exact mono G hreg _ _ ht
    have hz : G.reduces (w i j) 0 := by
      rcases lt_or_eq_of_le (not_lt.mp ht) with h|h
      · rw [(hw i j).2 h];exact ⟨0,map_zero _,map_zero _⟩
      rw [← hzero i j h]; exact (hw i j).1
    obtain ⟨r,s,hr,hs,he'⟩ := split hz
    rw [he',show (r*C.t+s*C.u)*C.t^i*C.u^j =
      r*C.t^(i+1)*C.u^j+s*C.t^i*C.u^(j+1) by ring]
    by_cases hlt : J.a*i+J.b*j < d
    · rw [← (show (r*C.t+s*C.u)*C.t^i*C.u^j =
        r*C.t^(i+1)*C.u^j+s*C.t^i*C.u^(j+1) by ring),← he',(hw i j).2 hlt,zero_mul,zero_mul]
      exact ⟨0,d+2,0,by omega,fun i j => ⟨⟨0,map_zero _,map_zero _⟩,fun _ => rfl⟩,by simp⟩
    exact add (mono G hr _ _ (by rw [Nat.mul_succ];omega))
      (mono G hs _ _ (by rw [Nat.mul_succ];omega))

end BCHM.Comparison.PencilExpansion
end
