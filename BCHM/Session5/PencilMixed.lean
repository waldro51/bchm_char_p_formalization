module

public import BCHM.Session5.DesMixed
public import BCHM.Session5.MovCovers
public import BCHM.Session5.DesModels
import BCHM.Session1.FrameRelations
import Mathlib.Tactic.Linarith

/-! Mixed degrees of restrictions. Changing the rational frames in a
real Cartier presentation changes the first slot by a numerically
trivial class. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Projection
open Session1 NV NV.Increment
variable {k : Type u} [Field k] {W T Y : Variety k} {n : ℕ}

theorem pullFrame (hw : IsNormal W.S) (ht : IsNormal T.S) (a : Modification T W)
    {H : Divisor W} {D : Divisor T} (hh : Cartier H) (hd : PullsTo a H D) :
    RestrictsCartier a.f H D := by
  obtain ⟨t,h⟩ := frames_of_cartier hh (a.f (genericPoint T.S))
  have hn : t ≠ 0 := by obtain ⟨_,_,hn,_⟩ := h; exact hn
  refine ⟨hh,pullCartier hw ht hh hd,t,a.pull t,h,(map_ne_zero _).mpr hn,fun P => ?_⟩
  obtain ⟨s,hs⟩ := frames_of_cartier hh (a.f P.val)
  obtain ⟨V,hV,hs',he⟩ := pullEquation hw ht hh hd hs
  refine ⟨s,a.pull (s/t),hs,(restrictFunctionMod _ _ _).mpr rfl,?_,?_⟩
  · rw [map_div₀]
    exact div_ne_zero hs' ((map_ne_zero _).mpr hn)
  rw [← map_mul,mul_div_cancel₀ _ hn]
  exact he P hV

theorem single {f : T.S ⟶ W.S} {H : Divisor W} {D : Divisor T}
    (hd : RestrictsCartier f H D) : Restricts f H D :=
  ⟨1,fun _ => 1,fun _ => H,fun _ => D,fun _ => hd,by simp,by simp⟩

theorem realTarget {f : T.S ⟶ W.S} {H : Divisor W} {D : Divisor T}
    (hd : Restricts f H D) : RCartier D := by
  obtain ⟨m,c,L,M,h,_,hD⟩ := hd
  exact ⟨m,c,M,fun i => (h i).2.1,hD⟩

variable [IsAlgClosed k]

theorem freeNef (ht : IsNormal T.S) {J : Divisor T} (hj : Cartier J)
    (hg : ∀ x : T.S, ∃ s, IsSection J ⊤ 1 s ∧ GeneratesAt J 1 s x) : AbsNef J := by
  refine ⟨realCartier hj,fun C => ?_⟩
  obtain ⟨s,hs,hs'⟩ := hg (C.f (genericPoint C.T.S))
  exact sectionDegree ht C hj hs hs'

theorem testingNef (hw : IsNormal W.S) {H : Divisor W} (hh : VeryAmple H) :
    AbsNef H := by
  obtain ⟨h,m,s,hs,hg,_⟩ := hh
  refine freeNef hw h (fun x => ?_)
  obtain ⟨i,hi⟩ := hg x
  exact ⟨s i,(hs i).2,hi⟩

theorem pullNef (hw : IsNormal W.S) (ht : IsNormal T.S) (a : Modification T W)
    {H : Divisor W} {D : Divisor T} (hh : VeryAmple H) (hd : RestrictsCartier a.f H D) :
    AbsNef D := by
  refine ⟨realCartier hd.2.1,fun C => ?_⟩
  rcases restrictDegree hw ht a.f a.projective.2 (single hd) C with h|⟨E,_,he⟩
  · exact h.ge
  exact ((testingNef hw hh).2 E).trans_eq he.symm

theorem addMultipleNef (ht : IsNormal T.S) {D J : Divisor T} (hd : AbsNef D) (hj : AbsNef J)
    (m : ℕ) : AbsNef (m • D + J) := by
  rw [add_comm,← Nat.cast_smul_eq_nsmul ℝ]
  refine ⟨realAdd hj.1 (realSmul hd.1 _),fun C => ?_⟩
  rw [linearDegree ht C _ _ _ hj.1 hd.1]
  exact add_nonneg (hj.2 C) (mul_nonneg (Nat.cast_nonneg _) (hd.2 C))

theorem qSame (ht : IsNormal T.S) (hp : IsHProjective T.toSpec) (I : IntersectionForm T (n+1))
    {f : T.S ⟶ Y.S} (hy : IsNormal Y.S) (hk : f ≫ Y.toSpec = T.toSpec)
    {L : Divisor Y} {A B D : Divisor T} (ha : Restricts f L A) (hb : Restricts f L B)
    (hd : AbsNef D) : q I A D = q I B D := by
  have aux (A B) (ha : Restricts f L A) (hb : Restricts f L B) : q I A D ≤ q I B D := by
    have h : AbsNef (B-A) := by
      refine ⟨realSub (realTarget hb) (realTarget ha),fun C => ?_⟩
      have he : degree C A = degree C B := (mapDegRestriction ht ht hy C C.overK hk ha).trans
        (mapDegRestriction ht ht hy C C.overK hk hb).symm
      simpa [he,sub_eq_add_neg] using
        (linearDegree ht C B A (-1) (realTarget hb) (realTarget ha)).symm.le
    have hn : 0 ≤ q I (B-A) D := by
      apply mixedNef ht hp
      simp [Fin.forall_fin_succ,h,hd]
    have he := qLinear I (realTarget ha) h.1 hd.1 1
    rw [one_smul,add_sub_cancel,one_mul] at he
    exact (le_add_of_nonneg_right hn).trans_eq he.symm
  exact le_antisymm (aux _ _ ha hb) (aux _ _ hb ha)

omit [IsAlgClosed k] in
theorem qSum (I : IntersectionForm T (n+1)) {D : Divisor T} (hd : RCartier D)
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (J : ι → Divisor T)
    (hj : ∀ i, RCartier (J i)) :
    q I (∑ i ∈ s, c i • J i) D = ∑ i ∈ s, c i * q I (J i) D := by
  induction s using Finset.induction_on with
  | empty =>
    have h := qLinear I realZero realZero hd 1
    simpa using h.symm
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm (c i • J i),
      qLinear I (realSum s _ (fun l => realSmul (hj l) (c l))) (hj i) hd,ih,add_comm]

end BCHM.NR.Projection
end
