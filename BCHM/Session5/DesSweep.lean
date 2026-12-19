module

public import BCHM.Session5.DesCuts
import BCHM.Session5.DesCorrection
import BCHM.Session5.DesSlicing
import BCHM.Session5.DesPencil
import BCHM.Session1.FrameRelations
import Mathlib.Tactic.Linarith

/-! Carry mixed intersection inequalities down successive cuts and
propagate equality to each terminal component above a prescribed point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Sweep
open GeneralFibre Pencil Session1
variable {k : Type u} [Field k] {X W Y : Variety k} {t m n : ℕ}
  {f : Y.S ⟶ X.S} {H A : Divisor X} {D E : Divisor Y}

lemma transfer (hx : IsNormal X.S) (hy : IsNormal Y.S) (hp : IsHProjective Y.toSpec)
    (hk : f ≫ X.toSpec = Y.toSpec) (ha : Chosen H A)
    (he : Restricts f A E) (hd : Restricts f H D)
    (I : IntersectionForm Y (n+1)) (T : Fin n → Divisor Y) (ht : ∀ i, RCartier (T i)) :
    ∃ c : ℝ, 0 < c ∧ c * I.value (Fin.cons D T) = I.value (Fin.cons E T) := by
  obtain ⟨m,hm,hA⟩ := ha.2.2
  rw [← Nat.cast_smul_eq_nsmul ℝ,sub_eq_add_neg,← neg_smul] at hA
  have hz := mixedFieldZero hy hp I
    (fieldPull hx hk hA (restrictLinear he hd (-(m:ℝ)))) T ht
  rw [inFirst I T ht (realRes he).2 (realRes hd).2,neg_mul,← sub_eq_add_neg] at hz
  exact ⟨m,by exact_mod_cast hm,(sub_eq_zero.mp hz).symm⟩

lemma coheightFinite [AlgebraicGeometry.IsFinite f] (hk : f ≫ X.toSpec = Y.toSpec)
    (hd : topologicalKrullDim X.S = topologicalKrullDim Y.S + n) :
    Order.coheight (f (genericPoint Y.S)) = n := by
  let y := genericPoint Y.S
  obtain ⟨a,b,hX,ha,hb⟩ := splitDim (f y)
  have hl := imageLower hk y
  have hc : topologicalKrullDim (closure ({y} : Set Y.S)) = topologicalKrullDim Y.S := by
    rw [(genericPoint_spec Y.S).def]
    exact (Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq
  have hs : closure ({y} : Set Y.S) ⊆ f ⁻¹' closure ({f y} : Set X.S) :=
    closure_minimal (Set.singleton_subset_iff.mpr (subset_closure (Set.mem_singleton _)))
      (isClosed_closure.preimage f.continuous)
  have heq := (le_antisymm hl ((topologicalKrullDim_le_of_subset hs).trans
    (finitePreimage isClosed_closure))).symm
  rw [hc,ha] at heq
  rw [hX,heq] at hd
  have h : a+b = a+n := by exact_mod_cast hd
  exact hb.trans (congrArg Nat.cast (Nat.add_left_cancel h))

lemma finiteClosed [AlgebraicGeometry.IsFinite f] {T : Set X.S} (hT : IsClosed T)
    (h : f (genericPoint Y.S) ∈ T) (y : Y.S) : f y ∈ T :=
  ((genericPoint_specializes y).map f.continuous).mem_closed hT h

lemma pointOnCut (M : ∀ P : Prime Y, Slice P n) (D : Divisor Y)
    (x : Y.S) (hx : x ∈ support D) : ∃ P ∈ D.support, x ∈ Set.range (M P).f := by
  obtain ⟨P,hp,h⟩ := Set.mem_iUnion₂.mp hx
  have := (M P).finite
  refine ⟨P,hp,(specializes_iff_mem_closure.mpr h).mem_closed
    (M P).f.isClosedMap.isClosed_range ?_⟩
  exact ⟨_,(M P).generic⟩

lemma sumStep {ι : Type*} {s : Finset ι} {a v : ι → ℝ} {c u : ℝ} {P : Prop} {R : ι → Prop}
    (hc : 0 < c) (he : c*u = ∑ i ∈ s, a i * v i)
    (ha : ∀ i ∈ s, 0 < a i)
    (hv : ∀ i ∈ s, v i ≤ 0 ∧ (v i = 0 → R i → P))
    (h : ¬P → ∃ i ∈ s, R i) : u ≤ 0 ∧ (u = 0 → P) := by
  have hl (i) (hi : i ∈ s) := mul_nonpos_of_nonneg_of_nonpos (ha i hi).le (hv i hi).1
  refine ⟨nonpos_of_mul_nonpos_right (he.le.trans (Finset.sum_nonpos hl)) hc,fun hu => ?_⟩
  by_contra hn
  obtain ⟨i,hi,hr⟩ := h hn
  rw [hu,mul_zero] at he
  have hf := (Finset.sum_eq_zero_iff_of_nonpos hl).mp he.symm i hi
  exact hn ((hv i hi).2 ((mul_eq_zero.mp hf).resolve_left (ha i hi).ne') hr)

end BCHM.NV.Increment.Sweep
end


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Sweep
open GeneralFibre Pencil Session1
variable {k : Type u} [Field k] {X W Y : Variety k} {t m i : ℕ} {H : Divisor X}
  {g : W.S ⟶ X.S} {T : Set X.S} {A : Fin m → Divisor X} {B : Fin t → Divisor W}
  {j : Y.S ⟶ W.S}

lemma emptyHead {α : Type*} (E : Fin 0 → α) (R : Fin t → α) :
    Fin.append E R = R ∘ Fin.cast (Nat.zero_add t) := by
  funext i
  cases i using Fin.addCases with
  | left x => exact Fin.elim0 x
  | right y =>
    rw [Fin.append_right,Function.comp_apply]
    exact congrArg R (Fin.ext (Nat.zero_add _).symm)

set_option maxHeartbeats 3000000 in
theorem sweep (hx : IsNormal X.S) (hw : IsNormal W.S) (hg : g ≫ X.toSpec = W.toSpec)
    (hh : RCartier H) (hB : ∀ l, RCartier (B l))
    (ht : IsClosed T) (hA : ∀ l, Chosen H (A l)) (hp : ProperCuts g T i A)
    (z : W.S) (Goal : Prop) (c : ℝ) (hz : ¬Goal → ∀ l, g z ∈ support (A l))
    (finish : ∀ (V : Variety k), IsNormal V.S → IsHProjective V.toSpec →
      ∀ a : V.S ⟶ W.S, AlgebraicGeometry.IsFinite a → a ≫ W.toSpec = V.toSpec →
      (∀ y, g (a y) ∈ T ∧ ∀ l, g (a y) ∈ support (A l)) →
      ∀ (J : IntersectionForm V t) (R : Fin t → Divisor V), (∀ l, Restricts a (B l) (R l)) →
      c * J.value R ≤ 0 ∧ (c * J.value R = 0 → z ∈ Set.range a → Goal))
    (hy : IsNormal Y.S) (hq : IsHProjective Y.toSpec) [hj : AlgebraicGeometry.IsFinite j]
    (hk : j ≫ W.toSpec = Y.toSpec) (hT : ∀ y, g (j y) ∈ T)
    (hd : topologicalKrullDim W.S = topologicalKrullDim Y.S + i)
    (I : IntersectionForm Y (m+t)) (U : Fin m → Divisor Y) (V : Fin t → Divisor Y)
    (hu : ∀ l, Restricts (j ≫ g) H (U l)) (hv : ∀ l, Restricts j (B l) (V l)) :
    c * I.value (Fin.append U V) ≤ 0 ∧
      (c * I.value (Fin.append U V) = 0 → z ∈ Set.range j → Goal) := by
  induction m generalizing Y i T with
  | zero =>
    rw [emptyHead,changeLength]
    exact finish Y hy hq j hj hk (fun y => ⟨hT y,fun l => Fin.elim0 l⟩) _ _ hv
  | succ m ih =>
    rw [ProperCuts] at hp
    obtain ⟨E,hE,hn,hs⟩ := pullCut (g := j ≫ g) hx hy (hA 0).1.1 (hA 0).2.1
      (hp.1 _ (hT _) (coheightFinite hk hd))
    have hl : ∀ l, RCartier (Fin.append (Fin.tail U) V l) :=
      appendAll RCartier (fun l => (realRes (hu l.succ)).2) (fun l => (realRes (hv l)).2)
    let J : IntersectionForm Y (m+t+1) := (Nat.add_right_comm m 1 t) ▸ I
    have hkg : (j ≫ g) ≫ X.toSpec = Y.toSpec := by rw [Category.assoc,hg,hk]
    obtain ⟨a,ha,he⟩ := transfer hx hy hq hkg (hA 0) (cartierRes hE) (hu 0) J _ hl
    let M := fun P : Prime Y => (sliceExists hq J.dimension P).some
    let D := fun P => trace hx ((M P).f ≫ j ≫ g) H
    let L := fun P => trace hw ((M P).f ≫ j) ∘ B
    let G := fun P => Fin.append (fun _ : Fin m => D P) (L P)
    have hgr (P : Prime Y) (l : Fin (m+t)) :
        Restricts (M P).f (Fin.append (Fin.tail U) V l) (G P l) :=
      appendRestrict (fun l => through hx (hu l.succ) (trace_spec hx _ hh))
        (fun l => through hw (hv l) (trace_spec hw _ (hB l))) l
    have heq : a * (c * I.value (Fin.append U V)) =
        ∑ P ∈ E.support, E P * (c * (M P).form.value (G P)) := by
      have hlen : I.value (Fin.append U V) = J.value (Fin.cons (U 0) (Fin.append (Fin.tail U) V)) := by
        conv => lhs; rw [← Fin.cons_self_tail U,Fin.append_cons,changeLength]
      rw [hlen,mul_left_comm,he,mixedSliceWith hy hq J M (realCartier hE.2.1) _ hl G hgr,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    refine sumStep (R := fun P => z ∈ Set.range ((M P).f ≫ j)) ha heq
      (fun P h => lt_of_le_of_ne (hn P) (Finsupp.mem_support_iff.mp h).symm)
      (fun P h => ?_) (fun h => ?_)
    · have := (M P).finite
      have hT' : ∀ y, g (((M P).f ≫ j) y) ∈ T ∩ support (A 0) := by
        intro y
        refine ⟨hT _,?_⟩
        have hP := hs.le (supportSelf h)
        exact ((genericPoint_specializes y).map (M P).f.continuous |>.map (j ≫ g).continuous).mem_closed
          (show IsClosed (support (A 0)) from isClosed_biUnion_finset fun _ _ => isClosed_closure)
          (by rwa [(M P).generic])
      have hk' : ((M P).f ≫ j) ≫ W.toSpec = (M P).Y.toSpec := by rw [Category.assoc,hk,(M P).hk]
      have hd' : topologicalKrullDim W.S = topologicalKrullDim (M P).Y.S + ↑(i+1 : ℕ) := by
        rw [hd,J.dimension,(M P).form.dimension]
        simp only [Nat.cast_add,Nat.cast_one]
        ac_rfl
      have h := ih (ht.inter (isClosed_biUnion_finset fun _ _ => isClosed_closure))
        (fun l => hA l.succ) hp.2 (fun h l => hz h l.succ)
        (fun V hv hq a hf hk h => finish V hv hq a hf hk (fun y =>
          ⟨(h y).1.1,fun l => by
            cases l using Fin.cases with
            | zero => exact (h y).1.2
            | succ i => exact (h y).2 i⟩))
        (M P).normal (M P).proj hk' hT' hd' (M P).form (fun _ => D P) (L P)
        (fun _ => by rw [Category.assoc];exact trace_spec hx _ hh)
        (fun l => trace_spec hw _ (hB l))
      exact ⟨h.1,fun h₀ h' _ => h.2 h₀ h'⟩
    · push Not at h
      obtain ⟨⟨y,hy⟩,hn⟩ := h
      obtain ⟨P,hp,⟨x,hx⟩⟩ := pointOnCut M E y (hs.ge (by
        change g (j y) ∈ support (A 0)
        rw [hy];exact hz hn 0))
      exact ⟨P,hp,x,by rw [Scheme.Hom.comp_apply,hx,hy]⟩

end BCHM.NV.Increment.Sweep
end

