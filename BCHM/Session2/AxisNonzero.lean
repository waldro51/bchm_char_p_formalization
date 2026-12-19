module

public import BCHM.Session2.AxisTransfer
public import BCHM.Session2.AxisSame
import BCHM.Session2.Sections
import BCHM.Session2.Residues
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Omit zero restrictions when applying the lifting theorem on a single
axis and restore the original indices afterwards. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Axis
open PencilReturn
variable {k : Type u} [Field k] {X Y : Variety k} {x : X.S} {P : Prime X}
  {D : Divisor X} {n r : ℕ} {b : Fin r → X.F} {H : Divisor Y}

theorem restore (hx : IsNormal X.S) (ν : Normalization P Y)
    (s : Fin r → Y.F) (hs : Spans H n s)
    (hb : ∀ i, RestrictsFunction ν.ι (b i) (s i))
    (h : ∀ (m : ℕ) (v : Fin m → X.F) (u : Fin m → Y.F),
      (∀ i, u i ≠ 0) → (∀ i, RestrictsFunction ν.ι (v i) (u i)) →
        Spans H n u → At P D v n x) : At P D b n x := by
  let I := {i // s i ≠ 0}
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  have hg : Spans H n (fun i => s (e.symm i).val) := by
    refine ⟨fun _ => hs.1 _,fun y => ?_⟩
    obtain ⟨i,hi⟩ := hs.2 y
    exact ⟨e ⟨i,hi.1⟩,by simpa using hi⟩
  obtain ⟨U,m,hU,hm,hf⟩ := h _ (fun i => b (e.symm i).val) _
    (fun i => (e.symm i).property) (fun i => hb _) hg
  refine ⟨U,m,hU,hm,fun d hd => ?_⟩
  obtain ⟨f,hf,hf',he⟩ := hf d hd
  let g (i) := if hi : s i ≠ 0 then f (e ⟨i,hi⟩) else if d = 0 then 1 else 0
  refine ⟨g,fun i => ?_,fun z hz hz' => ?_,fun i => ?_⟩
  · by_cases hi : s i ≠ 0
    · rw [show g i = _ from dif_pos hi]
      exact hf _
    rw [show g i = _ from dif_neg hi]
    by_cases hd : d = 0
    · rw [if_pos hd,hd,Nat.mul_zero]
      exact sectionOn.mpr fun _ _ => .inr fun _ _ => by simp [ord]
    rw [if_neg hd]
    exact sectionOn.mpr fun _ _ => .inl rfl
  · obtain ⟨i,hi⟩ := hf' z hz hz'
    exact ⟨(e.symm i).val,by simpa [g,(e.symm i).property] using hi⟩
  by_cases hi : s i ≠ 0
  · simpa [g,hi] using he (e ⟨i,hi⟩)
  have hi' := not_ne_iff.mp hi
  by_cases hd : d = 0
  · exact .inl (by simp [g,hi,hd])
  rw [show g i = _ from dif_neg hi,if_neg hd]
  by_cases he : b i ^ d = 0
  · exact .inl he.symm
  refine .inr ?_
  rw [zero_sub,ord,Scheme.ord_neg]
  apply (restrictZeroIff hx ν he).mp
  simpa [hi',zero_pow hd] using restrictPow (hb i) d

end BCHM.Comparison.Axis
end
