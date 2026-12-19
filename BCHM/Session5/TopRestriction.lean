module

public import BCHM.Session5.DesMixed
public import BCHM.Session5.MovCovers

/-! The top degree of a restricted ample Cartier class does not depend on
the real Cartier presentation used to restrict it. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.HProjective
universe u
namespace BCHM.NV
open Session1 Increment
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {n : ℕ}

private theorem diagonal (I : IntersectionForm W (n+1)) (A : Divisor W) :
    q I A A = I.value (fun _ => A) := by
  unfold q
  congr 1
  funext i
  exact Fin.cases rfl (fun j => rfl) i

theorem topMonotone (hw : IsNormal W.S) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W n) {A B : Divisor W}
    (ha : AbsNef A) (hb : AbsNef B) (hd : AbsNef (B-A)) :
    I.value (fun _ => A) ≤ I.value (fun _ => B) := by
  cases n with
  | zero => exact le_of_eq (congrArg I.value (funext fun i => Fin.elim0 i))
  | succ n =>
    have he : A + (B-A) = B := add_sub_cancel _ _
    have h := monoNef hw hp I ha hd (he.symm ▸ hb) ha
    rw [he,diagonal] at h
    have hn : 0 ≤ q I (B-A) B := by
      apply mixedNef hw hp
      simp [Fin.forall_fin_succ,hd,hb]
    have he' := qLinear I ha.1 hd.1 hb.1 1
    rw [one_smul,he,diagonal,one_mul] at he'
    exact h.trans ((le_add_of_nonneg_right hn).trans_eq he'.symm)

theorem equalTopOfDegrees (hw : IsNormal W.S) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W n) {A B : Divisor W}
    (ha : RCartier A) (hb : AbsNef B) (he : ∀ C, degree C A = degree C B) :
    I.value (fun _ => A) = I.value (fun _ => B) := by
  have ha' : AbsNef A := ⟨ha,fun C => (hb.2 C).trans_eq (he C).symm⟩
  apply le_antisymm
  · refine topMonotone hw hp I ha' hb ⟨realSub hb.1 ha,fun C => ?_⟩
    simpa [he C,sub_eq_add_neg] using (linearDegree hw C B A (-1) hb.1 ha).symm.le
  · refine topMonotone hw hp I hb ha' ⟨realSub ha hb.1,fun C => ?_⟩
    simpa [he C,sub_eq_add_neg] using (linearDegree hw C A B (-1) ha hb.1).symm.le

theorem topRestriction (hx : IsNormal X.S) (hw : IsNormal W.S) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W n) {f : W.S ⟶ X.S} (hk : f ≫ X.toSpec = W.toSpec)
    {D : Divisor X} {A B : Divisor W} (ha : Restricts f D A)
    (hb : Restricts f D B) (hn : AbsNef B) :
    I.value (fun _ => A) = I.value (fun _ => B) := by
  refine equalTopOfDegrees hw hp I ?_ hn (fun C => ?_)
  · obtain ⟨r,c,P,Q,h,_,hA⟩ := ha
    exact ⟨r,c,Q,fun i => (h i).2.1,hA⟩
  exact (mapDegRestriction hw hw hx C C.overK hk ha).trans
    (mapDegRestriction hw hw hx C C.overK hk hb).symm

end BCHM.NV
end
