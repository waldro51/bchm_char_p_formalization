module

public import BCHM.Session5.DesFieldIntersection
import BCHM.Session1.FrameRelations
import BCHM.Session1.Linear
import BCHM.Session2.DilutionRegular
import BCHM.Session5.DesFibreTransport
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith

/-! A product with too many factors from the base vanishes. Choose a
frame at the generic image in each step and intersect with the resulting
divisor. Every component then has strictly smaller image. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment
open Session1 GeneralFibre
variable {k : Type u} [Field k] {X Y : Variety k} {m n r : ℕ}
  {f : Y.S ⟶ X.S} {D : Divisor X} {E F : Divisor Y}

lemma differentFrames (hx : IsNormal X.S) (he : Restricts f D E) (hf : Restricts f D F) :
    FieldTrivial (E-F) := by
  refine ⟨realSub (realRes he).2 (realRes hf).2,fun C => ?_⟩
  obtain ⟨T,hT⟩ := takeRes hx (C.f ≫ f) (realRes he).1
  refine ⟨0,?_,by simp⟩
  simpa only [neg_one_smul,← sub_eq_add_neg,sub_self] using
    restrictLinear (through hx he hT) (through hx hf hT) (-1:ℝ)

lemma restrictedAway (hx : IsNormal X.S) (f : Y.S ⟶ X.S) (hd : RCartier D) :
    ∃ E, Restricts f D E ∧ ∀ P ∈ E.support, f P.val ≠ f (genericPoint Y.S) := by
  obtain ⟨r,c,A,hA,rfl⟩ := hd
  choose t ht using fun i => frames_of_cartier (hA i) (f (genericPoint Y.S))
  choose B hB using fun i => InFrame.exists hx (hA i) (ht i)
  refine ⟨_,⟨r,c,A,B,fun i => (hB i).restrict,rfl,rfl⟩,fun P hp he => ?_⟩
  apply Finsupp.mem_support_iff.mp hp
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨b,hb,hb',h⟩ := (hB i).2.2.2 P (t i) (by rw [he];exact ht i)
  obtain ⟨_,_,ht',_⟩ := ht i
  have h₁ : RestrictsFunction f (t i / t i) 1 :=
    ⟨1,by rw [map_one,div_self ht'],map_one _⟩
  simp [Finsupp.smul_apply,h,restrict_unique hb h₁,ord]

lemma inFirst (I : IntersectionForm Y (n+1)) (A : Fin n → Divisor Y)
    (ha : ∀ i, RCartier (A i)) (he : RCartier E) (hf : RCartier F) (c : ℝ) :
    I.value (Fin.cons (E+c • F) A) = I.value (Fin.cons E A) + c * I.value (Fin.cons F A) := by
  simpa only [Fin.update_cons_zero] using
    I.linear (Fin.cons E A) 0 E F c (by simp [Fin.forall_fin_succ,he,ha]) he hf

lemma replaceFirst (hy : IsNormal Y.S) (hp : IsHProjective Y.toSpec)
    (I : IntersectionForm Y (n+1)) (A : Fin n → Divisor Y)
    (ha : ∀ i, RCartier (A i)) (he : RCartier E) (hf : RCartier F)
    (ht : FieldTrivial (E-F)) :
    I.value (Fin.cons E A) = I.value (Fin.cons F A) := by
  have hz := mixedFieldZero hy hp I ht A ha
  rw [sub_eq_add_neg,← neg_one_smul ℝ F,inFirst I A ha he hf,neg_one_mul,← sub_eq_add_neg] at hz
  exact sub_eq_zero.mp hz

lemma reverseLast (I : IntersectionForm Y (n+1)) (A : Fin n → Divisor Y) (E : Divisor Y)
    (he : RCartier E) : I.value (Fin.snoc A E) = I.value (Fin.cons E A) := by
  have hi : Brunn.Form I.value := ⟨I.linear,I.symmetric⟩
  have eq : I.value (Fin.snoc A E ∘ Fin.rev) = I.value (Fin.snoc A E) :=
    I.symmetric _ Fin.revPerm
  rw [← eq,Fin.snoc_comp_rev]
  exact (hi.freeze he).symm A Fin.revPerm

lemma changeLength (I : IntersectionForm Y m) (e : m = n) (A : Fin n → Divisor Y) :
    I.value (A ∘ Fin.cast e) = (e ▸ I : IntersectionForm Y n).value A := by
  subst n
  rfl

lemma appendAll {β : Type*} (P : β → Prop) {A : Fin m → β} {B : Fin n → β}
    (ha : ∀ i, P (A i)) (hb : ∀ i, P (B i)) : ∀ i, P (Fin.append A B i) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; exact ha _
  rw [Fin.append_right];exact hb _

lemma appendRestrict {A : Fin m → Divisor X} {B : Fin n → Divisor X}
    {U : Fin m → Divisor Y} {V : Fin n → Divisor Y}
    (ha : ∀ i, Restricts f (A i) (U i)) (hb : ∀ i, Restricts f (B i) (V i)) :
    ∀ i, Restricts f (Fin.append A B i) (Fin.append U V i) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left,Fin.append_left];exact ha _
  rw [Fin.append_right,Fin.append_right];exact hb _

lemma vanishEnd (hx : IsNormal X.S) (hy : IsNormal Y.S) (hp : IsHProjective Y.toSpec)
    (I : IntersectionForm Y (r+n))
    (hd : topologicalKrullDim X.S < (n : WithBot ℕ∞) + Order.coheight (f (genericPoint Y.S)))
    (A : Fin n → Divisor X) (T : Fin n → Divisor Y) (B : Fin r → Divisor Y)
    (h : ∀ i, Restricts f (A i) (T i)) (hb : ∀ i, RCartier (B i)) :
    I.value (Fin.append B T) = 0 := by
  induction n generalizing Y with
  | zero =>
    rw [Nat.cast_zero,zero_add,topologicalKrullDim,
      Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints] at hd
    exact (hd.not_ge (Order.coheight_le_krullDim _)).elim
  | succ n ih =>
    let U := Fin.init T
    let V := Fin.init A
    have hu (i) : Restricts f (V i) (U i) := h i.castSucc
    have hr := appendAll RCartier hb (fun i => (realRes (hu i)).2)
    have he := h (Fin.last n)
    obtain ⟨G,hG,hg⟩ := restrictedAway hx f (realRes he).1
    let S := fun P : Prime Y => (sliceExists (n := r+n) hp I.dimension P).some
    rw [show T = Fin.snoc U (T (Fin.last n)) from (Fin.snoc_init_self T).symm,
      Fin.append_snoc,reverseLast I _ _ (realRes he).2,
      replaceFirst hy hp I _ hr (realRes he).2 (realRes hG).2 (differentFrames hx he hG)]
    let E := fun P => trace hy (S P).f ∘ B
    let L := fun P => trace hx ((S P).f ≫ f) ∘ V
    rw [mixedSliceWith hy hp I S (realRes hG).2 _ hr (fun P => Fin.append (E P) (L P))
      (fun P => appendRestrict (fun i => trace_spec hy _ (hb i))
        (fun i => through hx (hu i) (trace_spec hx _ (realRes (hu i)).1)))]
    apply Finset.sum_eq_zero
    intro P hP
    apply mul_eq_zero_of_right
    refine ih (S P).normal (S P).proj _ ?_ V _ _
      (fun i => trace_spec hx _ (realRes (hu i)).1) (fun i => trace_real hy _ (hb i))
    rw [Scheme.Hom.comp_apply,(S P).generic]
    have hs := (genericPoint_specializes P.val).map f.continuous
    have hl : f P.val < f (genericPoint Y.S) :=
      ⟨Scheme.le_iff_specializes.mpr hs,fun h => hg P hP
        ((Scheme.le_iff_specializes.mp h).antisymm hs).eq⟩
    apply hd.trans_le
    rw [Nat.cast_succ,add_assoc,add_comm (1 : WithBot ℕ∞),← WithBot.coe_one,← WithBot.coe_add]
    exact add_le_add_right (WithBot.coe_le_coe.mpr (Order.coheight_add_one_le hl)) _

lemma vanishFront (hx : IsNormal X.S) (hy : IsNormal Y.S) (hp : IsHProjective Y.toSpec)
    (I : IntersectionForm Y (n+r))
    (hd : topologicalKrullDim X.S < (n : WithBot ℕ∞) + Order.coheight (f (genericPoint Y.S)))
    (A : Fin n → Divisor X) (T : Fin n → Divisor Y) (B : Fin r → Divisor Y)
    (h : ∀ i, Restricts f (A i) (T i)) (hb : ∀ i, RCartier (B i)) :
    I.value (Fin.append T B) = 0 := by
  have he : I.value (Fin.append T B ∘ Fin.rev) = I.value (Fin.append T B) :=
    I.symmetric _ Fin.revPerm
  rw [← he,Fin.append_comp_rev,changeLength]
  exact vanishEnd hx hy hp _ hd (A ∘ Fin.rev) _ _ (fun i => h i.rev) (fun i => hb i.rev)

end BCHM.NV.Increment
end

/-! Codimension two errors do not enter the fibre average. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment
open Session1
variable {k : Type u} [Field k] {W V : Variety k} {m r : ℕ}
    {g : W.S ⟶ V.S} {P H L R : Divisor W} {B C : Divisor V}

lemma regularReal (hr : Regular W) (D : Divisor W) : RCartier D := by
  have he : D = ∑ P ∈ D.support, D P • P.divisor := by
    ext Q
    rw [Finsupp.finsetSum_apply,Finset.sum_eq_single Q]
    · simp [Prime.divisor]
    · intro P _ h
      simp [Prime.divisor,h]
    intro h
    simp [Prime.divisor,Finsupp.notMem_support_iff.mp h]
  rw [he]
  exact realSum _ _ (fun P => realSmul (realCartier
    (Dilution.primeCartierOnRegular (normalOfRegular hr) hr P)) _)

lemma verticalZero (hw : IsNormal W.S) (hp : IsHProjective W.toSpec)
    (hb : IsNormal V.S) (I : IntersectionForm W (m+r+1)) (J : IntersectionForm V (m+1))
    (hh : RCartier H) (hr : RCartier R)
    (hv : ∀ P ∈ R.support, 2 ≤ Order.coheight (g P.val))
    (A : Fin m → Divisor V) (T : Fin m → Divisor W)
    (ht : ∀ i, Restricts g (A i) (T i)) :
    I.value (Fin.cons R (Fin.append T (fun _ : Fin r => H))) = 0 := by
  let S := fun P : Prime W => (sliceExists hp I.dimension P).some
  let f := fun P => (S P).f ≫ g
  let U := fun P => trace hb (f P) ∘ A
  let M := fun P (_ : Fin r) => trace hw (S P).f H
  have ha := appendAll RCartier (fun i => (realRes (ht i)).2) (fun _ : Fin r => hh)
  rw [mixedSliceWith hw hp I S hr _ ha (fun P => Fin.append (U P) (M P))
    (fun P => appendRestrict
      (fun i => through hb (ht i) (trace_spec hb _ (realRes (ht i)).1))
      (fun _ => trace_spec hw _ hh))]
  apply Finset.sum_eq_zero
  intro P hP
  apply mul_eq_zero_of_right
  refine vanishFront hb (S P).normal (S P).proj (S P).form (f := f P) ?_ A _ _
    (fun i => trace_spec hb _ (realRes (ht i)).1) (fun _ => trace_real hw _ hh)
  unfold f
  rw [Scheme.Hom.comp_apply,(S P).generic,J.dimension,Nat.cast_add,Nat.cast_one]
  have hl : (1:ℕ∞) < Order.coheight (g P.val) :=
    lt_of_lt_of_le (by decide : (1:ℕ∞) < 2) (hv P hP)
  exact_mod_cast (ENat.add_lt_add_iff_left (by simp : (m:ℕ∞) ≠ ⊤)).mpr hl

lemma correctionTests (hw : Regular W) (hp : IsHProjective W.toSpec) (hv : Regular V)
    (hh : RCartier H) (hb : FibreAverage g r P H B)
    (hl : Restricts g (B+C) L) (he : FieldTrivial (P-(L+R)))
    (hr : ∀ F ∈ R.support, 2 ≤ Order.coheight (g F.val)) :
    C = 0 ∨ ∃ (m : ℕ) (J : IntersectionForm V (m+1)), ∀ A : Fin m → Divisor V,
      J.value (Fin.cons C A) = 0 := by
  rcases hb with hd | ⟨m,d,I,J,hd,h⟩
  · have := no_prime_of_dim_zero (X := V) hd.1
    exact Or.inl (Finsupp.ext fun P => isEmptyElim P)
  have hn := normalOfRegular hw
  have hn' := normalOfRegular hv
  refine Or.inr ⟨m,J,fun A => ?_⟩
  let T := trace hn' g ∘ A
  have ht (i) : Restricts g (A i) (T i) := trace_spec hn' _ (regularReal hv _)
  obtain ⟨h₁,h₂⟩ := h A T (fun i => ⟨regularReal hv _,ht i⟩)
  specialize h₁ _ _ (regularReal hv _) hl
  have h₃ := verticalZero hn hp hn' I J hh (regularReal hw R) hr A T ht
  let E := Fin.append T (fun _ : Fin r => H)
  have hE : ∀ i, RCartier (E i) := fun _ => regularReal hw _
  have h₄ := replaceFirst hn hp I E hE (regularReal hw _) (regularReal hw _) he
  have h₅ : I.value (Fin.cons (L+R) E) =
      I.value (Fin.cons L E) + I.value (Fin.cons R E) := by
    simpa only [one_smul,one_mul] using inFirst I E hE (regularReal hw L) (regularReal hw R) 1
  have h₆ : J.value (Fin.cons (B+C) A) =
      J.value (Fin.cons B A) + J.value (Fin.cons C A) := by
    simpa only [one_smul,one_mul] using inFirst J A
      (fun _ => regularReal hv _) (regularReal hv B) (regularReal hv C) 1
  rw [h₅,h₃,add_zero,h₁,h₂,h₆] at h₄
  exact (add_left_cancel ((mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne') h₄).symm.trans
    (add_zero _).symm))

end BCHM.NV.Increment
end
