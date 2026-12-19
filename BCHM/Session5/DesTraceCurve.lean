module

public import BCHM.Session5.DesAverage
import BCHM.Session1.BrunnIndex
import BCHM.Session5.DesMixed
import BCHM.Session5.DesProper
import BCHM.Session5.DesDominant
import BCHM.Session5.DesMatrix
import BCHM.Session5.DropProjective
import BCHM.Session5.DimCurve
import BCHM.Session1.BBSlope
import BCHM.Session1.FrameRelations
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The index theorem along a curve of the base. After subtracting a
multiple of the fibre class one is perpendicular to the polarization.
The square is unchanged, and equality gives numerical triviality. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open Session1 Session1.Brunn
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}
  {H J P D T : Divisor X}

lemma pairLinear (I : IntersectionForm X (n+2))
    (hh : RCartier H) (hp : RCartier P) (hd : RCartier D) (ht : RCartier T) (c : ℝ) :
    I.pair H (P + c • D) T = I.pair H P T + c * I.pair H D T :=
  inFirst I (Fin.cons T (fun _ => H)) (by simp [Fin.forall_fin_succ,ht,hh]) hp hd c

theorem isotropic (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+2)) (hh : PolarizedBy H)
    (hd : RCartier P) (hj : RCartier J)
    (h₁ : 0 < q I J H) (h₂ : I.pair H J J = 0) (h₃ : I.pair H P J = 0) :
    I.pair H P P ≤ 0 ∧
    (I.pair H P P = 0 → ∃ c : ℝ, FieldTrivial (P + c • J)) := by
  let c := -(q I P H) / q I J H
  have hr := realCartier hh.1
  have hm := realAdd hd (realSmul hj c)
  have ho : q I (P + c • J) H = 0 := by
    rw [qLinear I hd hj hr,div_mul_cancel₀ _ h₁.ne',add_neg_cancel]
  have he : I.pair H (P + c • J) (P + c • J) = I.pair H P P := by
    rw [pairLinear I hr hd hj hm,I.pair_comm H P,I.pair_comm H J,
      pairLinear I hr hd hj hd,pairLinear I hr hd hj hj,I.pair_comm H J P,h₃,h₂]
    ring
  constructor
  · rw [← he]
    exact (residueProduct I.dimension).nonpositive hx hp (specIso k) (overSpec X hp)
      (by simpa using I.dimension) (normalized hx hp I) hh hm ho
  exact fun h => ⟨c,Fibre.weightedIndex hx hp I hh hm ho (he.trans h)⟩

end BCHM.NV.Increment
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment.Pencil
open Session1 BB GeneralFibre
variable {k : Type u} [Field k] {X Y : Variety k} {n : ℕ} {f : Y.S ⟶ X.S}
  {D E : Divisor X}

def FreeDiv (D : Divisor X) : Prop := Cartier D ∧ BaseFree D

lemma FreeDiv.real (h : FreeDiv D) : RCartier D := realCartier h.1

lemma FreeDiv.pull (h : FreeDiv D) (hx : IsNormal X.S) (f : Y.S ⟶ X.S) :
    ∃ G, RestrictsCartier f D G ∧ FreeDiv G := by
  obtain ⟨_,ht⟩ := frames_of_cartier h.1 (f (genericPoint Y.S))
  obtain ⟨G,hG⟩ := InFrame.exists (f := f) hx h.1 ht
  exact ⟨G,hG.restrict,hG.2.1,hG.generated hx (U := ⊤) (fun _ => trivial) (fun y => h.2 (f y))⟩

lemma FreeDiv.ofVeryAmple (h : VeryAmple D) : FreeDiv D := by
  obtain ⟨hc,n,s,hs,hg,_⟩ := h
  exact ⟨hc,fun x => by obtain ⟨i,h⟩ := hg x;exact ⟨_,(hs i).2,h⟩⟩

lemma FreeDiv.moving (h : FreeDiv D) : Moving D := ⟨h.1,fun P => h.2 P.val⟩

lemma Moving.effective (h : Moving D) :
    ∃ G, RCartier G ∧ 0 ≤ G ∧ FieldTrivial (G-D) := by
  obtain ⟨s,hs,hs',_⟩ := atGeneric h
  obtain ⟨A,hA,_⟩ := principalExists s hs'
  have h₀ := principalZero hA
  refine ⟨A+D,realAdd h₀.1 (realCartier h.1),fun P => ?_,by simpa using h₀⟩
  simpa [hA.2] using (unroundedSectionTest _ _ _ _ hs').mp hs P trivial

lemma Moving.effectiveOnSlice (h : Moving D) (hx : IsNormal X.S)
    {P : Prime X} (S : Slice P n) :
    ∃ G, RestrictsCartier S.f D G ∧ 0 ≤ G := by
  obtain ⟨s,hs,hg⟩ := h.2 P
  have ht : LocalEquation D (S.f (genericPoint S.Y.S)) s⁻¹ := by
    rw [S.generic];exact inverseFrame hg
  obtain ⟨G,hG⟩ := InFrame.exists hx h.1 ht
  exact ⟨G,hG.restrict,hG.actual hx (fun _ => trivial) hs hg.1⟩

lemma freeValue (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X n) (A : Fin n → Divisor X) (ha : ∀ i, FreeDiv (A i)) :
    0 ≤ I.value A := by
  induction n generalizing X with
  | zero =>
    rw [value_zero_dim hx hp]
    exact Nat.cast_nonneg _
  | succ n ih =>
    let M := fun P : Prime X => (sliceExists hp I.dimension P).some
    obtain ⟨G,hG,hG',he⟩ := (ha 0).moving.effective
    choose B hB using fun P (i : Fin n) => (ha i.succ).pull hx (M P).f
    have ht (i : Fin n) : RCartier (Fin.tail A i) := (ha i.succ).real
    rw [← Fin.cons_self_tail A,← replaceFirst hx hp I (Fin.tail A) ht hG (ha 0).real he,
      mixedSliceWith hx hp I M hG _ ht B (fun P i => cartierRes (hB P i).1)]
    exact Finset.sum_nonneg fun P _ => mul_nonneg (hG' P)
      (ih (M P).normal (M P).proj _ _ (fun i => (hB P i).2))

lemma effectiveValue (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+1)) (hd : RCartier D) (hD : 0 ≤ D)
    (A : Fin n → Divisor X) (ha : ∀ i, FreeDiv (A i)) :
    0 ≤ I.value (Fin.cons D A) := by
  let M := fun P : Prime X => (sliceExists hp I.dimension P).some
  choose B hB using fun P i => (ha i).pull hx (M P).f
  rw [mixedSliceWith hx hp I M hd _ (fun i => (ha i).real) B (fun P i => cartierRes (hB P i).1)]
  exact Finset.sum_nonneg fun P _ => mul_nonneg (hD P)
    (freeValue (M P).normal (M P).proj _ _ (fun i => (hB P i).2))

lemma movingPair (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+2)) (hd : Moving D) (he : Moving E)
    (A : Fin n → Divisor X) (ha : ∀ i, FreeDiv (A i)) :
    0 ≤ I.value (Fin.cons D (Fin.cons E A)) := by
  let M := fun P : Prime X => (sliceExists hp I.dimension P).some
  obtain ⟨G,hG,hG',ht⟩ := hd.effective
  choose F hF using fun P => he.effectiveOnSlice hx (M P)
  choose B hB using fun P i => (ha i).pull hx (M P).f
  have hr : ∀ i, RCartier (Fin.cons (α := fun _ => Divisor X) E A i) := by
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    exact ⟨realCartier he.1,fun i => (ha i).real⟩
  rw [← replaceFirst hx hp I _ hr hG (realCartier hd.1) ht,
    mixedSliceWith hx hp I M hG _ hr (fun P => Fin.cons (F P) (B P)) (by
      intro P
      simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
      exact ⟨cartierRes (hF P).1,fun i => cartierRes (hB P i).1⟩)]
  exact Finset.sum_nonneg fun P _ => mul_nonneg (hG' P)
    (effectiveValue (M P).normal (M P).proj _ (realCartier (hF P).1.2.1) (hF P).2 _
      (fun i => (hB P i).2))

end BCHM.NV.Increment.Pencil
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment.Pencil
open Session1 BB GeneralFibre
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ} {D E : Divisor X}

lemma closedLimit (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+1)) (hd : ClosedMovable D)
    (A : Fin n → Divisor X) (ha : ∀ i, RCartier (A i))
    (h : ∀ M, Moving M → 0 ≤ I.value (Fin.cons M A)) :
    0 ≤ I.value (Fin.cons D A) := by
  obtain ⟨H,hH⟩ := polarizedExists hx hp
  have ht : Tendsto (fun t : ℝ => I.value (Fin.cons D A) + t * I.value (Fin.cons H A))
      (𝓝[>] 0) (𝓝 (I.value (Fin.cons D A))) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
      (((tendsto_id (x := 𝓝 (0:ℝ))).mul_const (I.value (Fin.cons H A))).const_add
        (I.value (Fin.cons D A))))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  obtain ⟨r,c,B,hB,he⟩ := hd.2 (t • H) ⟨_,_,specIso k,overSpec X hp,pos_ample hH.2 ht⟩
  have hr := realCartier hH.1
  have hsum := realSum Finset.univ (fun i => c i • B i) (fun i => realSmul (realCartier (hB i).2.1) _)
  let M := fun P : Prime X => (sliceExists hp I.dimension P).some
  rw [← inFirst I A ha hd.1 hr,
    replaceFirst hx hp I _ ha (realAdd hd.1 (realSmul hr t)) hsum he,
    mixedSlice hx hp I M hsum _ ha,map_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [map_smul,smul_eq_mul,← mixedSlice hx hp I M (realCartier (hB i).2.1) _ ha]
  exact mul_nonneg (hB i).1 (h _ (hB i).2)

lemma closedPair (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+2)) (hd : ClosedMovable D) (he : ClosedMovable E)
    (A : Fin n → Divisor X) (ha : ∀ i, FreeDiv (A i)) :
    0 ≤ I.value (Fin.cons D (Fin.cons E A)) := by
  have hr (B : Divisor X) (h : RCartier B) : ∀ i, RCartier (Fin.cons (α := fun _ => Divisor X) B A i) := by
    simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
    exact ⟨h,fun i => (ha i).real⟩
  refine closedLimit hx hp I hd _ (hr E he.1) fun M hM => ?_
  have hi : Brunn.Form I.value := ⟨I.linear,I.symmetric⟩
  have hh := congrFun (hi.swap M E) A
  unfold Brunn.fix at hh
  rw [hh]
  exact closedLimit hx hp I he _ (hr M (realCartier hM.1))
    fun _ hm => movingPair hx hp I hm hM A ha

end BCHM.NV.Increment.Pencil
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open Session1 Dimension.CurveTheory
variable {k : Type u} [Field k] {X Y V : Variety k} {n : ℕ}
  {g : X.S ⟶ V.S} {j : Y.S ⟶ X.S} {P H J : Divisor X}

lemma trivialThrough (hx : IsNormal X.S) (hk : j ≫ X.toSpec = Y.toSpec)
    (hu : RCartier P) {v : V.S}
    (ht : ∀ C : Curve X, C.Vertical g → g (C.f (genericPoint C.T.S)) = v → ZeroOn P C)
    (h : ∀ y : Y.S, g (j y) = v)
    {E : Divisor Y} (he : Restricts j P E) : FieldTrivial E := by
  refine ⟨(realRes he).2,fun C => ?_⟩
  by_cases hn : ∃ x y, (C.f ≫ j) x ≠ (C.f ≫ j) y
  · let C' : Curve X := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ j,
      by rw [Category.assoc,hk,C.overK],hn⟩
    obtain ⟨F,hF,h₀⟩ := ht C' (fun x y => (h _).trans (h _).symm)
      (h _)
    exact ⟨F,through hx he (g := C.f) hF,h₀⟩
  push Not at hn
  exact ⟨0,through hx he (restrictsConstant hn hu),by simp⟩

lemma mixedVertical (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+2)) (hp' : RCartier P) (hh : RCartier H) (hj : RCartier J)
    {v : V.S} (hv : IsClosed ({v} : Set V.S)) (hf : ∀ F ∈ J.support, g F.val = v)
    (ht : ∀ C : Curve X, C.Vertical g → g (C.f (genericPoint C.T.S)) = v → ZeroOn P C) :
    I.pair H P J = 0 := by
  let S := fun F : Prime X => (sliceExists hp I.dimension F).some
  rw [I.pair_comm,IntersectionForm.pair,mixedSlice hx hp I S hj _
    (by simp [Fin.forall_fin_succ,hp',hh])]
  simp only [evaluation,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro F hF
  apply mul_eq_zero_of_right
  have h (y : (S F).Y.S) : g ((S F).f y) = v := by
    have h := ((genericPoint_specializes y).map (S F).f.continuous).map g.continuous
    rw [(S F).generic,hf F hF] at h
    exact h.mem_closed hv (Set.mem_singleton v)
  have ht' := trivialThrough hx (S F).hk hp' ht h (trace_spec hx _ hp')
  unfold sliced
  rw [Fin.comp_cons]
  exact mixedFieldZero (S F).normal (S F).proj _ ht' _ (fun _ => trace_real hx _ hh)

lemma isolatedPoint (hd : topologicalKrullDim V.S = 1) (O : V.S.Opens) (ho : O ≠ ⊥) :
    ∃ Q : Prime V, Q.val ∈ O := by
  have := V.locallyFiniteType
  have := LocallyOfFiniteType.jacobsonSpace V.toSpec
  obtain ⟨y,hy,hc⟩ := nonempty_inter_closedPoints
    (show (O : Set V.S).Nonempty from (by_contra fun h => ho (bot_unique (fun x hx => (h ⟨x,hx⟩).elim)) : (O : Set V.S).Nonempty))
    O.isOpen.isLocallyClosed
  have h : Order.krullDim V.S = 1 := by
    rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := V.S))]
    exact hd
  refine ⟨⟨y,le_antisymm (WithBot.coe_le_coe.mp ((Order.coheight_le_krullDim y).trans h.le))
    (Order.one_le_iff_ne_zero.mpr ?_)⟩,hy⟩
  intro he
  have hmax := Order.coheight_eq_zero.mp he (Scheme.le_iff_specializes.mpr (genericPoint_specializes y))
  have hη := (Scheme.le_iff_specializes.mp hmax).mem_closed hc (Set.mem_singleton y)
  have hall (z : V.S) : z = y := (genericPoint_specializes z).mem_closed hc hη
  obtain ⟨x,z,hxz⟩ := nonconstantIdentity hd
  exact hxz ((hall x).trans (hall z).symm)

lemma supportedAbove (hs : Function.Surjective g) (hv : IsNormal V.S)
    (hd : topologicalKrullDim V.S = 1) {Q : Prime V}
    (hj : ProperRestriction g Q.divisor J) : ∀ F ∈ J.support, g F.val = Q.val := by
  intro F hF
  have hn := Finsupp.mem_support_iff.mp hF
  have h₀ : g F.val ≠ genericPoint V.S := fun he =>
    hn (properHorizontal hs hj F he)
  have h : Order.krullDim V.S = 1 := by
    rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := V.S))]
    exact hd
  let R : Prime V := ⟨_,le_antisymm
    (WithBot.coe_le_coe.mp ((Order.coheight_le_krullDim (g F.val)).trans h.le))
    (Pencil.nonzeroCoheight h₀)⟩
  exact by_contra fun h => hn (properOffPrime hs hv hj F R rfl
    (Finsupp.single_eq_of_ne (fun he : R = Q => h (congrArg Subtype.val he))))

end BCHM.NV.Increment
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open Session1 Dimension.CurveTheory BB
variable {k : Type u} [Field k] {X V : Variety k} {n : ℕ}
  {g : X.S ⟶ V.S} {P H J : Divisor X}

lemma positiveAgainst (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+1)) (hh : AmpleCartier (U := specBase k) X.toSpec H)
    (hj : RCartier J) (hne : J.support.Nonempty) (hpos : ∀ F ∈ J.support, 0 < J F) :
    0 < q I J H := by
  let S := fun F : Prime X => (sliceExists hp I.dimension F).some
  choose A hA using fun F => restrictCartier_exists hx (S F).f hh.1
  rw [q,mixedSliceWith hx hp I S hj _ (fun _ => realCartier hh.1)
    (fun F _ => A F) (fun F _ => cartierRes (hA F))]
  refine Finset.sum_pos (fun F hF => mul_pos (hpos _ hF) ?_) hne
  have := (S F).finite
  have ha := affineAmple hx (S F).normal hh (hA F)
  erw [(S F).hk] at ha
  have h : PolarizedBy (A F) := ⟨ha.1,ampleOfCartier ha⟩
  rw [(normalized (S F).normal (S F).proj (S F).form).diagonal (A F) h]
  exact mul_pos (by positivity) (volume_spec (S F).normal (specIso k) (overSpec _ (S F).proj)
    (S F).form.dimension h).1

theorem overCurve (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hv : IsNormal V.S) (hd : topologicalKrullDim V.S = 1) (hs : Function.Surjective g)
    (I : IntersectionForm X (n+2)) (hh : AmpleCartier (U := specBase k) X.toSpec H)
    (hP : RCartier P) (ht : TrivialOnOpen g P) :
    I.pair H P P ≤ 0 ∧
    (I.pair H P P = 0 → ∃ B L, Restricts g B L ∧ FieldTrivial (P-L)) := by
  obtain ⟨O,ho,ht⟩ := ht
  obtain ⟨Q,hQ⟩ := isolatedPoint hd O ho
  have hq := primeCartier hd hv Q
  obtain ⟨J,hJ,hJ'⟩ := properExists hs hv (realCartier hq)
  have hr := cartierRes (properRestricts hs hv hJ' hq)
  have hF := supportedAbove hs hv hd hJ'
  have hm : 0 < q I J H := by
    apply positiveAgainst hx hp I hh hJ
    · obtain ⟨x,hx'⟩ := hs Q.val
      obtain ⟨F,hf,_⟩ := fibreSupport hs hv hx hJ' x hx'
      exact ⟨F,Finsupp.mem_support_iff.mpr (fibrePos hs hv hx hJ' _ hf).ne'⟩
    exact fun F h => fibrePos hs hv hx hJ' F (hF F h)
  have h₂ := mixedVertical hx hp I hJ (realCartier hh.1) hJ (closedPrime hd Q) hF
    (fun C hc _ => ⟨0,through hv hr (g := C.f) (restrictsConstant (g := C.f ≫ g) (fun x y => hc x y) (realCartier hq)),by simp⟩)
  have h₃ := mixedVertical hx hp I hP (realCartier hh.1) hJ (closedPrime hd Q) hF
    (fun C hc he => ht C hc (he.symm ▸ hQ))
  obtain ⟨ha,hb⟩ := isotropic hx hp I ⟨hh.1,ampleOfCartier hh⟩ hP hJ hm h₂ h₃
  refine ⟨ha,fun he => ?_⟩
  obtain ⟨c,hc⟩ := hb he
  have hr' := restrictLinear (cartierRes (restrict_zero g)) hr (-c)
  rw [zero_add,zero_add] at hr'
  exact ⟨_,_,hr',by simpa [sub_eq_add_neg] using hc⟩

end BCHM.NV.Increment
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open Session1 Dimension.CurveTheory BB Pencil
variable {k : Type u} [Field k] {X Y V : Variety k} {n r : ℕ}
  {g : X.S ⟶ V.S} {P H L : Divisor X} {B : Divisor V}

lemma pushModification (a : Modification Y X) (hx : IsNormal X.S) (D : Divisor Y) :
    PushesTo a D (push a.f D) := by
  intro Q F he
  have hi := a.stalkIsoOverPrime hx F Q he
  have hd : a.f.residueDegree F.val = 1 := by
    letI := (a.f.residueFieldMap F.val).hom.toAlgebra
    change Module.finrank (X.S.residueField (a.f F.val)) (Y.S.residueField F.val) = 1
    apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
    refine ⟨RingHom.injective _,fun z => ?_⟩
    obtain ⟨w,rfl⟩ := Y.S.residue_surjective F.val z
    obtain ⟨u,rfl⟩ := (ConcreteCategory.bijective_of_isIso (a.f.stalkMap F.val)).2 w
    exact ⟨X.S.residue _ u,DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (Scheme.residue_residueFieldMap a.f F.val)) u⟩
  rw [push_coeff,Finset.sum_eq_single F,hd,Nat.cast_one,mul_one]
  · intro T hT hn
    exact (hn ((a.primeOver hx Q).unique (Finset.mem_filter.mp hT).2 he)).elim
  intro hn
  have hF : F ∉ D.support := fun h => hn (Finset.mem_filter.mpr ⟨h,he⟩)
  rw [Finsupp.notMem_support_iff.mp hF,zero_mul]

lemma pushOfFieldTrivialOfReal (a : Modification Y X) (hn : IsNormal X.S)
    (hy : IsNormal Y.S) (hp : IsHProjective X.toSpec) (hq : IsHProjective Y.toSpec)
    (J : IntersectionForm Y (n+1)) {D : Divisor Y} (hd : FieldTrivial D)
    (hpush : RCartier (push a.f D)) :
    ∃ R : Divisor X, PushesTo a D R ∧ FieldTrivial R := by
  obtain ⟨I⟩ := formOfDim hn hp ((modelDimension a).symm.trans J.dimension)
  refine ⟨_,pushModification a hn D,Fibre.mixedDetectCartier hn hp I hpush fun A hA => ?_⟩
  have h (i) : Restricts a.f (A i) (trace hn a.f (A i)) := trace_spec hn _ (hA i)
  rw [← push_mixed_of_real hn hy hp hq I J a.projective.2 hd.1 hpush A _ h]
  exact mixedFieldZero hy hq J hd _ (fun i => trace_real hn _ (hA i))

lemma pushOfFieldTrivial (a : Modification Y X) (hx : Regular X)
    (hy : IsNormal Y.S) (hp : IsHProjective X.toSpec) (hq : IsHProjective Y.toSpec)
    (J : IntersectionForm Y (n+1)) {D : Divisor Y} (hd : FieldTrivial D) :
    ∃ R : Divisor X, PushesTo a D R ∧ FieldTrivial R :=
  pushOfFieldTrivialOfReal a (normalOfRegular hx) hy hp hq J hd (regularReal hx _)

lemma fieldSum (hp : FieldTrivial P) (hl : FieldTrivial L) : FieldTrivial (P+L) := by
  refine ⟨realAdd hp.1 hl.1,fun C => ?_⟩
  obtain ⟨M,hM,hm⟩ := hp.2 C
  obtain ⟨N,hN,hn⟩ := hl.2 C
  exact ⟨M+N,by simpa using restrictLinear hM hN 1,by
    rw [Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _),hm,hn,zero_add]⟩

lemma overCurveDifference (hx : Regular X) (hp : IsHProjective X.toSpec)
    (hv : Regular V) (hq : IsHProjective V.toSpec)
    (hd : topologicalKrullDim V.S = 1) (hs : Function.Surjective g)
    (hk : g ≫ V.toSpec = X.toSpec) (I : IntersectionForm X (n+2)) (hh : VeryAmple H)
    (hP : ClosedMovable P) (ht : TrivialOnOpen g P)
    (hb : FibreAverage g r P H B) (hl : Restricts g B L) : FieldTrivial (P-L) := by
  have hn := normalOfRegular hx
  have hnv := normalOfRegular hv
  obtain ⟨ha,he⟩ := overCurve hn hp hnv hd hs I (affineAbsolute (affineSystem hh)) hP.1 ht
  obtain ⟨C,T,hT,ht⟩ := he (le_antisymm ha
    (closedPair hn hp I hP hP (fun _ => H) (fun _ => FreeDiv.ofVeryAmple hh)))
  have hc : FieldTrivial (C-B) := Fibre.correction (R := 0) hx hp hv hq (realCartier hh.1) hb
    (by rw [add_sub_cancel];exact hT) (by simpa using ht) (by simp)
  have ht' : Restricts g (C-B) (T-L) := by
    simpa only [neg_one_smul,← sub_eq_add_neg] using restrictLinear hT hl (-1:ℝ)
  simpa using fieldSum ht (fieldPull hnv hk hc ht')

end BCHM.NV.Increment
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open Session1
variable {k : Type u} [Field k] {X Y V : Variety k} {r : ℕ}
  {g : Y.S ⟶ V.S} {P H L : Divisor Y} {B : Divisor V}

lemma overPointDifference (hv : IsNormal V.S) (hd : topologicalKrullDim V.S = 0)
    (hP : RCartier P) (ht : TrivialOnOpen g P) (hl : Restricts g B L) :
    FieldTrivial (P-L) := by
  have he (x : V.S) : x = genericPoint V.S := by
    by_contra hn
    have hle : (1 : WithBot ℕ∞) ≤ topologicalKrullDim V.S := by
      rw [topologicalKrullDim,Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints,
        ← WithBot.coe_one]
      exact (WithBot.coe_le_coe.mpr (Pencil.nonzeroCoheight hn)).trans
        (Order.coheight_le_krullDim x)
    rw [hd] at hle
    exact (not_le_of_gt zero_lt_one) hle
  obtain ⟨O,ho,ht⟩ := ht
  obtain ⟨y,hy⟩ := (by_contra fun h => ho (bot_unique (fun x hx => (h ⟨x,hx⟩).elim)) : (O : Set V.S).Nonempty)
  have hp : FieldTrivial P := ⟨hP,fun C => ht C (fun x y => (he _).trans (he _).symm)
    (by rw [he (g _),← he y];exact hy)⟩
  have ht := differentFrames hv (restrictsConstant (fun x y => (he (g x)).trans (he (g y)).symm)
    (realRes hl).1) hl
  simpa [sub_eq_add_neg] using fieldSum hp ht

theorem smallBaseOfReal (a : Modification Y X) (hx : IsNormal X.S) (hy : Regular Y)
    (hp : IsHProjective Y.toSpec) (hv : Regular V) (hq : IsHProjective V.toSpec)
    (hs : Function.Surjective g) (hk : g ≫ V.toSpec = Y.toSpec)
    (hr : 0 < r) (hd : topologicalKrullDim Y.S = topologicalKrullDim V.S + r)
    (hv' : topologicalKrullDim V.S ≤ 1)
    (hh : VeryAmple H) (hP : ClosedMovable P) (ht : TrivialOnOpen g P)
    (hb : FibreAverage g r P H B) (hl : Restricts g B L)
    (hpush : RCartier (Pencil.push a.f (P-L))) :
    ∃ T : Divisor X, PushesTo a (P-L) T ∧ FieldTrivial T := by
  have hx' := projectiveImage a.projective (Resolution.surjective a) hp
  have hn := normalOfRegular hy
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hm := dimensionNat V
  generalize ((topologicalKrullDim V.S).unbotD 0).toNat = m at hm
  have hm' : m ≤ 1 := by exact_mod_cast (hm.ge.trans hv')
  interval_cases m
  · rw [Nat.cast_zero] at hm
    rw [hm,zero_add] at hd
    obtain ⟨I⟩ := formOfDim hn hp hd
    exact pushOfFieldTrivialOfReal a hx hn hx' hp I
      (overPointDifference (normalOfRegular hv) hm hP.1 ht hl) hpush
  rw [Nat.cast_one] at hm
  have he : topologicalKrullDim Y.S = (n+2 : ℕ) := by
    rw [hd,hm,add_comm];simp [Nat.cast_succ]
  obtain ⟨I⟩ := formOfDim hn hp he
  exact pushOfFieldTrivialOfReal a hx hn hx' hp I
    (overCurveDifference hy hp hv hq hm hs hk I hh hP ht hb hl) hpush

theorem smallBase (a : Modification Y X) (hx : Regular X) (hy : Regular Y)
    (hp : IsHProjective Y.toSpec) (hv : Regular V) (hq : IsHProjective V.toSpec)
    (hs : Function.Surjective g) (hk : g ≫ V.toSpec = Y.toSpec)
    (hr : 0 < r) (hd : topologicalKrullDim Y.S = topologicalKrullDim V.S + r)
    (hv' : topologicalKrullDim V.S ≤ 1)
    (hh : VeryAmple H) (hP : ClosedMovable P) (ht : TrivialOnOpen g P)
    (hb : FibreAverage g r P H B) (hl : Restricts g B L) :
    ∃ T : Divisor X, PushesTo a (P-L) T ∧ FieldTrivial T :=
  smallBaseOfReal a (normalOfRegular hx) hy hp hv hq hs hk hr hd hv' hh hP ht hb hl
    (regularReal hx _)

end BCHM.NV.Increment
end
