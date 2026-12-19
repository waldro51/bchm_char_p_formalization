module

public import BCHM.Session5.DesTraceCurve
public import BCHM.Session5.DesAverage
import BCHM.Session5.DesProper
import BCHM.Session5.DesDominant
import BCHM.Session5.DimCurve
import BCHM.Session2.ResolutionGraph
import BCHM.Session1.FrameRelations
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic

/-! Pullback of a divisorial norm on the finite locus. Simultaneous
frames over a finite fibre and the principal-divisor norm formula
identify the orders of vanishing at all primes there. The same
calculation works for real Cartier classes by linearity. -/
@[expose] public noncomputable section
open Module
open scoped Classical
universe u
namespace BCHM.NV.Increment.Pencil


theorem normProduct (K L Ω : Type u) [Field K] [Field L] [Field Ω] [Algebra K L]
    [Module.Finite K L] [Algebra K Ω] [IsAlgClosed Ω] :
    ∃ (n d : ℕ) (σ : Fin n → L →ₐ[K] Ω), n*d = finrank K L ∧
      ∀ x : L, algebraMap K Ω (Algebra.norm K x) = (∏ i, σ i x)^d := by
  let E := separableClosure K L
  have hf : Module.Finite E L := Module.Finite.of_restrictScalars_finite K E L
  let I := E →ₐ[K] Ω
  let n := Fintype.card I
  let d := finrank E L
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  choose σ hσ using fun i => IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := L) (e i)
  refine ⟨n,d,σ,?_,fun x => ?_⟩
  · unfold n d I
    rw [AlgHom.card,finrank_mul_finrank]
  have he : algebraMap E L (Algebra.norm E x) = x^d := by
    let q := ringExpChar E
    obtain ⟨a,t,ht⟩ := IsPurelyInseparable.pow_mem E q x
    have := expChar_of_injective_ringHom (algebraMap E L).injective q
    apply iterateFrobenius_inj L q a
    change (algebraMap E L (Algebra.norm E x))^(q^a) = (x^d)^(q^a)
    rw [← map_pow,← map_pow,← ht,Algebra.norm_algebraMap,map_pow,pow_right_comm,ht]
  rw [← Algebra.norm_norm (S := E),Algebra.norm_eq_prod_embeddings K Ω,
    ← Equiv.prod_comp e,← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => by
    rw [← hσ i,← map_pow,← he]
    rfl

end BCHM.NV.Increment.Pencil
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment.Pencil
open Session1 GeneralFibre
variable {k : Type u} [Field k] {X Y T : Variety k} {n : ℕ}
  {p : Y.S ⟶ X.S} {D A : Divisor Y} {v : X.S}

lemma localInverse {s : Y.F} (ha : Principal A s)
    (y : Y.S) (h : y ∉ support (A + D)) : LocalEquation D y s⁻¹ := by
  let U : Y.S.Opens := ⟨(support (A+D))ᶜ,
    (isClosed_biUnion_finset (s := (A+D).support) (fun _ _ => isClosed_closure)).isOpen_compl⟩
  refine ⟨U,h,inv_ne_zero ha.1,fun F hf => ?_⟩
  have he : (A+D) F = 0 := Finsupp.notMem_support_iff.mp fun hh => hf (supportSelf hh)
  rw [Finsupp.add_apply,ha.2] at he
  rw [ord,Scheme.ord_inv,Int.cast_neg]
  exact eq_neg_of_add_eq_zero_right he

lemma avoidPush [IsProper p]
    (h : ∀ y, p y = v → y ∉ support D) : v ∉ support (push p D) := by
  rintro hv
  obtain ⟨Q,hq,hv'⟩ := Set.mem_iUnion₂.mp hv
  have hv'' : v ∈ p '' support D := by
    refine closure_minimal ?_ (p.isClosedMap _ (isClosed_biUnion_finset
      (s := D.support) (fun _ _ => isClosed_closure))) hv'
    rintro _ (rfl : _ = Q.val)
    by_contra hn
    apply Finsupp.mem_support_iff.mp hq
    rw [push_coeff]
    apply Finset.sum_eq_zero
    intro F hF
    obtain ⟨hf,he⟩ := Finset.mem_filter.mp hF
    exact (hn ⟨F.val,supportSelf hf,he⟩).elim
  obtain ⟨y,hy,he⟩ := hv''
  exact h y he hy

lemma normFrame [Infinite k] [IsDominant p] [IsProper p]
    (I : IntersectionForm X n) (J : IntersectionForm Y n)
    (hk : p ≫ X.toSpec = Y.toSpec) (hy : IsNormal Y.S)
    (hm : FreeDiv D) (hf : (p ⁻¹' {v}).Finite) :
    letI := (dominantFunctionFieldMap p).toAlgebra
    ∃ t : Y.F, (∀ y, p y = v → LocalEquation D y t) ∧
      LocalEquation (push p D) v (Algebra.norm X.F t) := by
  letI := (dominantFunctionFieldMap p).toAlgebra
  choose a ha using frames_of_cartier hm.1
  obtain ⟨w,hw,hw',_⟩ := hm.2 (genericPoint Y.S)
  obtain ⟨s,hs,hs',hv⟩ := chooseOutside hy ha hf.toFinset (fun x _ => hm.2 x) ⊥
    ⟨w,hw,by simpa using hw'⟩
  have hn : s ≠ 0 := by simpa using hs'
  obtain ⟨A,hA,_⟩ := principalExists _ hn
  have he (y : Y.S) (hy' : p y = v) : y ∉ support (A+D) :=
    avoids hy (ha _) hs hn (hv _ (hf.mem_toFinset.mpr hy')) hA
  have hpush := avoidPush he
  rw [map_add] at hpush
  refine ⟨s⁻¹,fun y h => localInverse hA y (he y h),?_⟩
  have hN := normIdentity I J hk (J.dimension.trans I.dimension.symm) hA
  have hne : Algebra.norm X.F s⁻¹ = (Algebra.norm X.F s)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,inv_mul_cancel₀ hn,map_one]
  rw [hne]
  exact localInverse hN v hpush

end BCHM.NV.Increment.Pencil
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment.Pencil
open Session1 GeneralFibre
variable {k : Type u} [Field k] {X Y T : Variety k} {n d b : ℕ}
  {p : Y.S ⟶ X.S} {q : T.S ⟶ X.S} {σ : Fin n → (T.S ⟶ Y.S)}

lemma unsupported (f : T.S ⟶ X.S) {D : Divisor X} (hc : Cartier D)
    (h : ∀ x, f x ∉ support D) : Restricts f D 0 := by
  let U : X.S.Opens := ⟨(support D)ᶜ,
    (isClosed_biUnion_finset (s := D.support) (fun _ _ => isClosed_closure)).isOpen_compl⟩
  have ht (x : T.S) : LocalEquation D (f x) 1 :=
    ⟨U,h x,one_ne_zero,fun F hF => by
      have h₀ := Finsupp.notMem_support_iff.mp (show F ∉ D.support from
        fun h => hF (supportSelf h))
      simp [h₀,ord]⟩
  refine cartierRes ⟨hc,(restrict_zero f).2.1,1,1,ht _,one_ne_zero,fun P =>
    ⟨1,1,ht _,⟨1,by simp,map_one _⟩,one_ne_zero,by simp [ord]⟩⟩

lemma normAt [Infinite k] [IsDominant p] [IsProper p]
    (I : IntersectionForm X b) (J : IntersectionForm Y b)
    (hk : p ≫ X.toSpec = Y.toSpec) (hy : IsNormal Y.S)
    (hx : IsNormal X.S)
    (hs : Function.Surjective q) (ht : ∀ i, Function.Surjective (σ i))
    (he : ∀ i, σ i ≫ p = q)
    {e : X.F →+* T.F} {a : Fin n → Y.F →+* T.F}
    (he' : ∀ t u, RestrictsFunction q t u ↔ e t = u)
    (ha : ∀ i t u, RestrictsFunction (σ i) t u ↔ a i t = u)
    (hn : letI := (dominantFunctionFieldMap p).toAlgebra
      ∀ x : Y.F, e (Algebra.norm X.F x) = (∏ i, a i x)^d)
    {D : Divisor Y} (hm : FreeDiv D) {G : Divisor T} {F : Fin n → Divisor T}
    (hG : ProperRestriction q (push p D) G)
    (hF : ∀ i, ProperRestriction (σ i) D (F i))
    (P : Prime T) (hf : (p ⁻¹' {q P.val}).Finite) :
    G P = (d • ∑ i, F i) P := by
  letI := (dominantFunctionFieldMap p).toAlgebra
  obtain ⟨t,ht',hn'⟩ := normFrame I J hk hy hm hf
  obtain ⟨_,h,h₀,hord⟩ := properFrame hs hx hG e he' hn'
  have h₁ (i : Fin n) : F i P = (ord P (a i t) : ℝ) ∧ a i t ≠ 0 := by
    have hti := ht' (σ i P.val) (by rw [← Scheme.Hom.comp_apply,he])
    obtain ⟨_,h₁,h₂,h₃⟩ := properFrame (ht i) hy (hF i) (a i) (ha i) hti
    exact ⟨h₃ P h₁,h₂⟩
  rw [hord P h,hn,ord,Scheme.ord_pow,Scheme.ord_prod _ _ _ (fun i _ => (h₁ i).2),
    Finsupp.smul_apply,Finsupp.finsetSum_apply,nsmul_eq_mul]
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_sum,ord,(h₁ _).1]

end BCHM.NV.Increment.Pencil
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open Session1

structure TestLine (k : Type u) [Field k] where
  T : Variety k
  hn : IsNormal T.S
  hp : IsHProjective T.toSpec
  I : IntersectionForm T 1

namespace TestLine
variable {k : Type u} [Field k] {X Y : Variety k} {D E : Divisor X} {A : Divisor Y}
  (C : TestLine k) (hx : IsNormal X.S) {f : C.T.S ⟶ X.S}

def score (f : C.T.S ⟶ X.S) (D : Divisor X) := weighted C.T (trace hx f D)

lemma score_eq {B : Divisor C.T} (h : Restricts f D B) : C.score hx f D = weighted C.T B := by
  have hd := (realRes h).1
  have h₁ := trace_spec hx f hd
  have he := trace_congr hx C.hn C.hp C.I (f := f) (A := fun _ => D)
    (B := fun _ => trace hx f D) (C := fun _ => B) (fun _ => h₁) (fun _ => h)
  have hv (M : Divisor C.T) (hm : RCartier M) :
      C.I.value (fun _ => M) = weighted C.T M := by
    rw [show (fun _ : Fin 1 => M) = Fin.cons M (fun _ : Fin 0 => M) by
      funext i;cases i using Fin.cases <;> simp]
    exact value_one_dim C.hn C.hp C.I hm _
  rw [hv _ (realRes h₁).2,hv _ (realRes h).2] at he
  exact he

lemma score_pull (hy : IsNormal Y.S) {g : Y.S ⟶ X.S} (h : Restricts g D A)
    (t : C.T.S ⟶ Y.S) : C.score hx (t ≫ g) D = C.score hy t A := by
  have h' := trace_spec hx (t ≫ g) (realRes h).1
  exact (C.score_eq hx h').trans (C.score_eq hy (through hx h h')).symm

lemma score_zero (f : C.T.S ⟶ X.S) : C.score hx f 0 = 0 := by
  rw [C.score_eq hx (cartierRes (restrict_zero f)),map_zero]

lemma score_linear (f : C.T.S ⟶ X.S) (h : RCartier D) (he : RCartier E) (t : ℝ) :
    C.score hx f (D + t • E) = C.score hx f D + t * C.score hx f E := by
  rw [C.score_eq hx (restrictLinear (trace_spec hx f h) (trace_spec hx f he) t),
    map_add,map_smul,smul_eq_mul]
  rfl

lemma score_smul (f : C.T.S ⟶ X.S) (h : RCartier D) (t : ℝ) :
    C.score hx f (t • D) = t * C.score hx f D := by
  simpa only [zero_add,C.score_zero hx] using C.score_linear hx f realZero h t

lemma score_sum (f : C.T.S ⟶ X.S) {ι : Type*} (s : Finset ι) (B : ι → Divisor X)
    (hb : ∀ i, RCartier (B i)) :
    C.score hx f (∑ i ∈ s,B i) = ∑ i ∈ s,C.score hx f (B i) := by
  induction s using Finset.induction_on with
  | empty => simp [C.score_zero hx]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    simpa only [one_smul,one_mul,ih] using C.score_linear hx f (hb i) (realSum s B hb) 1

end TestLine
end BCHM.NV.Increment
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment.Pencil
open Session1 BB
variable {k : Type u} [Field k] {X : Variety k} {D : Divisor X}

lemma linearFree (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    {l : Divisor X → ℝ}
    (hl : ∀ D E c, RCartier D → RCartier E → l (D + c • E) = l D + c * l E)
    (hz : ∀ D, FreeDiv D → l D = 0) (hd : RCartier D) : l D = 0 := by
  have ha (D : Divisor X) (h : AmpleCartier (U := specBase k) X.toSpec D) : l D = 0 := by
    obtain ⟨m,hm,hA⟩ := affinePower (specIso k) h
    have hb : FreeDiv (m • D) := by
      refine ⟨hA.1,fun x => ?_⟩
      obtain ⟨s,U,hu,_,hs,_,hg⟩ := hA.2 x
      exact ⟨s,hs,(hg _).mp hu⟩
    have he := hl 0 D (m:ℝ) realZero (realCartier h.1)
    have h0 : l 0 = 0 := by simpa using (hl 0 0 1 realZero realZero).symm
    rw [zero_add,Nat.cast_smul_eq_nsmul,hz _ hb,h0,zero_add] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr hm.ne')
  have he (D : Divisor X) (h : Ample (U := specBase k) X.toSpec D) : l D = 0 := by
    obtain ⟨n,c,A,h,rfl⟩ := h
    suffices ∀ s : Finset (Fin (n+1)), l (∑ i ∈ s,c i • A i) = 0 from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (hl 0 0 1 realZero realZero).symm
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,add_comm,hl _ _ _
        (realSum s _ (fun j => realSmul (realCartier (h j).2.1) (c j)))
        (realCartier (h i).2.1),ih,ha _ (h i).2,mul_zero,add_zero]
  obtain ⟨A,hA⟩ := polarizedExists hx hp
  refine linear_real hl (fun E hE => ?_) hd
  obtain ⟨m,hm,ht⟩ := ((eventually_gt_atTop 0).and (ample_twists hx (specIso k) hA hE)).exists
  have h := hl E _ 1 (realCartier hE) (realCartier (hA.multiple hm).1)
  rw [one_smul,he _ ht.2,he _ (hA.multiple hm).2,mul_zero,add_zero] at h
  exact h.symm

end BCHM.NV.Increment.Pencil
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment.Pencil
open Session1 GeneralFibre
variable {k : Type u} [Field k] {X Y T : Variety k} {n d b : ℕ}
  {p : Y.S ⟶ X.S} {q : T.S ⟶ X.S} {σ : Fin n → (T.S ⟶ Y.S)}

lemma normScore [Infinite k] [IsDominant p] [IsProper p]
    (I : IntersectionForm X b) (J : IntersectionForm Y b)
    (hk : p ≫ X.toSpec = Y.toSpec) (hy : IsNormal Y.S)
    (hx : Regular X) (hp : IsHProjective Y.toSpec) (hT : IsNormal T.S)
    (hs : Function.Surjective q) (ht : ∀ i, Function.Surjective (σ i))
    (he : ∀ i, σ i ≫ p = q)
    {e : X.F →+* T.F} {a : Fin n → Y.F →+* T.F}
    (he' : ∀ t u, RestrictsFunction q t u ↔ e t = u)
    (ha : ∀ i t u, RestrictsFunction (σ i) t u ↔ a i t = u)
    (hn : letI := (dominantFunctionFieldMap p).toAlgebra
      ∀ x : Y.F, e (Algebra.norm X.F x) = (∏ i, a i x)^d)
    (C : TestLine k) (f : C.T.S ⟶ T.S)
    (hf : ∀ P : Prime T, ∀ z, P.val ⤳ f z → (p ⁻¹' {q P.val}).Finite)
    {D : Divisor Y} (hd : RCartier D) :
    C.score (normalOfRegular hx) (f ≫ q) (push p D) =
      d * ∑ i, C.score hy (f ≫ σ i) D := by
  have hx' := normalOfRegular hx
  let l := fun E : Divisor Y => C.score hx' (f ≫ q) (push p E) -
      d * ∑ i, C.score hy (f ≫ σ i) E
  have hl (A B : Divisor Y) (t : ℝ) (ha : RCartier A) (hb : RCartier B) :
      l (A + t • B) = l A + t * l B := by
    unfold l
    rw [map_add,map_smul,C.score_linear hx' _ (regularReal hx _) (regularReal hx _)]
    simp_rw [C.score_linear hy _ ha hb,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  refine sub_eq_zero.mp (linearFree hy hp hl (fun E hm => ?_) hd)
  obtain ⟨G,hg,hG⟩ := properExists hs hx' (regularReal hx (push p E))
  choose F hr hF using fun i => properExists (ht i) hy hm.real
  have hc := properCartier hs hx' hG (push_cartier hx hm.1 p)
  have hh := Comparison.cartierSum Finset.univ F (fun i => properCartier (ht i) hy (hF i) hm.1)
  have hsum := realCartier hh
  have h0 : Restricts f (G - d • ∑ i, F i) 0 := by
    refine unsupported f (Dimension.CurveTheory.subCartier hc (cartierNat hh d)) fun z hz => ?_
    obtain ⟨P,hP,hz'⟩ := Set.mem_iUnion₂.mp hz
    have hw := normAt I J hk hy hx' hs ht he he' ha hn hm hG hF P
      (hf P z (specializes_iff_mem_closure.mpr hz'))
    exact Finsupp.mem_support_iff.mp hP (by rw [Finsupp.sub_apply,hw,sub_self])
  have hzero := C.score_eq hT h0
  rw [sub_eq_add_neg,← neg_one_smul ℝ,← Nat.cast_smul_eq_nsmul ℝ,
    C.score_linear hT f hg (realSmul hsum _),C.score_smul hT f hsum,
    C.score_sum hT f _ F hr,map_zero,neg_one_mul,← sub_eq_add_neg] at hzero
  have hσ (i) := C.score_pull hy hT (cartierRes (properRestricts (ht i) hy (hF i) hm.1)) f
  unfold l
  rw [C.score_pull hx' hT (cartierRes (properRestricts hs hx' hG (push_cartier hx hm.1 p))) f]
  simp_rw [hσ]
  exact hzero

end BCHM.NV.Increment.Pencil
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.Increment.Pencil
variable {k Ω : Type u} [Field k] [Field Ω] {X Y T : Variety k}
  {p : Y.S ⟶ X.S} {q : T.S ⟶ X.S}

def mark (e : X.F →+* Ω) : Spec (.of Ω) ⟶ X.S :=
  Spec.map (CommRingCat.ofHom e) ≫ X.S.fromSpecStalk (genericPoint X.S)

lemma mark_generic (e : X.F →+* Ω) (z : Spec (.of Ω)) :
    mark e z = genericPoint X.S := by
  rw [mark,Scheme.Hom.comp_apply,show Spec.map (CommRingCat.ofHom e) z =
    IsLocalRing.closedPoint X.F from Subsingleton.elim (α := PrimeSpectrum X.F) _ _]
  exact Scheme.fromSpecStalk_closedPoint

lemma mark_injective : Function.Injective (mark (X := X) (Ω := Ω)) := by
  intro e a h
  have he : CommRingCat.ofHom e = CommRingCat.ofHom a := by
    apply Spec.map_injective
    exact (cancel_mono (X.S.fromSpecStalk (genericPoint X.S))).mp h
  exact congrArg CommRingCat.Hom.hom he

lemma mark_comp (e : Y.F →+* Ω) {a : X.F →+* Y.F}
    (ha : Session1.Degree.Compatible p a) : mark e ≫ p = mark (e.comp a) := by
  unfold mark
  rw [Category.assoc,ha,← Category.assoc,← Spec.map_comp]
  rfl

lemma denseMark (δ : Spec (.of Ω) ⟶ X.S) (hd : DenseRange δ) :
    ∃ e : X.F →+* Ω, mark e = δ := by
  let z := IsLocalRing.closedPoint Ω
  have hz : δ z = genericPoint X.S := by
    apply Inseparable.eq
    apply Specializes.antisymm _ (genericPoint_specializes _)
    apply specializes_iff_mem_closure.mpr
    refine closure_minimal (s := Set.range δ) ?_ isClosed_closure (hd _)
    rintro _ ⟨x,rfl⟩
    rw [show x = z from Subsingleton.elim (α := PrimeSpectrum Ω) _ _]
    exact subset_closure (Set.mem_singleton _)
  have h (x : X.S) (he : δ z = x) :
      ∃ r : X.S.presheaf.stalk x →+* Ω, Spec.map (CommRingCat.ofHom r) ≫ X.S.fromSpecStalk x = δ := by
    subst x
    exact ⟨(Scheme.stalkClosedPointTo δ).hom,Scheme.Spec_stalkClosedPointTo_fromSpecStalk δ⟩
  exact h _ hz

lemma integralImage {A B : Scheme.{u}} [AlgebraicGeometry.IsIntegral A]
    (i : A ⟶ B) [QuasiCompact i] : AlgebraicGeometry.IsIntegral i.image := by
  have : IrreducibleSpace i.image := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set i.image)
    rw [← i.toImage.denseRange.closure_range]
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ A).image i.toImage
        i.toImage.continuous.continuousOn).closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

lemma pairMarks (hp : ProjectiveOver p) (hq : ProjectiveOver q)
    {a : T.F →+* Ω} {e : Y.F →+* Ω} (h : mark a ≫ q = mark e ≫ p) :
    ∃ (U : Variety k) (c : U.S ⟶ T.S) (d : U.S ⟶ Y.S) (r : U.F →+* Ω),
      ProjectiveOver c ∧ ProjectiveOver d ∧ c ≫ q = d ≫ p ∧
      mark r ≫ c = mark a ∧ mark r ≫ d = mark e := by
  let i := pullback.lift (mark a) (mark e) h
  have hfst : IsProjectiveMorphism (pullback.fst q p) :=
    IsProjectiveMorphism.of_iso (pullbackSymmetry p q) (Iso.refl T.S) (by simp)
      (IsProjectiveMorphism.baseChange hp.1 q)
  have hsnd : IsProjectiveMorphism (pullback.snd q p) :=
    IsProjectiveMorphism.baseChange hq.1 p
  have := isProper_of_isProjectiveMorphism _ hfst
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst q p)
  have : QuasiCompact i := inferInstance
  have := integralImage i
  let c := i.imageι ≫ pullback.fst q p
  let d := i.imageι ≫ pullback.snd q p
  have hc : IsProjectiveMorphism c :=
    Stacks.HProjective.IsHProjective.comp_isClosedImmersion i.imageι hfst
  have hd : IsProjectiveMorphism d :=
    Stacks.HProjective.IsHProjective.comp_isClosedImmersion i.imageι hsnd
  have := isProper_of_isProjectiveMorphism _ hc
  have := LocallyOfFiniteType.isLocallyNoetherian c
  let U : Variety k := ⟨i.image,c ≫ T.toSpec,Resolution.quasiProjective_comp (X := T) c hc⟩
  have he : c ≫ q = d ≫ p := by simp only [c,d,Category.assoc,pullback.condition]
  have hd' : d ≫ Y.toSpec = c ≫ T.toSpec := by
    rw [← hp.2,← Category.assoc,← he,Category.assoc,hq.2]
  obtain ⟨r,hr⟩ := denseMark (X := U) i.toImage i.toImage.denseRange
  exact ⟨U,c,d,r,⟨hc,rfl⟩,⟨hd,hd'⟩,he,by rw [hr];simp [c,i],by rw [hr];simp [d,i]⟩

end BCHM.NV.Increment.Pencil
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.Increment.Pencil
variable {k Ω : Type u} [Field k] [Field Ω] {X Y T : Variety k}
  {p : Y.S ⟶ X.S} {q : T.S ⟶ X.S}

lemma compProjective (hp : ProjectiveOver p) {f : T.S ⟶ Y.S} (hf : ProjectiveOver f) :
    ProjectiveOver (f ≫ p) :=
  ⟨IsProjectiveMorphism.comp hf.1 hp.1,by rw [Category.assoc,hp.2,hf.2]⟩

lemma tupleMarks (hp : ProjectiveOver p) (a : X.F →+* Ω) {n : ℕ}
    (e : Fin n → Y.F →+* Ω) (h : ∀ i, mark (e i) ≫ p = mark a) :
    ∃ (U : Variety k) (q : U.S ⟶ X.S) (σ : Fin n → (U.S ⟶ Y.S)) (r : U.F →+* Ω),
      ProjectiveOver q ∧ (∀ i, ProjectiveOver (σ i)) ∧ (∀ i, σ i ≫ p = q) ∧
      mark r ≫ q = mark a ∧ ∀ i, mark r ≫ σ i = mark (e i) := by
  induction n with
  | zero =>
    refine ⟨X,𝟙 _,Fin.elim0,a,?_,fun i => i.elim0,fun i => i.elim0,Category.comp_id _,fun i => i.elim0⟩
    exact (Modification.identity X).projective
  | succ n ih =>
    obtain ⟨T,q,σ,r,hq,hσ,he,hr,ht⟩ := ih (fun i => e i.succ) (fun i => h i.succ)
    obtain ⟨U,c,d,s,hc,hd,hcd,hs,hh⟩ := pairMarks hp hq (hr.trans (h 0).symm)
    let τ : Fin (n+1) → (U.S ⟶ Y.S) := Fin.cons d (fun i => c ≫ σ i)
    refine ⟨U,c ≫ q,τ,s,compProjective hq hc,?_,?_,by rw [← Category.assoc,hs,hr],?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hd
      | succ j => exact compProjective (hσ j) hc
    · intro i
      cases i using Fin.cases with
      | zero => exact hcd.symm
      | succ j => simp only [τ,Fin.cons_succ,Category.assoc,he]
    intro i
    cases i using Fin.cases with
    | zero => exact hh
    | succ j => simp only [τ,Fin.cons_succ,← Category.assoc,hs,ht]

lemma normalTuple (hp : ProjectiveOver p) (a : X.F →+* Ω) {n : ℕ}
    (e : Fin n → Y.F →+* Ω) (h : ∀ i, mark (e i) ≫ p = mark a) :
    ∃ (U : Variety k) (q : U.S ⟶ X.S) (σ : Fin n → (U.S ⟶ Y.S)) (r : U.F →+* Ω),
      IsNormal U.S ∧ ProjectiveOver q ∧ (∀ i, ProjectiveOver (σ i)) ∧
      (∀ i, σ i ≫ p = q) ∧ mark r ≫ q = mark a ∧ ∀ i, mark r ≫ σ i = mark (e i) := by
  obtain ⟨T,q,σ,r,hq,hσ,he,hr,ht⟩ := tupleMarks hp a e h
  obtain ⟨U,b,hu,_⟩ := Resolution.normalization T
  let s := r.comp b.pull.symm.toRingHom
  have hs : mark s ≫ b.f = mark r := by
    have hh : s.comp b.pull.toRingHom = r := RingHom.ext fun x => by simp [s]
    rw [mark_comp s b.generic,hh]
  exact ⟨U,b.f ≫ q,fun i => b.f ≫ σ i,s,hu,compProjective hq b.projective,
    fun i => compProjective (hσ i) b.projective,fun i => by rw [Category.assoc,he],
    by rw [← Category.assoc,hs,hr],fun i => by rw [← Category.assoc,hs,ht]⟩

end BCHM.NV.Increment.Pencil
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.Increment.Pencil
open Session1
variable {k Ω : Type u} [Field k] [Field Ω] {X Y T : Variety k}
  {p : Y.S ⟶ X.S} {q : T.S ⟶ X.S} {n b : ℕ}

lemma restrictDominant [IsDominant p] (t : X.F) (s : Y.F) :
    RestrictsFunction p t s ↔ dominantFunctionFieldMap p t = s := by
  have hη := map_genericPoint_of_isDominant p
  let j := X.S.presheaf.stalkSpecializes (specializes_of_eq hη)
  have hw (x : X.S) (hx : x = genericPoint X.S) :
      algebraMap (X.S.presheaf.stalk x) X.S.functionField
        (X.S.presheaf.stalkSpecializes (specializes_of_eq hx) t) = t := by
    subst x
    change X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S))
      (X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S)) t) = t
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  have he : CommRingCat.ofHom (dominantFunctionFieldMap p) =
      j ≫ p.stalkMap (genericPoint Y.S) := by
    apply Spec.map_injective
    apply (cancel_mono (X.S.fromSpecStalk (genericPoint X.S))).mp
    rw [Spec.map_comp,Category.assoc,Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
    exact (dominantCompatible (g := p)).symm
  have h : RestrictsFunction p t (dominantFunctionFieldMap p t) :=
    ⟨j t,hw _ hη,(DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) t).symm⟩
  exact ⟨fun he => restrict_unique h he,fun he => he ▸ h⟩

lemma markOnto (hp : ProjectiveOver p) {r : Y.F →+* Ω} {s : X.F →+* Ω}
    (h : mark r ≫ p = mark s) : Function.Surjective p := by
  apply onto hp
  let z : Spec (.of Ω) := IsLocalRing.closedPoint Ω
  rw [← mark_generic r z,← Scheme.Hom.comp_apply,h,mark_generic]

lemma splitNorm [IsDominant p] (hp : ProjectiveOver p) (I : IntersectionForm X b)
    (J : IntersectionForm Y b) :
    letI := (dominantFunctionFieldMap p).toAlgebra
    ∃ (n d : ℕ) (U : Variety k) (q : U.S ⟶ X.S) (σ : Fin n → (U.S ⟶ Y.S))
      (e : X.F →+* U.F) (a : Fin n → Y.F →+* U.F),
      IsNormal U.S ∧ ProjectiveOver q ∧ Function.Surjective q ∧
      (∀ i, ProjectiveOver (σ i)) ∧ (∀ i, Function.Surjective (σ i)) ∧ (∀ i, σ i ≫ p = q) ∧
      (∀ t u, RestrictsFunction q t u ↔ e t = u) ∧
      (∀ i t u, RestrictsFunction (σ i) t u ↔ a i t = u) ∧
      n*d = Module.finrank X.F Y.F ∧
      ∀ x : Y.F, e (Algebra.norm X.F x) = (∏ i, a i x)^d := by
  letI := (dominantFunctionFieldMap p).toAlgebra
  have hf : Module.Finite X.F Y.F :=
    Fibre.finiteOfSameDimension I J p hp.2 _ dominantCompatible
  let Ω := AlgebraicClosure X.F
  obtain ⟨n,d,w,hnd,hw⟩ := normProduct X.F Y.F Ω
  let j := algebraMap X.F Ω
  have hmark (i : Fin n) : mark (w i).toRingHom ≫ p = mark j := by
    have he : (w i).toRingHom.comp (dominantFunctionFieldMap p) = j :=
      RingHom.ext fun x => (w i).commutes x
    rw [mark_comp _ dominantCompatible,he]
  obtain ⟨U,q,σ,r,hU,hq,hσ,he,hr,h'⟩ := normalTuple hp j (fun i => (w i).toRingHom) hmark
  have hs := markOnto hq hr
  have ht i := markOnto (hσ i) (h' i)
  have : Surjective q := ⟨hs⟩
  letI : ∀ i, Surjective (σ i) := fun i => ⟨ht i⟩
  let e := dominantFunctionFieldMap q
  let a := fun i => dominantFunctionFieldMap (σ i)
  refine ⟨n,d,U,q,σ,e,a,hU,hq,hs,hσ,ht,he,restrictDominant,
    fun i => restrictDominant,hnd,fun x => ?_⟩
  have heq : r.comp e = j :=
    mark_injective ((mark_comp r (dominantCompatible (g := q))).symm.trans hr)
  have ha (i) : r.comp (a i) = (w i).toRingHom :=
    mark_injective ((mark_comp r (dominantCompatible (g := σ i))).symm.trans (h' i))
  apply r.injective
  rw [map_pow,map_prod]
  change (r.comp e) (Algebra.norm X.F x) = (∏ i, (r.comp (a i)) x)^d
  simp_rw [heq,ha]
  exact hw x

end BCHM.NV.Increment.Pencil
end
