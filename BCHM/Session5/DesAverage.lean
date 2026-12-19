module

public import BCHM.Session5.DesPencil
public import BCHM.Session5.DesWeil
import BCHM.Session1.BBSlope
import BCHM.Session1.BoundedAmple
import BCHM.Session1.BrunnReal
import BCHM.Session1.FrameRelations
import BCHM.Session1.Volume
import BCHM.Session5.DesGenerated
import BCHM.Session5.DimCurve
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward
import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Basic operations on moving classes and the recursion for mixed degrees. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Pencil
open Session1 BB GeneralFibre
variable {k : Type u} [Field k] {X Y : Variety k} {n r : ℕ} {g : Y.S ⟶ X.S}
  {D H : Divisor Y}

lemma movingZero : Moving (0 : Divisor Y) := by
  exact ⟨(restrict_zero (X := Y) (Y := Y) (𝟙 Y.S)).1,fun _ =>
    ⟨1,Or.inr (by simp [ord]),one_ne_zero,⊤,trivial,by simp [ord]⟩⟩

lemma Moving.add (hD : Moving D) (hH : Moving H) : Moving (D + H) := by
  refine ⟨cartier_add hD.1 hH.1, fun Q => ?_⟩
  obtain ⟨s, hs, hs0, A, hxA, hA⟩ := hD.2 Q
  obtain ⟨t, ht, ht0, B, hxB, hB⟩ := hH.2 Q
  refine ⟨s*t, (unroundedSectionTest _ _ _ _ (mul_ne_zero hs0 ht0)).mpr ?_,
    mul_ne_zero hs0 ht0, A ⊓ B, ⟨hxA, hxB⟩, ?_⟩
  · intro P hp
    have h₁ := (unroundedSectionTest _ _ _ _ hs0).mp hs P hp
    have h₂ := (unroundedSectionTest _ _ _ _ ht0).mp ht P hp
    rw [Finsupp.add_apply, ord, Scheme.ord_mul hs0 ht0, Int.cast_add, mul_add]
    unfold ord at h₁ h₂
    linarith
  intro P hp
  have h₁ := hA P hp.1
  have h₂ := hB P hp.2
  rw [Finsupp.add_apply, ord, Scheme.ord_mul hs0 ht0, Int.cast_add, mul_add]
  unfold ord at h₁ h₂
  linarith

lemma Moving.nat (hD : Moving D) (m : ℕ) : Moving (m • D) := by
  induction m with
  | zero => simpa using (movingZero (Y := Y))
  | succ m ih => rw [succ_nsmul]; exact ih.add hD

lemma movingSum {ι : Type*} {B : ι → Divisor Y} {s : Finset ι}
    (h : ∀ i ∈ s, Moving (B i)) : Moving (∑ i ∈ s, B i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (movingZero (Y := Y))
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma principalZero {s : Y.F} (h : Principal D s) : FieldTrivial D := by
  have he (y : Y.S) : LocalEquation D y s := ⟨⊤,trivial,h.1,fun P _ => h.2 P⟩
  have hc : Cartier D := fun y => ⟨⊤,s,trivial,h.1,fun P _ => h.2 P⟩
  refine ⟨realCartier hc,fun C => ⟨0,cartierRes ⟨hc,(restrict_zero C.f).2.1,
    s,1,he _,one_ne_zero,fun P => ?_⟩,by simp⟩⟩
  exact ⟨s,1,he _,⟨1,by rw [map_one,div_self h.1],map_one _⟩,one_ne_zero,by simp [ord]⟩

lemma traceChoice (hx : IsNormal X.S) (hy : IsNormal Y.S) {A : Divisor X}
    (h : Restricts g A H) (h' : Restricts g A D)
    {B : Divisor Y} {s : Y.F} (hs : Principal (B-D) s) : FieldTrivial (B-H) := by
  have he := principalZero hs
  have he' := differentFrames hx h' h
  have hb : RCartier B := by
    simpa using realAdd he.1 (realRes h').2
  refine ⟨realSub hb (realRes h).2,fun C => ?_⟩
  obtain ⟨T,hT,ht⟩ := he.2 C
  obtain ⟨U,hU,hu⟩ := he'.2 C
  refine ⟨T+U,?_,?_⟩
  · simpa using restrictLinear hT hU 1
  rw [Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _),ht,hu,add_zero]

lemma positiveMember (hy : IsNormal Y.S) (hp : IsHProjective Y.toSpec)
    (I : IntersectionForm Y (n+1)) (hh : PolarizedBy H)
    {s : Y.F} (h : Principal (D-H) s) : D.support.Nonempty := by
  have h₀ := principalZero h
  have hd : RCartier D := by simpa using realAdd h₀.1 (realCartier hh.1)
  apply Finsupp.support_nonempty_iff.mpr
  intro hn
  have he := replaceFirst hy hp I (fun _ => H) (fun _ => realCartier hh.1)
    hd (realCartier hh.1) h₀
  rw [show Fin.cons H (fun _ : Fin n => H) = fun _ => H by
    funext i;cases i using Fin.cases <;> simp] at he
  rw [hn] at he
  let M := fun P : Prime Y => (sliceExists hp I.dimension P).some
  rw [mixedSlice hy hp I M realZero _ (fun _ => realCartier hh.1),map_zero,
    (normalized hy hp I).diagonal _ hh] at he
  exact (mul_pos (by positivity) (volume_spec hy (specIso k) (overSpec Y hp)
    I.dimension hh).1).ne he

lemma multiplicity (hc : Cartier D) (he : 0 ≤ D) :
    ∃ d : Prime Y → ℕ, (∀ P, D P = d P) ∧ ∀ P ∈ D.support, 0 < d P := by
  choose a ha using coeff_integer hc
  have hn (P) : 0 ≤ a P := by exact_mod_cast (show (0:ℝ) ≤ (a P : ℝ) from (he P).trans_eq (ha P))
  have h (P) : D P = ((a P).toNat : ℝ) := by
    rw [ha,← Int.cast_natCast,Int.toNat_of_nonneg (hn P)]
  refine ⟨fun P => (a P).toNat,h,fun P hP => Nat.pos_of_ne_zero fun hz =>
    Finsupp.mem_support_iff.mp hP (by change (a P).toNat = 0 at hz;rw [h,hz,Nat.cast_zero])⟩

end BCHM.NV.Increment.Pencil
end

/-! Cutting one horizontal hyperplane computes both the fibre degree and
the mixed linear functional on the base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Pencil
open Session1 BB GeneralFibre
variable {k : Type u} [Field k] {X Y W : Variety k} {n r : ℕ} {g : Y.S ⟶ X.S}
  {j : Y.S ⟶ W.S} {D G F : Divisor Y} {B : Divisor X} {H : Divisor W}

def Tests (g : Y.S ⟶ X.S) (I : IntersectionForm Y (n+r+1)) (J : IntersectionForm X (n+1))
    (G D : Divisor Y) (B : Divisor X) : Prop :=
  ∀ A : Fin n → Divisor X, ∀ T : Fin n → Divisor Y, (∀ i, Restricts g (A i) (T i)) →
    I.value (Fin.cons (α := fun _ => Divisor Y) D (Fin.append T (fun _ : Fin r => G))) = J.value (Fin.cons B A)

def DegreeTests (g : Y.S ⟶ X.S) (I : IntersectionForm Y (n+r+1)) (J : IntersectionForm X (n+1))
    (G : Divisor Y) (d : ℕ) : Prop :=
  ∀ A : Fin n → Divisor X, ∀ T : Fin n → Divisor Y, (∀ i, Restricts g (A i) (T i)) →
    ∀ (B : Divisor X) (L : Divisor Y), Restricts g B L →
    I.value (Fin.cons L (Fin.append T (fun _ : Fin r => G))) = (d:ℝ) * J.value (Fin.cons B A)

lemma noTail {β : Type*} (T : Fin n → β) (G : β) :
    Fin.append T (fun _ : Fin 0 => G) = T :=
  funext fun i => Fin.append_left ..

lemma endsWith (T : Fin n → Divisor Y) (D G : Divisor Y) :
    Fin.cons (α := fun _ => Divisor Y) D (Fin.append T (fun _ : Fin (r+1) => G)) =
      Fin.snoc (α := fun _ => Divisor Y) (Fin.cons (α := fun _ => Divisor Y) D (Fin.append T (fun _ : Fin r => G))) G := by
  have he : (fun _ : Fin (r+1) => G) = Fin.snoc (α := fun _ => Divisor Y) (fun _ => G) G := by
    funext i
    cases i using Fin.lastCases <;> simp
  rw [he,Fin.append_snoc,Fin.cons_snoc_eq_snoc_cons]

lemma cutStep (hx : IsNormal X.S) (hy : IsNormal Y.S) (hw : IsNormal W.S)
    (hp : IsHProjective Y.toSpec) (I : IntersectionForm Y (n+(r+1)+1))
    (M : ∀ P : Prime Y, Slice P (n+r+1))
    (hg : Restricts j H G) (hf : RCartier F) (hfg : FieldTrivial (F-G))
    (hd : RCartier D) (E : ∀ P, Divisor (M P).Y)
    (he : ∀ P, Restricts (M P).f D (E P))
    (A : Fin n → Divisor X) (T : Fin n → Divisor Y) (ht : ∀ i, Restricts g (A i) (T i)) :
    I.value (Fin.cons (α := fun _ => Divisor Y) D (Fin.append T (fun _ : Fin (r+1) => G))) =
      ∑ P ∈ F.support, F P * (M P).form.value
        (Fin.cons (E P) (Fin.append (trace hx ((M P).f ≫ g) ∘ A)
          (fun _ : Fin r => trace hw ((M P).f ≫ j) H))) := by
  have hG := (realRes hg).2
  have hr : ∀ i, RCartier (Fin.cons (α := fun _ => Divisor Y) D (Fin.append T (fun _ : Fin r => G)) i) := by
    rw [Fin.forall_fin_succ,Fin.cons_zero]
    refine ⟨hd,fun i => ?_⟩
    rw [Fin.cons_succ]
    exact appendAll RCartier (fun i => (realRes (ht i)).2) (fun _ : Fin r => hG) i
  rw [endsWith,reverseLast I _ G hG,← replaceFirst hy hp I _ hr hf hG hfg]
  apply mixedSliceWith hy hp I M hf _ hr
  intro P i
  cases i using Fin.cases with
  | zero => simp [he]
  | succ i =>
    rw [Fin.cons_succ,Fin.cons_succ]
    exact appendRestrict (fun i => through hx (ht i) (trace_spec hx _ (realRes (ht i)).1))
      (fun _ => through hw hg (trace_spec hw _ (realRes hg).1)) i

end BCHM.NV.Increment.Pencil
end

/-! Combining the contributions with their scheme-theoretic multiplicities. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Pencil
open Session1 BB GeneralFibre
variable {k : Type u} [Field k] {X Y W : Variety k} {n r : ℕ} {g : Y.S ⟶ X.S}
  {j : Y.S ⟶ W.S} {D G F : Divisor Y} {B : Divisor X} {H : Divisor W}

def Computed (g : Y.S ⟶ X.S) (I : IntersectionForm Y (n+r+1)) (J : IntersectionForm X (n+1))
    (G D : Divisor Y) : Prop :=
  ∃ (d : ℕ) (B : Divisor X), 0 < d ∧ DegreeTests g I J G d ∧ Tests g I J G D B ∧
    (Moving D → Moving B)

lemma sum_test (hx : Regular X) (hp : IsHProjective X.toSpec)
    (J : IntersectionForm X (n+1)) {ι : Type*} (s : Finset ι)
    (c : ι → ℕ) (B : ι → Divisor X) (A : Fin n → Divisor X) :
    J.value (Fin.cons (∑ i ∈ s, c i • B i) A) =
      ∑ i ∈ s, (c i:ℝ) * J.value (Fin.cons (B i) A) := by
  let M := fun P : Prime X => (sliceExists hp J.dimension P).some
  have h (T : Divisor X) := mixedSlice (normalOfRegular hx) hp J M
    (regularReal hx T) A (fun _ => regularReal hx _)
  simp only [h,map_sum,map_nsmul,nsmul_eq_mul]

set_option maxHeartbeats 1200000 in
lemma assemble (hx : Regular X) (hy : IsNormal Y.S) (hw : IsNormal W.S)
    (hp : IsHProjective Y.toSpec) (hq : IsHProjective X.toSpec)
    (I : IntersectionForm Y (n+(r+1)+1)) (J : IntersectionForm X (n+1))
    (M : ∀ P : Prime Y, Slice P (n+r+1))
    (hg : Restricts j H G) (hf : Cartier F) (hf₀ : 0 ≤ F) (hfs : F.support.Nonempty)
    (hfg : FieldTrivial (F-G))
    (hd : RCartier D) (E : ∀ P, Divisor (M P).Y)
    (he : ∀ P, Restricts (M P).f D (E P))
    (hem : Moving D → ∀ P ∈ F.support, Moving (E P))
    (h : ∀ P ∈ F.support, Computed ((M P).f ≫ g) (M P).form J
      (trace hw ((M P).f ≫ j) H) (E P)) :
    Computed g I J G D := by
  have hn := normalOfRegular hx
  have aux (P : Prime Y) : ∃ (d : ℕ) (B : Divisor X), P ∈ F.support →
      let U := trace hw ((M P).f ≫ j) H
      0 < d ∧ DegreeTests ((M P).f ≫ g) (M P).form J U d ∧
      Tests ((M P).f ≫ g) (M P).form J U (E P) B ∧ (Moving (E P) → Moving B) := by
    by_cases hP : P ∈ F.support
    · obtain ⟨d,B,hb⟩ := h P hP
      exact ⟨d,B,fun _ => hb⟩
    exact ⟨0,0,fun h => (hP h).elim⟩
  choose d C hc using aux
  obtain ⟨c,hc',hc₀⟩ := multiplicity hf hf₀
  refine ⟨∑ P ∈ F.support, c P * d P,∑ P ∈ F.support, c P • C P,?_,?_,?_,?_⟩
  · exact Finset.sum_pos (fun P hP => Nat.mul_pos (hc₀ P hP) (hc P hP).1) hfs
  · intro A T ht B L hl
    let K := fun P => trace hn ((M P).f ≫ g) B
    have hk (P) : Restricts (M P).f L (K P) := through hn hl (trace_spec hn _ (realRes hl).1)
    rw [cutStep hn hy hw hp I M hg (realCartier hf) hfg (realRes hl).2 K hk A T ht,
      Nat.cast_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro P hP
    rw [(hc P hP).2.1 A (trace hn ((M P).f ≫ g) ∘ A) (fun i => trace_spec hn _ (realRes (ht i)).1)
      B (K P) (trace_spec hn _ (realRes hl).1),hc',Nat.cast_mul,mul_assoc]
  · intro A T ht
    rw [cutStep hn hy hw hp I M hg (realCartier hf) hfg hd E he A T ht,
      sum_test hx hq J]
    apply Finset.sum_congr rfl
    intro P hP
    rw [hc',(hc P hP).2.2.1 A (trace hn ((M P).f ≫ g) ∘ A) (fun i => trace_spec hn _ (realRes (ht i)).1)]
  exact fun hD => movingSum fun P hP => ((hc P hP).2.2.2 (hem hD P hP)).nat _

end BCHM.NV.Increment.Pencil
end

/-! The cone generated by movable integral systems. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment.Pencil
open Session1 BB
variable {k : Type u} [Field k] {X : Variety k} {D H : Divisor X}

def Cone (D : Divisor X) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℝ) (M : Fin n → Divisor X),
    (∀ i, 0 ≤ c i ∧ Moving (M i)) ∧ D = ∑ i, c i • M i

lemma Moving.cone (h : Moving D) : Cone D :=
  ⟨1,fun _ => 1,fun _ => D,fun _ => ⟨zero_le_one,h⟩,by simp⟩

lemma Cone.add (hd : Cone D) (hh : Cone H) : Cone (D+H) := by
  obtain ⟨m,c,A,ha,rfl⟩ := hd
  obtain ⟨n,d,B,hb,rfl⟩ := hh
  refine ⟨m+n,Fin.append c d,Fin.append A B,?_,by simp [Fin.sum_univ_add]⟩
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa using ha j
  intro j
  simpa using hb j

lemma Cone.smul (hd : Cone D) {a : ℝ} (ha : 0 ≤ a) : Cone (a • D) := by
  obtain ⟨m,c,A,h,rfl⟩ := hd
  exact ⟨m,fun i => a*c i,A,fun i => ⟨mul_nonneg ha (h i).1,(h i).2⟩,
    by simp only [Finset.smul_sum,mul_smul]⟩

lemma coneSum {ι : Type*} {B : ι → Divisor X} {s : Finset ι}
    (h : ∀ i ∈ s, Cone (B i)) : Cone (∑ i ∈ s, B i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (movingZero (Y := X)).cone
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma coneAmple (ha : Ample (U := specBase k) X.toSpec D) : Cone D := by
  obtain ⟨n,c,A,h,rfl⟩ := ha
  apply coneSum
  intro i _
  apply Cone.smul _ (h i).1.le
  obtain ⟨m,hm,hA⟩ := affinePower (specIso k) (h i).2
  have hp : Moving (m • A i) := by
    refine ⟨hA.1,fun P => ?_⟩
    obtain ⟨s,U,hu,_,hs,_,hg⟩ := hA.2 P.val
    exact ⟨s,hs,(hg _).mp hu⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  simpa only [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hm'.ne'] using
    hp.cone.smul (inv_pos.mpr hm').le

lemma conePerturb (hx : IsNormal X.S) (ha : AbsAmple H) (hd : RCartier D) :
    ∃ t : ℝ, 0 < t ∧ Cone (H-t • D) := by
  obtain ⟨n,c,A,h,rfl⟩ := ample_at_point X.toSpec (specIso k) ha
  let i : Fin (n+1) := 0
  have h₀ : PolarizedBy (A i) := ⟨(h i).2.1,ampleOfCartier (h i).2⟩
  have hn : RCartier (-D) := by simpa using realSub realZero hd
  have hr := (Brunn.perturb hx (specIso k) h₀ hn).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hp,hq⟩ := (ht.and hr).exists
  refine ⟨c i*t,mul_pos (h i).1 hp,?_⟩
  have hc := (coneAmple hq).smul (h i).1.le
  have hs : Cone (∑ j ∈ Finset.univ.erase i, c j • A j) :=
    coneSum fun j _ => (coneAmple (ampleOfCartier (h j).2)).smul (h j).1.le
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),mul_smul]
  convert hc.add hs using 1
  rw [smul_add,smul_neg,smul_neg]
  abel

lemma coneClosed (hd : Cone D) (hr : RCartier D) : ClosedMovable D := by
  refine ⟨hr,fun A hA => ?_⟩
  obtain ⟨m,c,E,hc,he⟩ := hd.add (coneAmple (ample_at_point X.toSpec (specIso k) hA))
  refine ⟨m,c,E,hc,?_⟩
  rw [he,sub_self]
  exact ⟨realZero,fun C => ⟨0,cartierRes (restrict_zero C.f),by simp⟩⟩

end BCHM.NV.Increment.Pencil
end

/-! Passing from moving systems to their closure in numerical classes.
The auxiliary push of the polarizing class is absorbed by a small ample
perturbation on the regular base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Pencil
open Session1 BB GeneralFibre
variable {k : Type u} [Field k] {X Y : Variety k} {n r : ℕ} {g : Y.S ⟶ X.S}
  {D H : Divisor Y} {B L : Divisor X}
  {I : IntersectionForm Y (n+r+1)} {J : IntersectionForm X (n+1)}

lemma transfer (hx : Regular X) (hy : Regular Y)
    (hp : IsHProjective Y.toSpec) (hq : IsHProjective X.toSpec)
    (hD : Tests g I J H D B) (hH : Tests g I J H H L)
    {m : ℕ} {M : Fin m → Divisor Y} {N : Fin m → Divisor X}
    (hM : ∀ i, Tests g I J H (M i) (N i)) {t : ℝ} {z : Fin m → ℝ}
    (he : FieldTrivial (D+t • H - ∑ i, z i • M i)) (c : ℝ) :
    FieldTrivial (c • (B+t • L - ∑ i, z i • N i)) := by
  have hn := normalOfRegular hx
  have hn' := normalOfRegular hy
  apply Fibre.mixedDetect hn hq J (regularReal hx _)
  intro A
  let T := trace hn g ∘ A
  have ht (i) : Restricts g (A i) (T i) := trace_spec hn g (regularReal hx _)
  let U := Fin.append T (fun _ : Fin r => H)
  let S := fun P : Prime Y => (sliceExists hp I.dimension P).some
  let R := fun P : Prime X => (sliceExists hq J.dimension P).some
  have h₁ (E : Divisor Y) := mixedSlice hn' hp I S (regularReal hy E) U
    (fun _ => regularReal hy _)
  have h₂ (E : Divisor X) := mixedSlice hn hq J R (regularReal hx E) A
    (fun _ => regularReal hx _)
  let p := evaluation (sliced hn' S U)
  let q := evaluation (sliced hn R A)
  have rel {E F} (h : Tests g I J H E F) : p E = q F :=
    (h₁ E).symm.trans ((h A T ht).trans (h₂ F))
  have hv : p (D+t • H - ∑ i, z i • M i) = 0 :=
    (h₁ _).symm.trans (mixedFieldZero hn' hp I he U (fun _ => regularReal hy _))
  simp only [map_sub,map_add,map_smul,map_sum,rel hD,rel hH,fun i => rel (hM i)] at hv
  rw [h₂]
  change q _ = 0
  simp only [map_smul,map_sub,map_add,map_sum,hv,smul_zero]

lemma closedImage (hx : Regular X) (hy : Regular Y)
    (hp : IsHProjective Y.toSpec) (hq : IsHProjective X.toSpec)
    (hh : AbsAmple H) (hd : ClosedMovable D) (hD : Tests g I J H D B)
    (hc : ∀ P, Computed g I J H P) {c : ℝ} (hc' : 0 ≤ c) :
    ClosedMovable (c • B) := by
  obtain ⟨_,L,_,_,hL,_⟩ := hc H
  refine ⟨regularReal hx _,fun A hA => ?_⟩
  obtain ⟨t,ht,hcone⟩ := conePerturb (normalOfRegular hx) hA (regularReal hx (c • L))
  have ha : AbsAmple (t • H) :=
    ⟨specBase k,Y.toSpec,specIso k,overSpec Y hp,pos_ample (ample_at_point _ (specIso k) hh) ht⟩
  obtain ⟨m,z,M,hm,he⟩ := hd.2 _ ha
  choose d N _ _ hN hmov using fun i => hc (M i)
  have hsum : Cone (∑ i, z i • N i) :=
    coneSum fun i _ => (hmov i (hm i).2).cone.smul (hm i).1
  obtain ⟨s,u,V,hV,h⟩ := (hsum.smul hc').add hcone
  refine ⟨s,u,V,hV,?_⟩
  rw [← h,smul_comm t c]
  convert transfer hx hy hp hq hD hL hN he c using 1
  rw [smul_sub,smul_add]
  abel

lemma averageOfComputed (hx : Regular X) (hy : Regular Y)
    (hp : IsHProjective Y.toSpec) (hq : IsHProjective X.toSpec)
    (hh : AbsAmple H) (hd : ClosedMovable D)
    (hc : ∀ P, Computed g I J H P) :
    ∃ B, ClosedMovable B ∧ FibreAverage g r D H B := by
  obtain ⟨d,B,hd',hdeg,hB,_⟩ := hc D
  have hd₁ : (0:ℝ) < d := by exact_mod_cast hd'
  refine ⟨(d:ℝ)⁻¹ • B,closedImage hx hy hp hq hh hd hB hc (inv_pos.mpr hd₁).le,
    Or.inr ⟨n,d,I,J,hd',fun A T ht => ?_⟩⟩
  have hav := fun i => (ht i).2
  refine ⟨fun E L _ hl => hdeg A T hav E L hl,?_⟩
  let R := fun P : Prime X => (sliceExists hq J.dimension P).some
  have h (E : Divisor X) := mixedSlice (normalOfRegular hx) hq J R (regularReal hx E) A
    (fun _ => regularReal hx _)
  rw [hB A T hav,h,h,map_smul,smul_eq_mul,mul_inv_cancel_left₀ hd₁.ne']

end BCHM.NV.Increment.Pencil
end

/-! A movable linear system pushes forward to a movable divisor under a
generically finite map onto a regular variety. This is a direct use of
the norm identity for principal divisors, including inseparability. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Pencil
open Session1 BB GeneralFibre Flatten
variable {k : Type u} [Field k] {X Y : Variety k} {n : ℕ} {g : Y.S ⟶ X.S}

lemma normIdentity [IsDominant g] [IsProper g]
    (I : IntersectionForm X n) (J : IntersectionForm Y n)
    (hk : g ≫ X.toSpec = Y.toSpec)
    (hd : topologicalKrullDim Y.S = topologicalKrullDim X.S)
    {a : Y.F} {A : Divisor Y} (ha : Principal A a) :
    letI := (dominantFunctionFieldMap g).toAlgebra
    Principal (push g A) (Algebra.norm X.F a) := by
  let e := dominantFunctionFieldMap g
  letI := e.toAlgebra
  have : Module.Finite X.F Y.F := Fibre.finiteOfSameDimension I J g hk e dominantCompatible
  refine ⟨Algebra.norm_ne_zero_iff.mpr ha.1,fun Q => ?_⟩
  have hg := map_genericPoint_of_isDominant g
  have hq (y : Y.S) (h : g y = Q.val) : Order.coheight y = 1 :=
    primesOver (Q := Q) hg hk hd y h
  obtain ⟨V,hV,hf⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton g Q.val
    (finiteOver hg hk hd Q)
  have hsum := Stacks.Chow.finsum_ord_mul_residueDegree_of_coheight_eq_one g
    (show algebraMap X.F Y.F = e from rfl) a ha.1 Q.val Q.property hq V hV hf
  let S := A.support.filter (fun P => g P.val = Q.val)
  let T := S.image Subtype.val
  have hsub : (T : Set Y.S) ⊆ g.base ⁻¹' {Q.val} := by
    rintro y hy
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hP).2
  have hs : g.base ⁻¹' {Q.val} ∩ Function.support
      (fun y => Y.S.ord a y * (g.residueDegree y : ℤ)) ⊆ ↑T := by
    rintro y ⟨hy,hne⟩
    let P : Prime Y := ⟨y,hq _ hy⟩
    refine Finset.mem_image.mpr ⟨P, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_,hy⟩,rfl⟩
    rw [ha.2]
    exact Int.cast_ne_zero.mpr (left_ne_zero_of_mul hne)
  rw [finsum_mem_eq_sum_of_subset _ hs hsub,Finset.sum_image Subtype.val_injective.injOn] at hsum
  rw [push_coeff]
  simp only [ha.2,ord]
  exact_mod_cast hsum

lemma movingPush [Infinite k] [IsDominant g] [IsProper g] (hx : Regular X)
    (I : IntersectionForm X n) (J : IntersectionForm Y n)
    (hy : IsNormal Y.S) (hk : g ≫ X.toSpec = Y.toSpec)
    (hd : topologicalKrullDim Y.S = topologicalKrullDim X.S)
    {D : Divisor Y} (hd' : Moving D) : Moving (push g D) := by
  refine ⟨push_cartier hx hd'.1 g,fun Q => ?_⟩
  have hg := map_genericPoint_of_isDominant g
  obtain ⟨w,hw,hw',_⟩ := atGeneric hd'
  choose t ht using frames_of_cartier hd'.1
  let S := finiteOver hg hk hd Q
  have hS : ∀ y ∈ S.toFinset, ∃ s, IsSection D ⊤ 1 s ∧ GeneratesAt D 1 s y :=
    fun y hy => hd'.2 ⟨y,primesOver (Q := Q) hg hk hd y (S.mem_toFinset.mp hy)⟩
  obtain ⟨s,hs,h₀,hv⟩ := chooseOutside hy ht S.toFinset hS ⊥ ⟨w,hw,by simpa using hw'⟩
  have hn : s ≠ 0 := by simpa using h₀
  obtain ⟨A,hA,_⟩ := principalExists _ hn
  letI := (dominantFunctionFieldMap g).toAlgebra
  let b := Algebra.norm X.F s
  have hb : Principal (push g A) b := normIdentity I J hk hd hA
  have hcoef (R : Prime X) : (ord R b : ℝ) + (push g D) R =
      ∑ P ∈ (A+D).support with g P.val = R.val, (A+D) P * (g.residueDegree P.val : ℝ) := by
    rw [← push_coeff,map_add,Finsupp.add_apply,hb.2]
  refine ⟨b,?_,Bounded.generatesAtPrime hb.1 ?_⟩
  · apply (unroundedSectionTest _ _ _ _ hb.1).mpr
    intro R _
    rw [Nat.cast_one,one_mul,hcoef]
    apply Finset.sum_nonneg
    intro P _
    apply mul_nonneg _ (Nat.cast_nonneg _)
    simpa [hA.2] using (unroundedSectionTest _ _ _ _ hn).mp hs P trivial
  rw [Nat.cast_one,one_mul,hcoef]
  apply Finset.sum_eq_zero
  intro P hp
  obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
  exact (avoids hy (ht _) hs hn (hv _ (S.mem_toFinset.mpr he)) hA (supportSelf hp)).elim

end BCHM.NV.Increment.Pencil
end

/-! The intersection computation, by induction on relative dimension.
The pencil may depend on the moving system. The degree will subsequently
be shown independent of all choices. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Pencil
open Session1 BB GeneralFibre Flatten
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y W : Variety k} {n r : ℕ} {g : Y.S ⟶ X.S}
  {j : Y.S ⟶ W.S} {D G F : Divisor Y} {B : Divisor X} {H : Divisor W}

lemma chooseRestrictions (hy : IsNormal Y.S) (hd : RCartier D)
    (hdim : topologicalKrullDim Y.S = (n+1:ℕ)) (M : ∀ P : Prime Y, Slice P n) :
    ∃ (S : Finset Y.S) (E : ∀ P, Divisor (M P).Y),
      (∀ P, Restricts (M P).f D (E P)) ∧
      ∀ (A : Divisor Y), (∀ x ∈ S, x ∉ support A) →
        Moving D → ∀ P ∈ A.support, Moving (E P) := by
  by_cases h : Moving D
  · obtain ⟨S,E,he,hE⟩ := movingSlice hy h hdim M
    exact ⟨S,E,fun P => cartierRes (he P),fun A hA _ => hE A hA⟩
  exact ⟨∅,fun P => trace hy (M P).f D,fun P => trace_spec hy _ hd,
    fun _ _ hD => (h hD).elim⟩

lemma chooseCut [Infinite k]
    (hy : IsNormal Y.S) (hw : IsNormal W.S)
    (hp : IsHProjective Y.toSpec)
    (I : IntersectionForm Y (n+(r+1)+1)) (J : IntersectionForm X (n+1))
    (hg : Restricts j H G) (hh : VeryAmple H) [AlgebraicGeometry.IsFinite j]
    (hj : j ≫ W.toSpec = Y.toSpec)
    (hk : g ≫ X.toSpec = Y.toSpec) (hs : Function.Surjective g)
    (S : Finset Y.S) :
    ∃ F, Cartier F ∧ 0 ≤ F ∧ F.support.Nonempty ∧ FieldTrivial (F-G) ∧
      (∀ x ∈ S, x ∉ support F) ∧ ∀ P ∈ F.support, g P.val = genericPoint X.S := by
  obtain ⟨φ,hφ⟩ := genericMap hs hk
  letI := φ.toRingHom.toAlgebra
  have : IsScalarTower k X.F Y.F := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  obtain ⟨m,hm,h'⟩ := relativeDimension (Z := X) (X := Y)
  have hdim : topologicalKrullDim Y.S =
      topologicalKrullDim X.S + ((r+1:ℕ) : WithBot ℕ∞) := by
    rw [I.dimension,J.dimension]
    push_cast
    ac_rfl
  have he : m = r+1 := by
    rw [I.dimension,J.dimension] at h'
    have hnat : n+(r+1)+1 = n+1+m := by exact_mod_cast h'
    omega
  have ht : Algebra.trdeg X.F Y.F = r+1 := by rw [hm,he];norm_cast
  have : Surjective g := ⟨hs⟩
  have hη := map_genericPoint_of_isDominant g
  obtain ⟨L,hL,hfree,hvar⟩ := finiteSystem (V := X) hw hy hj hh (by rw [ht];positivity)
  obtain ⟨F,hF,⟨s,hpr⟩,hS,hf⟩ := generalMember hy hL.2.1 hfree hvar hk
    (fun _ => horizontal hp hk hη hφ ht hdim) S
  have ha := affineAmple hw hy (affineAbsolute (affineSystem hh)) hL
  erw [hj] at ha
  have hpol : PolarizedBy L := ⟨hL.2.1,ampleOfCartier ha⟩
  have hc : Cartier (F-L) := fun _ => ⟨⊤,s,trivial,hpr.1,fun P _ => hpr.2 P⟩
  exact ⟨F,by simpa using cartier_add hc hL.2.1,hF,positiveMember hy hp I hpol hpr,
    traceChoice hw hy hg (cartierRes hL) hpr,hS,hf⟩

lemma terminal [Infinite k] (hx : Regular X) (hy : IsNormal Y.S)
    (hp : IsHProjective Y.toSpec) (hq : IsHProjective X.toSpec)
    (I : IntersectionForm Y (n+1)) (J : IntersectionForm X (n+1))
    (hk : g ≫ X.toSpec = Y.toSpec) (hs : Function.Surjective g) (hd : RCartier D) :
    Computed (r := 0) g I J G D := by
  have : Surjective g := ⟨hs⟩
  have := isProper_of_isProjectiveMorphism g (projectsTo hp hq hk).1
  let e := dominantFunctionFieldMap g
  letI := e.toAlgebra
  have he : Degree.Compatible g e := dominantCompatible
  have hf : Module.Finite X.F Y.F := Fibre.finiteOfSameDimension J I g hk e he
  refine ⟨Module.finrank X.F Y.F,push g D,Module.finrank_pos,?_,?_,?_⟩
  · intro A T ht B L hl
    rw [noTail]
    exact projection (normalOfRegular hx) hy hq hp J I g hk e he hf
      (Fin.cons B A) (Fin.cons L T) (by simp [Fin.forall_fin_succ,ht,hl])
  · intro A T ht
    rw [noTail]
    exact push_mixed hx hy hq hp J I hk hd A T ht
  exact movingPush hx J I hy hk (I.dimension.trans J.dimension.symm)

set_option maxHeartbeats 1200000 in
lemma compute [Infinite k] (hx : Regular X) (hy : IsNormal Y.S) (hw : IsNormal W.S)
    (hp : IsHProjective Y.toSpec) (hq : IsHProjective X.toSpec)
    (I : IntersectionForm Y (n+r+1)) (J : IntersectionForm X (n+1))
    (hg : Restricts j H G) (hh : VeryAmple H) (hfin : AlgebraicGeometry.IsFinite j)
    (hj : j ≫ W.toSpec = Y.toSpec)
    (hk : g ≫ X.toSpec = Y.toSpec) (hs : Function.Surjective g) (hd : RCartier D) :
    Computed g I J G D := by
  induction r generalizing Y with
  | zero => exact terminal hx hy hp hq I J hk hs hd
  | succ r ih =>
    let M := fun P : Prime Y => (sliceExists (n := n+r+1) hp I.dimension P).some
    obtain ⟨S,E,he,hE⟩ := chooseRestrictions hy hd I.dimension M
    obtain ⟨F,hf,hf₀,hfs,hfg,hA,hP⟩ := chooseCut hy hw hp I J hg hh hj hk hs S
    refine assemble hx hy hw hp hq I J M hg hf hf₀ hfs hfg hd E he (hE F hA) ?_
    intro P hp'
    have := (M P).finite
    have hkp : ((M P).f ≫ g) ≫ X.toSpec = (M P).Y.toSpec := by
      rw [Category.assoc,hk,(M P).hk]
    have hsp := onto (projectsTo (M P).proj hq hkp) (by
      rw [Scheme.Hom.comp_apply,(M P).generic];exact hP P hp')
    exact ih (M P).normal (M P).proj (M P).form (trace_spec hw _ (realCartier hh.1))
      inferInstance (by rw [Category.assoc,hj,(M P).hk]) hkp hsp (realRes (he P)).2

end BCHM.NV.Increment.Pencil
end

/-! Existence of the movable fibre average over an infinite field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Pencil
open Session1 BB GeneralFibre
variable {k : Type u} [Field k] {X Y : Variety k} {r : ℕ} {g : Y.S ⟶ X.S}
  {D H : Divisor Y}

theorem average [Infinite k] (hx : Regular X) (hy : Regular Y)
    (hp : IsHProjective Y.toSpec) (hq : IsHProjective X.toSpec)
    (hdim : topologicalKrullDim Y.S = topologicalKrullDim X.S + r)
    (hk : g ≫ X.toSpec = Y.toSpec) (hs : Function.Surjective g)
    (hh : VeryAmple H) (hd : ClosedMovable D) :
    ∃ B, ClosedMovable B ∧ FibreAverage g r D H B := by
  have he := dimensionNat X
  generalize ((topologicalKrullDim X.S).unbotD 0).toNat = m at he
  cases m with
  | zero =>
    exact ⟨0,coneClosed (movingZero (Y := X)).cone realZero,.inl ⟨by simpa using he,rfl⟩⟩
  | succ n =>
    obtain ⟨J⟩ := formOfDim (n := n+1) (normalOfRegular hx) hq he
    obtain ⟨I⟩ := formOfDim (n := n+r+1) (normalOfRegular hy) hp (by
      rw [hdim,he]
      norm_cast
      ac_rfl)
    have hr := Dimension.CurveTheory.identityRestriction H hh.1
    have ha := affineAbsolute (affineSystem hh)
    refine averageOfComputed (I := I) (J := J) hx hy hp hq
      (abs_of_polar hp ⟨hh.1,ampleOfCartier ha⟩) hd (fun P => ?_)
    exact compute hx (normalOfRegular hy) (normalOfRegular hy) hp hq I J
      (cartierRes hr) hh inferInstance (Category.id_comp _) hk hs (regularReal hy P)

end BCHM.NV.Increment.Pencil
end
