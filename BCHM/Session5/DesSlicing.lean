module

public import BCHM.Session5.DesPrimeRestriction
public import BCHM.Session5.DesProjection
public import BCHM.Session1.BrunnSeries
import BCHM.Session5.DesFibreTransport
import BCHM.Session5.MovMulti
import BCHM.Session5.MovNef
import BCHM.Session1.BBSlope
import BCHM.Session5.AmpleSums
import BCHM.Session1.BBAffine
import BCHM.Session1.FrameRelations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Intersecting first with a Cartier divisor on an arbitrary normal
projective variety. Every prime is counted on its normalization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open BB Session1 GeneralFibre
variable {k : Type u} [Field k] {X Y : Variety k} {n : ℕ}

structure Slice (P : Prime X) (n : ℕ) where
  Y : Variety k
  f : Y.S ⟶ X.S
  normal : IsNormal Y.S
  proj : IsHProjective Y.toSpec
  finite : AlgebraicGeometry.IsFinite f
  hk : f ≫ X.toSpec = Y.toSpec
  generic : f (genericPoint Y.S) = P.val
  surj : Function.Surjective (f.stalkMap (genericPoint Y.S))
  form : IntersectionForm Y n

lemma sliceExists (hp : IsHProjective X.toSpec) (hd : topologicalKrullDim X.S = (n+1:ℕ))
    (P : Prime X) : Nonempty (Slice P n) := by
  obtain ⟨Z,j,hj,hc,hr⟩ := pointClosure P.val
  obtain ⟨Y,b,hy,hf⟩ := Resolution.normalization Z
  have hq : IsHProjective Y.toSpec := by
    rw [← b.projective.2,← hj.2]
    exact IsProjectiveMorphism.comp b.projective.1 (IsProjectiveMorphism.comp hj.1 hp)
  have hj' : j (genericPoint Z.S) = P.val := by
    have h₁ := specializes_iff_mem_closure.mpr (hr ▸ Set.mem_range_self (f := j) (genericPoint Z.S) :
      j (genericPoint Z.S) ∈ closure {P.val})
    obtain ⟨z,hz⟩ := hr.ge (subset_closure (Set.mem_singleton _))
    have h₂ := (genericPoint_specializes z).map j.continuous
    rw [hz] at h₂
    exact (h₂.antisymm h₁).eq
  have he : topologicalKrullDim Z.S = topologicalKrullDim (closure ({P.val} : Set X.S)) :=
    (j.isClosedEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hr)).isHomeomorph.topologicalKrullDim_eq
  have hd' : topologicalKrullDim Y.S = n := by
    rw [modelDimension b]
    have ht := codim P.val
    rw [hd,← he,P.property,dimensionNat Z] at ht
    rw [dimensionNat Z]
    generalize ((topologicalKrullDim Z.S).unbotD 0).toNat = m at *
    have hh : n+1 = m+1 := by exact_mod_cast ht
    rw [Nat.add_right_cancel hh]
  obtain ⟨I⟩ := formOfDim hy hq hd'
  refine ⟨⟨Y,b.f ≫ j,hy,hq,inferInstance,?_,?_,?_,I⟩⟩
  · rw [Category.assoc,hj.2,b.projective.2]
  · rw [Scheme.Hom.comp_apply,GeneralFibre.generic,hj']
  rw [Scheme.Hom.stalkMap_comp]
  have := b.birational.isIso_stalkMap (genericPoint Y.S)
    (by rw [genericPoints_eq_singleton]; exact rfl)
  exact (ConcreteCategory.bijective_of_isIso (b.f.stalkMap (genericPoint Y.S))).2.comp
    (j.stalkMap_surjective _)

lemma affineAbsolute {H : Divisor X} (ha : AffineSystem H) :
    AmpleCartier (U := specBase k) X.toSpec H := by
  have := specIso k
  have : Subsingleton (specBase k).S := (specBase k).toSpec.homeomorph.injective.subsingleton
  refine ⟨ha.1,fun V x hx => ?_⟩
  obtain ⟨s,O,ho,hg,hs,hO,hgen⟩ := ha.2 x
  have hv (y : X.S) : X.toSpec y ∈ V.val := by
    rwa [Subsingleton.elim (X.toSpec y) (X.toSpec x)]
  exact ⟨1,s,O,one_pos,hs.imp_right (fun h P _ => h P trivial),ho,hO,fun y =>
    (hgen y).trans (and_iff_right (hv y)).symm⟩

lemma Slice.polar {P : Prime X} (M : Slice P n) (hx : IsNormal X.S)
    {H : Divisor X} {G : Divisor M.Y} (ha : AffineSystem H) (h : RestrictsCartier M.f H G) :
    AbsAmple G := by
  have := M.finite
  have hb := affineAmple hx M.normal (affineAbsolute ha) h
  erw [M.hk] at hb
  exact abs_of_polar M.proj ⟨h.2.1,ampleOfCartier hb⟩

def sliced (hx : IsNormal X.S) (M : ∀ P : Prime X, Slice P n)
    (A : Fin n → Divisor X) (P : Prime X) :=
  (M P).form.value (trace hx (M P).f ∘ A)

lemma slice_limit (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (M : ∀ P : Prime X, Slice P n) {H : Divisor X} (ha : AffineSystem H)
    (P : Prime X) :
    incrementLimit H P.divisor n (sliced hx M (fun _ => H) P) := by
  obtain ⟨t,ht⟩ := frames_of_cartier ha.1 ((M P).f (genericPoint (M P).Y.S))
  obtain ⟨G,hG⟩ := InFrame.exists hx ha.1 ht
  have he : sliced hx M (fun _ => H) P = (M P).form.value (fun _ => G) :=
    trace_congr hx (M P).normal (M P).proj _ (A := fun _ => H)
      (fun _ => trace_spec hx _ (realCartier ha.1)) (fun _ => cartierRes hG.restrict)
  rw [he]
  exact primeDegree hx hp (M P).normal (M P).proj (M P).hk (M P).generic (M P).surj
    ha hG ((M P).polar hx ha hG.restrict) (M P).form

lemma linear_real {l : Divisor X → ℝ}
    (hl : ∀ D E c, RCartier D → RCartier E → l (D + c • E) = l D + c * l E)
    (hz : ∀ D, Cartier D → l D = 0) {D : Divisor X} (hd : RCartier D) : l D = 0 := by
  obtain ⟨r,c,V,hV,rfl⟩ := hd
  suffices h : ∀ s : Finset (Fin r), l (∑ i ∈ s, c i • V i) = 0 from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hz _ (restrict_zero (𝟙 X.S)).1
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,add_comm,
      hl _ _ _ (realSum _ _ fun j => realSmul (realCartier (hV j)) _)
        (realCartier (hV i)),hz _ (hV i),ih,mul_zero,add_zero]

lemma slice_diag (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+1)) (M : ∀ P : Prime X, Slice P n)
    {D H : Divisor X} (hd : RCartier D) (ha : AffineSystem H) :
    q I D H = evaluation (sliced hx M (fun _ => H)) D := by
  rw [← sub_eq_zero]
  apply linear_real (l := fun E => q I E H - evaluation (sliced hx M (fun _ => H)) E) _ _ hd
  · intro A B t hA hB
    rw [qLinear I hA hB (realCartier ha.1),map_add,map_smul,smul_eq_mul];ring
  intro A hA
  exact sub_eq_zero.mpr (defectFormula hx hp ha
    (abs_of_polar hp ⟨ha.1,ampleOfCartier (affineAbsolute ha)⟩) I _ (slice_limit hx hp M ha) hA)

lemma scaledSlice (hx : IsNormal X.S) (M : ∀ P : Prime X, Slice P n)
    {H : Divisor X} (hc : Cartier H) (m : ℕ) (P : Prime X) :
    sliced hx M (fun _ => m • H) P =
      (m:ℝ)^n * sliced hx M (fun _ => H) P := by
  have h₀ := trace_spec hx (M P).f (realCartier hc)
  have hr : Restricts (M P).f (m • H) ((m:ℝ) • trace hx (M P).f H) := by
    simpa only [zero_add,Nat.cast_smul_eq_nsmul] using
      restrictLinear (cartierRes (restrict_zero (M P).f)) h₀ (m:ℝ)
  exact (trace_congr hx (M P).normal (M P).proj _ (A := fun _ => m • H)
    (B := fun _ => trace hx (M P).f (m • H)) (C := fun _ => (m:ℝ) • trace hx (M P).f H)
    (fun _ => trace_spec hx _ (realCartier (cartierNat hc m))) (fun _ => hr)).trans
      (scaleTop (M P).form (realRes h₀).2 (m:ℝ))

lemma slice_ample (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+1)) (M : ∀ P : Prime X, Slice P n)
    {D H : Divisor X} (hd : RCartier D) (ha : PolarizedBy H) :
    q I D H = evaluation (sliced hx M (fun _ => H)) D := by
  obtain ⟨r,hr,h⟩ := Session5.ampleMultiple
    (Session5.ratOfQC ⟨1,one_pos,by simpa using ha.1⟩) ha.2
  obtain ⟨a,ha',hA⟩ := affinePower (specIso k) h
  rw [← mul_smul] at hA
  have he := slice_diag hx hp I M hd hA
  let m := a*r
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos ha' hr).ne'
  have he' : q I D (m • H) = (m:ℝ)^n * q I D H := by
    simpa only [Nat.cast_smul_eq_nsmul] using qScale I hd (realCartier ha.1) (m:ℝ)
  apply mul_left_cancel₀ (pow_ne_zero n hm)
  rw [← he',he]
  simp only [evaluation,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [scaledSlice hx M ha.1]
  ring

end BCHM.NV.Increment
end

/-! Polarizing the previous identity gives the mixed form, including
arbitrary real restrictions chosen independently on each normalization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open BB Session1 GeneralFibre
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}
variable {D : Divisor X}

lemma sliced_linear (hx : IsNormal X.S) (M : ∀ P : Prime X, Slice P n)
    (D : Divisor X) :
    Degree.LinearSlots (fun A => evaluation (sliced hx M A) D) := by
  intro A i B C c hA hB hC
  simp only [evaluation,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro P _
  have h := trace_linear hx (M P).normal (M P).proj (M P).form (M P).f A i B C c hA hB hC
  unfold sliced
  dsimp only at h
  rw [h]
  ring

lemma sliced_symmetric (hx : IsNormal X.S) (M : ∀ P : Prime X, Slice P n)
    (A : Fin n → Divisor X) (e : Equiv.Perm (Fin n)) :
    sliced hx M (A ∘ e) = sliced hx M A := by
  funext P
  unfold sliced
  rw [← Function.comp_assoc,(M P).form.symmetric]

lemma mixedSlice (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+1)) (M : ∀ P : Prime X, Slice P n) (hd : RCartier D)
    (A : Fin n → Divisor X) (ha : ∀ i, RCartier (A i)) :
    I.value (Fin.cons D A) = evaluation (sliced hx M A) D := by
  have hi : Brunn.Form I.value := ⟨I.linear,I.symmetric⟩
  have hf := hi.freeze hd
  rw [← sub_eq_zero]
  refine extend_zero hx hp (fun B => Brunn.fix I.value D B - evaluation (sliced hx M B) D)
    ?_ ?_ (fun H hH => sub_eq_zero.mpr (slice_ample hx hp I M hd hH)) A ha
  · intro T i U V t hT hU hV
    have h:=sliced_linear hx M D T i U V t hT hU hV
    dsimp only at h ⊢
    rw [hf.linear T i U V t hT hU hV,h]
    ring
  intro B e
  rw [hf.symm B e,sliced_symmetric]

lemma mixedSliceWith (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+1)) (M : ∀ P : Prime X, Slice P n) (hd : RCartier D)
    (A : Fin n → Divisor X) (ha : ∀ i, RCartier (A i))
    (B : ∀ P, Fin n → Divisor (M P).Y)
    (hb : ∀ P i, Restricts (M P).f (A i) (B P i)) :
    I.value (Fin.cons D A) = ∑ P ∈ D.support, D P * (M P).form.value (B P) := by
  rw [mixedSlice hx hp I M hd A ha]
  simp only [evaluation,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
  exact Finset.sum_congr rfl fun P _ => congrArg (D P * ·)
    (trace_congr hx (M P).normal (M P).proj _ (A := A)
      (fun i => trace_spec hx (M P).f (ha i)) (hb P))

end BCHM.NV.Increment
end

/-! A class vanishing on every curve in a closed support pairs
trivially with the corresponding divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {n : ℕ}

lemma mixedZeroClosed (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+1)) {D : Divisor X} (hd : AbsTrivial D)
    (A : Fin n → Divisor X) (ha : ∀ i, RCartier (A i)) : I.value (Fin.cons D A) = 0 := by
  have hi : Brunn.Form I.value := ⟨I.linear,I.symmetric⟩
  have h := hi.freeze hd.1
  refine extend_zero hx hp _ h.linear h.symm ?_ A ha
  intro H hH
  have hn := absNef hx (abs_of_polar hp hH)
  have h₁ : AbsNef D := ⟨hd.1,fun C => (hd.2 C).ge⟩
  have h₂ : AbsNef ((-1:ℝ) • D) := by
    refine ⟨realSmul hd.1 _,fun C => ?_⟩
    rw [degree_smul hx C hd.1,hd.2,mul_zero]
  have h₃ := mixedNef hx hp I (Fin.cons D (fun _ => H)) (by simp [Fin.forall_fin_succ,h₁,hn])
  have h₄ := mixedNef hx hp I (Fin.cons ((-1:ℝ) • D) (fun _ => H))
    (by simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ];exact ⟨h₂,fun _ => hn⟩)
  have hz : q I 0 H = 0 := by
    simpa using (qLinear I realZero realZero hn.1 1).symm
  have he := qLinear I realZero hd.1 hn.1 (-1)
  rw [zero_add,hz,zero_add,neg_one_mul] at he
  change 0 ≤ q I ((-1:ℝ) • D) H at h₄
  rw [he] at h₄
  exact le_antisymm (neg_nonneg.mp h₄) h₃

theorem pair_zero (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+2)) {H F D : Divisor X} (hh : RCartier H) (hf : RCartier F)
    (hd : RCartier D) (hz : ∀ C : Curve X, Set.range C.f ⊆ support F → degree C D = 0) :
    I.pair H F D = 0 := by
  let M := fun P : Prime X => (sliceExists hp I.dimension P).some
  rw [IntersectionForm.pair,mixedSlice hx hp I M hf _
    (by simp [Fin.forall_fin_succ,hd,hh])]
  simp only [evaluation,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro P hP
  apply mul_eq_zero_of_right
  let r := (M P).f
  have ht : AbsTrivial (trace hx r D) := by
    refine ⟨trace_real hx r hd,fun C => ?_⟩
    rcases restrictDegree hx (M P).normal r (M P).hk (trace_spec hx r hd) C with h|⟨T,hT,he⟩
    · exact h
    rw [he]
    apply hz
    rw [hT]
    rintro _ ⟨x,rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨P,hP,specializes_iff_mem_closure.mp ?_⟩
    rw [Scheme.Hom.comp_apply,← (M P).generic]
    exact (genericPoint_specializes _).map r.continuous
  unfold sliced
  rw [Fin.comp_cons]
  exact mixedZeroClosed (M P).normal (M P).proj _ ht _ (fun _ => trace_real hx r hh)

end BCHM.NV.Increment
end
