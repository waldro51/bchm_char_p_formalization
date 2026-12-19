module

public import BCHM.Session5.DesTests
public import BCHM.Session5.DesWeil
public import BCHM.Session5.SpreadOpen
import BCHM.Session5.BigBase
import BCHM.Session5.DesProper
import BCHM.Session5.DesFibreTransport
import BCHM.Session5.DropProjective
import BCHM.Session5.FibrePoint
import BCHM.Session5.MovNef
import BCHM.Session5.ParameterSweep
import BCHM.Session4.DirRepresentative
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.Tactic.Linarith

/-! Restrict the family to a complete irreducible parameter curve. Pull
back two closed points of its normalization. Their numerical equivalence
transports all intersection numbers with one fixed first factor. Every
component of the second fibre maps onto the same irreducible closed set,
so its intersection numbers are positive multiples of those on the
normalization, and the two vanishing tests persist. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Complete
open Session1 Dimension.CurveTheory NR.FibreIndex Increment
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y T B : Variety k}

lemma pointTest (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (P Q : Prime X) :
    AbsTrivial (P.divisor-Q.divisor) := by
  have hP := realCartier (primeCartier hd hn P)
  have hQ := realCartier (primeCartier hd hn Q)
  apply one hn hp hd (realSub hP hQ) (asCurve hp hd hn)
  have h₁ := clsTotal hp hd hn _ hP
  have h₂ := clsTotal hp hd hn _ hQ
  rw [Curve.cls,ite_eq_left hP,primeTotal] at h₁
  rw [Curve.cls,ite_eq_left hQ,primeTotal] at h₂
  rw [sub_eq_add_neg,← neg_one_smul ℝ Q.divisor,linearDegree hn _ _ _ _ hP hQ,h₁,h₂]
  norm_num

lemma pullPoint (hn : IsNormal T.S) (hy : IsNormal Y.S)
    (hp : IsHProjective Y.toSpec) (hd : topologicalKrullDim Y.S = 1)
    {g : T.S ⟶ Y.S} (hg : Function.Surjective g) (hk : g ≫ Y.toSpec = T.toSpec)
    (M : Curve T) (hm : ¬ M.Vertical g) {z : Y.S} (hc : IsClosed ({z} : Set Y.S)) :
    ∃ (P : Prime Y) (F : Divisor T), Restricts g P.divisor F ∧ RCartier F ∧ 0 ≤ F ∧
      F.support.Nonempty ∧ ∀ Q ∈ F.support, g Q.val = z := by
  let P : Prime Y := ⟨z,primeOfClosed hd hc⟩
  have hP := primeCartier hd hy P
  obtain ⟨F,hF,hproper⟩ := properCartierExists hg hy hP
  have hr := cartierRes (properRestricts hg hy hproper hP)
  refine ⟨P,F,hr,realCartier hF,properNonnegative hg hy hproper ?_,?_,?_⟩
  · intro Q
    simp only [Prime.divisor,Finsupp.zero_apply,Finsupp.single_apply]
    split <;> simp
  · have he := ((pullDegree hn hy hp hd P hk hr M).resolve_left (fun h => hm h.1)).2
    by_contra! hn'
    have hz : F = 0 := Finsupp.support_eq_empty.mp hn'
    rw [hz,degree_zero hn] at he
    exact he.false
  intro Q hQ
  by_contra h
  apply Finsupp.mem_support_iff.mp hQ
  apply properAtZero hg hy hproper Q ⟨_,hc.isOpen_compl⟩ h
  intro R hR
  have hne : P ≠ R := fun e => hR (congrArg Subtype.val e.symm)
  simp [Prime.divisor,hne]

lemma pointPair (hn : IsNormal T.S) (hp : IsHProjective T.toSpec)
    {f : T.S ⟶ B.S} (hf : ProjectiveOver f) (hd : topologicalKrullDim B.S = 1)
    (M : Curve T) (hm : Function.Surjective (M.f ≫ f)) {x y : B.S}
    (hx : IsClosed ({x} : Set B.S)) (hy : IsClosed ({y} : Set B.S)) :
    ∃ (F G : Divisor T), RCartier F ∧ RCartier G ∧ 0 ≤ G ∧ G.support.Nonempty ∧
      (∀ Q ∈ F.support, f Q.val = x) ∧ (∀ Q ∈ G.support, f Q.val = y) ∧ AbsTrivial (G-F) := by
  obtain ⟨V⟩ := normalBaseExists B
  have hs : Function.Surjective f := fun u => by obtain ⟨t,h⟩ := hm u; exact ⟨M.f t,h⟩
  obtain ⟨g,he,_⟩ := V.lift T f hn hs
  have hg := V.onto hf hs he
  have hk : g ≫ V.V.toSpec = T.toSpec := by
    rw [← V.a.projective.2,← Category.assoc,he,hf.2]
  have hp' := V.projects (projectiveImage hf hs hp)
  have := isProper_of_isProjectiveMorphism _ V.a.projective.1
  have hd' := (modelDimension V.a).trans hd
  have hn' : ¬ M.Vertical g := by
    intro hv
    obtain ⟨p,q,hpq⟩ := nonconstantIdentity hd
    obtain ⟨u,rfl⟩ := hm p
    obtain ⟨v,rfl⟩ := hm q
    apply hpq
    rw [← he]
    exact congrArg V.a.f (hv u v)
  have := V.V.compact
  obtain ⟨z,hz,hc⟩ := (hx.preimage V.a.f.continuous).exists_closed_singleton
    (show (V.a.f ⁻¹' {x}).Nonempty from Resolution.surjective V.a x)
  obtain ⟨w,hw,hc'⟩ := (hy.preimage V.a.f.continuous).exists_closed_singleton
    (show (V.a.f ⁻¹' {y}).Nonempty from Resolution.surjective V.a y)
  obtain ⟨P,F,hP,hF,_,_,hF'⟩ := pullPoint hn V.normal hp' hd' hg hk M hn' hc
  obtain ⟨Q,G,hQ,hG,hg',hs',hG'⟩ := pullPoint hn V.normal hp' hd' hg hk M hn' hc'
  refine ⟨F,G,hF,hG,hg',hs',fun R hR => ?_,fun R hR => ?_,realSub hG hF,fun C => ?_⟩
  · rw [← he,Scheme.Hom.comp_apply,hF' R hR]; exact hz
  · rw [← he,Scheme.Hom.comp_apply,hG' R hR]; exact hw
  have h : Restricts g (Q.divisor-P.divisor) (G-F) := by
    simpa only [neg_one_smul,sub_eq_add_neg] using restrictLinear hQ hP (-1:ℝ)
  rcases restrictDegree V.normal hn _ hk h C with h₀|⟨D,_,h₀⟩
  · exact h₀
  exact h₀.trans ((pointTest V.normal hp' hd' Q P).2 D)

end BCHM.NV.Complete
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Complete
open Session1 Increment GeneralFibre
variable {k : Type u} [Field k] {X R W T : Variety k} {n : ℕ}

lemma finiteOnto (g : X.S ⟶ R.S) [AlgebraicGeometry.IsFinite g]
    (h : topologicalKrullDim R.S ≤ topologicalKrullDim X.S) :
    Function.Surjective g := by
  let x := genericPoint X.S
  have hm : topologicalKrullDim X.S ≤ topologicalKrullDim (closure ({g x} : Set R.S)) := by
    refine le_trans ?_ (finitePreimage (f := g) isClosed_closure)
    have he : g ⁻¹' closure ({g x} : Set R.S) = Set.univ := Set.eq_univ_of_forall fun y =>
      specializes_iff_mem_closure.mp ((genericPoint_specializes y).map g.continuous)
    rw [he]
    exact (Homeomorph.Set.univ X.S).symm.isHomeomorph.topologicalKrullDim_eq.le
  have he : g x = genericPoint R.S := by
    by_contra hne
    have hb : topologicalKrullDim R.S + 1 ≤ topologicalKrullDim R.S := by
      exact (add_le_add (h.trans hm) (show (1 : WithBot ℕ∞) ≤
        (Order.coheight (g x) : WithBot ℕ∞) by
          rw [← WithBot.coe_one]
          exact WithBot.coe_le_coe.mpr (Pencil.nonzeroCoheight hne))).trans_eq (GeneralFibre.codim (g x)).symm
    rw [dimensionNat R] at hb
    generalize ((topologicalKrullDim R.S).unbotD 0).toNat = d at hb
    exact Nat.not_succ_le_self d (by exact_mod_cast hb)
  intro y
  exact (genericPoint_specializes y).mem_closed g.isClosedMap.isClosed_range ⟨x,he⟩

lemma fibreBound {i : R.S ⟶ X.S} [IsClosedImmersion i] {b : T.S ⟶ X.S}
    (hb : b ≫ X.toSpec = T.toSpec) (hr : Set.range i ⊆ Set.range b)
    (hη : b (genericPoint T.S) ∉ Set.range i)
    (ht : topologicalKrullDim T.S = (n+1:ℕ)) : topologicalKrullDim R.S ≤ n := by
  obtain ⟨w,hw⟩ := hr (Set.mem_range_self (genericPoint R.S))
  have hn : w ≠ genericPoint T.S := fun e => hη ⟨_,(congrArg b e.symm).trans hw |>.symm⟩
  have he : Set.range i = closure ({b w} : Set X.S) := by
    rw [hw]
    exact Set.Subset.antisymm (by
      rintro _ ⟨y,rfl⟩
      exact specializes_iff_mem_closure.mp ((genericPoint_specializes y).map i.continuous))
      (closure_minimal (Set.singleton_subset_iff.mpr (Set.mem_range_self _))
        i.isClosedEmbedding.isClosed_range)
  have hl : topologicalKrullDim R.S ≤ topologicalKrullDim (closure ({w} : Set T.S)) := by
    rw [i.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq,he]
    exact Pencil.imageLower hb w
  have he' : topologicalKrullDim R.S + 1 ≤ topologicalKrullDim T.S := by
    rw [GeneralFibre.codim w,← WithBot.coe_one]
    exact add_le_add hl (WithBot.coe_le_coe.mpr (Pencil.nonzeroCoheight hn))
  rw [ht,dimensionNat R] at he'
  rw [dimensionNat R]
  generalize ((topologicalKrullDim R.S).unbotD 0).toNat = m at *
  exact Nat.cast_le.mpr (Nat.le_of_succ_le_succ (show m+1 ≤ n+1 by exact_mod_cast he'))

structure FibreModel (b : T.S ⟶ X.S) (G : Divisor T) (Z : Set X.S) (n : ℕ) where
  W : Variety k
  i : W.S ⟶ X.S
  normal : IsNormal W.S
  proj : IsHProjective W.toSpec
  hk : i ≫ X.toSpec = W.toSpec
  finite : AlgebraicGeometry.IsFinite i
  image : Set.range i = Z
  dim : topologicalKrullDim W.S = n
  lift : ∀ Q ∈ G.support, ∀ M : Slice Q n,
    ∃ g : M.Y.S ⟶ W.S, g ≫ i = M.f ≫ b ∧ g (genericPoint M.Y.S) = genericPoint W.S

lemma fibreModel (hx : IsHProjective X.toSpec)
    (ht : topologicalKrullDim T.S = (n+1:ℕ)) (hp : IsHProjective T.toSpec)
    {b : T.S ⟶ X.S} [AlgebraicGeometry.IsFinite b] (hb : b ≫ X.toSpec = T.toSpec)
    {Z : Set X.S} (hc : IsClosed Z) (hi : IsIrreducible Z) (hr : Z ⊆ Set.range b)
    (hη : b (genericPoint T.S) ∉ Z) {G : Divisor T} (hne : G.support.Nonempty)
    (hg : ∀ Q ∈ G.support, b Q.val ∈ Z) : Nonempty (FibreModel b G Z n) := by
  obtain ⟨x,hx'⟩ := QuasiSober.sober hi hc
  obtain ⟨R,j,hj,hjc,hj'⟩ := pointClosure x
  have he := hj'.trans hx'.def
  have hd := fibreBound (i := j) hb (he.le.trans hr) (by rw [he];exact hη) ht
  have hl (Q : Prime T) (hQ : Q ∈ G.support) (M : Slice Q n) :
      ∃ v : M.Y.S ⟶ R.S, v ≫ j = M.f ≫ b ∧ AlgebraicGeometry.IsFinite v ∧
        Function.Surjective v := by
    obtain ⟨v,hv⟩ := closedFactor (π := M.f ≫ b) j (by
      rw [he]
      rintro _ ⟨y,rfl⟩
      apply ((genericPoint_specializes y).map (M.f ≫ b).continuous).mem_closed hc
      rw [Scheme.Hom.comp_apply,M.generic]; exact hg _ hQ)
    have := M.finite
    have : AlgebraicGeometry.IsFinite (v ≫ j) := by rw [hv];infer_instance
    have := AlgebraicGeometry.IsFinite.of_comp v j
    exact ⟨v,hv,this,finiteOnto v (hd.trans_eq M.form.dimension.symm)⟩
  obtain ⟨B⟩ := normalBaseExists R
  have := B.finite
  have hproj : IsHProjective R.toSpec := by
    rw [← hj.2];exact IsProjectiveMorphism.comp hj.1 hx
  refine ⟨⟨B.V,B.a.f ≫ j,B.normal,B.projects hproj,?_,inferInstance,?_,?_,?_⟩⟩
  · rw [Category.assoc,hj.2,B.a.projective.2]
  · rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,(Resolution.surjective B.a).range_eq,
      Set.image_univ,he]
  · obtain ⟨Q,hQ⟩ := hne
    obtain ⟨M⟩ := sliceExists hp ht Q
    obtain ⟨v,_,hv,_⟩ := hl Q hQ M
    rw [modelDimension B.a]
    have hfin := finitePreimage (f := v) isClosed_univ
    rw [Set.preimage_univ,(Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq,
      (Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq] at hfin
    exact le_antisymm hd (M.form.dimension.ge.trans hfin)
  intro Q hQ M
  obtain ⟨v,hv,hvf,hvs⟩ := hl Q hQ M
  have hvk : v ≫ R.toSpec = M.Y.toSpec := by
    rw [← hj.2,← Category.assoc,hv,Category.assoc,hb,M.hk]
  obtain ⟨g,hg',_⟩ := B.lift M.Y v M.normal hvs
  have : Surjective g := ⟨B.onto (Pencil.projectsTo M.proj hproj hvk) hvs hg'⟩
  exact ⟨g,by rw [← Category.assoc,hg',hv],map_genericPoint_of_isDominant g⟩

end BCHM.NV.Complete
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Complete
open Session1 Increment BB
variable {k : Type u} [Field k] [IsAlgClosed k] {X T : Variety k} {n : ℕ}
  {b : T.S ⟶ X.S} {F G : Divisor T} {Z : Set X.S}

lemma sliceZero (ht : IsNormal T.S) (hp : IsHProjective T.toSpec)
    (I : IntersectionForm T (n+2)) {D : Divisor T}
    (hf : RCartier F) (hd : RCartier D)
    (hz : ∀ C : Curve T, Set.range C.f ⊆ support F → degree C D = 0)
    (A : Fin n → Divisor T) (ha : ∀ i, RCartier (A i)) :
    I.value (Fin.cons F (Fin.cons D A)) = 0 := by
  let M := fun P : Prime T => (sliceExists hp I.dimension P).some
  rw [mixedSlice ht hp I M hf _ (by simp [Fin.forall_fin_succ,hd,ha])]
  simp only [Increment.evaluation,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro P hP
  apply mul_eq_zero_of_right
  let r := (M P).f
  have h : AbsTrivial (trace ht r D) := by
    refine ⟨trace_real ht r hd,fun C => ?_⟩
    rcases restrictDegree ht (M P).normal r (M P).hk (trace_spec ht r hd) C with h|⟨T,hT,he⟩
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
  exact mixedZeroClosed (M P).normal (M P).proj _ h _ (fun i => trace_real ht r (ha i))

lemma positiveFactors {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (t : ι → ℝ) {v : ℝ} (h : ∀ i ∈ s, ∃ a : ℝ, 0 < a ∧ t i = a*v)
    (hz : ∑ i ∈ s, t i = 0) : v = 0 := by
  rcases lt_trichotomy 0 v with h'|h'|h'
  · exfalso
    refine hz.symm.not_lt (Finset.sum_pos ?_ hs)
    intro i hi
    obtain ⟨a,ha,he⟩ := h i hi
    exact he.symm ▸ mul_pos ha h'
  · exact h'.symm
  exfalso
  refine hz.not_lt (Finset.sum_neg ?_ hs)
  intro i hi
  obtain ⟨a,ha,he⟩ := h i hi
  exact he.symm ▸ mul_neg_of_pos_of_neg ha h'

lemma transferMixed (hx : IsNormal X.S) (ht : IsNormal T.S) (hp : IsHProjective T.toSpec)
    (hk : b ≫ X.toSpec = T.toSpec) (I : IntersectionForm T (n+1))
    (hG : RCartier G) (hg : 0 ≤ G) (hne : G.support.Nonempty)
    (N : FibreModel b G Z n) (J : IntersectionForm N.W n)
    (A : Fin n → Divisor X) (ha : ∀ i, RCartier (A i))
    (hz : I.value (Fin.cons G (trace hx b ∘ A)) = 0) :
    J.value (trace hx N.i ∘ A) = 0 := by
  let M := fun P : Prime T => (sliceExists hp I.dimension P).some
  let B := fun P : Prime T => trace hx ((M P).f ≫ b) ∘ A
  have hb (P : Prime T) (j : Fin n) : Restricts (M P).f ((trace hx b ∘ A) j) (B P j) :=
    through hx (trace_spec hx b (ha j)) (trace_spec hx _ (ha j))
  rw [mixedSliceWith ht hp I M hG (trace hx b ∘ A) (fun i => trace_real hx _ (ha i)) B hb] at hz
  refine positiveFactors hne _ ?_ hz
  intro P hP
  obtain ⟨g,he,hη⟩ := N.lift P hP (M P)
  have hm (j : Fin n) : Restricts g ((trace hx N.i ∘ A) j) (B P j) := by
    apply through hx (trace_spec hx N.i (ha j))
    rw [he]; exact trace_spec hx _ (ha j)
  have hk' : g ≫ N.W.toSpec = (M P).Y.toSpec := by
    rw [← N.hk,← Category.assoc,he,Category.assoc,hk,(M P).hk]
  obtain ⟨e,he'⟩ := Fibre.genericHom hη
  let := e.toAlgebra
  have : Module.Finite N.W.F (M P).Y.F :=
    Fibre.finiteOfSameDimension J (M P).form g hk' e he'
  have hpos : 0 < G P := lt_of_le_of_ne (hg P) (Finsupp.mem_support_iff.mp hP).symm
  have hm' := Increment.projection N.normal (M P).normal N.proj (M P).proj J (M P).form
    g hk' e he' this _ _ hm
  exact ⟨_,mul_pos hpos (Nat.cast_pos.mpr (Module.finrank_pos : 0 < Module.finrank N.W.F (M P).Y.F)),
    by rw [hm',mul_assoc]⟩

end BCHM.NV.Complete
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Complete
open Session1 Increment
variable {k : Type u} [Field k] [IsAlgClosed k] {X T : Variety k} {n r : ℕ}
  {b : T.S ⟶ X.S} {D : Divisor X} {F G : Divisor T} {Z : Set X.S}

lemma transport (hx : IsNormal X.S) (ht : IsNormal T.S) (hp : IsHProjective T.toSpec)
    (hk : b ≫ X.toSpec = T.toSpec) (hdim : topologicalKrullDim T.S = (n+1:ℕ))
    (hF : RCartier F) (hG : RCartier G) (hg : 0 ≤ G) (hne : G.support.Nonempty)
    (he : AbsTrivial (G-F)) (hd : RCartier D)
    (hz : ∀ C : Curve T, Set.range C.f ⊆ support F → degree C (trace hx b D) = 0)
    (N : FibreModel b G Z n) (J : IntersectionForm N.W (r+1))
    {E : Divisor N.W} (hE : Restricts N.i D E)
    {A : Fin r → Divisor X} {B : Fin r → Divisor N.W}
    (hAB : ∀ j, Restricts N.i (A j) (B j)) :
    J.value (Fin.cons E B) = 0 := by
  have h : n = r+1 := by exact_mod_cast N.dim.symm.trans J.dimension
  subst n
  obtain ⟨I⟩ := formOfDim (n := r+2) ht hp hdim
  let U : Fin (r+1) → Divisor X := Fin.cons D A
  have hu : ∀ i, Restricts N.i (U i) ((Fin.cons E B : Fin (r+1) → Divisor N.W) i) := by
    simp [U,Fin.forall_fin_succ,hE,hAB]
  have hc (i) := (realRes (hu i)).1
  refine (trace_congr hx N.normal N.proj J hu (fun i => trace_spec hx _ (hc i))).trans ?_
  refine transferMixed hx ht hp hk I hG hg hne N J U hc ?_
  have ha (i) : RCartier ((trace hx b ∘ U) i) := trace_real hx b (hc i)
  have hh := mixedZeroClosed ht hp I he (trace hx b ∘ U) ha
  rw [sub_eq_add_neg,← neg_one_smul ℝ F,inFirst I _ ha hG hF,neg_one_mul,← sub_eq_add_neg] at hh
  rw [sub_eq_zero.mp hh]
  unfold U
  rw [Fin.comp_cons]
  exact sliceZero ht hp I hF (trace_real hx b hd) hz _
    fun j => trace_real hx b (realRes (hAB j)).1

lemma propagated (hx : IsNormal X.S) (px : IsHProjective X.toSpec)
    (ht : IsNormal T.S) (hp : IsHProjective T.toSpec) [AlgebraicGeometry.IsFinite b]
    (hk : b ≫ X.toSpec = T.toSpec)
    (hF : RCartier F) (hG : RCartier G) (hg : 0 ≤ G) (hne : G.support.Nonempty)
    (he : AbsTrivial (G-F)) (hd : RCartier D)
    (hz : ∀ C : Curve T, Set.range C.f ⊆ support F → degree C (trace hx b D) = 0)
    (hc : IsClosed Z) (hi : IsIrreducible Z) (hr : Z ⊆ Set.range b)
    (hη : b (genericPoint T.S) ∉ Z) (hs : ∀ Q ∈ G.support, b Q.val ∈ Z)
    (C : Curve X) (hC : Set.range C.f ⊆ Z) : degree C D = 0 := by
  have hdim := dimensionNat T
  generalize ((topologicalKrullDim T.S).unbotD 0).toNat = d at hdim
  cases d with
  | zero =>
    have := no_prime_of_dim_zero (X := T) (by simpa using hdim)
    exact isEmptyElim hne.choose
  | succ n =>
    obtain ⟨N⟩ := fibreModel (n := n) px hdim hp hk hc hi hr hη hne hs
    obtain ⟨E,hE⟩ := takeRes hx N.i hd
    have := N.finite
    obtain ⟨H,hH⟩ := polarizedExists hx px
    obtain ⟨A,hA,ha⟩ := Directed.ample_finite hx N.normal N.i hH.2
    have ha' : AbsAmple A := by
      refine ⟨_,_,specIso k,overSpec N.W N.proj,?_⟩
      have eq : (N.i ≫ X.toSpec : N.W.S ⟶ (specBase k).S) = N.W.toSpec := N.hk
      rw [← eq];exact ha
    have hv : AbsTrivial E := by
      refine ofTests N.normal N.proj ha' (realRes hE).2 (fun r J => ?_) (fun r J => ?_)
      · exact transport hx ht hp hk hdim hF hG hg hne he hd hz N J hE
          (A := fun _ => H) (B := fun _ => A) (fun _ => hA)
      exact transport hx ht hp hk hdim hF hG hg hne he hd hz N J hE
        (A := Fin.cons D (fun _ => H)) (B := Fin.cons E (fun _ => A))
        (by simp [Fin.forall_fin_succ,hE,hA])
    exact NR.trivialOnImage hx N.normal N.proj N.hk hd hE hv C (N.image.symm ▸ hC)

end BCHM.NV.Complete
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Complete
open Session1 Increment NR
variable {k : Type u} [Field k] [IsAlgClosed k] {X T B Y U : Variety k}

lemma across (G : NR.Graph X) (hn : IsNormal G.Γ.S) {D : Divisor G.Γ} (hd : RCartier D)
    {V : G.Y.S.Opens} (hg : G.Good 0 V)
    {x y : G.Y.S} (hx : IsClosed ({x} : Set G.Y.S)) (hy : IsClosed ({y} : Set G.Y.S))
    (hxv : x ∈ V) (hyv : y ∈ V) (hz : TrivialAlong G.q D x) : TrivialAlong G.q D y := by
  by_cases e : x = y
  · exact e ▸ hz
  obtain ⟨R,⟨u,hu⟩,⟨v,hv⟩⟩ := throughPair G.Y G.projective hx hy e
  obtain ⟨A,m,_,hm,hem⟩ := coverInImage G.proj R (by rw [G.surj.range_eq]; exact Set.subset_univ _)
  obtain ⟨u,rfl⟩ := hm u
  obtain ⟨v,rfl⟩ := hm v
  have hu' : (A.f ≫ G.q) u = x := by rw [← hem]; exact hu
  have hv' : (A.f ≫ G.q) v = y := by rw [← hem]; exact hv
  have hA : ¬ A.Vertical G.q := fun h => e (hu'.symm.trans ((h u v).trans hv'))
  obtain ⟨w,hw⟩ := G.surj x
  obtain ⟨T,B,b,f,j,ht,htp,hb,hfin,hf,hj,heq,hd',_,hs,hq,hfull⟩ :=
    Parameters.familyFinite G hg (w := w) (hw.symm ▸ hxv) A ⟨u,hu'.trans hw.symm⟩ hA
  obtain ⟨M,l,_,hms,em⟩ := coverInImage hb A hs
  have hsur : Function.Surjective (M.f ≫ f) := by
    intro z
    obtain ⟨t,ht'⟩ := hq.ge (Set.mem_range_self z)
    obtain ⟨s,rfl⟩ := hms t
    refine ⟨s,j.isClosedEmbedding.injective ?_⟩
    change (M.f ≫ f ≫ j) s = j z
    rw [← heq,← Category.assoc,← em,Category.assoc]
    exact ht'
  obtain ⟨z,hz'⟩ := hq.le (show x ∈ Set.range (A.f ≫ G.q) from ⟨u,hu'⟩)
  obtain ⟨t,ht'⟩ := hq.le (show y ∈ Set.range (A.f ≫ G.q) from ⟨v,hv'⟩)
  have hcz : IsClosed ({z} : Set B.S) :=
    j.isClosedEmbedding.isClosed_iff_image_isClosed.mpr (by rw [Set.image_singleton,hz']; exact hx)
  have hct : IsClosed ({t} : Set B.S) :=
    j.isClosedEmbedding.isClosed_iff_image_isClosed.mpr (by rw [Set.image_singleton,ht']; exact hy)
  obtain ⟨F,L,hF,hL,hpos,hne,hzF,htL,he⟩ := pointPair ht htp hf hd' M hsur hcz hct
  have hp : IsHProjective G.Γ.toSpec := by
    rw [← G.proj.2]
    exact IsProjectiveMorphism.comp G.proj.1 G.projective
  have hzero (C : Curve T) (hC : Set.range C.f ⊆ support F) :
      degree C (trace hn b D) = 0 := by
    rcases restrictDegree hn ht b hb.2 (trace_spec hn b hd) C with h | ⟨E,hE,h⟩
    · exact h
    rw [h]
    apply hz
    rw [hE]
    rintro _ ⟨v,rfl⟩
    obtain ⟨P,hP,hP'⟩ := Set.mem_iUnion₂.mp (hC (Set.mem_range_self v))
    have hzP : (b ≫ G.q) P.val = x := by
      rw [heq,Scheme.Hom.comp_apply,hzF P hP,hz']
    exact ((specializes_iff_mem_closure.mpr hP').map (b ≫ G.q).continuous).mem_closed hx hzP
  refine propagated hn hp ht htp hb.2 hF hL hpos hne he hd hzero
    (hy.preimage G.q.continuous) (hg.2.2 y hyv hy).1 ?_ ?_ ?_
  · intro a ha
    change G.q a = y at ha
    exact hfull a (hq.le ⟨v,hv'.trans ha.symm⟩) (ha.symm ▸ hyv)
  · intro h
    have h' : (b ≫ G.q) (genericPoint T.S) = y := h
    obtain ⟨a,ha⟩ := hs (Set.mem_range_self u)
    have hv := (genericPoint_specializes a).map (b ≫ G.q).continuous
    have hh : (b ≫ G.q) a = y := hv.mem_closed hy h'
    rw [Scheme.Hom.comp_apply,ha] at hh
    exact e (hu'.symm.trans hh)
  intro P hP
  change (b ≫ G.q) P.val = y
  rw [heq,Scheme.Hom.comp_apply,htL P hP,ht']

variable [Uncountable k]

lemma projectiveCase (X Y : Variety k) (q : X.S ⟶ Y.S) (hq : ProjectiveOver q)
    (hs : Function.Surjective q) (hx : IsNormal X.S) (hy : IsNormal Y.S) (hp : IsHProjective Y.toSpec)
    (D : Divisor X) (hd : RCartier D) (hg : GeneralTest q D) : OpenTest q D := by
  let G := graph hq hs hy hp
  obtain ⟨V,hV,h⟩ := Spread.initial hx G (VeryGeneral.imp hg (fun _ h => h.1))
  obtain ⟨S,hS,hg⟩ := hg
  obtain ⟨x,hxv,hxc,ho⟩ := avoidClosed S hS V ⟨_,hV⟩
  exact ⟨V,hV,fun y hyv hyc => across G hx hd h hxc hyc hxv hyv (hg x hxc ho).2⟩

lemma trivial {π : X.S ⟶ U.S} (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) {D : Divisor X} (hd : RCartier D) (hg : OpenTest π D) :
    TrivialOnOpen π D := by
  obtain ⟨V,hv,h⟩ := hg
  refine ⟨V,fun e => by rw [e] at hv; exact hv,fun C hc hC => ?_⟩
  let x := genericPoint C.T.S
  have hz : IsClosed ({π (C.f x)} : Set U.S) := by
    have := C.T.compact
    obtain ⟨t,_,ht⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := C.T.S))
    rw [hc x t]
    exact NR.closedImage π hπ.2 _ (NR.closedImage C.f C.overK _ ht)
  have h₀ := h _ hC hz C (by rintro _ ⟨t,rfl⟩; exact hc t x)
  obtain ⟨E,hE⟩ := (degreeRestriction C D hd hx).1
  refine ⟨E,hE,?_⟩
  rw [(degreeRestriction C D hd hx).2 E hE] at h₀
  simpa [fieldDegreeOne C] using h₀

end BCHM.NV.Complete
end
