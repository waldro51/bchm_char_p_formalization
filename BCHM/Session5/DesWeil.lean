module

public import BCHM.Session5.DesPencil
import BCHM.Session2.DilutionRegular
import BCHM.Session5.MovClosed
import BCHM.Session5.NormalBase
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

/-! Dimensions and degrees in the generically finite case. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Pencil
open Session1 BB GeneralFibre Flatten
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y V : Variety k} {n : ℕ} {g : Y.S ⟶ X.S}

lemma imageLower (hk : g ≫ X.toSpec = Y.toSpec) (y : Y.S) :
    topologicalKrullDim (closure ({g y} : Set X.S)) ≤
    topologicalKrullDim (closure ({y} : Set Y.S)) := by
  have := NR.varietyFiniteType X
  have := NR.varietyFiniteType Y
  letI := Flatten.residueScalar X (g y)
  letI := Flatten.residueScalar Y y
  letI := (g.residueFieldMap y).hom.toAlgebra
  have : IsScalarTower k (X.S.residueField (g y)) (Y.S.residueField y) :=
    IsScalarTower.of_algebraMap_eq fun c => (residueComm hk y c).symm
  rw [topologicalKrullDim_closure_singleton_eq_trdeg k Y.S Y.toSpec y,
    topologicalKrullDim_closure_singleton_eq_trdeg k X.S X.toSpec (g y),
    ← trdeg_add_eq k (X.S.residueField (g y)) (A:=Y.S.residueField y),map_add]
  exact WithBot.coe_le_coe.mpr le_self_add

lemma coheightLower (hk : g ≫ X.toSpec = Y.toSpec)
    (hd : topologicalKrullDim Y.S = topologicalKrullDim X.S)
    (y : Y.S) : Order.coheight y ≤ Order.coheight (g y) := by
  by_contra! hn
  have h₁ : Order.coheight (g y) + 1 ≤ Order.coheight y :=
    (ENat.add_one_le_iff (ne_top_of_lt hn)).mpr hn
  have hbad : topologicalKrullDim X.S + 1 ≤ topologicalKrullDim Y.S := by
    rw [GeneralFibre.codim (g y),GeneralFibre.codim y,add_assoc,
      ← WithBot.coe_one,← WithBot.coe_add]
    exact add_le_add (imageLower hk y) (WithBot.coe_le_coe.mpr h₁)
  rw [hd,dimensionNat X] at hbad
  generalize ((topologicalKrullDim X.S).unbotD 0).toNat = m at hbad
  exact Nat.not_succ_le_self m (by exact_mod_cast hbad)

lemma nonzeroCoheight {x : X.S} (h : x ≠ genericPoint X.S) : 1 ≤ Order.coheight x := by
  apply Order.one_le_iff_ne_zero.mpr
  intro e
  have hs := genericPoint_specializes x
  exact h ((Scheme.le_iff_specializes.mp (Order.coheight_eq_zero.mp e
    (Scheme.le_iff_specializes.mpr hs))).antisymm hs).eq

lemma differentGeneric (P : Prime X) : P.val ≠ genericPoint X.S := by
  intro h
  have hz : Order.coheight P.val = 0 := Order.coheight_eq_zero.mpr (fun y _ =>
    Scheme.le_iff_specializes.mpr (h.symm ▸ genericPoint_specializes y))
  rw [P.property] at hz
  exact one_ne_zero hz

lemma primesOver {Q : Prime X} (hg : g (genericPoint Y.S) = genericPoint X.S)
    (hk : g ≫ X.toSpec = Y.toSpec) (hd : topologicalKrullDim Y.S = topologicalKrullDim X.S)
    (y : Y.S) (hy : g y = Q.val) : Order.coheight y = 1 := by
  refine le_antisymm ((coheightLower hk hd y).trans_eq (by rw [hy,Q.property]))
    (nonzeroCoheight (fun h => differentGeneric Q ?_))
  rw [← hy,h,hg]

lemma finiteOver (hg : g (genericPoint Y.S) = genericPoint X.S)
    (hk : g ≫ X.toSpec = Y.toSpec) (hd : topologicalKrullDim Y.S = topologicalKrullDim X.S)
    (Q : Prime X) : (g ⁻¹' {Q.val}).Finite := by
  let U : X.S.Opens := ⟨(closure ({Q.val} : Set X.S))ᶜ,isClosed_closure.isOpen_compl⟩
  have hu : genericPoint X.S ∈ U := fun h => differentGeneric Q
    ((specializes_iff_mem_closure.mpr h).antisymm (genericPoint_specializes _)).eq
  have := Y.compact
  have : AlgebraicGeometry.IsNoetherian Y.S := {}
  have : Nonempty (g ⁻¹ᵁ U) := ⟨⟨_,show g (genericPoint Y.S) ∈ U from hg.symm ▸ hu⟩⟩
  refine (Stacks.Chow.finite_notMem_coheight_eq_one (g ⁻¹ᵁ U)).subset fun y hy =>
    ⟨?_,primesOver (Q := Q) hg hk hd y hy⟩
  change g y = Q.val at hy
  exact fun h => h (hy.symm ▸ subset_closure (Set.mem_singleton _))

lemma genericDegree (hg : g (genericPoint Y.S) = genericPoint X.S) :
    ∃ e : X.F →+* Y.F, Degree.Compatible g e ∧
      (letI := e.toAlgebra
       Module.finrank X.F Y.F = g.residueDegree (genericPoint Y.S)) := by
  let y := genericPoint Y.S
  let x := genericPoint X.S
  let h := specializes_of_eq hg
  let e := X.S.presheaf.stalkSpecializes h ≫ g.stalkMap y
  refine ⟨e.hom,?_,?_⟩
  · unfold Degree.Compatible
    change _ = Spec.map e ≫ _
    unfold e
    rw [Spec.map_comp,Category.assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk,Scheme.SpecMap_stalkMap_fromSpecStalk]
  letI := e.hom.toAlgebra
  letI := (g.residueFieldMap y).hom.toAlgebra
  let a := X.S.presheaf.stalkSpecializes h ≫ X.S.residue (g y)
  have ha : Function.Bijective a.hom := by
    suffices ∀ z : X.S, ∀ hz : z = x, Function.Bijective
        (X.S.presheaf.stalkSpecializes (specializes_of_eq hz) ≫ X.S.residue z).hom from this _ hg
    rintro _ rfl
    rw [TopCat.Presheaf.stalkSpecializes_refl,Category.id_comp]
    exact ⟨(X.S.residue x).hom.injective,X.S.residue_surjective x⟩
  let u := RingEquiv.ofBijective a.hom ha
  let v := RingEquiv.ofBijective (Y.S.residue y).hom
    ⟨(Y.S.residue y).hom.injective,Y.S.residue_surjective y⟩
  apply Algebra.finrank_eq_of_equiv_equiv u v
  have he := congrArg CommRingCat.Hom.hom
    (congrArg (X.S.presheaf.stalkSpecializes h ≫ ·) (Scheme.residue_residueFieldMap g y))
  exact he

lemma dominantCompatible [IsDominant g] :
    Degree.Compatible g (dominantFunctionFieldMap g) := by
  have h (z : X.S) (hz : z = genericPoint X.S)
      (u : X.S.presheaf.stalk z ⟶ Y.S.functionField) :
      (hz ▸ u : X.S.presheaf.stalk (genericPoint X.S) ⟶ Y.S.functionField) =
        X.S.presheaf.stalkSpecializes (specializes_of_eq hz) ≫ u := by
    subst z
    rw [TopCat.Presheaf.stalkSpecializes_refl,Category.id_comp]
  unfold Degree.Compatible dominantFunctionFieldMap
  dsimp only
  rw [h]
  change _ = Spec.map (X.S.presheaf.stalkSpecializes _ ≫ g.stalkMap (genericPoint Y.S)) ≫ _
  rw [Spec.map_comp,Category.assoc,Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

lemma sliceBijective {P : Prime X} (M : Slice P n) :
    Function.Bijective (M.f.residueFieldMap (genericPoint M.Y.S)).hom := by
  let y := genericPoint M.Y.S
  refine ⟨RingHom.injective _,fun z => ?_⟩
  obtain ⟨w,rfl⟩ := M.Y.S.residue_surjective y z
  obtain ⟨u,rfl⟩ := M.surj w
  exact ⟨X.S.residue _ u,DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom (Scheme.residue_residueFieldMap M.f y)) u⟩

end BCHM.NV.Increment.Pencil
end

/-! Mapping normalized components onto normalized primes and comparing
the generic degree of the induced map with the residue degree. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Pencil
open Session1 BB GeneralFibre Flatten
variable {k : Type u} [Field k] {X Y V : Variety k} {n : ℕ} {g : Y.S ⟶ X.S}

lemma projectsTo (hp : IsHProjective Y.toSpec) (hq : IsHProjective X.toSpec)
    (hk : g ≫ X.toSpec = Y.toSpec) : ProjectiveOver g := by
  have := isProper_of_isProjectiveMorphism X.toSpec hq
  exact ⟨IsProjectiveMorphism.of_comp _ X.toSpec (by rw [hk];exact hp),hk⟩

lemma onto {f : Y.S ⟶ X.S} (hp : ProjectiveOver f)
    (hg : f (genericPoint Y.S) = genericPoint X.S) : Function.Surjective f := by
  have := isProper_of_isProjectiveMorphism _ hp.1
  intro x
  obtain ⟨z,_,hz⟩ := (genericPoint_specializes x).mem_closed (f.isClosedMap _ isClosed_univ)
    ⟨_,trivial,hg⟩
  exact ⟨z,hz⟩

lemma lifts (hp : IsHProjective X.toSpec) (hd : topologicalKrullDim X.S = (n+1:ℕ))
    (P : Prime X) : ∃ M : Slice P n,
    ∀ (Y : Variety k) (g : Y.S ⟶ X.S), IsNormal Y.S → ProjectiveOver g →
      g (genericPoint Y.S) = P.val →
      ∃ f : Y.S ⟶ M.Y.S, f ≫ M.f = g ∧ f (genericPoint Y.S) = genericPoint M.Y.S := by
  obtain ⟨Z,j,hj,hc,hr⟩ := pointClosure P.val
  obtain ⟨B⟩ := normalBaseExists Z
  let Y := B.V
  let b := B.a
  have hy := B.normal
  have hf : AlgebraicGeometry.IsFinite b.f := B.finite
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
  refine ⟨⟨Y,b.f ≫ j,hy,hq,inferInstance,?_,?_,?_,I⟩,?_⟩
  · rw [Category.assoc,hj.2,b.projective.2]
  · rw [Scheme.Hom.comp_apply,GeneralFibre.generic,hj']
  · rw [Scheme.Hom.stalkMap_comp]
    have := b.birational.isIso_stalkMap (genericPoint Y.S)
      (by rw [genericPoints_eq_singleton]; exact rfl)
    exact (ConcreteCategory.bijective_of_isIso (b.f.stalkMap (genericPoint Y.S))).2.comp
      (j.stalkMap_surjective _)
  intro T q ht hq hη
  obtain ⟨v,hv⟩ := closedFactor (π := q) j (by
    rw [hr,← hη]
    rintro _ ⟨y,rfl⟩
    exact specializes_iff_mem_closure.mp ((genericPoint_specializes y).map q.continuous))
  have hvp : ProjectiveOver v := by
    have := hj.1.isSeparated
    refine ⟨IsProjectiveMorphism.of_comp _ j (by rw [hv];exact hq.1),?_⟩
    rw [← hj.2,← Category.assoc,hv,hq.2]
  have hvs := onto hvp (by
    apply j.isClosedEmbedding.injective
    rw [← Scheme.Hom.comp_apply,hv,hη,hj'])
  obtain ⟨f,hf,_⟩ := B.lift T v ht hvs
  have : Surjective f := ⟨B.onto hvp hvs hf⟩
  refine ⟨f,?_,map_genericPoint_of_isDominant f⟩
  change f ≫ B.a.f ≫ j = q
  rw [← Category.assoc,hf,hv]

lemma overDegree {P : Prime Y} {Q : Prime X} (M : Slice P n) (N : Slice Q n)
    {f : M.Y.S ⟶ N.Y.S} (h : f ≫ N.f = M.f ≫ g)
    (hg : f (genericPoint M.Y.S) = genericPoint N.Y.S) :
    f.residueDegree (genericPoint M.Y.S) = g.residueDegree P.val := by
  have hN := sliceBijective N
  rw [← hg] at hN
  rw [← Stacks.Chow.residueDegree_comp_of_bijective_residueFieldMap f N.f _ hN,
    h,Stacks.Chow.residueDegree_of_bijective_residueFieldMap_comp M.f g _ (sliceBijective M)]
  change _ = _
  exact congrArg g.residueDegree M.generic

end BCHM.NV.Increment.Pencil
end

/-! Divisorial pushforward of classes on a generically finite slice.
An image of smaller dimension contributes zero to the intersection. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Pencil
open Session1 BB GeneralFibre Flatten
variable {k : Type u} [Field k] {X Y V : Variety k} {n : ℕ} {g : Y.S ⟶ X.S}

def image (g : Y.S ⟶ X.S) (P : Prime Y) : Divisor X :=
  if h : Order.coheight (g P.val) = 1 then
    (g.residueDegree P.val : ℝ) • (Prime.divisor (X := X) ⟨g P.val,h⟩) else 0

def push (g : Y.S ⟶ X.S) : Divisor Y →ₗ[ℝ] Divisor X :=
  Finsupp.linearCombination ℝ (image g)

lemma push_coeff (g : Y.S ⟶ X.S) (D : Divisor Y) (Q : Prime X) :
    push g D Q = ∑ P ∈ D.support with g P.val = Q.val,
      D P * (g.residueDegree P.val : ℝ) := by
  rw [push,Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.finsetSum_apply,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro P _
  rw [Finsupp.smul_apply,smul_eq_mul]
  by_cases he : g P.val = Q.val
  · have h : Order.coheight (g P.val) = 1 := he.symm ▸ Q.property
    have hd : (⟨g P.val,h⟩ : Prime X) = Q := Subtype.ext he
    rw [image,dif_pos h,hd,if_pos he];simp [Prime.divisor]
  rw [if_neg he,image]
  split
  · rename_i h
    have hne : (⟨g P.val,h⟩ : Prime X) ≠ Q := mt (congrArg Subtype.val) he
    simp [Prime.divisor,hne]
  simp

lemma push_cartier (hx : Regular X) {D : Divisor Y} (hd : Cartier D)
    (g : Y.S ⟶ X.S) : Cartier (push g D) := by
  rw [push,Finsupp.linearCombination_apply,Finsupp.sum]
  apply Comparison.cartierSum
  intro P
  obtain ⟨a,ha⟩ := coeff_integer hd P
  rw [ha,Int.cast_smul_eq_zsmul]
  apply Comparison.cartierInt
  unfold image
  split
  · rw [Nat.cast_smul_eq_nsmul]
    exact cartierNat (Dilution.primeCartierOnRegular (normalOfRegular hx) hx _) _
  exact (restrict_zero (X := X) (Y := X) (𝟙 X.S)).1

lemma push_mixed_of_real (hn : IsNormal X.S) (hy : IsNormal Y.S)
    (hp : IsHProjective X.toSpec) (hq : IsHProjective Y.toSpec)
    (I : IntersectionForm X (n+1)) (J : IntersectionForm Y (n+1))
    (hk : g ≫ X.toSpec = Y.toSpec) {D : Divisor Y} (hd : RCartier D)
    (hv : RCartier (push g D))
    (A : Fin n → Divisor X) (T : Fin n → Divisor Y)
    (ht : ∀ i, Restricts g (A i) (T i)) :
    J.value (Fin.cons D T) = I.value (Fin.cons (push g D) A) := by
  let M := fun P : Prime Y => (sliceExists hq J.dimension P).some
  choose N hN using lifts hp I.dimension
  rw [mixedSlice hy hq J M hd T (fun i => (realRes (ht i)).2),
    mixedSlice hn hp I N hv A (fun i => (realRes (ht i)).1)]
  suffices ∀ P : Prime Y, sliced hy M T P = Increment.evaluation (sliced hn N A) (image g P) by
    rw [push,Finsupp.linearCombination_apply,Finsupp.sum,map_sum]
    unfold Increment.evaluation
    rw [Finsupp.linearCombination_apply,Finsupp.sum]
    exact Finset.sum_congr rfl fun P _ => by rw [map_smul,this];rfl
  intro P
  let p := (M P).f ≫ g
  have hp' : p ≫ X.toSpec = (M P).Y.toSpec := by
    unfold p;rw [Category.assoc,hk,(M P).hk]
  let U := trace hn p ∘ A
  have hu (i) : Restricts p (A i) (U i) := trace_spec hn p (realRes (ht i)).1
  have heq : sliced hy M T P = (M P).form.value U :=
    trace_congr hy (M P).normal (M P).proj _ (A := T)
      (fun i => trace_spec hy _ (realRes (ht i)).2)
      (fun i => through hn (ht i) (hu i))
  rw [heq,image]
  split
  · rename_i h
    let Q : Prime X := ⟨_,h⟩
    obtain ⟨f,hf,hg⟩ := hN Q _ p (M P).normal (projectsTo (M P).proj hp hp') (by
      show p _ = _
      unfold p;rw [Scheme.Hom.comp_apply,(M P).generic])
    have hk' : f ≫ (N Q).Y.toSpec = (M P).Y.toSpec := by
      rw [← (N Q).hk,← Category.assoc,hf,hp']
    obtain ⟨e,he,he'⟩ := genericDegree hg
    have hfin := Fibre.finiteOfSameDimension (N Q).form (M P).form f hk' e he
    have hval := projection (N Q).normal (M P).normal (N Q).proj (M P).proj
      (N Q).form (M P).form f hk' e he hfin (trace hn (N Q).f ∘ A) U
      (fun i => through hn (trace_spec hn _ (realRes (ht i)).1) (by rw [hf];exact hu i))
    letI := e.toAlgebra
    rw [hval,he',overDegree (M P) (N Q) hf hg,map_smul,eval_prime]
    rfl
  rw [map_zero]
  rename_i h
  have ht : 1 < Order.coheight (g P.val) := lt_of_le_of_ne
    (by simpa only [P.property] using coheightLower hk (J.dimension.trans I.dimension.symm) P.val)
    (Ne.symm h)
  have hv := vanishFront hn (M P).normal (M P).proj (M P).form (r := 0) (n := n) (f := p)
    (by
      unfold p;rw [Scheme.Hom.comp_apply,(M P).generic,I.dimension,
        Nat.cast_add,Nat.cast_one]
      exact_mod_cast (ENat.add_lt_add_iff_left (by simp : (n:ℕ∞) ≠ ⊤)).mpr ht)
    A U (fun _ => 0) hu (fun _ => realZero)
  rw [show Fin.append U (fun _ : Fin 0 => 0) = U from funext (fun i => Fin.append_left ..)] at hv
  exact hv

lemma push_mixed (hx : Regular X) (hy : IsNormal Y.S)
    (hp : IsHProjective X.toSpec) (hq : IsHProjective Y.toSpec)
    (I : IntersectionForm X (n+1)) (J : IntersectionForm Y (n+1))
    (hk : g ≫ X.toSpec = Y.toSpec) {D : Divisor Y} (hd : RCartier D)
    (A : Fin n → Divisor X) (T : Fin n → Divisor Y)
    (ht : ∀ i, Restricts g (A i) (T i)) :
    J.value (Fin.cons D T) = I.value (Fin.cons (push g D) A) :=
  push_mixed_of_real (normalOfRegular hx) hy hp hq I J hk hd (regularReal hx _) A T ht

end BCHM.NV.Increment.Pencil
end
