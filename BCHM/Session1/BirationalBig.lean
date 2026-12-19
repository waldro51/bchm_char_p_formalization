module

public import BCHM.Session1.BaseEquations
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Dominant
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Compare the sections of big classes at the generic point of the base.
Principal corrections pass in either direction through the field isomorphism.
The possible poles over proper closed subsets are handled separately. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session1
variable {k : Type u} [Field k] {X W U : Variety k} {π : X.S ⟶ U.S}
    {D : Divisor X} {G : Divisor W}

def Clearable (π : X.S ⟶ U.S) (D : Divisor X) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℝ) (F : Fin n → Divisor X),
    (∀ i, ∃ t, Principal (F i) t) ∧
      ∀ P : Prime X, π P.val = π (genericPoint X.S) → 0 ≤ (D + ∑ i, c i • F i) P

theorem Clearable.mono {E : Divisor X} (h : Clearable π D) (he : D ≤ E) :
    Clearable π E := by
  obtain ⟨n,c,F,hF,h⟩ := h
  refine ⟨n,c,F,hF,fun P hp => (h P hp).trans ?_⟩
  rw [Finsupp.add_apply,Finsupp.add_apply]
  exact add_le_add_left (he P) _

theorem clear_big (h : Big π D) : Clearable π D := by
  obtain ⟨B,⟨n,c,A,ha,rfl⟩,hle⟩ := h
  apply Clearable.mono _ hle
  obtain ⟨V,hV,hv,_⟩ := exists_isAffineOpen_mem_and_subset
    (show π (genericPoint X.S) ∈ (⊤ : U.S.Opens) from trivial)
  choose m t W hm ht hw _ he using fun i => (ha i).2.2 ⟨V,hV⟩ _ hv
  have ht' (i) := ((he i _).mp (hw i)).2.1
  choose F hf _ using fun i => principalExists (t i) (ht' i)
  refine ⟨n+1,fun i => c i / (m i : ℝ),F,fun i => ⟨_,hf i⟩,fun P hp => ?_⟩
  rw [← Finset.sum_add_distrib,Finsupp.finsetSum_apply]
  apply Finset.sum_nonneg
  intro i _
  have hP : π P.val ∈ V := by rwa [hp]
  have ho := (unroundedSectionTest _ _ _ _ (ht' i)).mp (ht i) P hP
  have hmi : 0 < (m i : ℝ) := Nat.cast_pos.mpr (hm i)
  rw [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,(hf i).2]
  have h' := mul_nonneg (div_nonneg (ha i).1.le hmi.le) ho
  rwa [mul_add,← mul_assoc _ _ (A i P),div_mul_cancel₀ _ hmi.ne',add_comm] at h'

private theorem generic_eq (a : Modification W X) :
    a.f (genericPoint W.S) = genericPoint X.S := by
  have h := a.birational
  rw [isBirational_iff, genericPoints_eq_singleton, genericPoints_eq_singleton,
    Set.bijOn_singleton] at h
  exact h.1

private theorem principal_pull (a : Modification W X)
    {f : X.F} (h : Principal D f) (g : Principal G (a.pull f)) : PullsTo a D G := by
  intro Q
  rw [g.2]
  exact EquationOn.pullCoeff (V := ⊤) ⟨h.1,fun P _ => h.2 P⟩ a Q trivial

private theorem pull_sum (a : Modification W X) (h : PullsTo a D G)
    {ι : Type*} (c : ι → ℝ) {F : ι → Divisor X} {J : ι → Divisor W}
    (hp : ∀ i, PullsTo a (F i) (J i)) (s : Finset ι) :
    PullsTo a (D + ∑ i ∈ s, c i • F i) (G + ∑ i ∈ s, c i • J i) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_left_comm,add_left_comm G,
      add_comm (c i • F i),add_comm (c i • J i)]
    exact pullbackLinear a _ _ _ _ ih (hp i) (c i)

private theorem nonneg_at_generic (hx : IsNormal X.S) (a : Modification W X)
    (h : PullsTo a D G) (he : ∀ P : Prime X, π P.val = π (genericPoint X.S) → 0 ≤ D P)
    (Q : Prime W) (hq : π (a.f Q.val) = π (genericPoint X.S)) : 0 ≤ G Q := by
  let S := D.support.filter (fun P => D P < 0)
  let Z := ⋃ P ∈ S, P.locus
  have hz : IsClosed Z := isClosed_biUnion_finset fun _ _ => isClosed_closure
  let O : X.S.Opens := ⟨Zᶜ,hz.isOpen_compl⟩
  have hO : a.f Q.val ∈ O := by
    intro he'
    obtain ⟨P,hP,hz'⟩ := Set.mem_iUnion₂.mp he'
    have hs : P.val ⤳ a.f Q.val := specializes_iff_mem_closure.mpr hz'
    have h1 : π P.val ⤳ π (genericPoint X.S) := hq ▸ hs.map π.continuous
    have h2 := ((genericPoint_spec X.S).specializes (Set.mem_univ P.val)).map π.continuous
    exact (Finset.mem_filter.mp hP).2.not_ge (he P (h1.antisymm h2).eq)
  have hn (P : Prime X) (hp : P.val ∈ O) : 0 ≤ D P := by
    by_contra! hneg
    exact hp (Set.mem_iUnion₂.mpr ⟨P, Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr hneg.ne,hneg⟩,subset_closure (Set.mem_singleton _)⟩)
  obtain ⟨V,r,c,f,hv,hf,hd,hg⟩ := h Q
  have h' : PullbackCoeff a (D ⊔ 0) Q (G Q) := by
    refine ⟨V ⊓ O,r,c,f,⟨hv,hO⟩,hf,fun P hp => ?_,hg⟩
    change D P ⊔ (0 : ℝ) = _
    rw [sup_eq_left.mpr (hn P hp.2),hd P hp.1]
  exact h'.nonneg hx le_sup_right

theorem Clearable.pull (hx : IsNormal X.S) (a : Modification W X)
    (h : Clearable π D) (hp : PullsTo a D G) : Clearable (a.f ≫ π) G := by
  obtain ⟨n,c,F,hf,he⟩ := h
  choose t ht using hf
  choose J hj _ using fun i => principalExists (X := W) (a.pull (t i))
    ((map_ne_zero_iff _ a.pull.injective).mpr (ht i).1)
  have hh := pull_sum a hp c (fun i => principal_pull a (ht i) (hj i)) Finset.univ
  refine ⟨n,c,J,fun i => ⟨_,hj i⟩,fun Q hQ => nonneg_at_generic hx a hh he Q ?_⟩
  rwa [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,generic_eq] at hQ

theorem Clearable.push (hx : IsNormal X.S) (hw : IsNormal W.S) (a : Modification W X)
    (h : Clearable (a.f ≫ π) G) (hp : PullsTo a D G) : Clearable π D := by
  obtain ⟨n,c,J,hj,he⟩ := h
  choose t ht using hj
  choose F hf _ using fun i => principalExists (X := X) (a.pull.symm (t i))
    ((map_ne_zero_iff _ a.pull.symm.injective).mpr (ht i).1)
  have hh := pull_sum a hp c (F := F) (J := J) (fun i =>
    principal_pull a (hf i) (by rw [RingEquiv.apply_symm_apply]; exact ht i)) Finset.univ
  refine ⟨n,c,F,fun i => ⟨_,hf i⟩,fun P hP => ?_⟩
  obtain ⟨Q,hQ,_⟩ := a.primeOver hx P
  rw [← hh.pushesTo hx hw P Q hQ]
  exact he Q (by rw [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,generic_eq,hQ,hP])

/-- Find an effective Cartier divisor downstairs whose pullback has
positive multiplicity at a given prime. Clear the poles of a uniformizer
using an effective twist over the identity map. -/
private theorem cover_valuation (hx : IsNormal X.S) (hw : IsNormal W.S)
    (a : Modification W X) (Q : Prime W) :
    ∃ (E : Divisor X) (J : Divisor W), Cartier E ∧ PullsTo a E J ∧ 0 ≤ J ∧ 1 ≤ J Q := by
  have := primeStalkDVR hw Q
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (W.S.presheaf.stalk Q.val)
  let u : W.F := algebraMap (W.S.presheaf.stalk Q.val) W.S.functionField t
  have hu : u ≠ 0 := Scheme.algebraMap_functionField_ne_zero ht.ne_zero
  obtain ⟨F,hF,_⟩ := principalExists (X := X) (a.pull.symm u)
    ((map_ne_zero_iff _ a.pull.symm.injective).mpr hu)
  obtain ⟨J,hJ,_⟩ := principalExists (X := W) u hu
  have hJF : PullsTo a F J := principal_pull a hF (by rw [RingEquiv.apply_symm_apply]; exact hJ)
  obtain ⟨B,hB,hpos⟩ := dominate_vertical hx (𝟙 X.S) (F ⊓ 0) (by
    intro P _
    exact prime_non_dominant hx (Modification.identity X) P)
  have hb : 0 ≤ B := by
    have h := hpos.trans (add_le_add_left (show F ⊓ 0 ≤ 0 from inf_le_right) B)
    simpa using h
  have he : 0 ≤ F + B := hpos.trans (add_le_add_left inf_le_left _)
  obtain ⟨L,hL,_⟩ := hB.1.pull hx a
  have hl := effectivePullback a hx hw _ _ (realCartier hB.1) hb hL
  have h : PullsTo a (F+B) (J+L) := by simpa using pullbackLinear a _ _ _ _ hJF hL 1
  have hc := cartier_add (TrivialOnCurves.of_principal (π := 𝟙 X.S) hF).1 hB.1
  refine ⟨_,_,hc,h,effectivePullback a hx hw _ _ (realCartier hc) he h,?_⟩
  have hQ : J Q = 1 := by
    rw [hJ.2, ord, Scheme.ord_algebraMap_irreducible ht,Int.cast_one]
  rw [Finsupp.add_apply,hQ]
  exact le_add_of_nonneg_right (hl Q)

/-- Even exceptional components can be bounded above by a pullback. -/
theorem dominate_pull (hx : IsNormal X.S) (hw : IsNormal W.S) (a : Modification W X)
    (H : Divisor W) : ∃ (E : Divisor X) (J : Divisor W),
      RCartier E ∧ PullsTo a E J ∧ H ≤ J := by
  choose F G hf hg he hp using cover_valuation hx hw a
  let c (Q : Prime W) := max (H Q) 0
  have hz : PullsTo a 0 0 := fun P => ⟨⊤,0,Fin.elim0,Fin.elim0,trivial,
    fun i => Fin.elim0 i,fun _ _ => by simp,by simp⟩
  have h := pull_sum a hz c hg H.support
  rw [zero_add,zero_add] at h
  refine ⟨_,_,realSum _ _ (fun i => realSmul (realCartier (hf i)) (c i)), h, fun P => ?_⟩
  have hn (i) : 0 ≤ (c i • G i) P := mul_nonneg (le_max_right _ _) (he i P)
  rw [Finsupp.finsetSum_apply]
  by_cases hP : P ∈ H.support
  · refine le_trans ?_ (Finset.single_le_sum (f := fun i => (c i • G i) P) (fun i _ => hn i) hP)
    exact (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) (hp P))
  rw [Finsupp.notMem_support_iff.mp hP]
  exact Finset.sum_nonneg fun i _ => hn i

theorem projective_composite (a : Modification W X) (hπ : ProjectiveOver π) :
    ProjectiveOver (a.f ≫ π) :=
  ⟨IsProjectiveMorphism.comp a.projective.1 hπ.1,
    by rw [Category.assoc,hπ.2,a.projective.2]⟩

end BCHM.Session1
end

