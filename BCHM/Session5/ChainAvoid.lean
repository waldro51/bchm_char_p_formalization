module

public import BCHM.Session5.ChainChart
public import BCHM.Session5.ChainFlat

/-! Countable avoidance on the closure of a point. Keeping the actual
countable intersection of opens allows another specialization after a
first coordinate has been fixed. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Links
open BCHM.NV
variable {k : Type u} [Field k] {D W R Y : Variety k}

theorem maximalIn {S : Set D.S} (hs : IsClosed S) {d : D.S} (hd : d ∈ S) :
    ∃ t ∈ S, t ⤳ d ∧ ∀ q ∈ S, q ⤳ t → q = t := by
  have := hs.isClosedEmbedding_subtypeVal.quasiSober
  let x : S := ⟨d,hd⟩
  let u := (isIrreducible_irreducibleComponent (x := x)).genericPoint
  have h : IsGenericPoint u (irreducibleComponent x) :=
    isIrreducible_irreducibleComponent.isGenericPoint_genericPoint isClosed_irreducibleComponent
  refine ⟨u.val,u.property,(h.specializes mem_irreducibleComponent).map continuous_subtype_val,?_⟩
  intro q hq ht
  let y : S := ⟨q,hq⟩
  have hy : y ⤳ u := Topology.IsInducing.subtypeVal.specializes_iff.mp ht
  have hh : irreducibleComponent x ⊆ closure {y} := by
    rw [← h]
    exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hy))
      isClosed_closure
  have he := (irreducibleComponent_mem_irreducibleComponents x).2 isIrreducible_singleton.closure hh
  exact congrArg Subtype.val (Inseparable.eq (Specializes.antisymm hy
    (h.specializes (he (subset_closure (Set.mem_singleton y))))))

/-- A countable intersection of opens, with no density requirement on
the ambient variety. -/
def Avoid (D : Variety k) (H : D.S → Prop) : Prop :=
  ∃ Z : ℕ → Set D.S, (∀ i, IsClosed (Z i)) ∧ ∀ t, H t ↔ ∀ i, t ∉ Z i

variable {H J : D.S → Prop} {d t : D.S}

theorem Avoid.up (h : Avoid D H) (hd : H d) (ht : t ⤳ d) : H t := by
  obtain ⟨Z,hZ,e⟩ := h
  exact (e t).mpr fun i hi => (e d).mp hd i (ht.mem_closed (hZ i) hi)

theorem Avoid.inter (h : Avoid D H) (j : Avoid D J) : Avoid D (fun t => H t ∧ J t) := by
  obtain ⟨Z,hZ,e⟩ := h
  obtain ⟨B,hB,e'⟩ := j
  refine ⟨fun i => Z i ∪ B i,fun i => (hZ i).union (hB i),fun t => ?_⟩
  simp only [e,e']
  exact ⟨fun ⟨a,b⟩ i hi => hi.elim (a i) (b i),
    fun f => ⟨fun i hi => f i (Or.inl hi),fun i hi => f i (Or.inr hi)⟩⟩

theorem Avoid.all {n : ℕ} {P : Fin n → D.S → Prop} (h : ∀ i, Avoid D (P i)) :
    Avoid D fun t => ∀ i, P i t := by
  choose Z hZ e using h
  refine ⟨fun j => ⋃ i, Z i j,fun j => isClosed_iUnion_of_finite (fun i => hZ i j),?_⟩
  intro t
  simp only [e,Set.mem_iUnion,not_exists]
  exact forall_comm

theorem avoidOfGeneral {P : D.S → Prop} (h : VeryGeneral D P) :
    ∃ H : D.S → Prop, Avoid D H ∧ VeryGeneral D H ∧
      ∀ d, IsClosed ({d} : Set D.S) → H d → P d := by
  obtain ⟨Z,hZ,e⟩ := h
  exact ⟨fun d => ∀ i,d ∉ Z i,⟨Z,fun i => (hZ i).1,fun d => Iff.rfl⟩,
    ⟨Z,hZ,fun _ _ h => h⟩,e⟩

theorem Avoid.closed [IsAlgClosed k] [Uncountable k] (h : Avoid D H) (ht : H t) :
    ∃ d : D.S, t ⤳ d ∧ IsClosed ({d} : Set D.S) ∧ H d := by
  obtain ⟨Z,hZ,e⟩ := h
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({t} : Set D.S))
  let i := I.subschemeι
  have hi : Set.range i = closure {t} := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have hir : IsIrreducible (Set.range i) := hi.symm ▸ isIrreducible_singleton.closure
  have : IrreducibleSpace I.subscheme := Scheme.IdealSheafData.irreducibleSpace_subscheme _ _ hir
  have : AlgebraicGeometry.IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have := LocallyOfFiniteType.isLocallyNoetherian i
  let T : Variety k := ⟨I.subscheme,i ≫ D.toSpec,quasiClosed i _ D.quasiProjective⟩
  obtain ⟨a,ha⟩ := hi.ge (subset_closure (Set.mem_singleton t))
  have hz (j) : IsClosed (i ⁻¹' Z j) ∧ i ⁻¹' Z j ≠ Set.univ := by
    refine ⟨(hZ j).preimage i.continuous,fun he => (e t).mp ht j ?_⟩
    rw [← ha]
    exact he.ge (Set.mem_univ a)
  obtain ⟨w,_,hw,hw'⟩ := avoidClosed (X := T) _ hz ⊤ Set.univ_nonempty
  refine ⟨i w,specializes_iff_mem_closure.mpr (hi.le (Set.mem_range_self w)),?_,(e _).mpr hw'⟩
  rw [← Set.image_singleton]
  exact i.isClosedMap _ hw

theorem avoidOn {P : R.S → Prop} (h : VeryGeneral R P) (i : R.S ⟶ W.S)
    [IsClosedImmersion i] {f : D.S ⟶ W.S} (hf : f ≫ W.toSpec = D.toSpec) :
    ∃ A : D.S → Prop, Avoid D A ∧ (∀ t, f t = i (genericPoint R.S) → A t) ∧
      ∀ d, IsClosed ({d} : Set D.S) → A d → ∀ r, f d = i r → P r := by
  obtain ⟨Z,hZ,e⟩ := h
  refine ⟨fun d => ∀ j, f d ∉ i '' Z j,
    ⟨fun j => f ⁻¹' (i '' Z j),fun j => (i.isClosedMap _ (hZ j).1).preimage f.continuous,
      fun _ => Iff.rfl⟩,?_,?_⟩
  · rintro t ht j ⟨r,hr,he⟩
    have heq := i.isClosedEmbedding.injective (he.trans ht)
    rw [heq] at hr
    exact (hZ j).2 (Set.eq_univ_of_forall fun x =>
      (genericPoint_specializes x).mem_closed (hZ j).1 hr)
  · intro d hd ha r hr
    apply e r
    · have hc := closedImage f hf d hd
      rw [hr] at hc
      have he : i ⁻¹' ({i r} : Set W.S) = {r} := by
        ext x
        exact i.isClosedEmbedding.injective.eq_iff
      exact he ▸ hc.preimage i.continuous
    · exact fun j hj => ha j ⟨r,hj,hr.symm⟩

end BCHM.NR.Links
end
