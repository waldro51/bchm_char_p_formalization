module

public import BCHM.Types.Quotient
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Y W U Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

theorem LimitProblem.projective (P : LimitProblem π ζ) : ProjectiveOver π := by
  rw [← P.comp]
  exact ⟨IsProjectiveMorphism.comp P.contraction.1.1 P.base.1,
    by rw [Category.assoc, P.base.2, P.contraction.1.2]⟩

theorem VeryGeneral.inter {P Q : X.S → Prop} (hp : VeryGeneral X P) (hq : VeryGeneral X Q) :
    VeryGeneral X fun x => P x ∧ Q x := by
  obtain ⟨A, ha, hpa⟩ := hp
  obtain ⟨B, hb, hqb⟩ := hq
  refine ⟨fun i => A i ∪ B i, fun i => ⟨(ha i).1.union (hb i).1, ?_⟩,
    fun x hc hx => ⟨hpa x hc (fun i hi => hx i (.inl hi)),
      hqb x hc (fun i hi => hx i (.inr hi))⟩⟩
  intro he
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp
    (PreirreducibleSpace.isPreirreducible_univ : IsPreirreducible (Set.univ : Set X.S)) _ _
    (ha i).1 (hb i).1 he.ge with h|h
  · exact (ha i).2 (Set.univ_subset_iff.mp h)
  · exact (hb i).2 (Set.univ_subset_iff.mp h)

theorem VeryGeneral.imp {P Q : X.S → Prop} (hp : VeryGeneral X P)
    (h : ∀ x, P x → Q x) : VeryGeneral X Q := by
  obtain ⟨A, ha, hpa⟩ := hp
  exact ⟨A, ha, fun x hc hx => h x (hpa x hc hx)⟩

/-- The lift of a parametrized curve meeting the isomorphism locus is unique. -/
theorem Lifts.unique {G : MapGraph π} {C : Curve X} {h g : C.T.S ⟶ G.W.S}
    (hh : Lifts G C h) (hg : Lifts G C g) : h = g := by
  obtain ⟨hh, O, ho, hi⟩ := hh
  let V := C.f ⁻¹ᵁ O
  have : IsDominant V.ι := by
    rw [isDominant_iff, DenseRange, Scheme.Opens.range_ι]
    exact V.isOpen.dense ⟨genericPoint C.T.S, ho⟩
  have := G.a.projective.1.isSeparated
  refine ext_of_isDominant_of_isSeparated G.a.f (hh.trans hg.1.symm) V.ι ?_
  have hp := isPullback_morphismRestrict G.a.f O
  have he (m : C.T.S ⟶ G.W.S) (hm : m ≫ G.a.f = C.f) :
      C.f ∣_ O ≫ O.ι = (V.ι ≫ m) ≫ G.a.f := by
    rw [Category.assoc, hm, morphismRestrict_ι]
  rw [← hp.lift_snd _ _ (he h hh), ← hp.lift_snd _ _ (he g hg.1)]
  congr 1
  apply (cancel_mono (G.a.f ∣_ O)).mp
  rw [hp.lift_fst, hp.lift_fst]

/-- If a map is constant on points, a rational function restricting to a
nonzero element of the source function field restricts to units everywhere. -/
private theorem order_zero_of_constant {T : Variety k} (f : T.S ⟶ Y.S)
    (hf : ∀ x y, f x = f y) {a : Y.F} {b : T.F} (h : RestrictsFunction f a b)
    (hb : b ≠ 0) (E : Prime T) : ord E b = 0 := by
  obtain ⟨u, -, hu⟩ := h
  let η := genericPoint T.S
  let e := Y.S.presheaf.stalkCongr (Inseparable.of_eq (hf η E.val))
  have hunit : IsUnit u := isUnit_of_map_unit (f.stalkMap η).hom u
    (show IsUnit (f.stalkMap η u) from hu.symm ▸ isUnit_iff_ne_zero.mpr hb)
  have he : algebraMap (T.S.presheaf.stalk E.val) T.S.functionField
      (f.stalkMap E.val (e.hom u)) = b := by
    have hη := (genericPoint_spec T.S).specializes (Set.mem_univ E.val)
    refine (f.stalkSpecializes_stalkMap_apply η E.val hη (e.hom u)).symm.trans ?_
    change f.stalkMap η (e.inv (e.hom u)) = b
    rw [← CommRingCat.comp_apply e.hom e.inv, e.hom_inv_id]
    exact hu
  rw [← he]
  exact Scheme.ord_algebraMap_eq_zero_of_isUnit ((hunit.map e.hom.hom).map (f.stalkMap E.val).hom)

/-- Restriction along a constant map yields a principal divisor. It can
therefore also be represented as a restriction of zero along the curve. -/
theorem constant_restriction {C : Curve X} (f : C.T.S ⟶ Y.S)
    (hf : ∀ x y, f x = f y) {A : Divisor Y} {B : Divisor C.T}
    (h : RestrictsCartier f A B) : RestrictsCartier C.f 0 B := by
  obtain ⟨-, hB, t, s, -, hs, he⟩ := h
  have h1 (x : X.S) : LocalEquation 0 x 1 :=
    ⟨⊤, trivial, one_ne_zero, fun P _ => by simp [ord]⟩
  refine ⟨fun x => ⟨⊤, 1, trivial, one_ne_zero, fun P _ => by simp [ord]⟩,
    hB, 1, s, h1 _, hs, fun E => ?_⟩
  obtain ⟨a, b, -, hb, hb', hE⟩ := he E
  refine ⟨1, 1, h1 _, ⟨1, by simp, map_one (C.f.stalkMap _).hom⟩, one_ne_zero, ?_⟩
  rw [mul_one, hE, ord, Scheme.ord_mul hs hb', show Scheme.ord b E.val = 0 from
    order_zero_of_constant f hf hb hb' E, add_zero]
  rfl

theorem GraphDegree.unique [IsAlgClosed k] (hπ : ProjectiveOver π) (hn : IsNormal X.S)
    {G : Polarized π} {C : Curve X} {a b : ℝ}
    (ha : GraphDegree G C a) (hb : GraphDegree G C b) : a = b := by
  obtain ⟨h, hh, A, hA, rfl⟩ := ha
  obtain ⟨g, hg, B, hB, rfl⟩ := hb
  obtain rfl := hh.unique hg
  let f := h ≫ G.b
  by_cases hf : ∃ x y, f x ≠ f y
  · have hk : f ≫ G.Y.toSpec = C.T.toSpec := by
      unfold f
      rw [← G.projective.2, Category.assoc, ← Category.assoc G.b, G.compatible,
        Category.assoc G.a.f, hπ.2, ← Category.assoc, hh.1, C.overK]
    let D : Curve G.Y := { C with f := f, overK := hk, nonconstant := hf }
    obtain ⟨n, c, H, hH, e⟩ := G.ample
    have hd := (degreeRestriction D G.L ⟨n+1,c,H,fun i => (hH i).2.1,e⟩ G.normalY).2
    exact (hd A hA).symm.trans (hd B hB)
  push Not at hf
  have hzero : RCartier (0 : Divisor X) :=
    ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, by simp⟩
  have hd := (degreeRestriction C 0 hzero hn).2
  have ht (D : Divisor C.T) (hD : Restricts f G.L D) : Restricts C.f 0 D := by
    obtain ⟨n, c, L, M, hm, -, e⟩ := hD
    exact ⟨n, c, fun _ => 0, M, fun i => constant_restriction f hf (hm i), by simp, e⟩
  exact (hd A (ht A hA)).symm.trans (hd B (ht B hB))

end BCHM.NV
