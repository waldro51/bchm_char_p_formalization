module

public import BCHM.Session3.GStepsExceptional
public import BCHM.Session3.GStepsSeparate
public import BCHM.Session3.GStepsUpper
import BCHM.Session1.ProjectiveAmple
import BCHM.Session1.Linear
import BCHM.Session1.CurveBounds
public import BCHM.Types.Graphs
import Mathlib.Tactic.Linarith

/-! Signs on a contracted exceptional ray. Negativity makes all coordinates
of a supporting divisor nonpositive. If all exceptional intersections are
nonpositive, one supporting coordinate vanishes. A covering by zero-degree
curves then rules out smallness, with no need to assume the ray is generic. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1
variable {k : Type u} [Field k] {X Y W : Variety k}

theorem cover_zero_coefficient [IsAlgClosed k] (a : Modification X W) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (hf : QFactorial X) (P : Prime X) (he : Exceptional a P)
    (D L : Divisor X) (hD : 0 ≤ D) (hzero : D P = 0)
    (hl : NumEq a.f L (-D)) (hn : Nef a.f L) :
    ∀ O : X.S.Opens, P.val ∈ O → ∃ C : Curve X, C.Vertical a.f ∧ Set.range C.f ⊆ P.locus ∧
      degree C L = 0 ∧ ∃ x : C.T.S, C.f x ∈ O := by
  intro O ho
  have hgen : P.val ∉ support D := by
    intro h
    obtain ⟨Q,hQ,h⟩ := Set.mem_iUnion₂.mp h
    have hle := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr h)
    have heq : P.val = Q.val := by
      by_contra hne
      have hh := Order.coheight_add_one_le (lt_of_le_not_ge hle fun hge =>
        hne (((Scheme.le_iff_specializes.mp hge).antisymm
          (Scheme.le_iff_specializes.mp hle)).eq))
      rw [P.property,Q.property] at hh
      norm_num at hh
    rw [← Subtype.ext heq] at hQ
    exact Finsupp.mem_support_iff.mp hQ hzero
  have hcl : IsClosed (support D) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  let V : X.S.Opens := ⟨(support D)ᶜ,hcl.isOpen_compl⟩
  obtain ⟨C,hv,hs,ho',haway⟩ := covered_by_curves a hw P
    he (O ⊓ V) ⟨ho,hgen⟩
  exact ⟨C,hv,hs,degree_zero_when_away a hx hf L D hl hn hD C hv haway,
    genericPoint C.T.S,ho'⟩

private theorem nonpositive_expansion [IsAlgClosed k] (a : Modification X W)
    (hx : IsNormal X.S) (hw : IsNormal W.S) (hf : QFactorial X)
    {r : ℕ} (E : Fin r → Prime X) (he : Enumerates a E) (hs : Spanning a E)
    (L : Divisor X) (hn : Nef a.f L) (α : CurveClass X) (ha : α ∈ Cone a.f) :
    ∃ b : Fin r → ℝ, (∀ i, b i ≤ 0) ∧
      NumEq a.f L (∑ i, b i • (E i).divisor) ∧ 0 ≤ -(∑ i, b i • (E i).divisor) ∧
      α L = ∑ i, b i * α (E i).divisor := by
  have rc := realCartierOfFactorial hf
  obtain ⟨b,hb⟩ := hs L hn.1
  let G := ∑ i, b i • (E i).divisor
  have hp : PushesTo a (-G) 0 := by
    intro Q P hP
    have hne (i : Fin r) : E i ≠ P :=
      fun h => ((he.2 P).mp ⟨i,h⟩) (by rw [hP]; exact Q.property)
    simp [G,Prime.divisor,hne]
  have heq (C : Curve X) (hv : C.Vertical a.f) : degree C L = degree C G :=
    degree_eq hx hn.1 (rc _) hb hv
  have hnef : Nef a.f G := (nefCurveCriterion a.f a.projective hx G (rc _)).mpr
    fun C hv => ((nefCurveCriterion a.f a.projective hx L hn.1).mp hn C hv).trans_eq (heq C hv)
  have hnon := negativity a hw hx (-G) 0 (by simpa using hnef) hp le_rfl
  refine ⟨b,fun i => ?_,hb,hnon,?_⟩
  · simpa [G,Finset.sum_apply',Prime.divisor,Finsupp.single_apply,he.1.eq_iff] using hnon (E i)
  rw [cone_eq (rc _) (rc _) heq ha]
  exact coneCombination hx _ (fun i => rc (E i).divisor) b ha

theorem exceptional_ray [IsAlgClosed k] (a : Modification X W) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (hf : QFactorial X) {r : ℕ} (E : Fin r → Prime X)
    (he : Enumerates a E) (hs : Spanning a E) (D : Divisor X) (hn : ¬ Nef a.f D) :
    ∃ α : CurveClass X, Extremal a.f α ∧ α D < 0 ∧ ∃ i, α (E i).divisor < 0 := by
  have rc := realCartierOfFactorial hf
  rw [nefCurveCriterion a.f a.projective hx D (rc _)] at hn
  push Not at hn
  obtain ⟨C,hv,hn⟩ := hn
  obtain ⟨α,ha,hd⟩ := negative_extremal a.projective hx (rc _) C hv hn
  refine ⟨α,ha,hd,?_⟩
  obtain ⟨A,hA,_⟩ := Session1.effectiveAmple hx a.projective
  have hpos := (ampleConeCriterion a.f a.projective hx A (rc _)).mp (ampleOfCartier hA)
    _ ha.1 ha.2.1
  have hnef : Nef a.f A := (nefCurveCriterion a.f a.projective hx A (rc _)).mpr
    fun C hv => (ample_degree hx hA hv).le
  obtain ⟨b,hb,_,_,heq⟩ := nonpositive_expansion a hx hw hf E he hs A hnef α ha.1
  by_contra! hh
  exact hpos.not_ge (heq.trans_le (Finset.sum_nonpos fun i _ =>
    mul_nonpos_of_nonpos_of_nonneg (hb i) (hh i)))

-- As in BCHM.DirectedSteps, a contracted curve misses every isomorphic fibre.
private theorem misses_iso_chart {π : X.S ⟶ Y.S} (C : Curve X) (hv : C.Vertical π)
    (x : C.T.S) : ¬ IsoAt π (π (C.f x)) := by
  rintro ⟨V, hx, hΓ⟩
  obtain ⟨y, z, hyz⟩ := C.nonconstant
  have hmem (t : C.T.S) : C.f t ∈ π ⁻¹ᵁ V := by
    change π (C.f t) ∈ V
    rwa [hv t x]
  let a : π ⁻¹ᵁ V := ⟨C.f y, hmem y⟩
  let b : π ⁻¹ᵁ V := ⟨C.f z, hmem z⟩
  have hab : (π ∣_ V) a = (π ∣_ V) b := by
    apply Subtype.ext
    exact (morphismRestrict_base_coe π V a).trans ((hv y z).trans
      (morphismRestrict_base_coe π V b).symm)
  exact hyz (congrArg Subtype.val ((π ∣_ V).homeomorph.injective hab))

theorem exceptional_signs [IsAlgClosed k] (a : Modification X W) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (hf : QFactorial X) {r : ℕ} (E : Fin r → Prime X)
    (he : Enumerates a E) (hs : Spanning a E) (D : Divisor X) (α : CurveClass X)
    (ha : Extremal a.f α) (hd : α D < 0) (j : Fin r) (hj : α (E j).divisor < 0)
    (L : Divisor X) (hn : Nef a.f L)
    (hL : ∀ β ∈ Cone a.f, β L = 0 ↔ OnRay α β)
    (f : Modification X Y) (g : Y.S ⟶ W.S) (hfg : f.f ≫ g = a.f) (hy : IsNormal Y.S)
    (hc : ∀ C : Curve X, C.Vertical a.f → (C.Vertical f.f ↔ OnRay α C.cls)) :
    Ample f.f (-D) ∧ (∃ i, Ample f.f (-(E i).divisor)) ∧
      (Small f → ∃ i, Ample f.f (E i).divisor) := by
  have rc := realCartierOfFactorial hf
  have hv (C : Curve X) (h : C.Vertical f.f) : C.Vertical a.f := by
    rw [← hfg]
    exact fun x y => congrArg g (h x y)
  have hpos (P : Divisor X) (h : 0 < α P) : Ample f.f P := by
    refine (ampleConeCriterion f.f f.projective hx P (rc _)).mpr fun β hβ hne => ?_
    have hb : β ∈ Cone a.f := by
      refine closure_mono ?_ hβ
      rintro _ ⟨n,C,c,ht,rfl⟩
      exact ⟨n,C,c,fun i => ⟨hv _ (ht i).1,(ht i).2⟩,rfl⟩
    have hz : β L = 0 := by
      refine closure_minimal ?_ (isClosed_eq (continuous_apply L) continuous_const) hβ
      rintro _ ⟨n,C,c,ht,rfl⟩
      change (∑ i, c i • (C i).cls) L = 0
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hv' := hv _ (ht i).1
      have h0 := (hL _ (curve_mem hv')).mpr ((hc _ hv').mp (ht i).1)
      rw [Pi.smul_apply,smul_eq_mul,h0,mul_zero]
    obtain ⟨t,ht,rfl⟩ := (hL β hb).mp hz
    have ht0 : 0 < t := lt_of_le_of_ne ht fun h => hne (by rw [← h,zero_smul])
    exact mul_pos ht0 h
  have neg (P : Divisor X) (h : α P < 0) : Ample f.f (-P) := by
    apply hpos
    simpa using (show 0 < α ((-1 : ℝ) • P) by
      rw [Session4.coneSmul hx (rc _) _ ha.1,neg_one_mul]
      exact neg_pos.mpr h)
  refine ⟨neg _ hd,⟨j,neg _ hj⟩,fun hsmall => ?_⟩
  suffices ∃ i, 0 < α (E i).divisor by
    obtain ⟨i,hi⟩ := this
    exact ⟨i,hpos _ hi⟩
  by_contra! hall
  obtain ⟨b,hb,hnum,hG,hline⟩ := nonpositive_expansion a hx hw hf E he hs L hn α ha.1
  have h0 := (hL α ha.1).mpr ⟨1,zero_le_one,(one_smul _ _).symm⟩
  have hb0 : b j = 0 := (mul_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg_of_nonpos_of_nonpos (hb i) (hall i)).mp (hline.symm.trans h0) j
        (Finset.mem_univ j))).resolve_right hj.ne
  let G := -(∑ i, b i • (E i).divisor)
  have hG0 : G (E j) = 0 := by
    simp [G,Finset.sum_apply',Prime.divisor,Finsupp.single_apply,he.1.eq_iff,hb0]
  let Q : Prime Y := ⟨f.f (E j).val,hsmall _⟩
  obtain ⟨V,hV,hiso⟩ := f.isoAtPrime hy Q
  obtain ⟨C,hv',_,hz,x,hx'⟩ := cover_zero_coefficient a hx hw hf (E j)
    ((he.2 _).mp (Set.mem_range_self _)) G L hG hG0 (by simpa [G] using hnum) hn
    (f.f ⁻¹ᵁ V) hV
  have hvf := (hc C hv').mpr ((hL _ (curve_mem hv')).mp (by simpa [Curve.cls,rc] using hz))
  exact misses_iso_chart C hvf x ⟨V,hx',hiso⟩

end BCHM.Graphs
end
