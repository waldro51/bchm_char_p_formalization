module

public import BCHM.Session1.SystemsIncidenceRows
public import BCHM.Adjunction
public import BCHM.Session1.SystemsResolution
import BCHM.Session1.Restriction
import BCHM.Session1.FrameRelations
import BCHM.Session1.SystemsOrders
import BCHM.Session3.SpreadGeometry
import BCHM.Session3.ValRegular
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! The affine product detects all divisorial inequalities of the base.
For the converse it is enough to lift the primes on a fixed resolution. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Incidence
open Session1
variable {k : Type u} [Field k] {X Y : Variety k} {n : ℕ} {K B : Divisor X}
    {M : Fin n → Mark X}

theorem criterion [IsAlgClosed k] (h : LC K B) (R : ResolvedSystems K B M)
    (w : Fin n → ℝ) (strict : Bool) : TestSystems K B M w strict ↔
      ∀ P, if strict then (R.G + ∑ i, w i • R.F i) P < 1
        else (R.G + ∑ i, w i • R.F i) P ≤ 1 := by
  have hy := R.base.1
  constructor
  · intro ht P
    obtain ⟨d,v,hd,hv,hle⟩ := ht R.Y hy R.a P
    have hdisc : LogDiscrepancy R.a K B P (1-R.G P) := by
      refine ⟨R.L,R.base.2.1,R.pushes,?_⟩
      convert R.crepant P using 1
      rw [Finsupp.add_apply]
      ring
    have he (i) : v i = R.F i P :=
      (hv i).unique h.2.1.1 hy ((R.rep i).value hy P)
    rw [discUnique h.2.1 hy hd hdisc] at hle
    simp_rw [he] at hle
    simp only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hle ⊢ <;> linarith
  intro hbound
  let C := R.G + ∑ i, w i • R.F i
  have hC : SubPair R.L C := by
    refine ⟨hy,R.base.2.1,?_⟩
    unfold C
    rw [← add_assoc]
    exact realAdd R.base.2.2 (realSum _ _ fun i => realSmul (R.rep i).1 _)
  intro Z hz c E
  obtain ⟨W, b, d, hw, hcomm⟩ := commonModel h.2.1.1 R.a c
  let e := Resolution.compose R.a b
  have he : d.f ≫ c.f = e.f := hcomm.symm
  obtain ⟨Q, hQ⟩ := (d.primeOver hz E).exists
  obtain ⟨δ,hδ,_⟩ := h.2.2 W hw e Q
  choose v hv using fun i => (pullbackCoeffUnique hy hw b Q _ (R.rep i).1).exists
  have hdisc := (crepantDiscrepancy R.a b e rfl hw K B R.L R.G h.2.1
    R.base R.pushes R.crepant Q δ).mpr hδ
  refine ⟨δ, v, discrepancyBelow h.2.1 hz hw he hQ hδ, fun i =>
    orderBelow h.2.1.1 hz hw he hQ ((R.rep i).2 W hw b e rfl Q _ (hv i)), ?_⟩
  obtain ⟨z, hz', hpos⟩ := sncTest hC (R.snc w) strict hbound hw b Q
  rw [discUnique hC hw hz'
    (discSub hdisc (coeffSum Finset.univ fun i => coeffSmul (hv i) (w i)))] at hpos
  cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpos ⊢ <;> linarith



theorem lift_prime [IsNormal (line X).S] (hx : Graphs.Regular X) (P : Prime X) :
    ∃ Q : Prime (line X), proj X Q.val = P.val := by
  obtain ⟨y,hy⟩ := (lineSurjective X).surj P.val
  obtain ⟨V,t,hV,ht,h⟩ := hx.primeCartier P (proj X y)
  have hV' : P.val ∈ V := hy ▸ hV
  have h1 : ord P t = 1 := by
    have e := h P hV'
    rw [Prime.divisor,Finsupp.single_eq_same] at e
    exact_mod_cast e.symm
  obtain ⟨u,hu⟩ := germ_of_order_nonneg hx.normal hV t (fun Q hQ => by
    have h0 : 0 ≤ (ord Q t : ℝ) := by
      rw [← h Q hQ,Prime.divisor,Finsupp.single_apply]
      split <;> simp
    exact_mod_cast h0)
  have hnu : ¬IsUnit u := by
    intro hn
    have h0 := Scheme.ord_algebraMap_eq_zero_of_isUnit hn
    rw [hu,hy] at h0
    exact one_ne_zero (h1.symm.trans h0)
  by_contra! hf
  obtain ⟨v,hv,he⟩ := germ_unit_of_order_zero (inferInstance : IsNormal (line X).S)
    (show y ∈ proj X ⁻¹ᵁ V from hV) (dominantFunctionFieldMap (proj X) t)
    ((map_ne_zero _).mpr ht) (fun Q hQ => by
      rcases primeOrGeneric Q with hq|hq
      · let E : Prime X := ⟨_,hq⟩
        have hz : P ≠ E := fun e => hf Q (congrArg Subtype.val e.symm)
        rw [order_prime hx.normal (P := Q) (Q := E) rfl]
        have he := h E hQ
        rw [Prime.divisor,Finsupp.single_eq_of_ne hz.symm] at he
        exact_mod_cast he.symm
      exact order_generic hx.normal hq t)
  rw [← hu,Graphs.dominant_stalk] at he
  have he' := FaithfulSMul.algebraMap_injective _ _ he
  exact hnu (isUnit_of_map_unit ((proj X).stalkMap y).hom u (he' ▸ hv))
private theorem restrict_dominant {g : Y.S ⟶ X.S} [IsDominant g] (a : X.F) :
    RestrictsFunction g a (dominantFunctionFieldMap g a) := by
  have hη : g (genericPoint Y.S) = genericPoint X.S :=
    ((tfae_isDominant_of_isIntegral g).out 1 2).mp (inferInstance : IsDominant g)
  obtain ⟨b, hb⟩ : ∃ b : X.S.presheaf.stalk (g (genericPoint Y.S)),
      algebraMap (X.S.presheaf.stalk (g (genericPoint Y.S))) X.S.functionField b = a := by
    rw [hη]
    refine ⟨a, ?_⟩
    change X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S)) a = a
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  refine ⟨b, hb, ?_⟩
  rw [← hb, Graphs.dominant_stalk]
  change _ = Y.S.presheaf.stalkSpecializes (specializes_refl (genericPoint Y.S)) _
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl


theorem proper_pull [IsNormal (line X).S] (hx : IsNormal X.S) (h : RCartier B) :
    ProperRestriction (proj X) B (pullLinear B) := by
  obtain ⟨r,c,A,hA,rfl⟩ := h
  refine ⟨r,c,A,hA,rfl,fun Q => ?_⟩
  choose t ht using fun i => frames_of_cartier (hA i) (proj X Q.val)
  refine ⟨t,fun i => dominantFunctionFieldMap (proj X) (t i),fun i =>
    ⟨ht i,restrict_dominant _,(map_ne_zero _).mpr (by
      obtain ⟨_,_,hn,_⟩ := ht i
      exact hn)⟩,?_⟩
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨V,hV,he⟩ := ht i
  exact congrArg (c i * ·) ((equation_proj hx he).2 Q hV)

end BCHM.Bounded.Incidence
end
