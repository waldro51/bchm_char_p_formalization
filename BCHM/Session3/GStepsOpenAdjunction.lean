module

public import BCHM.Session3.GStepsOpenNormalize
import BCHM.Session3.OpenDiscrepancy
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-!
# The different over a smaller open

Restrict both the ambient residue frame and its frame on the cut.
This is the open-immersion counterpart of the modification square in
Session2.AdjunctionBaseChange.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session3
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z : Variety k}

theorem along_open (i : Z.S ⟶ Y.S) [IsOpenImmersion i] [IsDominant i]
    {f : Y.S ⟶ X.S} {t : X.F} {s : Y.F} (h : RestrictsFunction f t s) :
    RestrictsFunction (i ≫ f) t (dominantFunctionFieldMap i s) := by
  obtain ⟨z,hz,rfl⟩ := h
  have he (u : Y.S.functionField) : germ Y (genericPoint Y.S) u = u := by
    change Y.S.presheaf.stalkSpecializes (specializes_refl (genericPoint Y.S)) u = u
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  rw [← he (f.stalkMap (genericPoint Y.S) z)]
  have aux (y : Y.S) (u : X.S.presheaf.stalk (f y))
      (hy : i (genericPoint Z.S) = y) (hu : germ X (f y) u = t) :
      RestrictsFunction (i ≫ f) t
        (dominantFunctionFieldMap i (germ Y y (f.stalkMap y u))) := by
    subst y
    refine ⟨u,hu,?_⟩
    rw [Scheme.Hom.stalkMap_comp,germ,dominant_stalk]
    change _ = Z.S.presheaf.stalkSpecializes (specializes_refl (genericPoint Z.S)) _
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  exact aux _ z (genericPoint_eq_of_isOpenImmersion i) hz

theorem proper_along_open (i : Z.S ⟶ Y.S) [IsOpenImmersion i]
    {f : Y.S ⟶ X.S} {D : Divisor X} {G : Divisor Y} (h : ProperRestriction f D G) :
    ProperRestriction (i ≫ f) D (Open.divisor i G) := by
  have := Open.dominant i
  obtain ⟨n,c,A,hA,hd,h⟩ := h
  refine ⟨n,c,A,hA,hd,fun Q => ?_⟩
  obtain ⟨a,b,ha,hb⟩ := h (Open.prime i Q)
  refine ⟨a,dominantFunctionFieldMap i ∘ b,fun l =>
    ⟨(ha l).1,along_open i (ha l).2.1,(map_ne_zero _).mpr (ha l).2.2⟩,?_⟩
  simp only [Open.coeff,hb,Function.comp_apply,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
  rfl

variable {P : Prime Y} {j : Y.S ⟶ X.S} [IsOpenImmersion j]
    {M : PrimeNormalization P} {N : PrimeNormalization (Open.prime j P)}

theorem restrict_residue (hj : j ≫ X.toSpec = Y.toSpec) (i : M.T.S ⟶ N.T.S)
    [IsOpenImmersion i] (hi : i ≫ N.T.toSpec = M.T.toSpec) (he : i ≫ N.ν = M.ν ≫ j)
    {K : Divisor X} {L : Divisor N.T} (hr : ResiduePair N K L) :
    ResiduePair M (Open.divisor j K) (Open.divisor i L) := by
  have := Open.dominant j
  have := Open.dominant i
  obtain ⟨d,e,u,v,t,s,he',hu,hv,ht,hK,hL⟩ := hr
  have rr {x : X.F} {y : N.T.F} (h : RestrictsFunction N.ν x y) :
      RestrictsFunction M.ν (dominantFunctionFieldMap j x) (dominantFunctionFieldMap i y) :=
    open_function j M.ν (he ▸ along_open i h)
  refine ⟨d,dominantFunctionFieldMap j e,dominantFunctionFieldMap j u,dominantFunctionFieldMap i v,
    dominantFunctionFieldMap j ∘ t,dominantFunctionFieldMap i ∘ s,?_,rr hu,
    (map_ne_zero _).mpr hv,fun a => rr (ht a),?_,open_form i hi hL⟩
  · rw [ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    exact he'
  · have h := open_form j hj hK
    rw [map_div₀,show dominantFunctionFieldMap j ∘ (Fin.cons (α := fun _ => X.F) e t) =
        Fin.cons (α := fun _ => Y.F) (dominantFunctionFieldMap j e) (dominantFunctionFieldMap j ∘ t)
          by funext a; cases a using Fin.cases <;> simp] at h
    exact h

theorem restrict_diff (hj : j ≫ X.toSpec = Y.toSpec) (i : M.T.S ⟶ N.T.S)
    [IsOpenImmersion i] (hi : i ≫ N.T.toSpec = M.T.toSpec) (he : i ≫ N.ν = M.ν ≫ j)
    {K B : Divisor X} {K' B' : Divisor Y} {L Θ : Divisor N.T}
    (hk : ProperRestriction j K K') (hb : ProperRestriction j B B')
    (hd : IsDifferent N K (B-(Open.prime j P).divisor) L Θ) :
    IsDifferent M K' (B'-P.divisor) (Open.divisor i L) (Open.divisor i Θ) := by
  have := Open.dominant j
  obtain ⟨hz,J,⟨t,ht⟩,hr,hp⟩ := hd
  have h : Open.divisor j (J+(Open.prime j P).divisor+(B-(Open.prime j P).divisor)) =
      Open.divisor j J + P.divisor + (B'-P.divisor) := by
    ext R
    simp only [Open.coeff,Finsupp.add_apply,Finsupp.sub_apply,((Open.proper j).mp hb).2]
    abel
  have H := proper_along_open i hp
  rw [he,show Open.divisor i (L+Θ) = Open.divisor i L + Open.divisor i Θ by
    ext Q; simp only [Open.coeff,Finsupp.add_apply]] at H
  refine ⟨?_,Open.divisor j J,⟨dominantFunctionFieldMap j t,(map_ne_zero _).mpr ht.1,
    fun R => ?_⟩,restrict_residue hj i hi he hr,h ▸ open_proper j M.ν H⟩
  · simpa [Prime.divisor,((Open.proper j).mp hb).2] using hz
  rw [Finsupp.sub_apply,Open.coeff,((Open.proper j).mp hk).2,
    ← Finsupp.sub_apply,ht.2,ord,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
  rfl

end BCHM.Graphs.Cuts
end
