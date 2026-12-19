module

public import BCHM.Session1.LayerRate
public import BCHM.Session1.IntersectionOrder
public import BCHM.Session1.DegreeDiagonal
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On a projective normal parameter curve, the normalized intersection
functional is a positive multiple of degree. The multiplier may be kept
fixed while varying the restricted divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter Module
open scoped Classical Pointwise Topology
universe u
namespace BCHM.Session1.Loss
variable {k : Type u} [Field k] {X Y U : Variety k} {π : Y.S ⟶ U.S}

lemma image_not_closed (C : Curve X) :
    ¬ IsClosed ({C.f (genericPoint C.T.S)} : Set X.S) := by
  intro hc
  have h (z : C.T.S) : C.f z = C.f (genericPoint C.T.S) := by
    have h' : C.f (genericPoint C.T.S) ⤳ C.f z :=
      ((genericPoint_spec C.T.S).specializes (Set.mem_univ z)).map C.f.continuous
    simpa only [hc.closure_eq,Set.mem_singleton_iff] using specializes_iff_mem_closure.mp h'
  obtain ⟨x,y,hxy⟩ := C.nonconstant
  exact hxy ((h x).trans (h y).symm)

lemma curve_generic (C : Curve X) (B : Curve C.T) :
    B.f (genericPoint B.T.S) = genericPoint C.T.S := by
  by_contra h
  apply image_not_closed B
  let z := B.f (genericPoint B.T.S)
  have hz : z < genericPoint C.T.S :=
    ⟨(genericPoint_spec C.T.S).specializes trivial, fun h' =>
      h (Specializes.antisymm (show z ⤳ genericPoint C.T.S from h')
        ((genericPoint_spec C.T.S).specializes trivial)).eq⟩
  have hle : (Order.coheight z : WithBot ℕ∞) ≤ 1 := by
    rw [← C.dim,topologicalKrullDim,Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
    exact Order.coheight_le_krullDim _
  exact curve_prime_closed C ⟨z,le_antisymm (by exact_mod_cast hle)
    (le_trans le_add_self (Order.coheight_add_one_le hz))⟩

def identity_curve (C : Curve X) : Curve C.T where
  T := C.T
  normal := C.normal
  dim := C.dim
  proper := C.proper
  f := 𝟙 _
  overK := Category.id_comp _
  nonconstant := by
    obtain ⟨x,y,hxy⟩ := C.nonconstant
    exact ⟨x,y,fun he => hxy (congrArg C.f he)⟩

private lemma self_restrict {D : Divisor Y} (hd : RCartier D) : Restricts (𝟙 Y.S) D D := by
  obtain ⟨r,c,A,ha,he⟩ := hd
  refine ⟨r,c,A,A,fun i => ?_,he,he⟩
  obtain ⟨V,t,hη,ht,hv⟩ := ha i (genericPoint Y.S)
  refine ⟨ha i,ha i,t,t,⟨V,hη,ht,hv⟩,ht,fun P => ?_⟩
  obtain ⟨O,a,hP,ha0,hO⟩ := ha i P.val
  refine ⟨a,a/t,⟨O,hP,ha0,hO⟩,⟨a/t,?_,?_⟩,div_ne_zero ha0 ht,?_⟩
  · change Y.S.presheaf.stalkSpecializes (specializes_refl (genericPoint Y.S)) (a/t) = a/t
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  · rw [Scheme.Hom.stalkMap_id]
    rfl
  rw [mul_div_cancel₀ _ ht]
  exact hO P hP

variable [IsAlgClosed k]

lemma nef_total (C : Curve X) {D : Divisor C.T} (hd : RCartier D)
    (ht : 0 ≤ total C.T D) : AbsNef D := by
  refine ⟨hd,fun B => ?_⟩
  let h := specializes_of_eq (curve_generic C B)
  let e := C.T.S.presheaf.stalkSpecializes h ≫ B.f.stalkMap (genericPoint B.T.S)
  have he : Degree.Compatible (X := C.T) (Y := B.T) B.f e.hom := by
    unfold Degree.Compatible
    change _ = Spec.map e ≫ _
    unfold e
    rw [Spec.map_comp,Category.assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk,Scheme.SpecMap_stalkMap_fromSpecStalk]
  let d := letI := e.hom.toAlgebra; finrank C.T.F B.T.F
  have he' := degreeCover C.normal (identity_curve C) B B.f (Category.comp_id _) d e.hom he rfl D hd
  rw [he',degree_value C.normal (identity_curve C) (G := D) (self_restrict hd)]
  exact mul_nonneg (Nat.cast_nonneg _) ht

theorem curve_form (C : Curve X) (hu : IsIso U.toSpec) {ρ : C.T.S ⟶ U.S}
    (hρ : ProjectiveOver ρ) :
    ∃ (J : (Fin 1 → Divisor C.T) → ℝ) (q : ℝ), Degree.Normalized ρ J ∧ 0 < q ∧
      ∀ D, RCartier D → J (fun _ => D) = q * total C.T D := by
  have hdim : topologicalKrullDim C.T.S = (1:ℕ) := by simpa using C.dim
  obtain ⟨J,hs,hl,hg⟩ := intersection_data C.normal C.proper hu hρ hdim
  have hn : Degree.Normalized ρ J := by
    refine ⟨fun A i D G c _ _ _ => hl i A D G c,hs,fun D hd => ?_⟩
    exact tendsto_nhds_unique (hg D hd) (by simpa only [mul_div_assoc] using
      ((volume_spec C.normal hu hρ hdim hd).2.const_mul ((1:ℕ).factorial : ℝ)))
  let g := fun D => J (fun _ => D)
  have lin (D H : Divisor C.T) (t : ℝ) (_ : RCartier D) (_ : RCartier H) :
      g (D+t • H) = g D + t*g H := by
    have he (D : Divisor C.T) : Function.update (fun _ : Fin 1 => H) 0 D = fun _ => D := by
      ext i
      rw [Subsingleton.elim i 0,Function.update_self]
    simpa only [he] using hl 0 (fun _ => H) D H t
  have pos (D) (hd : IntegralAmple ρ D) : 0 < g D := by
    unfold g
    rw [hn.diagonal D hd]
    exact mul_pos (by positivity) (volume_spec C.normal hu hρ hdim hd).1
  have ge (D) (hd : RCartier D) (ht : 0 ≤ total C.T D) : 0 ≤ g D :=
    nonnegative_on_nef C.normal hρ g lin (fun E he => (pos E he).le) D (nef_total C hd ht)
  obtain ⟨H,hH,_⟩ := effectiveAmple C.normal hρ
  have hr := realCartier hH.1
  have hh := pos H ⟨hH.1,ampleOfCartier hH⟩
  have hv : (identity_curve C).Vertical ρ :=
    fun x y => U.toSpec.homeomorph.injective (Subsingleton.elim _ _)
  have hp := ample_degree C.normal hH hv
  rw [degree_value C.normal (identity_curve C) (G := H) (self_restrict hr)] at hp
  refine ⟨J,g H/total C.T H,hn,div_pos hh hp,fun D hd => ?_⟩
  let z := total C.T D / total C.T H
  have he : total C.T (D + (-z) • H) = 0 := by
    rw [map_add,map_smul,smul_eq_mul,neg_mul,show z * total C.T H = _ from div_mul_cancel₀ _ hp.ne',
      add_neg_cancel]
  have hg₁ := ge _ (realAdd hd (realSmul hr (-z))) he.ge
  have hg₂ := ge _ (realSmul (realAdd hd (realSmul hr (-z))) (-1)) (by rw [map_smul,he,smul_zero])
  have h₀ : g 0 = 0 := by simpa using (lin 0 0 1 realZero realZero).symm
  rw [lin D H _ hd hr] at hg₁
  rw [← zero_add ((-1:ℝ) • _),lin _ _ _ realZero (realAdd hd (realSmul hr (-z))),h₀,
    lin D H _ hd hr] at hg₂
  change g D = _
  have he' : g D = z*g H := by linarith
  rw [he']
  unfold z
  ring

end BCHM.Session1.Loss
end
