module

public import BCHM.Session1.SystemsIncidenceDifferentials
public import BCHM.Dilution
import BCHM.Session5.FieldParameters
import BCHM.Session3.ParameterForms
import BCHM.Session3.SpreadGeometry
import BCHM.Session4.FibreDimensions
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth
import Mathlib.RingTheory.Ideal.Cotangent

/-! Normal crossing charts on affine-line products. Independent local
parameters from the base extend to a regular system upstairs. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Bounded.Incidence
open NV.ScalarExtension
variable {k : Type u} [Field k] {X : Variety k} {R : Divisor X} {y : (line X).S}

theorem pullPrime {P : Prime (line X)} {Q : Prime X} (h : proj X P.val = Q.val) :
    pullLinear Q.divisor = P.divisor := by
  ext E
  change pull Q.divisor E = P.divisor E
  by_cases he : E = P
  · subst E
    rw [pull_prime _ h]
    simp [Prime.divisor]
  have hn : proj X P.val ≠ genericPoint X.S := fun e => primeNotGeneric Q (h.symm.trans e)
  rcases primeOrGeneric E with hc|hc
  · let F : Prime X := ⟨_,hc⟩
    have hf : proj X E.val = F.val := rfl
    have he' : F ≠ Q := fun hq => he (uniquePrime _ _ hn
      (hf.trans ((congrArg Subtype.val hq).trans h.symm)))
    rw [pull_prime _ hf]
    simp [Prime.divisor,Ne.symm he',Ne.symm he]
  rw [pull_generic _ hc]
  simp [Prime.divisor,Ne.symm he]

abbrev Through {Y : Variety k} (T : Divisor Y) (x : Y.S) :=
  {P : Prime Y // T P ≠ 0 ∧ x ∈ P.locus}

theorem through_proj (R : Divisor X) (y : (line X).S)
    (P : Through (pullLinear R) y) :
    ∃ Q : Through R (proj X y), proj X P.val.val = Q.val.val := by
  have hn : pull R P.val ≠ 0 := P.property.1
  have hc := (primeOrGeneric P.val).resolve_right fun e => hn (pull_generic _ e)
  let Q : Prime X := ⟨_,hc⟩
  have he : proj X P.val.val = Q.val := rfl
  rw [pull_prime _ he] at hn
  have hs : P.val.val ⤳ y := specializes_iff_mem_closure.mpr P.property.2
  exact ⟨⟨Q,hn,specializes_iff_mem_closure.mp (hs.map (proj X).continuous)⟩,he⟩

theorem through_injection (R : Divisor X) (y : (line X).S) :
    ∃ e : Through (pullLinear R) y ↪ Through R (proj X y),
      ∀ P, proj X P.val.val = (e P).val.val := by
  choose f hf using through_proj R y
  have hi : Function.Injective f := by
    intro P Q h
    have hn : proj X Q.val.val ≠ genericPoint X.S := fun e =>
      primeNotGeneric (f Q).val ((hf Q).symm.trans e)
    exact Subtype.ext (uniquePrime _ _ hn ((hf P).trans (by rw [h,hf Q])))
  exact ⟨⟨f,hi⟩,hf⟩

theorem push_parameter [IsNormal (line X).S] (hx : IsNormal X.S)
    {P : Prime (line X)} {Q : Prime X} (h : proj X P.val = Q.val)
    {t : X.S.presheaf.stalk (proj X y)}
    (ht : LocalEquation Q.divisor (proj X y)
      (algebraMap (X.S.presheaf.stalk (proj X y)) X.S.functionField t)) :
    LocalEquation P.divisor y (algebraMap ((line X).S.presheaf.stalk y)
      (line X).S.functionField ((proj X).stalkMap y t)) := by
  obtain ⟨V,hv,he⟩ := ht
  rw [← pullPrime h,← Graphs.dominant_stalk]
  exact ⟨proj X ⁻¹ᵁ V,hv,equation_proj hx he⟩

theorem extend_parameters [PerfectField k]
    (hs : Smooth X.toSpec) (y : (line X).S)
    {r : ℕ} (t : Fin r → X.S.presheaf.stalk (proj X y))
    (hr : ringKrullDim (X.S.presheaf.stalk (proj X y)) = r)
    (ht : Ideal.span (Set.range t) = maximalIdeal _) :
    ∃ (n : ℕ) (u : Fin n → (line X).S.presheaf.stalk y) (e : Fin r ↪ Fin n),
      ringKrullDim ((line X).S.presheaf.stalk y) = n ∧
      Ideal.span (Set.range u) = maximalIdeal _ ∧
      ∀ i, u (e i) = (proj X).stalkMap y (t i) := by
  have := lineRegular hs
  have := isRegularLocalRing_stalk_of_smooth_over_field (line X).toSpec y
  obtain ⟨n,hn⟩ := Session4.dimensionNatural X
  obtain ⟨s,j,hj,hd⟩ := X.parameters (proj X y) hn t hr ht
  have hn' : topologicalKrullDim (line X).S = ↑(n+1) := by rw [lineDim,hn]; simp
  let v := liftParams X y s
  have hv := lifted_differentials X y s hd
  have hl := independentFrame y hn' v hv
  let := (line X).stalkScalars y
  let T (i : Fin r) : maximalIdeal ((line X).S.presheaf.stalk y) :=
    ⟨(proj X).stalkMap y (t i),fun h => (show t i ∈ maximalIdeal _ from
      (ht ▸ Ideal.subset_span (Set.mem_range_self i))) ((isUnit_map_iff
        ((proj X).stalkMap y).hom (t i)).mp h)⟩
  exact extendParameters T (independentParameters v hv hl T (j.trans (Fin.succEmb _))
    (fun i => by simp [v,liftParams,hj,T]))


theorem reduced_proj [PerfectField k] [IsNormal (line X).S] (hx : IsNormal X.S)
    (hs : Smooth X.toSpec) (h : Dilution.ReducedSNC R) :
    Dilution.ReducedSNC (pullLinear R) := by
  refine ⟨fun P => ?_,fun y => ?_⟩
  · change pull R P = 0 ∨ pull R P = 1
    rcases primeOrGeneric P with hc|hc
    · let Q : Prime X := ⟨_,hc⟩
      have he : proj X P.val = Q.val := rfl
      rw [pull_prime _ he]
      exact h.1 Q
    exact Or.inl (pull_generic _ hc)
  · have := lineRegular hs
    obtain ⟨_,r,t,hr,ht,j,hj,hg⟩ := h.2 (proj X y)
    obtain ⟨n,u,e,hn,hu,he⟩ := extend_parameters hs y t hr ht
    obtain ⟨f,hf⟩ := through_injection R y
    refine ⟨isRegularLocalRing_stalk_of_smooth_over_field (line X).toSpec y,n,u,hn,hu,
      fun P => e (j (f P)),e.injective.comp (hj.comp f.injective),fun P => ?_⟩
    rw [he]
    exact push_parameter hx (hf P) (hg (f P))

end BCHM.Bounded.Incidence
end
