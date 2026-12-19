module

public import BCHM.Session1.SystemsIncidenceLine
public import BCHM.Session3.SpreadGeometry
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.FibreStalk
/-! Flat pullback of arbitrary real Weil divisors to the affine line.
The unique height one point over a prime has ramification index one,
because the local equation of the prime cuts out the integral fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Bounded.Incidence
variable {k : Type u} [Field k] {X Y U : Variety k}

instance lineGeomIntegral (X : Variety k) : GeometricallyIntegral (proj X) :=
  inferInstanceAs (GeometricallyIntegral (𝔸(Index; X.S) ↘ X.S))

private theorem ltScheme {S : Scheme.{u}} {x y : S} (h : x ≤ y) (hne : x ≠ y) : x < y :=
  lt_of_le_not_ge h (fun hh => hne ((Scheme.le_iff_specializes.mp hh).antisymm
    (Scheme.le_iff_specializes.mp h)).eq)

private theorem generic_of_lower (P : Prime X) {x : X.S} (h : P.val < x) :
    x = genericPoint X.S := by
  by_contra hn
  have e := Order.coheight_add_one_le
    (ltScheme (Scheme.le_iff_specializes.mpr (genericPoint_specializes x)) hn)
  rw [show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _, zero_add] at e
  have := (add_le_add_left e 1).trans (Order.coheight_add_one_le h)
  rw [P.property] at this
  norm_num at this

theorem projGeneric (X : Variety k) :
    proj X (genericPoint (line X).S) = genericPoint X.S :=
  ((tfae_isDominant_of_isIntegral (proj X)).out 1 2).mp (inferInstance : IsDominant _)

theorem uniquePrime (P Q : Prime (line X)) (hp : proj X P.val ≠ genericPoint X.S)
    (he : proj X Q.val = proj X P.val) : Q = P := by
  let e := (proj X).fiberHomeo (proj X P.val)
  let z := e (genericPoint ((proj X).fiber (proj X P.val)))
  have hz : z.val ≠ genericPoint (line X).S := fun h =>
    hp ((show proj X z.val = proj X P.val from z.property).symm.trans
      ((congrArg (proj X) h).trans (projGeneric X)))
  have hh (R : Prime (line X)) (hR : proj X R.val = proj X P.val) : R.val = z.val := by
    let y : (proj X ⁻¹' {proj X P.val} : Set (line X).S) := ⟨R.val,hR⟩
    have hs := (genericPoint_specializes (e.symm y)).map e.continuous
    rw [e.apply_symm_apply] at hs
    have hsp : z.val ⤳ R.val := hs.map continuous_subtypeVal
    exact by_contra fun h => hz (generic_of_lower R (ltScheme (Scheme.le_iff_specializes.mpr hsp) h))
  exact Subtype.ext ((hh Q he).trans (hh P rfl).symm)

theorem primeOrGeneric (P : Prime (line X)) :
    Order.coheight (proj X P.val) = 1 ∨ proj X P.val = genericPoint X.S := by
  apply or_iff_not_imp_right.mpr
  intro hn
  refine le_antisymm ?_ ?_
  · apply (Order.coheight_le_coe_iff (n := 1)).mpr
    intro x hx
    obtain ⟨y,hy,he⟩ := Flat.generalizingMap (proj X) (Scheme.le_iff_specializes.mp hx.le)
    have hg := generic_of_lower P (ltScheme (Scheme.le_iff_specializes.mpr hy)
      (fun e => hx.ne ((congrArg (proj X) e).trans he)))
    rw [← he,hg,projGeneric,show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _]
    simp
  · have hh := Order.coheight_add_one_le
      (ltScheme (Scheme.le_iff_specializes.mpr (genericPoint_specializes _)) hn)
    rwa [show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _,zero_add] at hh

theorem primeNotGeneric (P : Prime X) : P.val ≠ genericPoint X.S := by
  intro he
  have hh := P.property
  rw [he,show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at hh
  contradiction

def pull (D : Divisor X) : Divisor (line X) :=
  Finsupp.ofSupportFinite
    (fun Q => if h : Order.coheight (proj X Q.val) = 1 then D ⟨_,h⟩ else 0) (by
      have hf := D.support.finite_toSet.image (fun P : Prime X => P.val)
      refine Set.Finite.subset (hf.preimage (f := fun Q : Prime (line X) => proj X Q.val) ?_) ?_
      · rintro P ⟨R,_,he⟩ Q _ h
        exact (uniquePrime P Q (fun h' => primeNotGeneric R (he.trans h')) h.symm).symm
      · intro P hp
        simp only [Function.mem_support] at hp
        split_ifs at hp with h
        · exact ⟨⟨_,h⟩, Finsupp.mem_support_iff.mpr hp, rfl⟩
        exact (hp rfl).elim)

theorem pull_prime (D : Divisor X) {P : Prime (line X)} {Q : Prime X}
    (h : proj X P.val = Q.val) : pull D P = D Q := by
  have hc : Order.coheight (proj X P.val) = 1 := h ▸ Q.property
  change (if h : Order.coheight (proj X P.val) = 1 then D ⟨_,h⟩ else 0) = _
  rw [dif_pos hc]
  exact congrArg D (Subtype.ext h)

theorem pull_generic (D : Divisor X) {P : Prime (line X)}
    (h : proj X P.val = genericPoint X.S) : pull D P = 0 := by
  change (if h : Order.coheight (proj X P.val) = 1 then D ⟨_,h⟩ else 0) = _
  exact dif_neg (fun e => primeNotGeneric ⟨_,e⟩ h)

def pullLinear : Divisor X →ₗ[ℝ] Divisor (line X) where
  toFun := pull
  map_add' D E := by
    ext P
    rw [Finsupp.add_apply]
    rcases primeOrGeneric P with h | h
    · simp only [pull_prime (Q := ⟨_,h⟩) (P := P) _ rfl, Finsupp.add_apply]
    · rw [pull_generic _ h, pull_generic _ h, pull_generic _ h, add_zero]
  map_smul' c D := by
    ext P
    rw [Finsupp.smul_apply]
    rcases primeOrGeneric P with h | h
    · simp only [pull_prime (Q := ⟨_,h⟩) (P := P) _ rfl, Finsupp.smul_apply, RingHom.id_apply]
    · rw [pull_generic _ h,pull_generic _ h, smul_zero]


variable [IsNormal (line X).S]

private theorem proj_irreducible (hx : IsNormal X.S) (P : Prime (line X))
    (hc : Order.coheight (proj X P.val) = 1)
    {t : X.S.presheaf.stalk (proj X P.val)} (ht : Irreducible t) :
    Irreducible ((proj X).stalkMap P.val t) := by
  have : IsDiscreteValuationRing (X.S.presheaf.stalk (proj X P.val)) :=
    primeStalkDVR hx ⟨_,hc⟩
  let e := quotientStalkEquivFiberStalk (proj X) P.val
  have hp := (Ideal.Quotient.isDomain_iff_prime _).mp
    (Function.Injective.isDomain e e.injective)
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht,
    Ideal.map_span,Set.image_singleton] at hp
  have hn := (map_ne_zero (dominantFunctionFieldMap (proj X))).mpr
    (Scheme.algebraMap_functionField_ne_zero ht.ne_zero)
  rw [Graphs.dominant_stalk] at hn
  exact ((Ideal.span_singleton_prime (fun h => hn (by rw [h,map_zero]))).mp hp).irreducible

private theorem order_stalk (hx : IsNormal X.S) (P : Prime (line X))
    (a : X.S.presheaf.stalk (proj X P.val)) (ha : a ≠ 0) :
    ord P (dominantFunctionFieldMap (proj X)
      (algebraMap (X.S.presheaf.stalk (proj X P.val)) X.F a)) =
      X.S.ord (algebraMap (X.S.presheaf.stalk (proj X P.val)) X.F a) (proj X P.val) := by
  have := primeStalkDVR (inferInstance : IsNormal (line X).S) P
  rw [ord,Graphs.dominant_stalk]
  rcases primeOrGeneric P with hc | hc
  · have : IsDiscreteValuationRing (X.S.presheaf.stalk (proj X P.val)) :=
      primeStalkDVR hx ⟨_,hc⟩
    obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible
      (X.S.presheaf.stalk (proj X P.val))
    obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha ht
    rw [Scheme.ord_algebraMap_eq_of_eq_unit_mul_pow a u ht n hu]
    let φ := ((proj X).stalkMap P.val).hom
    refine Scheme.ord_algebraMap_eq_of_eq_unit_mul_pow _ (Units.map φ.toMonoidHom u)
      (proj_irreducible hx P hc ht) n ?_
    change φ a = φ u * φ t ^ n
    rw [hu,map_mul,map_pow]
  · have hu : IsUnit a := by
      have hh (x : X.S) (e : x = genericPoint X.S) (b : X.S.presheaf.stalk x)
          (hb : b ≠ 0) : IsUnit b := by
        subst x
        exact (isUnit_iff_ne_zero (G₀ := X.F)).mpr hb
      exact hh _ hc a ha
    rw [Scheme.ord_algebraMap_eq_zero_of_isUnit hu]
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit (hu.map ((proj X).stalkMap P.val).hom)

theorem order_proj (hx : IsNormal X.S) (P : Prime (line X)) (f : X.F) :
    ord P (dominantFunctionFieldMap (proj X) f) = X.S.ord f (proj X P.val) := by
  by_cases hf : f = 0
  · rw [hf,map_zero,ord,Scheme.ord_zero,Scheme.ord_zero]
    rfl
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (X.S.presheaf.stalk (proj X P.val)) f
  have ha : a ≠ 0 := fun h => hf (by rw [h,map_zero,zero_div])
  have hb' := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have ha₁ := Scheme.algebraMap_functionField_ne_zero ha
  have hb₁ := Scheme.algebraMap_functionField_ne_zero hb'
  let F := dominantFunctionFieldMap (proj X)
  rw [map_div₀, Scheme.ord_div _ ha₁ hb₁, ← order_stalk hx P a ha, ← order_stalk hx P b hb']
  exact Scheme.ord_div _ ((map_ne_zero F).mpr ha₁) ((map_ne_zero F).mpr hb₁)

theorem order_prime (hx : IsNormal X.S) {P : Prime (line X)} {Q : Prime X}
    (h : proj X P.val = Q.val) (f : X.F) :
    ord P (dominantFunctionFieldMap (proj X) f) = ord Q f := by
  rw [order_proj hx,h,ord]

theorem order_generic (hx : IsNormal X.S) {P : Prime (line X)}
    (h : proj X P.val = genericPoint X.S) (f : X.F) :
    ord P (dominantFunctionFieldMap (proj X) f) = 0 := by
  rw [order_proj hx,h]
  apply Scheme.ord_eq_zero_of_coheight_neq_one
  rw [show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _]
  exact zero_ne_one


variable {D E : Divisor X} {f : X.F}

theorem equation_proj (hx : IsNormal X.S) {V : X.S.Opens} (h : EquationOn D V f) :
    EquationOn (pull D) (proj X ⁻¹ᵁ V) (dominantFunctionFieldMap (proj X) f) := by
  refine ⟨(map_ne_zero _).mpr h.1,fun P hp => ?_⟩
  rcases primeOrGeneric P with hc|hc
  · let Q : Prime X := ⟨_,hc⟩
    have he : proj X P.val = Q.val := rfl
    rw [pull_prime _ he,order_prime hx he]
    exact h.2 Q hp
  rw [pull_generic _ hc,order_generic hx hc,Int.cast_zero]

theorem principal_proj (hx : IsNormal X.S) (h : Principal D f) :
    Principal (pull D) (dominantFunctionFieldMap (proj X) f) := by
  have he := equation_proj (D := D) (V := ⊤) (f := f) hx ⟨h.1,fun P _ => h.2 P⟩
  exact ⟨he.1,fun P => he.2 P (Opens.mem_top _)⟩

theorem cartier_proj (hx : IsNormal X.S) (h : Cartier D) : Cartier (pullLinear D) := by
  intro x
  obtain ⟨V,t,hxV,ht⟩ := h (proj X x)
  exact ⟨_,_,hxV,equation_proj (D := D) (V := V) (f := t) hx ht⟩

theorem qCartier_proj (hx : IsNormal X.S) (h : QCartier D) : QCartier (pullLinear D) := by
  obtain ⟨n,hn,h⟩ := h
  exact ⟨n,hn,by rw [← map_nsmul]; exact cartier_proj hx h⟩

theorem le_proj (h : D ≤ E) : pullLinear D ≤ pullLinear E := by
  intro P
  change pull D P ≤ pull E P
  rcases primeOrGeneric P with hc|hc
  · let Q : Prime X := ⟨_,hc⟩
    have he : proj X P.val = Q.val := rfl
    rw [pull_prime _ he,pull_prime _ he]
    exact h _
  rw [pull_generic _ hc,pull_generic _ hc]

theorem rational_proj (h : RationalDiv D) : RationalDiv (pullLinear D) := by
  intro P
  change ∃ a : ℚ, pull D P = a
  rcases primeOrGeneric P with hc|hc
  · let Q : Prime X := ⟨_,hc⟩
    have he : proj X P.val = Q.val := rfl
    rw [pull_prime _ he]
    exact h _
  exact ⟨0,by rw [pull_generic _ hc,Rat.cast_zero]⟩

theorem support_subset (D : Divisor X) :
    support (pullLinear D) ⊆ proj X ⁻¹' support D := by
  intro x h
  obtain ⟨P,hP,h⟩ := Set.mem_iUnion₂.mp h
  have hn : pull D P ≠ 0 := Finsupp.mem_support_iff.mp hP
  rcases primeOrGeneric P with hc|hc
  · let Q : Prime X := ⟨_,hc⟩
    have he : proj X P.val = Q.val := rfl
    rw [pull_prime _ he] at hn
    exact Set.mem_iUnion₂.mpr ⟨Q,Finsupp.mem_support_iff.mpr hn,
      specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr h).map (proj X).continuous)⟩
  exact (hn (pull_generic _ hc)).elim

end BCHM.Bounded.Incidence
end
