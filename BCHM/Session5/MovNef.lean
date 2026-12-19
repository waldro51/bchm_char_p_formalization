module

public import BCHM.Session5.MovDegrees
public import BCHM.Session5.DesNef
import BCHM.Session1.BBRestriction

/-! Degree comparison for pullbacks along contractions and positivity on the two models. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X Y W U Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

/-- A Cartier presentation of a real pullback can be used simultaneously
on both curves. In the constant case the pulled-back degree vanishes. -/
theorem restrictDegree [IsAlgClosed k] (hz : IsNormal Z.S) (hx : IsNormal X.S)
    (f : X.S ⟶ Z.S) (hf : f ≫ Z.toSpec = X.toSpec)
    {A : Divisor Z} {H : Divisor X} (h : Restricts f A H) (C : Curve X) :
    degree C H = 0 ∨ ∃ D : Curve Z, Set.range D.f = Set.range (C.f ≫ f) ∧
      degree C H = degree D A := by
  obtain ⟨n,c,L,M,hm,ha,hh⟩ := h
  have hA : RCartier A := ⟨n,c,L,fun i => (hm i).1,ha⟩
  have hH : RCartier H := ⟨n,c,M,fun i => (hm i).2.1,hh⟩
  have hd := (degreeRestriction C H hH hx).2
  by_cases he : ∃ x y, (C.f ≫ f) x ≠ (C.f ≫ f) y
  · let D : Curve Z := ⟨C.T, C.normal, C.dim, C.proper, C.f ≫ f,
      by rw [Category.assoc, hf, C.overK], he⟩
    choose N hN using fun i => restrictCartier_exists hz (C.f ≫ f) (hm i).1
    let B := ∑ i, c i • N i
    have hc : Restricts C.f H B :=
      ⟨n,c,M,N,fun i => restrictCartierThrough hz (hm i) (hN i),hh,rfl⟩
    have hz' : Restricts D.f A B := ⟨n,c,L,N,hN,ha,rfl⟩
    exact Or.inr ⟨D, rfl, (hd B hc).trans ((degreeRestriction D A hA hz).2 B hz').symm⟩
  · push Not at he
    have hc : Restricts C.f H 0 := by
      refine ⟨n,c,M,fun _ => 0,fun i => restrictCartierThrough hz (hm i) ?_,hh,by simp⟩
      obtain ⟨O, t, ho, ht, hu⟩ := (hm i).1 ((C.f ≫ f) (genericPoint C.T.S))
      refine ⟨(hm i).1, ?_, t, 1, ⟨O, ho, ht, hu⟩, one_ne_zero, ?_⟩
      · exact fun _ => ⟨⊤, 1, trivial, one_ne_zero, fun P _ => by simp [ord]⟩
      · intro E
        refine ⟨t, 1, ⟨O, ?_, ht, hu⟩, ⟨1, by rw [map_one, div_self ht], map_one _⟩,
          one_ne_zero, by simp [ord]⟩
        rw [he _ (genericPoint C.T.S)]
        exact ho
    exact .inl (by simpa using hd 0 hc)

theorem nefOfRestriction [IsAlgClosed k] (hz : IsNormal Z.S) (hx : IsNormal X.S)
    (hπ : ProjectiveOver π) (hζ : ProjectiveOver ζ) (f : X.S ⟶ Z.S)
    (h : f ≫ ζ = π) {A : Divisor Z} {H : Divisor X}
    (ha : Nef ζ A) (hh : Restricts f A H) : Nef π H := by
  have hH : RCartier H := by
    obtain ⟨n,c,L,M,hm,-,e⟩ := hh
    exact ⟨n,c,M,fun i => (hm i).2.1,e⟩
  refine (nefCurveCriterion π hπ hx H hH).mpr fun C hv => ?_
  have hf : f ≫ Z.toSpec = X.toSpec := by rw [← hζ.2, ← Category.assoc, h, hπ.2]
  rcases restrictDegree hz hx f hf hh C with e|⟨D,hD,e⟩
  · exact e.ge
  rw [e]
  apply (nefCurveCriterion ζ hζ hz A ha.1).mp ha D
  intro x y
  obtain ⟨a,ea⟩ := show D.f x ∈ Set.range (C.f ≫ f) from hD ▸ Set.mem_range_self x
  obtain ⟨b,eb⟩ := show D.f y ∈ Set.range (C.f ≫ f) from hD ▸ Set.mem_range_self y
  rw [← ea, ← eb]
  change (f ≫ ζ) (C.f a) = (f ≫ ζ) (C.f b)
  rw [h, hv]

/-- Compute the sum of the orders of a rational function as the degree of
a rational trivialization of the trivial bundle. -/
private theorem totalPrincipal [IsAlgClosed k] (hx : IsNormal X.S) (C : Curve X)
    {G : Divisor C.T} {t : C.T.F} (h : Principal G t) : G.sum (fun _ x => x) = 0 := by
  have hc : RestrictsCartier C.f 0 G := by
    have e : EquationOn (0 : Divisor X) ⊤ 1 := ⟨one_ne_zero, fun _ _ => by simp [ord]⟩
    refine ⟨fun _ => ⟨⊤,1,trivial,e⟩,fun _ => ⟨⊤,t,trivial,h.1,fun Q _ => h.2 Q⟩,
      1,t,⟨⊤,trivial,e⟩,h.1,fun Q =>
        ⟨1,1,⟨⊤,trivial,e⟩,⟨1,by simp,map_one _⟩,one_ne_zero,by rw [mul_one,h.2]⟩⟩
  have hG : Restricts C.f 0 G :=
    ⟨1,fun _ => 1,fun _ => 0,fun _ => G,fun _ => hc,by simp,by simp⟩
  exact ((degreeRestriction C 0 realZero hx).2 G hG).symm.trans (degree_zero hx C)

/-- A section nonvanishing at the generic image of a curve exhibits a
principal lower bound for the divisor in any Cartier frame on the curve. -/
theorem sectionDegree [IsAlgClosed k] (hx : IsNormal X.S) (C : Curve X)
    {D : Divisor X} (hd : Cartier D) {u : X.F} (hu : IsSection D ⊤ 1 u)
    (hg : GeneratesAt D 1 u (C.f (genericPoint C.T.S))) : 0 ≤ degree C D := by
  obtain ⟨B,hB⟩ := restrictCartier_exists hx C.f hd
  have hr : Restricts C.f D B :=
    ⟨1,fun _ => 1,fun _ => D,fun _ => B,fun _ => hB,by simp,by simp⟩
  rw [(degreeRestriction C D (realCartier hd) hx).2 B hr]
  obtain ⟨-, -, t, s, ht, hs, hb⟩ := hB
  obtain ⟨hu0,O,hO,he⟩ := hg
  have hi : LocalEquation D (C.f (genericPoint C.T.S)) u⁻¹ := by
    refine ⟨O,hO,inv_ne_zero hu0,fun P hp => ?_⟩
    have h := he P hp
    simp only [Nat.cast_one, one_mul, ord] at h
    rw [ord, Scheme.ord_inv, Int.cast_neg]
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  obtain ⟨z,hz,hz0⟩ := restrict_ratio hx hi ht
  obtain ⟨G,hG,-⟩ := principalExists (s*z) (mul_ne_zero hs hz0)
  have hle (P : Prime C.T) : G P ≤ B P := by
    obtain ⟨a,b,⟨V,hv,ha0,ha⟩,hf,hb0,h⟩ := hb P
    obtain ⟨w,hw⟩ := germ_of_order_nonneg hx hv (a*u) (by
      intro Q hQ
      have hQ' := (unroundedSectionTest D ⊤ 1 u hu0).mp hu Q trivial
      rw [Nat.cast_one, one_mul, ha _ hQ, add_comm] at hQ'
      rw [ord, Scheme.ord_mul ha0 hu0]
      exact_mod_cast hQ')
    let r := C.f.stalkMap P.val w
    let d : C.T.F := algebraMap (C.T.S.presheaf.stalk P.val) C.T.S.functionField r
    have hrd : RestrictsFunction C.f (a*u) d := hw ▸ restrict_germ C.f P.val w
    have heq : b = d*z := by
      apply restrict_unique hf
      have hw' := restrict_mul hrd hz
      rw [← mul_div_assoc, mul_assoc a u, mul_inv_cancel₀ hu0, mul_one] at hw'
      exact hw'
    have hd0 : d ≠ 0 := left_ne_zero_of_mul (heq ▸ hb0 : d*z ≠ 0)
    have hr0 : r ≠ 0 := by intro h; apply hd0; unfold d; rw [h, map_zero]
    have hd : 0 ≤ ord P d := Scheme.ord_algebraMap_nonneg hr0
    rw [hG.2, h, heq, ← mul_assoc, mul_comm s d, mul_assoc, ord, ord,
      Scheme.ord_mul hd0 (mul_ne_zero hs hz0), Int.cast_add]
    apply le_add_of_nonneg_left
    exact_mod_cast hd
  rw [← totalPrincipal hx C hG]
  let T := B.support ∪ G.support
  rw [Finsupp.sum_of_support_subset _ (show G.support ⊆ T from Finset.subset_union_right) _ (by simp),
    Finsupp.sum_of_support_subset _ (show B.support ⊆ T from Finset.subset_union_left) _ (by simp)]
  exact Finset.sum_le_sum fun i _ => hle i

theorem LimitProblem.nefH [IsAlgClosed k] (P : LimitProblem π ζ) : Nef π P.H := by
  refine nefOfRestriction P.contraction.2.1 P.normal P.projective P.base P.f P.comp ?_ P.pullH
  obtain ⟨ha,m,s,hs,hg,-⟩ := P.ample
  refine (nefCurveCriterion ζ P.base P.contraction.2.1 P.A (realCartier ha)).mpr fun C _ => ?_
  obtain ⟨i,hi⟩ := hg (C.f (genericPoint C.T.S))
  exact sectionDegree P.contraction.2.1 C ha (hs i).2 hi

theorem PositivePart.nef [IsAlgClosed k] {P : LimitProblem π ζ} {t : ℝ}
    (T : PositivePart P t) : Nef T.φ.ρ (T.D + t • T.H) := by
  refine nefOfRestriction T.stein.2.1 T.φ.normal T.φ.projective T.projective T.g T.comp ?_ T.pull
  have h := ampleReal T.ample
  refine (nefCurveCriterion T.b T.projective T.stein.2.1 T.L h).mpr fun C hv => ?_
  suffices hh : 0 ≤ C.cls T.L by simpa [Curve.cls, h] using hh
  by_cases hc : C.cls = 0
  · simp [hc]
  exact ((ampleConeCriterion T.b T.projective T.stein.2.1 T.L h).mp
    T.ample _ (curve_mem hv) hc).le

end BCHM.NV
