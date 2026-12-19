module

public import BCHM.Resolution
import BCHM.Session2.ResolutionProduct
import BCHM.Session3.Rational
public import BCHM.Session3.Orders
public import BCHM.Session3.ValRegular
public import BCHM.Session3.ParameterForms
public import BCHM.Session3.Projective
import BCHM.Session3.AmpleModels
public import BCHM.Session3.Crossings
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Order.Int.LeastGreatest
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary.PrincipalCycle
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.NormalExtension.Basic
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero
public import StacksFrontier.AlgebraicGeometry.Variety.Geometric.BirationalIsomorphismLocusDVR

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open Filter
open scoped Classical nonZeroDivisors Topology
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

/-! The properties required of the divisor, section, and birational definitions in Main. -/

variable {π : X.S ⟶ U.S}

-- @proof div:principal | 210 | standard
/-- The orders of a nonzero rational function form a unique finitely supported
principal divisor. -/
theorem principalExists (f : X.F) (hf : f ≠ 0) :
    ∃! D : Divisor X, Principal D f := by
  have h : (Function.support fun P : Prime X => (ord P f : ℝ)).Finite :=
    (finiteOrderSupport f).subset fun P hp h0 => hp (by simp [h0])
  refine ⟨Finsupp.ofSupportFinite _ h, ⟨hf, fun _ => rfl⟩, ?_⟩
  exact fun D hD => Finsupp.ext hD.2

-- @proof div:regular | 311 | hard
/-- On a normal variety a rational function without a divisorial pole on a
nonempty open is the germ of a unique section on that open. -/
theorem regularInCodimensionOne (hX : IsNormal X.S) (V : X.S.Opens) [Nonempty V]
    (f : X.F) (h : ∀ P : Prime X, P.val ∈ V → 0 ≤ ord P f) :
    ∃! s : Γ(X.S, V), X.S.germToFunctionField V s = f := by
  obtain ⟨s,hs⟩ := exists_regular_section hX V f h
  exact ⟨s, hs, fun t ht => X.S.germToFunctionField_injective V (ht.trans hs.symm)⟩

-- @proof div:reflexive | 698 | standard
/-- Removing a closed subset of codimension at least two preserves the sections of
every rounded multiple of a Weil divisor. -/
theorem sectionsOffCodimTwo (D : Divisor X) (V A : X.S.Opens) (ha : A ≤ V)
    (hc : ∀ x ∈ V, x ∉ A → 2 ≤ Order.coheight x) (m : ℕ) (f : X.F) :
    IsSection D V m f ↔ IsSection D A m f := by
  refine or_congr_right ⟨fun h P hp => h P (ha hp), fun h P hp => h P ?_⟩
  by_contra hpa
  have hbad := hc P.val hp hpa
  rw [P.property] at hbad
  exact (by decide : ¬(2 : ℕ∞) ≤ 1) hbad

-- @proof div:product | 312 | routine
/-- Products of sections of rounded multiples land in the degree given by the sum. -/
theorem sectionMul (D : Divisor X) (V : X.S.Opens) (i j : ℕ) (a b : X.F)
    (ha : IsSection D V i a) (hb : IsSection D V j b) :
    IsSection D V (i + j) (a*b) := by
  by_cases ha0 : a = 0
  · exact Or.inl (by rw [ha0, zero_mul])
  by_cases hb0 : b = 0
  · exact Or.inl (by rw [hb0, mul_zero])
  refine Or.inr fun P hp => ?_
  have h₁ := ha.resolve_left ha0 P hp
  have h₂ := hb.resolve_left hb0 P hp
  have h₃ := Int.le_floor_add ((i : ℝ) * D P) ((j : ℝ) * D P)
  rw [Nat.cast_add, add_mul, ord, Scheme.ord_mul ha0 hb0]
  unfold ord at h₁ h₂
  omega

-- @proof div:round | 311 | routine
/-- The rounded test for a nonzero section is equivalent to the unrounded
inequality at every prime of the open. -/
theorem unroundedSectionTest (D : Divisor X) (V : X.S.Opens) (m : ℕ) (a : X.F)
    (ha : a ≠ 0) : IsSection D V m a ↔
    ∀ P : Prime X, P.val ∈ V → 0 ≤ (ord P a : ℝ) + m * D P := by
  simp only [IsSection, ha, false_or, ← neg_le_iff_add_nonneg', Int.le_floor, Int.cast_neg]

theorem Modification.birational (a : Modification W X) : IsBirational a.f := by
  let g : X.S.presheaf.stalk (genericPoint X.S) ⟶ W.S.presheaf.stalk (genericPoint W.S) :=
    CommRingCat.ofHom a.pull.toRingHom
  have hg : IsIso g := a.pull.toCommRingCatIso.isIso_hom
  have hh : W.S.fromSpecStalk (genericPoint W.S) ≫ a.f =
      Spec.map g ≫ X.S.fromSpecStalk (genericPoint X.S) := a.generic
  have hη : a.f (genericPoint W.S) = genericPoint X.S := by
    have e := congrArg (fun m : Spec (W.S.presheaf.stalk (genericPoint W.S)) ⟶ X.S =>
      m (IsLocalRing.closedPoint (W.S.presheaf.stalk (genericPoint W.S)))) hh
    dsimp only at e
    erw [Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint] at e
    have hpt : Spec.map g (IsLocalRing.closedPoint (W.S.presheaf.stalk (genericPoint W.S))) =
        IsLocalRing.closedPoint (X.S.presheaf.stalk (genericPoint X.S)) :=
      Subsingleton.elim (α := PrimeSpectrum X.S.functionField) _ _
    exact e.trans ((congrArg (fun z => X.S.fromSpecStalk (genericPoint X.S) z) hpt).trans
      Scheme.fromSpecStalk_closedPoint)
  rw [isBirational_iff, genericPoints_eq_singleton, genericPoints_eq_singleton,
    Set.bijOn_singleton]
  refine ⟨hη, ?_⟩
  rintro _ (rfl : _ = genericPoint W.S)
  let j := (X.S.presheaf.stalkCongr (Inseparable.of_eq hη)).hom
  have hj : IsIso j := by unfold j; infer_instance
  have e : a.f.stalkMap (genericPoint W.S) = j ≫ g := by
    apply Spec.map_injective
    rw [← cancel_mono (X.S.fromSpecStalk (a.f (genericPoint W.S))),
      Scheme.SpecMap_stalkMap_fromSpecStalk, hh, Spec.map_comp, Category.assoc]
    exact congrArg (Spec.map g ≫ ·) (Scheme.SpecMap_stalkSpecializes_fromSpecStalk
      (specializes_of_eq hη.symm)).symm
  rw [e]
  infer_instance

theorem Modification.isoAtPrime (a : Modification W X) (hx : IsNormal X.S) (P : Prime X) :
    IsoAt a.f P.val := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have := primeStalkDVR hx P
  exact exists_isIso_restrict_of_isDiscreteValuationRing a.f a.birational P.val

theorem Modification.primeOver (a : Modification W X) (hx : IsNormal X.S) (P : Prime X) :
    ∃! E : Prime W, a.f E.val = P.val := by
  obtain ⟨V, hp, hi⟩ := a.isoAtPrime hx P
  obtain ⟨x, he⟩ := (a.f ∣_ V).homeomorph.surjective ⟨P.val, hp⟩
  change (a.f ∣_ V) x = ⟨P.val, hp⟩ at he
  have hx' : a.f x.val = P.val :=
    (morphismRestrict_base_coe a.f V x).symm.trans (congrArg Subtype.val he)
  have hc : Order.coheight x.val = 1 := by
    calc
      _ = Order.coheight x := coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ V).ι
      _ = Order.coheight ((a.f ∣_ V) x) :=
        (coheight_eq_of_isOpenImmersion (a.f ∣_ V)).symm
      _ = Order.coheight (a.f x.val) := by
        rw [← morphismRestrict_base_coe a.f V x]
        exact (coheight_eq_of_isOpenImmersion V.ι).symm
      _ = 1 := by rw [hx', P.property]
  refine ⟨⟨x.val, hc⟩, hx', fun E hE => Subtype.ext ?_⟩
  let y : a.f ⁻¹ᵁ V := ⟨E.val, show a.f E.val ∈ V by rwa [hE]⟩
  have hy : y = x := by
    apply (a.f ∣_ V).isOpenEmbedding.injective
    rw [he]
    exact Subtype.ext ((morphismRestrict_base_coe a.f V y).trans hE)
  exact congrArg (fun t : a.f ⁻¹ᵁ V => t.val) hy

-- @proof div:push | 205 | standard
/-- A Weil divisor upstairs has a unique pushforward along a projective birational
map to a normal variety. -/
theorem pushforwardUnique (a : Modification W X) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (G : Divisor W) : ∃! D, PushesTo a G D := by
  choose E he using fun P => (a.primeOver hx P).exists
  have hinj : Function.Injective E := fun P Q heq =>
    Subtype.ext ((he P).symm.trans ((congrArg (fun J : Prime W => a.f J.val) heq).trans (he Q)))
  refine ⟨G.comapDomain E hinj.injOn, fun P J hJ => ?_, fun D hD => ?_⟩
  · rw [(a.primeOver hx P).unique hJ (he P)]
    rfl
  · exact Finsupp.ext fun P => (hD P (E P) (he P)).symm

-- @proof div:transform | 246 | hard
/-- Pushing across a marked birational contraction determines a unique transformed
divisor, independently of any exceptional prime on the common model. -/
theorem transformUnique (hX : IsNormal X.S) (φ : BirationalContraction π)
    (B : Divisor X) : ∃! G, TransformsTo φ B G := by
  choose E he using fun P => (φ.b.primeOver φ.normal P).exists
  let p (Q : Prime φ.Y) : Prime X :=
    ⟨φ.a.f (E Q).val, φ.noExtraction _ (by rw [he]; exact Q.property)⟩
  have hinj : Function.Injective p := by
    intro Q R h
    have e : E Q = E R := (φ.a.primeOver hX (p R)).unique (congrArg Subtype.val h) rfl
    apply Subtype.ext
    rw [← he Q, ← he R, e]
  refine ⟨B.comapDomain p hinj.injOn, fun J P Q hJ hQ => ?_, fun G hG => ?_⟩
  · change B (p Q) = B P
    rw [(φ.b.primeOver φ.normal Q).unique hQ (he Q)] at hJ
    exact congrArg B (Subtype.ext hJ)
  · exact Finsupp.ext fun Q => hG (E Q) (p Q) Q rfl (he Q)

/-- The specified field map agrees with the morphism on every local ring. -/
theorem Modification.pull_stalk (a : Modification W X) (x : W.S)
    (t : X.S.presheaf.stalk (a.f x)) :
    algebraMap (W.S.presheaf.stalk x) W.S.functionField (a.f.stalkMap x t) =
      a.pull (algebraMap (X.S.presheaf.stalk (a.f x)) X.S.functionField t) := by
  have hx : genericPoint W.S ⤳ x := (genericPoint_spec W.S).specializes trivial
  have hy : genericPoint X.S ⤳ a.f x := (genericPoint_spec X.S).specializes trivial
  have h (φ : X.S.presheaf.stalk (genericPoint X.S) ⟶ W.S.presheaf.stalk (genericPoint W.S))
      (e : W.S.fromSpecStalk (genericPoint W.S) ≫ a.f =
        Spec.map φ ≫ X.S.fromSpecStalk (genericPoint X.S)) :
      a.f.stalkMap x ≫ W.S.presheaf.stalkSpecializes hx =
        X.S.presheaf.stalkSpecializes hy ≫ φ := by
    apply Spec.map_injective
    rw [← cancel_mono (X.S.fromSpecStalk (a.f x))]
    simp only [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, e]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (h _ a.generic)) t

theorem pullRegularGerm (a : Modification W X) (hx : IsNormal X.S) (V : X.S.Opens)
    (x : W.S) (hv : a.f x ∈ V) (f : X.F) (h : ∀ P : Prime X, P.val ∈ V → 0 ≤ ord P f) :
    ∃ s : W.S.presheaf.stalk x, algebraMap (W.S.presheaf.stalk x) W.S.functionField s =
      a.pull f := by
  have : Nonempty V := ⟨⟨a.f x, hv⟩⟩
  obtain ⟨s, hs, _⟩ := regularInCodimensionOne hx V f h
  refine ⟨a.f.stalkMap x (X.S.presheaf.germ V (a.f x) hv s), ?_⟩
  rw [a.pull_stalk, X.S.algebraMap_germ_eq_germToFunctionField hv, hs]

theorem PullbackCoeff.add_smul {a : Modification W X} {P : Prime W}
    {D E : Divisor X} {x y : ℝ} (h : PullbackCoeff a D P x)
    (g : PullbackCoeff a E P y) (r : ℝ) : PullbackCoeff a (D + r • E) P (x + r * y) := by
  obtain ⟨V, m, c, f, hv, hf, hd, hd'⟩ := h
  obtain ⟨U, n, d, t, hu, ht, he, he'⟩ := g
  refine ⟨V ⊓ U, m + n, Fin.append c (fun j => r * d j), Fin.append f t,
    ⟨hv, hu⟩, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [hf, ht]
  · intro Q hQ
    rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hd Q hQ.1, he Q hQ.2,
      Fin.sum_univ_add, Finset.mul_sum]
    simp only [Fin.append_left, Fin.append_right, mul_assoc]
  · rw [hd', he', Fin.sum_univ_add, Finset.mul_sum]
    simp only [Fin.append_left, Fin.append_right, mul_assoc]

private theorem mappedOrder {r : ℕ} (c : Fin r → ℝ) (φ : ℝ →ₗ[ℚ] ℚ) (n : Fin r → ℤ)
    (hn : ∀ i, φ (c i) = n i) (f : Fin r → X.F) (hf : ∀ i, f i ≠ 0) (P : Prime X) :
    φ (∑ i, c i * (ord P (f i) : ℝ)) = (ord P (∏ i, f i ^ n i) : ℚ) := by
  unfold ord
  rw [map_sum, Scheme.ord_prod _ _ _ (fun i _ => zpow_ne_zero _ (hf i)), Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Scheme.ord_zpow, mul_comm (c i), ← zsmul_eq_mul, map_zsmul, hn, zsmul_eq_mul,
    Int.cast_mul, mul_comm]

/-- Positivity of any local expression for an effective divisor. A hypothetical
negative value yields a rational expression with the same signs, so clearing
denominators reduces to regularity in codimension one. -/
theorem PullbackCoeff.nonneg {a : Modification W X} {D : Divisor X} {E : Prime W} {d : ℝ}
    (h : PullbackCoeff a D E d) (hx : IsNormal X.S) (he : 0 ≤ D) : 0 ≤ d := by
  by_contra! hd
  obtain ⟨V, r, c, f, hv, hf, hD, hd'⟩ := h
  let S := insert (-d) (D.support.image D)
  have hs : ∀ x ∈ S, 0 < x := by
    intro x h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact neg_pos.mpr hd
    · obtain ⟨P, hp, rfl⟩ := Finset.mem_image.mp h
      exact lt_of_le_of_ne (he P) (Finsupp.mem_support_iff.mp hp).symm
  obtain ⟨φ, n, hφ, hn⟩ := integerFunctional c S hs
  let t := ∏ i, f i ^ n i
  have ht (P : Prime X) (hp : P.val ∈ V) : 0 ≤ ord P t := by
    have hpos : 0 ≤ φ (D P) := by
      by_cases hP : D P = 0
      · simp [hP]
      exact (hφ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem D
        (Finsupp.mem_support_iff.mpr hP)))).le
    rw [hD P hp, mappedOrder c φ n hn f hf P] at hpos
    exact_mod_cast hpos
  obtain ⟨s, hs⟩ := pullRegularGerm a hx V E.val hv t ht
  have ht0 : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hf i)
  have hs0 : s ≠ 0 := fun h0 => (map_ne_zero_iff a.pull a.pull.injective).mpr ht0
    (hs.symm.trans (by rw [h0, map_zero]))
  have hge := Scheme.ord_algebraMap_nonneg hs0
  rw [hs] at hge
  have hlt := hφ (-d) (Finset.mem_insert_self ..)
  rw [map_neg, neg_pos, hd', mappedOrder c φ n hn (fun i => a.pull (f i))
    (fun i => (map_ne_zero_iff _ a.pull.injective).mpr (hf i)) E] at hlt
  simp only [t, map_prod, map_zpow₀] at hge
  exact hlt.not_ge (by exact_mod_cast hge)

theorem PullbackCoeff.unique {a : Modification W X} {D : Divisor X} {E : Prime W} {x y : ℝ}
    (h : PullbackCoeff a D E x) (g : PullbackCoeff a D E y) (hx : IsNormal X.S) : x = y := by
  have hle {s t : ℝ} (hs : PullbackCoeff a D E s) (ht : PullbackCoeff a D E t) : t ≤ s := by
    have h' := (hs.add_smul ht (-1)).nonneg hx (by simp)
    simpa [← sub_eq_add_neg] using h'
  exact le_antisymm (hle g h) (hle h g)

theorem RCartier.localData {D : Divisor X} (h : RCartier D) (x : X.S) :
    ∃ (V : X.S.Opens) (r : ℕ) (c : Fin r → ℝ) (f : Fin r → X.F),
      x ∈ V ∧ (∀ i, f i ≠ 0) ∧
      ∀ P : Prime X, P.val ∈ V → D P = ∑ i, c i * (ord P (f i) : ℝ) := by
  obtain ⟨r, c, A, hA, rfl⟩ := h
  choose V f hv hf hD using fun i => hA i x
  let U : X.S.Opens := ⟨⋂ i, (V i : Set X.S), isOpen_iInter_of_finite fun i => (V i).isOpen⟩
  refine ⟨U, r, c, f, Set.mem_iInter.mpr hv, hf, fun P hp => ?_⟩
  rw [Finset.sum_apply']
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finsupp.smul_apply, smul_eq_mul, hD i P (Set.mem_iInter.mp hp i)]

-- @proof div:pull | 204 | hard
/-- Local real Cartier equations give unique coefficients at every prime above
their centre, independent of the chosen expression. -/
theorem pullbackCoeffUnique (hX : IsNormal X.S) (hw : IsNormal W.S)
    (a : Modification W X) (E : Prime W) (D : Divisor X) (h : RCartier D) :
    ∃! d, PullbackCoeff a D E d := by
  obtain ⟨V, r, c, f, hv, hf, hD⟩ := h.localData (a.f E.val)
  have hp : PullbackCoeff a D E (∑ i, c i * (ord E (a.pull (f i)) : ℝ)) :=
    ⟨V, r, c, f, hv, hf, hD, rfl⟩
  exact ⟨_, hp, fun _ h' => h'.unique hp hX⟩

theorem Modification.stalkIsoOverPrime (a : Modification W X) (hx : IsNormal X.S)
    (E : Prime W) (P : Prime X) (he : a.f E.val = P.val) : IsIso (a.f.stalkMap E.val) := by
  obtain ⟨V, hp, hi⟩ := a.isoAtPrime hx P
  let x : a.f ⁻¹ᵁ V := ⟨E.val, show a.f E.val ∈ V by rwa [he]⟩
  exact (MorphismProperty.arrow_mk_iso_iff (P := .isomorphisms _)
    (morphismRestrictStalkMap a.f V x)).mp (((isIso_iff_isIso_stalkMap _).mp hi).2 x)

/-- In a local isomorphism at a prime, both orders are normalized by the
same uniformizer. This also handles rational functions with a pole. -/
theorem Modification.ord_pull (a : Modification W X) (hx : IsNormal X.S) (hw : IsNormal W.S)
    (E : Prime W) (P : Prime X) (he : a.f E.val = P.val) (f : X.F) :
    ord E (a.pull f) = ord P f := by
  have := a.stalkIsoOverPrime hx E P he
  have := primeStalkDVR hw E
  have : IsDiscreteValuationRing (X.S.presheaf.stalk (a.f E.val)) := by
    rw [he]
    exact primeStalkDVR hx P
  by_cases hf : f = 0
  · simp [hf, ord, Scheme.ord_zero]
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible
    (X.S.presheaf.stalk (a.f E.val))
  obtain ⟨m, u, rfl⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible ht hf
  have ht' : Irreducible (a.f.stalkMap E.val t) :=
    ht.map (asIso (a.f.stalkMap E.val)).commRingCatIsoToRingEquiv
  have hu' : IsUnit (a.f.stalkMap E.val u.val) := u.isUnit.map (a.f.stalkMap E.val).hom
  unfold ord
  rw [← he, Units.smul_def, Algebra.smul_def, map_mul, map_zpow₀, ← a.pull_stalk,
    ← a.pull_stalk, Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero hu'.ne_zero)
      (zpow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero ht'.ne_zero)),
    Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero u.isUnit.ne_zero)
      (zpow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero ht.ne_zero)),
    Scheme.ord_algebraMap_eq_zero_of_isUnit hu', Scheme.ord_algebraMap_eq_zero_of_isUnit u.isUnit,
    Scheme.ord_zpow_algebraMap_irreducible ht', Scheme.ord_zpow_algebraMap_irreducible ht]

theorem PullsTo.pushesTo {a : Modification W X} {D : Divisor X} {G : Divisor W}
    (h : PullsTo a D G) (hx : IsNormal X.S) (hw : IsNormal W.S) : PushesTo a G D := by
  intro P E he
  obtain ⟨V, r, c, f, hv, _, hd, hg⟩ := h E
  rw [he] at hv
  rw [hg, hd P hv]
  exact Finset.sum_congr rfl fun i _ => by rw [a.ord_pull hx hw E P he]

theorem EquationOn.pullCoeff {D : Divisor X} {V : X.S.Opens} {f : X.F}
    (h : EquationOn D V f) (a : Modification W X) (E : Prime W) (hv : a.f E.val ∈ V) :
    PullbackCoeff a D E (ord E (a.pull f) : ℝ) :=
  ⟨V, 1, fun _ => 1, fun _ => f, hv, fun _ => h.1, fun P hp => by simp [h.2 P hp], by simp⟩

theorem Cartier.pull {D : Divisor X} (h : Cartier D) (hx : IsNormal X.S)
    (a : Modification W X) : ∃ G : Divisor W, PullsTo a D G ∧ Cartier G := by
  choose V f hv hf he using h
  have eq (x : X.S) : EquationOn D (V x) (f x) := ⟨hf x, he x⟩
  let g := fun P : Prime W => (ord P (a.pull (f (a.f P.val))) : ℝ)
  have hg (P : Prime W) : PullbackCoeff a D P (g P) := (eq _).pullCoeff a P (hv _)
  have hu (x : X.S) (P : Prime W) (hp : a.f P.val ∈ V x) :
      g P = (ord P (a.pull (f x)) : ℝ) := (hg P).unique ((eq x).pullCoeff a P hp) hx
  have := X.compact
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X.S))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hv x⟩)
  have hfin : (Function.support g).Finite := by
    apply (s.finite_toSet.biUnion (fun x _ => finiteOrderSupport (a.pull (f x)))).subset
    intro P hp
    obtain ⟨x, hx', hm⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (a.f P.val)))
    exact Set.mem_iUnion₂.mpr ⟨x, hx', fun h0 => hp ((hu x P hm).trans (by simp [h0]))⟩
  refine ⟨Finsupp.ofSupportFinite g hfin, hg, fun y => ?_⟩
  exact ⟨a.f ⁻¹ᵁ V (a.f y), a.pull (f (a.f y)), hv _, (map_ne_zero_iff _ a.pull.injective).mpr
    (hf _), hu _⟩

-- @proof div:pullLinear | 248 | standard
/-- Pullback on normal models commutes with real linear combinations. -/
theorem pullbackLinear (a : Modification W X) (D E : Divisor X) (D' E' : Divisor W)
    (h : PullsTo a D D') (g : PullsTo a E E') (r : ℝ) :
    PullsTo a (D + r • E) (D' + r • E') := by
  intro P
  exact (h P).add_smul (g P) r

-- @proof div:pullExists | 204 | hard
/-- The coefficients of a real Cartier pullback assemble into a real Cartier
divisor whose pushforward recovers the original divisor. -/
theorem pullbackExists (hX : IsNormal X.S) (hw : IsNormal W.S)
    (a : Modification W X) (D : Divisor X) (h : RCartier D) :
    ∃ G, PullsTo a D G ∧ RCartier G ∧ PushesTo a G D := by
  obtain ⟨r, c, A, ha, rfl⟩ := h
  choose B hb hc using fun i => (ha i).pull hX a
  have pull (s : Finset (Fin r)) :
      PullsTo a (∑ i ∈ s, c i • A i) (∑ i ∈ s, c i • B i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact fun P => ⟨⊤, 0, Fin.elim0, Fin.elim0, trivial, fun i => Fin.elim0 i,
        fun _ _ => by simp, by simp⟩
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm, add_comm (c i • B i)]
      exact pullbackLinear a _ _ _ _ ih (hb i) (c i)
  exact ⟨_, pull Finset.univ, ⟨r, c, B, hc, rfl⟩, (pull Finset.univ).pushesTo hX hw⟩

theorem Modification.pull_comp (a : Modification W X) (b : Modification Y W)
    (c : Modification Y X) (hab : b.f ≫ a.f = c.f) (t : X.F) : b.pull (a.pull t) = c.pull t := by
  let f : X.S.functionField ⟶ W.S.functionField := CommRingCat.ofHom a.pull.toRingHom
  let g : W.S.functionField ⟶ Y.S.functionField := CommRingCat.ofHom b.pull.toRingHom
  let h : X.S.functionField ⟶ Y.S.functionField := CommRingCat.ofHom c.pull.toRingHom
  have e : f ≫ g = h := by
    apply Spec.map_injective
    rw [← cancel_mono (X.S.fromSpecStalk (genericPoint X.S)), Spec.map_comp, Category.assoc]
    exact (congrArg (Spec.map g ≫ ·) a.generic.symm).trans (by
      rw [← Category.assoc]
      exact (congrArg (· ≫ a.f) b.generic.symm).trans (by rw [Category.assoc, hab]; exact c.generic))
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) t

theorem pullCoeffComposite {a : Modification W X} {b : Modification Y W}
    {c : Modification Y X} (hab : b.f ≫ a.f = c.f) (hx : IsNormal X.S) (hw : IsNormal W.S)
    {D : Divisor X} {G : Divisor W} (h : RCartier D) (ha : PullsTo a D G)
    (E : Prime Y) (d : ℝ) : PullbackCoeff b G E d ↔ PullbackCoeff c D E d := by
  obtain ⟨V, r, u, f, hv, hf, hd⟩ := h.localData (c.f E.val)
  let t := ∑ i, u i * (ord E (c.pull (f i)) : ℝ)
  have hc : PullbackCoeff c D E t := ⟨V, r, u, f, hv, hf, hd, rfl⟩
  have hb : PullbackCoeff b G E t := by
    refine ⟨a.f ⁻¹ᵁ V, r, u, fun i => a.pull (f i), ?_, fun i =>
      (map_ne_zero_iff _ a.pull.injective).mpr (hf i), ?_, ?_⟩
    · change (b.f ≫ a.f) E.val ∈ V
      rwa [hab]
    · intro Q hQ
      exact (ha Q).unique ⟨V, r, u, f, hQ, hf, hd, rfl⟩ hx
    · simp only [t, a.pull_comp b c hab]
  exact ⟨fun h' => (h'.unique hb hw).symm ▸ hc, fun h' => (h'.unique hc hx).symm ▸ hb⟩

theorem PullsTo.compose {a : Modification W X} {b : Modification Y W}
    {c : Modification Y X} (hab : b.f ≫ a.f = c.f) (hx : IsNormal X.S) (hw : IsNormal W.S)
    {D : Divisor X} {G : Divisor W} {H : Divisor Y} (ha : PullsTo a D G) (hb : PullsTo b G H)
    (hc : RCartier D) : PullsTo c D H := by
  exact fun E => (pullCoeffComposite hab hx hw hc ha E _).mp (hb E)

-- @proof div:pullComp | 506 | standard
/-- Pullbacks of a real Cartier divisor through a tower agree with pullback
through the composite. -/
theorem pullbackComposite (a : Modification W X) (b : Modification Y W)
    (c : Modification Y X) (hab : b.f ≫ a.f = c.f) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (hy : IsNormal Y.S) (D : Divisor X) (G : Divisor W)
    (H : Divisor Y) (hc : RCartier D) (ha : PullsTo a D G) (hb : PullsTo b G H) :
    PullsTo c D H := by
  exact PullsTo.compose hab hx hw ha hb hc

-- @proof div:positive | 313 | hard
/-- Effective real Cartier divisors pull back effectively under modifications of
normal varieties, also when individual supporting primes are not Cartier. -/
theorem effectivePullback (a : Modification W X) (hx : IsNormal X.S) (hw : IsNormal W.S)
    (D : Divisor X) (G : Divisor W) (hd : RCartier D) (he : 0 ≤ D) (h : PullsTo a D G) :
    0 ≤ G := by
  exact fun P => (h P).nonneg hx he

-- @proof div:qfactorial | 239 | standard
/-- On a Q-factorial variety every real Weil divisor is real Cartier. -/
theorem realCartierOfFactorial (h : QFactorial X) (D : Divisor X) : RCartier D := by
  have hQ (P : Prime X) : QCartier P.divisor := by
    apply h
    intro Q
    by_cases e : P = Q
    · exact ⟨1, by simp [Prime.divisor, e]⟩
    · exact ⟨0, by simp [Prime.divisor, e]⟩
  choose m hm hmC using hQ
  let e := (Fintype.equivFin ↥D.support).symm
  let P := fun i => (e i).val
  refine ⟨_, fun i => D (P i) / m (P i), fun i => m (P i) • (P i).divisor,
    fun i => hmC (P i), ?_⟩
  calc
    D = ∑ Q ∈ D.support, Finsupp.single Q (D Q) := D.sum_single.symm
    _ = ∑ Q : D.support, Finsupp.single Q.val (D Q.val) :=
      (Finset.sum_finset_coe _ _).symm
    _ = _ := by
      symm
      refine Fintype.sum_equiv e _ _ fun i => ?_
      have hne : (m (P i) : ℝ) ≠ 0 := by exact_mod_cast (hm (P i)).ne'
      dsimp only
      rw [← Nat.cast_smul_eq_nsmul ℝ (m (P i)) (P i).divisor, smul_smul, div_mul_cancel₀ _ hne]
      simp [Prime.divisor, Finsupp.smul_single, P]

section
attribute [local instance] Variety.scalars

/-- The minimum is attained at every prime. For almost every prime the
chart bound and one fixed rational determinant have order zero. -/
theorem canonicalFromFrame [PerfectField k] (hn : IsNormal X.S)
    {n : ℕ} (hdim : topologicalKrullDim X.S = n)
    (ω : ⋀[X.F]^n (KaehlerDifferential k X.F)) (hω : ω ≠ 0) :
    ∃ K : Divisor X, ∀ P : Prime X, ∃ m : ℤ, K P = (m : ℝ) ∧
      IsLeast (frameOrders P ω) (-m) := by
  have hchart (x : X.S) : ∃ (V : X.S.Opens) (b : X.F), x ∈ V ∧
      ∀ P : Prime X, P.val ∈ V → ∀ z ∈ frameOrders P ω, -ord P b ≤ z := by
    obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    have : Nonempty V := ⟨⟨x, hx⟩⟩
    obtain ⟨b,hb⟩ := frameOrders_chart hdim ω hω V hV
    exact ⟨V,b,hx,hb⟩
  choose V b hv hb using hchart
  have hleast (P : Prime X) : ∃ m, IsLeast (frameOrders P ω) m := by
    obtain ⟨m, hm, hm'⟩ := Int.exists_least_of_bdd (P := fun z => z ∈ frameOrders P ω)
      ⟨_, hb _ P (hv _)⟩ (frameOrders_nonempty hdim ω hω P)
    exact ⟨m, hm, fun _ h => hm' _ h⟩
  choose m hm using hleast
  obtain ⟨t,ht⟩ := exists_nonzero_wedge (fun x : X.F => x)
    (KaehlerDifferential.span_range_derivation k X.F) (X.topLine n hdim)
  obtain ⟨f,hf⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hdim) hω
    (exteriorPower.ιMulti X.F n fun i => KaehlerDifferential.D k X.F (t i))
  have hf0 : f ≠ 0 := fun e => ht (by rw [← hf, e, zero_smul])
  have := X.compact
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X.S))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hv x⟩)
  let d := fun P : Prime X => ((-m P : ℤ) : ℝ)
  have hfin : (Function.support d).Finite := by
    apply ((s.finite_toSet.biUnion fun x _ => finiteOrderSupport (b x)).union
      ((finiteOrderSupport f).union (Set.finite_iUnion fun i => finiteOrderSupport (t i)))).subset
    intro P hp
    by_contra he
    obtain ⟨x,hx,hx'⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ P.val))
    have he₁ : ord P (b x) = 0 := by
      by_contra h
      exact he (.inl (Set.mem_iUnion₂.mpr ⟨x, hx, h⟩))
    have he₂ : ord P f = 0 := by
      by_contra h
      exact he (.inr (.inl h))
    have hreg (i : Fin n) : t i ∈
        Set.range (algebraMap (X.S.presheaf.stalk P.val) X.S.functionField) := by
      have := primeStalkDVR hn P
      apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := P.val) (t i)).mpr
      exact le_of_eq (Eq.symm (by
        by_contra h
        exact he (.inr (.inr (Set.mem_iUnion.mpr ⟨i,h⟩)))))
    have hl := hb x P hx' _ (hm P).1
    have hu := (hm P).2 (show ord P f ∈ frameOrders P ω from ⟨t,f,hreg,hf0,hf.symm,rfl⟩)
    rw [he₁, neg_zero] at hl
    rw [he₂] at hu
    exact hp (by simp [d, le_antisymm hu hl])
  refine ⟨Finsupp.ofSupportFinite d hfin, fun P => ⟨-m P, rfl, ?_⟩⟩
  rw [neg_neg]
  exact hm P

-- @proof div:canonical | 201 | hard
/-- A normal variety over a perfect field has a canonical divisor in the
differential convention of the target statement. -/
theorem canonicalExists [PerfectField k] (X : Variety k) (hn : IsNormal X.S) :
    ∃ K : Divisor X, IsCanonical K := by
  obtain ⟨_, hd⟩ := X.differentialDimension
  let n := Module.finrank X.F (KaehlerDifferential k X.F)
  obtain ⟨t, ht⟩ := exists_nonzero_wedge (fun x : X.F => x)
    (KaehlerDifferential.span_range_derivation k X.F) (X.topLine n hd)
  obtain ⟨K, hK⟩ := canonicalFromFrame hn hd _ ht
  exact ⟨K, n, hd, _, ht, hK⟩
end

section
local instance fieldScalars (X : Variety k) : Algebra k X.F := X.scalars

theorem Modification.pull_constants (a : Modification W X) (c : k) :
    a.pull (algebraMap k X.F c) = algebraMap k W.F c := by
  let t := (Scheme.ΓSpecIso (CommRingCat.of k)).inv c
  obtain ⟨x⟩ := (inferInstance : Nonempty W.S)
  change a.pull (X.S.germToFunctionField ⊤ (X.toSpec.appTop t)) =
    W.S.germToFunctionField ⊤ (W.toSpec.appTop t)
  rw [← X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top (a.f x)),
    ← a.pull_stalk, a.f.germ_stalkMap_apply]
  change algebraMap (W.S.presheaf.stalk x) W.S.functionField
    (W.S.presheaf.germ ⊤ x (Opens.mem_top _) ((a.f ≫ X.toSpec).appTop t)) = _
  rw [a.projective.2, W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x)]

theorem Modification.pull_regular_iff (a : Modification W X) (hx : IsNormal X.S)
    (E : Prime W) (P : Prime X) (he : a.f E.val = P.val) (f : X.F) :
    a.pull f ∈ Set.range (algebraMap (W.S.presheaf.stalk E.val) W.S.functionField) ↔
      f ∈ Set.range (algebraMap (X.S.presheaf.stalk P.val) X.S.functionField) := by
  have := a.stalkIsoOverPrime hx E P he
  rw [← he]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨s, rfl⟩ := (asIso (a.f.stalkMap E.val)).commRingCatIsoToRingEquiv.surjective t
    exact ⟨s, a.pull.injective ((a.pull_stalk E.val s).symm.trans ht)⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, a.pull_stalk E.val s⟩

theorem Modification.liftFrame [PerfectField k] (a : Modification W X)
    (hx : IsNormal X.S) (hw : IsNormal W.S)
    {n : ℕ} (hn : topologicalKrullDim X.S = n)
    (ω : ⋀[X.F]^n (KaehlerDifferential k X.F)) (hω : ω ≠ 0) :
    topologicalKrullDim W.S = n ∧
      ∃ ν : ⋀[W.F]^n (KaehlerDifferential k W.F), ν ≠ 0 ∧
        (∀ s : Fin n → X.F, ∀ f : X.F,
          exteriorPower.ιMulti X.F n (fun i => KaehlerDifferential.D k X.F (s i)) = f • ω →
          exteriorPower.ιMulti W.F n (fun i => KaehlerDifferential.D k W.F (a.pull (s i))) =
            a.pull f • ν) ∧
        ∀ (E : Prime W) (P : Prime X), a.f E.val = P.val →
          frameOrders E ν = frameOrders P ω := by
  let e : X.F ≃ₐ[k] W.F := AlgEquiv.ofCommutes a.pull a.pull_constants
  have hn' : topologicalKrullDim W.S = n := by
    rw [W.genericDimension.2, ← e.trdeg_eq, ← X.genericDimension.2, hn]
  obtain ⟨g, hsmul, hd⟩ := exterior_transport e n
  have hnz : g ω ≠ 0 := by
    obtain ⟨s, hs⟩ := exists_nonzero_wedge (fun x : W.F => x)
      (KaehlerDifferential.span_range_derivation k W.F) (W.topLine n hn')
    obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn) hω
      (exteriorPower.ιMulti X.F n fun i => KaehlerDifferential.D k X.F (e.symm (s i)))
    have he := hd fun i => e.symm (s i)
    simp only [← hr, hsmul, AlgEquiv.apply_symm_apply] at he
    intro h
    exact hs (by simpa [h] using he.symm)
  have hinj : Function.Injective g := by
    intro x y h
    obtain ⟨r, rfl⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn) hω x
    obtain ⟨s, rfl⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn) hω y
    rw [hsmul, hsmul] at h
    rw [e.injective ((smul_left_injective W.F hnz) h)]
  refine ⟨hn', g ω, hnz, ?_, fun E P he => ?_⟩
  · intro s f he
    exact (hd s).symm.trans ((congrArg g he).trans (hsmul f ω))
  ext z
  constructor
  · rintro ⟨s, r, hs, hr, hv, rfl⟩
    refine ⟨fun i => e.symm (s i), e.symm r, fun i => ?_,
      (map_ne_zero_iff _ e.symm.injective).mpr hr, hinj ?_, ?_⟩
    · apply (a.pull_regular_iff hx E P he _).mp
      change e (e.symm (s i)) ∈ _
      rw [e.apply_symm_apply]
      exact hs i
    · rw [hd, hsmul]
      simpa only [AlgEquiv.apply_symm_apply] using hv
    · rw [← a.ord_pull hx hw E P he]
      change ord E r = ord E (e (e.symm r))
      rw [e.apply_symm_apply]
  · rintro ⟨s, r, hs, hr, hv, rfl⟩
    exact ⟨fun i => e (s i), e r, fun i => (a.pull_regular_iff hx E P he _).mpr (hs i),
      (map_ne_zero_iff _ e.injective).mpr hr, by rw [← hd, hv, hsmul],
      (a.ord_pull hx hw E P he r).symm⟩

-- @proof div:canonicalLift | 201 | hard
/-- A chosen rational canonical frame determines a compatible canonical divisor
on each higher normal model. -/
theorem canonicalLift [PerfectField k] (a : Modification W X)
    (hn : IsNormal X.S) (hw : IsNormal W.S) (K : Divisor X) (hk : IsCanonical K) :
    ∃! L, IsCanonical L ∧ PushesTo a L K := by
  obtain ⟨n, hdim, ω, hω, hK⟩ := hk
  obtain ⟨hdim', ν, hν, _, hcomp⟩ := a.liftFrame hn hw hdim ω hω
  obtain ⟨A, hA⟩ := canonicalFromFrame hw hdim' ν hν
  have hL : IsCanonical A := ⟨n, hdim', ν, hν, hA⟩
  have hpush : PushesTo a A K := by
    intro P E he
    obtain ⟨m, hm, hs⟩ := hA E
    obtain ⟨r, hr, ht⟩ := hK P
    rw [hcomp E P he] at hs
    rw [hm, hr, neg_inj.mp (hs.unique ht)]
  refine ⟨A, ⟨hL, hpush⟩, ?_⟩
  rintro M ⟨hM, hp⟩
  obtain ⟨s, hs, hs'⟩ := canonicalRatio M A hM hL
  obtain ⟨t, rfl⟩ := a.pull.surjective s
  have heq : EquationOn (0 : Divisor X) ⊤ t := by
    refine ⟨(map_ne_zero_iff _ a.pull.injective).mp hs, fun P _ => ?_⟩
    obtain ⟨E, he, _⟩ := a.primeOver hn P
    rw [← a.ord_pull hn hw E P he, ← hs' E, Finsupp.sub_apply, hp P E he, hpush P E he,
      sub_self, Finsupp.zero_apply]
  have h1 : EquationOn (0 : Divisor X) ⊤ 1 :=
    ⟨one_ne_zero, fun _ _ => by simp [ord, Scheme.ord_one]⟩
  refine sub_eq_zero.mp (Finsupp.ext fun E => ?_)
  rw [hs' E, (heq.pullCoeff a E trivial).unique (h1.pullCoeff a E trivial) hn]
  simp [ord, Scheme.ord_one]

end

-- @proof div:frame | 212 | standard
/-- Two canonical divisors on a normal variety over a perfect field differ by
the divisor of a rational function. -/
theorem canonicalFrames [PerfectField k] (hx : IsNormal X.S) (K L : Divisor X)
    (hk : IsCanonical K) (hl : IsCanonical L) : LinEq K L := by
  exact canonicalRatio K L hk hl

def Modification.identity (X : Variety k) : Modification X X where
  f := 𝟙 X.S
  projective := ⟨⟨0, (projectiveSpaceOver.zeroIsoBase X.S).inv, inferInstance,
    projectiveSpaceOver.zeroIsoBase_inv_comp_over X.S⟩, Category.id_comp _⟩
  pull := RingEquiv.refl _
  generic := by
    change _ ≫ 𝟙 _ = Spec.map (𝟙 X.S.functionField) ≫ _
    simp

theorem identityCoeff (D : Divisor X) (P : Prime X) {d : ℝ}
    (h : PullbackCoeff (Modification.identity X) D P d) : d = D P := by
  obtain ⟨V, r, c, f, hv, _, hd, hd'⟩ := h
  exact hd'.trans (hd P hv).symm

-- @proof div:unit | 503 | standard
/-- An effective klt pair has all boundary coefficients strictly below one. -/
theorem kltBelowOne [IsAlgClosed k] (K B : Divisor X) (h : KltPair K B) (P : Prime X) :
    B P < 1 := by
  obtain ⟨L, _, hl, he⟩ := h.2.2 X h.1.1 (Modification.identity X)
  obtain ⟨d, hd, hlt⟩ := he P
  rw [identityCoeff _ _ hd, Finsupp.add_apply, hl P P rfl, add_comm 1] at hlt
  exact (add_lt_add_iff_left _).mp hlt

theorem PushesTo.compose {a : Modification W X} {b : Modification Y W}
    {c : Modification Y X} (hab : b.f ≫ a.f = c.f) (hx : IsNormal X.S) (hw : IsNormal W.S)
    {D : Divisor X} {G : Divisor W} {H : Divisor Y} (ha : PushesTo a G D)
    (hb : PushesTo b H G) : PushesTo c H D := by
  intro P E he
  obtain ⟨Q, hq, _⟩ := a.primeOver hx P
  obtain ⟨J, hj, _⟩ := b.primeOver hw Q
  have he' : c.f J.val = P.val := by rw [← hab, Scheme.Hom.comp_apply, hj, hq]
  rw [(c.primeOver hx P).unique he he', hb Q J hj, ha P Q hq]

-- @proof div:crepant | 505 | hard
/-- Log discrepancies are unchanged after replacing a pair by its crepant
transform on a higher normal model. -/
theorem crepantDiscrepancy [IsAlgClosed k] (a : Modification W X) (b : Modification Y W)
    (c : Modification Y X) (hab : b.f ≫ a.f = c.f) (hy : IsNormal Y.S)
    (K B : Divisor X) (L G : Divisor W) (h : SubPair K B) (g : SubPair L G)
    (hk : PushesTo a L K) (hp : PullsTo a (K+B) (L+G)) (E : Prime Y) (d : ℝ) :
    LogDiscrepancy b L G E d ↔ LogDiscrepancy c K B E d := by
  have he := pullCoeffComposite hab h.1 g.1 h.2.2 hp E
  constructor
  · rintro ⟨M, hm, hmb, hc⟩
    exact ⟨M, hm, PushesTo.compose hab h.1 g.1 hk hmb, (he _).mp hc⟩
  · rintro ⟨M, hm, hmc, hc⟩
    obtain ⟨N, ⟨hn, hnb⟩, _⟩ := canonicalLift b g.1 hy L g.2.1
    have heq : M = N := (canonicalLift c h.1 hy K h.2.1).unique ⟨hm, hmc⟩
      ⟨hn, PushesTo.compose hab h.1 g.1 hk hnb⟩
    exact ⟨M, hm, heq.symm ▸ hnb, (he _).mpr hc⟩

theorem SubLC.bound {K B : Divisor X} (h : SubLC K B) (P : Prime X) : B P ≤ 1 := by
  obtain ⟨d, ⟨M, _, hm, hc⟩, hd⟩ := h.2 X h.1.1 (Modification.identity X) P
  have he := identityCoeff _ _ hc
  rw [hm P P rfl, Finsupp.add_apply, add_comm 1, add_sub_assoc] at he
  exact (add_left_cancel he).symm.le.trans (sub_le_self _ hd)

theorem Klt.bound [IsAlgClosed k] {K B : Divisor X} (h : SubPair K B)
    (hk : Klt K B) (a : Modification W X) (hw : IsNormal W.S) (L G : Divisor W)
    (hl : IsCanonical L) (hp : PushesTo a L K) (hg : PullsTo a (K+B) (L+G)) (P : Prime W) :
    G P < 1 := by
  obtain ⟨M, hm, hmp, hM⟩ := hk W hw a
  obtain ⟨d, hd, hlt⟩ := hM P
  have e : M = L := (canonicalLift a h.1 hw K h.2.1).unique ⟨hm, hmp⟩ ⟨hl, hp⟩
  rw [e, hd.unique (hg P) h.1, Finsupp.add_apply, add_comm 1] at hlt
  exact (add_lt_add_iff_left _).mp hlt

theorem Klt.descends [PerfectField k] {K B : Divisor X} (h : SubPair K B)
    (a : Modification W X) (hw : IsNormal W.S) {L G : Divisor W}
    (hk : PushesTo a L K) (hg : PullsTo a (K+B) (L+G)) (h' : Klt L G) : Klt K B := by
  intro Y hy b
  obtain ⟨M, ⟨hM,hp⟩, _⟩ := canonicalLift b h.1 hy K h.2.1
  obtain ⟨H, hH, hcart, _⟩ := pullbackExists h.1 hy b (K+B) h.2.2
  obtain ⟨T,c,d,ht,hcd⟩ := commonModel h.1 a b
  let g := Resolution.compose a c
  have hcg : c.f ≫ a.f = g.f := rfl
  have hdg : d.f ≫ b.f = g.f := hcd.symm
  obtain ⟨N,hN,hNc,hval⟩ := h' T ht c
  obtain ⟨P, ⟨hP,hPd⟩, _⟩ := canonicalLift d hy ht M hM
  have hEq : N = P := (canonicalLift g h.1 ht K h.2.1).unique
    ⟨hN, PushesTo.compose hcg h.1 hw hk hNc⟩ ⟨hP, PushesTo.compose hdg h.1 hy hp hPd⟩
  obtain ⟨J,hJ,_,hpush⟩ := pullbackExists hy ht d H hcart
  refine ⟨M,hM,hp,fun E => ⟨H E, hH E, ?_⟩⟩
  obtain ⟨F,hF,_⟩ := d.primeOver hy E
  obtain ⟨r,hr,hr'⟩ := hval F
  have he : r = J F := ((pullCoeffComposite hcg h.1 hw h.2.2 hg F r).mp hr).unique
    ((pullCoeffComposite hdg h.1 hy h.2.2 hH F _).mp (hJ F)) h.1
  rwa [he, hpush E F hF, hEq, hPd E F hF] at hr'

theorem Modification.pull_germ (a : Modification W X) (E : Prime W)
    {x : X.S} (hx : a.f E.val ⤳ x) (t : X.S.presheaf.stalk x) :
    a.pull (Graphs.germ X x t) ∈
      Set.range (algebraMap (W.S.presheaf.stalk E.val) W.S.functionField) := by
  obtain ⟨V,hv,r,rfl⟩ := X.S.presheaf.exists_germ_eq t
  have : Nonempty V := ⟨⟨x,hv⟩⟩
  let u := X.S.presheaf.germ V (a.f E.val) (hx.mem_open V.isOpen hv) r
  refine ⟨a.f.stalkMap E.val u, ?_⟩
  rw [a.pull_stalk, Graphs.germ, X.S.algebraMap_germ_eq_germToFunctionField hv]
  exact congrArg a.pull (X.S.algebraMap_germ_eq_germToFunctionField (hx.mem_open V.isOpen hv) r)

theorem Modification.pull_germ_nonneg (a : Modification W X) (E : Prime W)
    {x : X.S} (hx : a.f E.val ⤳ x) (t : X.S.presheaf.stalk x) :
    0 ≤ (ord E (a.pull (Graphs.germ X x t)) : ℝ) := by
  obtain ⟨u,hu⟩ := a.pull_germ E hx t
  rw [← hu, ord]
  by_cases h : u = 0
  · simp [h, Scheme.ord_zero]
  exact_mod_cast Scheme.ord_algebraMap_nonneg h

theorem PullbackCoeff.of_finite {D : Divisor X} (a : Modification W X) (E : Prime W)
    {ι : Type*} [Fintype ι] (V : X.S.Opens) (hx : a.f E.val ∈ V)
    (c : ι → ℝ) (f : ι → X.F) (hf : ∀ i, f i ≠ 0)
    (he : ∀ P : Prime X, P.val ∈ V → D P = ∑ i, c i * (ord P (f i) : ℝ)) :
    PullbackCoeff a D E (∑ i, c i * (ord E (a.pull (f i)) : ℝ)) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨V,_,c ∘ e,f ∘ e,hx,fun i => hf _,?_,?_⟩
  · intro P hP
    exact (he P hP).trans (Equiv.sum_comp e (fun i => c i * (ord P (f i) : ℝ))).symm
  · exact (Equiv.sum_comp e (fun i => c i * (ord E (a.pull (f i)) : ℝ))).symm

namespace Session3
abbrev Through (S : Divisor X) (x : X.S) := {P : Prime X // S P ≠ 0 ∧ x ∈ P.locus}

theorem crossingCoefficient (a : Modification W X) (E : Prime W)
    (S : Divisor X) {x : X.S} (he : a.f E.val = x) (hs : SNCAt S x)
    (hb : ∀ P, S P ≤ 1) :
    ∃ (n : ℕ) (t : Fin n → X.S.presheaf.stalk x) (b : ℝ),
      ringKrullDim (X.S.presheaf.stalk x) = n ∧
      Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _ ∧
      PullbackCoeff a S E b ∧ b ≤ (∑ i, (ord E (a.pull (Graphs.germ X x (t i))) : ℝ)) ∧
      ((∀ P, S P < 1) → 0 < b → b < ∑ i, (ord E (a.pull (Graphs.germ X x (t i))) : ℝ)) := by
  obtain ⟨_,n,t,hd,ht,j,hj,heq⟩ := hs
  letI : Fintype (Through S x) :=
    (S.support.finite_toSet.subset
      (show {P : Prime X | S P ≠ 0 ∧ x ∈ P.locus} ⊆ (S.support : Set (Prime X)) from
        fun P hP => Finsupp.mem_support_iff.mpr hP.1)).fintype
  let f (i : Fin n) := Graphs.germ X x (t i)
  let v (i : Fin n) := (ord E (a.pull (f i)) : ℝ)
  let b := ∑ P : Through S x, S P.val * v (j P)
  have hge (i) : 0 ≤ v i := a.pull_germ_nonneg E (specializes_of_eq he) _
  have hub : ∑ P : Through S x, v (j P) ≤ ∑ i, v i := by
    rw [← Finset.sum_image hj.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hge i)
  have hle (P : Through S x) : S P.val * v (j P) ≤ v (j P) :=
    mul_le_of_le_one_left (hge _) (hb _)
  refine ⟨n,t,b,hd,ht,?_,(Finset.sum_le_sum (fun P _ => hle P)).trans hub,?_⟩
  · choose V hx hv' using heq
    let s := S.support.filter (fun P => x ∉ P.locus)
    let U : X.S.Opens := ⟨(⋂ P : Through S x, (V P : Set X.S)) ∩ (⋂ P ∈ s, P.locusᶜ),
      (isOpen_iInter_of_finite (fun P => (V P).isOpen)).inter
        (isOpen_biInter_finset fun P _ => isClosed_closure.isOpen_compl)⟩
    have hU : x ∈ U := ⟨Set.mem_iInter.mpr hx,
      Set.mem_iInter₂.mpr (fun _ hP => (Finset.mem_filter.mp hP).2)⟩
    apply PullbackCoeff.of_finite a E U (he.symm ▸ hU) (fun P : Through S x => S P.val)
      (fun P => f (j P)) (fun P => (hv' P).1)
    intro Q hQ
    have hterm (P : Through S x) : (ord Q (f (j P)) : ℝ) = P.val.divisor Q :=
      ((hv' P).2 Q (Set.mem_iInter.mp hQ.1 P)).symm
    simp only [hterm]
    by_cases h0 : S Q = 0
    · rw [h0]
      exact (Finset.sum_eq_zero fun P _ => by
        have hn : P.val ≠ Q := fun h => P.property.1 (h.symm ▸ h0)
        simp [Prime.divisor,hn]).symm
    have hqx : x ∈ Q.locus := by
      by_contra hq'
      have hm : Q ∈ s := Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h0,hq'⟩
      exact Set.mem_iInter₂.mp hQ.2 Q hm (subset_closure (Set.mem_singleton _))
    let q : Through S x := ⟨Q,h0,hqx⟩
    rw [Finset.sum_eq_single q]
    · simp [q,Prime.divisor]
    · intro P _ hp
      have hne : P.val ≠ Q := fun h => hp (Subtype.ext h)
      simp [Prime.divisor,hne]
    · simp
  · intro hlt hpos
    have hex : ∃ P : Through S x, 0 < v (j P) := by
      by_contra! hnone
      exact hpos.not_ge (Finset.sum_nonpos fun P _ => (hle P).trans (hnone P))
    obtain ⟨P,hP⟩ := hex
    exact lt_of_lt_of_le (Finset.sum_lt_sum (fun Q _ => hle Q)
      ⟨P, Finset.mem_univ P, mul_lt_of_lt_one_left hP (hlt _)⟩) hub
end Session3

section
attribute [local instance] Variety.scalars

theorem localParameterEstimates [IsAlgClosed k] (hX : Graphs.Regular X)
    (hW : IsNormal W.S) (a : Modification W X)
    (K : Divisor X) (L : Divisor W) (hK : IsCanonical K) (hL : IsCanonical L)
    (hk : PushesTo a L K) (E : Prime W) (d : ℝ) (hd : PullbackCoeff a K E d)
    (x : X.S) (hx : a.f E.val ⤳ x)
    (n : ℕ) (t : Fin n → X.S.presheaf.stalk x)
    (hdim : ringKrullDim (X.S.presheaf.stalk x) = n)
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _) :
    d ≤ L E ∧ (∑ i, (ord E (a.pull (Graphs.germ X x (t i))) : ℝ)) ≤ 1 + L E - d := by
  have hn := hX.normal
  have hu := canonicalLift a hn hW K hK
  obtain ⟨r,hr,ω,hω,hmin⟩ := hK
  obtain ⟨hr',ν,hν,hform,hcomp⟩ := a.liftFrame hn hW hr ω hω
  obtain ⟨A,hA⟩ := canonicalFromFrame hW hr' ν hν
  have hpush : PushesTo a A K := by
    intro P F he
    obtain ⟨m,hm,hs⟩ := hA F
    obtain ⟨z,hz,hz'⟩ := hmin P
    rw [hcomp F P he] at hs
    rw [hm,hz,neg_inj.mp (hs.unique hz')]
  have HA : A = L := hu.unique ⟨⟨r,hr',ν,hν,hA⟩,hpush⟩ ⟨hL,hk⟩
  subst A
  obtain ⟨m,hm,hM⟩ := hA E
  let R := X.S.presheaf.stalk x
  let := X.stalkScalars x
  have : IsScalarTower k R X.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _).symm
  obtain ⟨s,j,hj,hs⟩ := X.parameters x hr t hdim ht
  let g (i : Fin r) := Graphs.germ X x (s i)
  let w := exteriorPower.ιMulti X.F r (fun i => KaehlerDifferential.D k X.F (g i))
  obtain ⟨f,hf⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine r hr) hω w
  have hf0 : f ≠ 0 := by
    intro he
    have hw : w ≠ 0 := generator_nonzero s hs (X.topLine r hr)
    exact hw (by rw [← hf,he,zero_smul])
  obtain ⟨V,hv,heq⟩ := canonicalParameterEquation hn x s hs ω hω hmin hf0 hf.symm
  have he : d = -(ord E (a.pull f) : ℝ) := by
    rw [hd.unique (heq.pullCoeff a E (hx.mem_open V.isOpen hv)) hn,
      map_inv₀,ord,Scheme.ord_inv,Int.cast_neg]
    rfl
  have hf' := hform g f hf.symm
  have hp : a.pull f ≠ 0 := (map_ne_zero_iff _ a.pull.injective).mpr hf0
  have : IsDiscreteValuationRing (W.S.presheaf.stalk E.val) := primeStalkDVR hW E
  have hreg : -m ≤ ord E (a.pull f) :=
    hM.2 ⟨_,a.pull f,fun i => a.pull_germ E hx (s i),hp,hf',rfl⟩
  let val (i : Fin r) := (ord E (a.pull (g i)) : ℝ)
  have htot : (∑ i, val i) ≤ 1 + (ord E (a.pull f) : ℝ) - (- (m : ℝ)) := by
    unfold val
    exact_mod_cast determinant_order_bound hr' E ν hν (-m) hM
      (fun i => a.pull (g i)) _ hp hf'
  rw [he,hm]
  constructor
  · have hreg' : -(m : ℝ) ≤ (ord E (a.pull f) : ℝ) := by exact_mod_cast hreg
    linarith
  calc
    _ = ∑ i, val (j i) := Finset.sum_congr rfl fun i _ => by simp only [val,g,hj]
    _ = ∑ i ∈ Finset.univ.image j, val i := (Finset.sum_image j.injective.injOn).symm
    _ ≤ ∑ i, val i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        a.pull_germ_nonneg E hx (s i)
    _ ≤ _ := by linarith

theorem localParameterBound [IsAlgClosed k] (hX : Graphs.Regular X)
    (hW : IsNormal W.S) (a : Modification W X)
    (K : Divisor X) (L : Divisor W) (hK : IsCanonical K) (hL : IsCanonical L)
    (hk : PushesTo a L K) (E : Prime W) (d : ℝ) (hd : PullbackCoeff a K E d)
    (x : X.S) (hx : a.f E.val ⤳ x)
    (n : ℕ) (t : Fin n → X.S.presheaf.stalk x)
    (hdim : ringKrullDim (X.S.presheaf.stalk x) = n)
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _) :
    (∑ i, (ord E (a.pull (Graphs.germ X x (t i))) : ℝ)) ≤ 1 + L E - d :=
  (localParameterEstimates hX hW a K L hK hL hk E d hd x hx n t hdim ht).2

theorem crossingBound [IsAlgClosed k] (K B : Divisor X) (h : SubPair K B)
    (hs : ∀ x, SNCAt B x) (hb : ∀ P, B P ≤ 1)
    (a : Modification W X) (hw : IsNormal W.S) (L : Divisor W)
    (hl : IsCanonical L) (hk : PushesTo a L K) (E : Prime W) :
    ∃ d : ℝ, PullbackCoeff a (K+B) E d ∧ d ≤ 1 + L E ∧
      ((∀ P, B P < 1) → d < 1 + L E) := by
  have hx : Graphs.Regular X := fun x => (hs x).1
  obtain ⟨H,hH,_,_⟩ := pullbackExists h.1 hw a K (hx.realCartier K)
  obtain ⟨n,t,b,hd,ht,hb',hle,hlt⟩ := Session3.crossingCoefficient a E B rfl (hs _) hb
  obtain ⟨hreg,hord⟩ := localParameterEstimates hx hw a K L h.2.1 hl hk E (H E) (hH E)
    _ (specializes_refl _) n t hd ht
  refine ⟨H E + b, by simpa using (hH E).add_smul hb' 1, by linarith, fun h' => ?_⟩
  rcases le_or_gt b 0 with h0 | h0
  · linarith
  · linarith [hlt h' h0]

end

-- @proof div:snc | 505 | hard
/-- On a regular model with simple normal crossings, sub-lc is equivalent to
the coefficient bound one, allowing negative coefficients. -/
theorem sncSubLC [IsAlgClosed k] (K B : Divisor X) (h : SubPair K B)
    (hs : ∀ x, SNCAt B x) : SubLC K B ↔ ∀ P, B P ≤ 1 := by
  refine ⟨fun hl => hl.bound, fun hb => ⟨h, ?_⟩⟩
  intro W hw a E
  obtain ⟨L,⟨hl,hk⟩,_⟩ := canonicalLift a h.1 hw K h.2.1
  obtain ⟨d,hd,hle,_⟩ := crossingBound K B h hs hb a hw L hl hk E
  exact ⟨1 + L E - d, ⟨L,hl,hk, by rwa [sub_sub_cancel]⟩, sub_nonneg.mpr hle⟩

-- @proof div:kltTest | 252 | hard
/-- A single regular resolution with a simple crossing crepant boundary tests
the all-place definition of klt used by the target theorem. -/
theorem kltOnResolution [IsAlgClosed k] (K B : Divisor X) (h : SubPair K B)
    (a : Modification W X) (hw : IsNormal W.S) (L G : Divisor W)
    (hl : IsCanonical L) (hk : PushesTo a L K) (hg : PullsTo a (K+B) (L+G))
    (hs : ∀ x, SNCAt G x) : Klt K B ↔ ∀ P, G P < 1 := by
  refine ⟨fun ht => Klt.bound h ht a hw L G hl hk hg, fun hb => ?_⟩
  apply Klt.descends h a hw hk hg
  have hr : Graphs.Regular W := fun x => (hs x).1
  have h' : SubPair L G := ⟨hw,hl,hr.realCartier _⟩
  intro Y hy b
  obtain ⟨M,⟨hm,hp⟩,_⟩ := canonicalLift b hw hy L hl
  refine ⟨M,hm,hp,fun E => ?_⟩
  obtain ⟨d,hd,_,hlt⟩ := crossingBound L G h' hs (fun P => (hb P).le) b hy M hm hp E
  exact ⟨d,hd,hlt hb⟩

namespace Session3
variable {K B : Divisor X}

/- The simultaneous resolution and coefficient estimates follow
Session4.Perturb and Session4.Strict. Both modules use kltSmallAddition
through their imports, so this proof needs the underlying argument here. -/
theorem genericOutside (D : Divisor X) : genericPoint X.S ∉ support D := by
  intro h
  obtain ⟨Q, _, hQ⟩ := Set.mem_iUnion₂.mp h
  have he : Q.val = genericPoint X.S :=
    ((specializes_iff_mem_closure.mpr hQ).antisymm (genericPoint_specializes _)).eq
  have hq := Q.property
  rw [he, show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at hq
  exact zero_ne_one hq

/-- Resolve the two supports together. The same model tests crepant
coefficients at every parameter, including when a component cancels. -/
theorem resolvePencil [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (h : SubPair K B) (A : Divisor X) (ha : RCartier A) :
    ∃ (W : Variety k) (a : Modification W X) (L G H : Divisor W),
      IsNormal W.S ∧ IsCanonical L ∧ PushesTo a L K ∧
      PullsTo a (K+B) (L+G) ∧ PullsTo a A H ∧
      ∀ t : ℝ, ∀ x, SNCAt (G + t • H) x := by
  letI : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let Z : Closeds X.S := ⟨support B ∪ support A, (supportClosed B).union (supportClosed A)⟩
  have hnot : Z ≠ ⊤ := by
    intro he
    have hmem : genericPoint X.S ∈ Z := by rw [he]; trivial
    exact hmem.elim (genericOutside B) (genericOutside A)
  let M : Markings X :=
    ⟨{Z}, fun z hz => (Finset.mem_singleton.mp hz).symm ▸ hnot, ∅, by simp, ∅, ∅, by simp⟩
  have hM : M.closedUnion = Z := by simp [M, Markings.closedUnion]
  have hgood : M.GoodOn ⊥ := by simp [Markings.GoodOn, M]
  obtain ⟨W, a, _, hw, _, _, _, ⟨T, hT, hlocus, hstrict⟩, _⟩ :=
    simultaneousResolution hfrob h.1 M ⊥ hgood
  obtain ⟨L, ⟨hL, hl⟩, _⟩ := canonicalLift a h.1 hw K h.2.1
  obtain ⟨J, hJ, _, hj⟩ := pullbackExists h.1 hw a (K+B) h.2.2
  obtain ⟨H, hH, _, hh⟩ := pullbackExists h.1 hw a A ha
  refine ⟨W, a, L, J-L, H, hw, hL, hl, by simpa using hJ, hH, fun t x =>
    sncAtOfStrictAt finiteOrderSupport hw T _ ?_ x (hstrict x)⟩
  simp only [support, Set.iUnion_subset_iff]
  intro Q hQ
  apply closure_minimal _ T.isClosed
  rw [Set.singleton_subset_iff]
  by_contra hQT
  obtain ⟨V, hV, hiso⟩ : IsoAt a.f (a.f Q.val) :=
    Classical.not_not.mp (fun hh => hQT (hlocus Q.val hh))
  let Q₀ : (a.f ⁻¹ᵁ V).toScheme := ⟨Q.val, hV⟩
  have hcoheight : Order.coheight (a.f Q.val) = 1 := by
    calc
      _ = Order.coheight ((a.f ∣_ V) Q₀) := by
        rw [← morphismRestrict_base_coe a.f V Q₀]
        exact coheight_eq_of_isOpenImmersion V.ι
      _ = Order.coheight Q₀ := coheight_eq_of_isOpenImmersion (a.f ∣_ V)
      _ = Order.coheight Q.val := (coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ V).ι).symm
      _ = 1 := Q.property
  let P : Prime X := ⟨a.f Q.val, hcoheight⟩
  have hz : P.val ∉ support B ∪ support A := by
    intro hp'
    apply hQT
    apply hT
    rw [hM]
    exact hp'
  have hzero (D : Divisor X) (hD : P.val ∉ support D) : D P = 0 := by
    by_contra hP
    exact hD (Set.mem_iUnion₂.mpr ⟨P, Finsupp.mem_support_iff.mpr hP,
      subset_closure (Set.mem_singleton _)⟩)
  exact Finsupp.mem_support_iff.mp hQ (by
    simp [hj P Q rfl, hl P Q rfl, hh P Q rfl, hzero A fun h => hz (.inr h),
      hzero B fun h => hz (.inl h)])

theorem upperPerturbation (G H : Divisor W) :
    ∃ t : ℝ, 0 < t ∧ ∀ E, G E < 1 → G E + t * H E < 1 := by
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ E ∈ H.support, G E < 1 → G E + t * H E < 1 := by
    refine (eventually_all_finset _).mpr fun E _ => ?_
    by_cases h : G E < 1
    · have hc : Continuous (fun t : ℝ => G E + t * H E) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have h' := (hc.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := (0 : ℝ)))).eventually
          (gt_mem_nhds (show G E + 0 * H E < 1 by simpa using h))
      exact h'.mono fun t ht _ => ht
    exact Eventually.of_forall fun t h' => (h h').elim
  obtain ⟨t, ht, h⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and ev).exists
  refine ⟨t, ht, fun E hE => ?_⟩
  by_cases he : E ∈ H.support
  · exact h E he hE
  simpa [Finsupp.notMem_support_iff.mp he] using hE

end Session3

-- @proof div:openKlt | 242 | standard
/-- A small positive multiple of a fixed effective real Cartier divisor can be
added to a klt boundary while preserving klt. -/
theorem kltSmallAddition [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (K B M : Divisor X) (h : KltPair K B) (hm : RCartier M) (he : 0 ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ ε → KltPair K (B + δ • M) := by
  obtain ⟨W,a,L,G,H,hw,hl,hk,hg,hh,hs⟩ := Session3.resolvePencil hp h.1 M hm
  obtain ⟨ε,hε,hbound⟩ := Session3.upperPerturbation G H
  have hn := effectivePullback a h.1.1 hw M H hm he hh
  refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
  have hsub : SubPair K (B + δ • M) :=
    ⟨h.1.1, h.1.2.1, by
      rw [← add_assoc]
      exact Session1.realAdd h.1.2.2 (Session1.realSmul hm δ)⟩
  have hpull : PullsTo a (K+(B+δ • M)) (L+(G+δ • H)) := by
    simpa only [add_assoc] using pullbackLinear a _ _ _ _ hg hh δ
  refine ⟨hsub, add_nonneg h.2.1 (smul_nonneg hδ he),
    (kltOnResolution _ _ hsub a hw _ _ hl hk hpull (hs δ)).mpr fun P => ?_⟩
  have hp' := Klt.bound h.1 h.2.2 a hw L G hl hk hg P
  change G P + δ * H P < 1
  exact (add_le_add_right (mul_le_mul_of_nonneg_right hδε (hn P)) _).trans_lt (hbound P hp')

namespace Session3
/-- A single regular denominator over an affine open of the base whose
pullback dominates a fixed Cartier divisor above that open. -/
theorem dominateCartier (a : Modification W X) (hx : IsNormal X.S)
    (V : X.S.Opens) [Nonempty V] (hV : IsAffineOpen V)
    {A : Divisor W} (ha : Cartier A) :
    ∃ d : X.F, d ≠ 0 ∧ ∀ F : Prime W, a.f F.val ∈ V →
      A F ≤ (ord F (a.pull d) : ℝ) := by
  have : IsFractionRing Γ(X.S,V) X.S.functionField :=
    functionField_isFractionRing_of_isAffineOpen X.S V hV
  choose U f hu hf he using fun F : A.support => ha F.val.val
  let g (F : A.support) := a.pull.symm (f F)
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors Γ(X.S,V)) (fun F => (g F)⁻¹)
  let b := algebraMap Γ(X.S,V) X.S.functionField d.val
  have hb : b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (nonZeroDivisors.ne_zero d.property)
  refine ⟨b, hb, fun F hF => ?_⟩
  have reg (x : X.F) (hx0 : x ≠ 0) (hxV : ∃ u : Γ(X.S,V),
      algebraMap Γ(X.S,V) X.S.functionField u = x) : 0 ≤ ord F (a.pull x) := by
    obtain ⟨u,hu⟩ := hxV
    have hh (P : Prime X) (hp : P.val ∈ V) : 0 ≤ ord P x := by
      have := primeStalkDVR hx P
      exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg x).mp
        ⟨_, (X.S.algebraMap_germ_eq_germToFunctionField hp u).trans hu⟩
    obtain ⟨t,ht⟩ := pullRegularGerm a hx V F.val hF x hh
    have ht0 : t ≠ 0 := fun h => (map_ne_zero_iff _ a.pull.injective).mpr hx0
      (ht.symm.trans (by rw [h, map_zero]))
    rw [← ht]
    exact Scheme.ord_algebraMap_nonneg ht0
  by_cases h : F ∈ A.support
  · let i : A.support := ⟨F,h⟩
    have hi : g i ≠ 0 := (map_ne_zero_iff _ a.pull.symm.injective).mpr (hf _)
    have hri := reg (b / g i) (div_ne_zero hb hi)
      (by rw [div_eq_mul_inv]; exact hd i)
    rw [map_div₀, show a.pull (g i) = f i from a.pull.apply_symm_apply _,
      ord, Scheme.ord_div _ ((map_ne_zero_iff _ a.pull.injective).mpr hb) (hf i),
      sub_nonneg] at hri
    rw [he i F (hu i)]
    exact_mod_cast hri
  · rw [Finsupp.notMem_support_iff.mp h]
    exact_mod_cast reg b hb ⟨d.val,rfl⟩

/-- Extend a nonnegative linear combination of orders on an open by zero
outside it. Positivity of pullback coefficients then applies at the centre. -/
theorem real_orders_nonneg (a : Modification W X) (hx : IsNormal X.S)
    {V : X.S.Opens} (E : Prime W) (hv : a.f E.val ∈ V)
    {r : ℕ} (c : Fin r → ℝ) (t : Fin r → X.F) (ht : ∀ i, t i ≠ 0)
    (h : ∀ P : Prime X, P.val ∈ V → 0 ≤ ∑ i, c i * (ord P (t i) : ℝ)) :
    0 ≤ ∑ i, c i * (ord E (a.pull (t i)) : ℝ) := by
  let d (P : Prime X) := if P.val ∈ V then ∑ i, c i * (ord P (t i) : ℝ) else 0
  have hs : (Function.support d).Finite := by
    apply (Set.finite_iUnion (fun i => finiteOrderSupport (t i))).subset
    intro P hP
    by_contra h'
    have hz (i) : ord P (t i) = 0 := by
      by_contra hi
      exact h' (Set.mem_iUnion.mpr ⟨i,hi⟩)
    exact hP (by simp [d,hz])
  let D : Divisor X := Finsupp.ofSupportFinite _ hs
  have he : 0 ≤ D := by
    intro P
    change 0 ≤ d P
    unfold d
    split
    · exact h P ‹_›
    · exact le_rfl
  have hp : PullbackCoeff a D E (∑ i, c i * (ord E (a.pull (t i)) : ℝ)) :=
    ⟨V,r,c,t,hv,ht,fun P hP => if_pos hP,rfl⟩
  exact hp.nonneg hx he

theorem ample_equations (a : Modification W X) {D : Divisor W} (h : Ample a.f D)
    (V : X.S.affineOpens) (E : Prime W) (hv : a.f E.val ∈ V.val) :
    ∃ (r : ℕ) (c : Fin r → ℝ) (f : Fin r → X.F), (∀ i, f i ≠ 0) ∧
      (∀ F : Prime W, a.f F.val ∈ V.val →
        0 ≤ D F + ∑ i, c i * (ord F (a.pull (f i)) : ℝ)) ∧
      D E + ∑ i, c i * (ord E (a.pull (f i)) : ℝ) = 0 := by
  obtain ⟨r,c,A,ha,rfl⟩ := h
  choose m f U hm hsec hu _ he using fun i => (ha i).2.2 V E.val hv
  have hgen i := ((he i _).mp (hu i)).2
  have h0 i := (hgen i).1
  have hpos (i) : 0 < (m i : ℝ) := by exact_mod_cast hm i
  have hscale (F : Prime W) (i) :
      c i * A i F + c i / m i * (ord F (f i) : ℝ) =
        c i / m i * ((ord F (f i) : ℝ) + (m i : ℝ) * A i F) := by
    have := (hpos i).ne'
    field_simp
    ring
  refine ⟨r+1, fun i => c i / m i, fun i => a.pull.symm (f i),
    fun i => (map_ne_zero_iff _ a.pull.symm.injective).mpr (h0 i), ?_, ?_⟩
  · intro F hF
    simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul,
      RingEquiv.apply_symm_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i _
    rw [hscale]
    exact mul_nonneg (div_pos (ha i).1 (hpos i)).le
      ((unroundedSectionTest _ _ _ _ (h0 i)).mp (hsec i) F hF)
  · simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul,
      RingEquiv.apply_symm_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨_,U,hU,hg⟩ := hgen i
    rw [hscale,hg E hU,mul_zero]

end Session3

-- @proof pre:negativity | 651 | hard
/-- The negativity lemma makes a relatively anti-nef real Cartier divisor
effective if its birational pushforward is effective. -/
theorem negativity [IsAlgClosed k] (a : Modification W X) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (G : Divisor W) (D : Divisor X)
    (h : Nef a.f (-G)) (hg : PushesTo a G D) (hd : 0 ≤ D) : 0 ≤ G := by
  intro E
  change 0 ≤ G E
  obtain ⟨V,hV,hv,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (a.f E.val))
  have : Nonempty V := ⟨⟨_,hv⟩⟩
  obtain ⟨A,hA,_⟩ := Session3.effectiveAmple hw a.projective
  obtain ⟨d,hd0,hdom⟩ := Session3.dominateCartier a hx V hV hA.1
  let B := (ord E (a.pull d) : ℝ) - A E
  have hn (ε : ℝ) (hε : 0 < ε) : 0 ≤ G E + ε * B := by
    obtain ⟨r,c,f,hf,hpos,hE⟩ := Session3.ample_equations a
      (h.2 _ (Session1.ampleOfCartier hA) ε hε) ⟨V,hV⟩ E hv
    have hbase (P : Prime X) (hp : P.val ∈ V) :
        0 ≤ ε * (ord P d : ℝ) + ∑ i, c i * (ord P (f i) : ℝ) := by
      obtain ⟨F,hF,_⟩ := a.primeOver hx P
      have hv' : a.f F.val ∈ V := by rwa [hF]
      have ht := hpos F hv'
      simp only [Finsupp.add_apply,Finsupp.neg_apply,Finsupp.smul_apply,smul_eq_mul,
        hg P F hF,a.ord_pull hx hw F P hF] at ht
      have hle := mul_le_mul_of_nonneg_left (hdom F hv') hε.le
      rw [a.ord_pull hx hw F P hF] at hle
      linarith [show 0 ≤ D P from hd P]
    have ht := Session3.real_orders_nonneg a hx E hv (Fin.cons ε c) (Fin.cons d f)
      (fun i => by cases i using Fin.cases <;> simp [hd0,hf])
      (fun P hp => by simpa [Fin.sum_univ_succ] using hbase P hp)
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at ht
    simp only [Finsupp.add_apply,Finsupp.neg_apply,Finsupp.smul_apply,smul_eq_mul] at hE
    unfold B
    linarith
  have hc : Continuous (fun ε : ℝ => G E + ε * B) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hlim := ge_of_tendsto (hc.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := (0 : ℝ))))
    (Filter.eventually_of_mem self_mem_nhdsWithin hn)
  simpa using hlim

-- The proof of smallAmpleModel is in BCHM.GraphsSpread, downstream of Bridge.

-- @proof pre:unique | 707 | hard
/-- Small normal ample models of the same integral Weil divisor are uniquely
isomorphic over the original variety. -/
theorem smallAmpleUnique [IsAlgClosed k] (a : Modification W X) (b : Modification Y X)
    (hx : IsNormal X.S) (hw : IsNormal W.S) (hy : IsNormal Y.S)
    (h1 : Small a) (h2 : Small b) (D : Divisor X) (hd : IntegralDiv D)
    (L : Divisor W) (G : Divisor Y) (ha : PushesTo a L D) (hb : PushesTo b G D)
    (hl : Ample a.f L) (hg : Ample b.f G) :
    ∃! i : W.S ≅ Y.S, i.hom ≫ b.f = a.f := by
  exact Session3.Models.uniqueModel a b hx hw hy h1 h2 D hd L G ha hb hl hg

end BCHM
end
end

