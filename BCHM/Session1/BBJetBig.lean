module

public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.RingHom.EssFiniteType
public import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import BCHM.Numerical
import BCHM.Session1.ProjectiveAmple
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero

universe u

/-! First jets and generic finiteness of the system of sections. -/
@[expose] public noncomputable section
open IsLocalRing
open scoped nonZeroDivisors
namespace BCHM.BB
variable (B A F : Type u) [CommRing B] [CommRing A] [IsLocalRing A] [Field F]
    [Algebra B A] [Algebra.EssFiniteType B A]

private theorem unramifiedOfJets
    (hj : ∀ t : A, ∃ b : B, algebraMap B A b - t ∈ maximalIdeal A ^ 2) :
    Algebra.FormallyUnramified B A := by
  let N : Submodule A Ω[A⁄B] := ⊤
  let I := maximalIdeal A
  let D := KaehlerDifferential.D B A
  have hD {x : A} (h : x ∈ I ^ 2) : D x ∈ I • N := by
    rw [sq] at h
    refine Submodule.mul_induction_on h ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz]
      exact add_mem (Submodule.smul_mem_smul ha (show D b ∈ N from trivial))
        (Submodule.smul_mem_smul hb (show D a ∈ N from trivial))
    · intro a b ha hb
      rw [map_add]
      exact add_mem ha hb
  have hle : N ≤ I • N := by
    conv_lhs => unfold N; rw [← KaehlerDifferential.span_range_derivation]
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    obtain ⟨b,hb⟩ := hj t
    simpa [D] using hD hb
  have he : N = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson I N
    (Module.Finite.fg_top) hle (IsLocalRing.ringJacobson_eq_maximalIdeal A).symm.le
  exact ⟨(subsingleton_iff_forall_eq 0).mpr fun x => he.le (show x ∈ N from trivial)⟩

/-- A subring that covers the first jets of a local ring makes its fraction field
algebraic over that subring. -/
theorem algebraicOfJets [IsDomain B] [IsDomain A]
    [Algebra B F] [Algebra A F] [IsScalarTower B A F] [IsFractionRing A F] [FaithfulSMul B F]
    (hj : ∀ t : A, ∃ b : B, algebraMap B A b - t ∈ maximalIdeal A ^ 2) :
    Algebra.IsAlgebraic B F := by
  let := FractionRing.liftAlgebra B F
  have : Algebra.EssFiniteType A F := Algebra.EssFiniteType.of_isLocalization F A⁰
  have : Algebra.EssFiniteType B F := Algebra.EssFiniteType.comp B A F
  have : Algebra.EssFiniteType (FractionRing B) F := Algebra.EssFiniteType.of_comp B _ _
  have : Algebra.FormallyUnramified B A := unramifiedOfJets B A hj
  have : Algebra.FormallyUnramified A F := Algebra.FormallyUnramified.of_isLocalization A⁰
  have : Algebra.FormallyUnramified B F := Algebra.FormallyUnramified.comp B A F
  have : Algebra.FormallyUnramified (FractionRing B) F :=
    Algebra.FormallyUnramified.of_restrictScalars B _ _
  have : Module.Finite (FractionRing B) F := Algebra.FormallyUnramified.finite_of_free _ _
  exact (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing B)).mpr inferInstance

end BCHM.BB
end

/-! If a linear system separates first jets, then effective divisors from
its positive multiples meet any finite list of prime divisors with positive
coefficient. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical nonZeroDivisors
namespace BCHM.BB
variable {k : Type u} [Field k] {X : Variety k}
attribute [local instance] Variety.scalars

def baseStalk (x : X.S) : k →+* X.S.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.presheaf.germ ⊤ x trivial).hom

theorem finiteStalk [LocallyOfFiniteType X.toSpec] (x : X.S) :
    (baseStalk x).EssFiniteType := by
  let R := (Spec (.of k)).presheaf.stalk (X.toSpec x)
  let : Algebra k R := StructureSheaf.stalkAlgebra k (X.toSpec x)
  have : (X.toSpec x).asIdeal.IsPrime := (X.toSpec x).isPrime
  have : IsLocalization (X.toSpec x).asIdeal.primeCompl R :=
    StructureSheaf.IsLocalization.to_stalk k (X.toSpec x)
  have h : baseStalk x = (X.toSpec.stalkMap x).hom.comp (algebraMap k R) := by
    change _ = (((Scheme.ΓSpecIso (.of k)).inv ≫
      (Spec (.of k)).presheaf.germ ⊤ (X.toSpec x) (by simp)) ≫ X.toSpec.stalkMap x).hom
    rw [Category.assoc, Scheme.Hom.germ_stalkMap (f := X.toSpec) (U := ⊤) (x := x)]
    simp [baseStalk]
    rfl
  rw [h]
  exact RingHom.EssFiniteType.comp
    (RingHom.essFiniteType_algebraMap.mpr
      (Algebra.EssFiniteType.of_isLocalization R (X.toSpec x).asIdeal.primeCompl))
    (LocallyOfFiniteType.stalkMap X.toSpec x)

private theorem constantOrder (P : Prime X) (c : k) : ord P (algebraMap k X.F c) = 0 := by
  by_cases h : c = 0
  · simp [h, ord]
  let f := (Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop
  exact Scheme.ord_of_isUnit ((isUnit_iff_ne_zero.mpr h).map f.hom) (Opens.mem_top _)

private theorem contractPrime (hx : IsNormal X.S) (P : Prime X) (B : Type u)
    [CommRing B] [Algebra B X.S.functionField] [Algebra.IsAlgebraic B X.S.functionField]
    (hi : Function.Injective (algebraMap B X.S.functionField))
    (hb : ∀ b : B, 0 ≤ ord P (algebraMap B X.S.functionField b)) :
    ∃ b : B, 0 < ord P (algebraMap B X.S.functionField b) := by
  have := primeStalkDVR hx P
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  let z := algebraMap (X.S.presheaf.stalk P.val) X.S.functionField t
  have hz : ord P z = 1 := Scheme.ord_algebraMap_irreducible ht
  have hn : z ≠ 0 := fun he => by simp [he,ord] at hz
  obtain ⟨s,hs,b,hb',e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := B) z).exists_ne_zero_eq_adjoin_mul
    (mem_nonZeroDivisors_of_ne_zero hn)
  have hs' : s ≠ 0 := by
    intro hs0
    apply hb'
    apply hi
    rw [← e, hs0, mul_zero, map_zero]
  have ho : 0 ≤ ord P s := by
    clear e hs'
    induction hs using Algebra.adjoin_induction with
    | mem y hy => obtain rfl := Set.mem_singleton_iff.mp hy; exact zero_le_one.trans hz.ge
    | algebraMap b => exact hb b
    | add a b _ _ ha hb =>
      by_cases h : a + b = 0
      · simp [h,ord]
      exact (le_min ha hb).trans (Scheme.ord_add h)
    | mul a b _ _ ha hb =>
      by_cases h : a = 0 ∨ b = 0
      · simp [mul_eq_zero.mpr h,ord]
      rw [ord, Scheme.ord_mul (not_or.mp h).1 (not_or.mp h).2]
      exact add_nonneg ha hb
  refine ⟨b, ?_⟩
  rw [← e,ord,Scheme.ord_mul hn hs']
  exact add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hz.ge) ho

/-- A single first-jet separating system trivialized at x gives one effective
member and functions with poles bounded by its support. Their orders detect
every prime outside that support. -/
theorem separatesPrimes (hx : IsNormal X.S) [LocallyOfFiniteType X.toSpec]
    (D : Divisor X) (x : X.S) (f : X.F)
    (hj : ∀ t : X.S.presheaf.stalk x,
      ∃ (s : X.F) (a : X.S.presheaf.stalk x), IsSection D ⊤ 1 s ∧
        algebraMap _ X.S.functionField a = f*s ∧ a-t ∈ maximalIdeal _ ^ 2) :
    ∃ s : X.F, s ≠ 0 ∧ (∀ P : Prime X, 0 ≤ (ord P s : ℝ) + D P) ∧
      ∀ P : Prime X, (ord P s : ℝ) + D P = 0 →
        ∃ t : X.F, 0 < ord P t ∧ ∀ Q : Prime X, (ord Q s : ℝ) + D Q = 0 → 0 ≤ ord Q t := by
  let A := X.S.presheaf.stalk x
  let F := X.S.functionField
  let ι := algebraMap A F
  let : Algebra k A := (baseStalk x).toAlgebra
  have : Algebra.EssFiniteType k A := RingHom.essFiniteType_algebraMap.mp (finiteStalk x)
  have hinj : Function.Injective ι := IsFractionRing.injective A F
  obtain ⟨s,a,hs,ha,ha'⟩ := hj 1
  have hu : IsUnit a := by
    apply IsLocalRing.isUnit_of_mem_nonunits_one_sub_self
    have h : a-1 ∈ maximalIdeal A := Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0) ha'
    exact show 1-a ∈ maximalIdeal A by simpa only [neg_sub] using (maximalIdeal A).neg_mem h
  obtain ⟨u,hu'⟩ := isUnit_iff_exists_inv.mp hu
  have ha0 : ι a ≠ 0 := (hu.map ι).ne_zero
  have hs0 : s ≠ 0 := by intro h; apply ha0; rw [show ι a = _ from ha,h,mul_zero]
  have hf0 : f ≠ 0 := by intro h; apply ha0; rw [show ι a = _ from ha,h,zero_mul]
  have he (P : Prime X) : 0 ≤ (ord P s : ℝ) + D P := by
    simpa using (unroundedSectionTest D ⊤ 1 s hs0).mp hs P trivial
  refine ⟨s,hs0,he,?_⟩
  let B : Subalgebra k A :=
    { carrier := {b | ∀ P : Prime X, (ord P s : ℝ) + D P = 0 → 0 ≤ ord P (ι b)}
      zero_mem' := by simp [ord]
      one_mem' := by simp [ord]
      algebraMap_mem' := by
        intro c P _
        have heq : ι (algebraMap k A c) = algebraMap k X.F c :=
          X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _
        rw [heq,constantOrder]
      add_mem' := by
        intro b c hb hc P hp
        rw [map_add]
        by_cases h : ι b + ι c = 0
        · simp [h,ord]
        have := primeStalkDVR hx P
        exact (le_min (hb P hp) (hc P hp)).trans (Scheme.ord_add h)
      mul_mem' := by
        intro b c hb hc P hp
        rw [map_mul]
        by_cases h : ι b = 0 ∨ ι c = 0
        · simp [mul_eq_zero.mpr h,ord]
        rw [ord, Scheme.ord_mul (not_or.mp h).1 (not_or.mp h).2]
        exact add_nonneg (hb P hp) (hc P hp) }
  have hB : ∀ r : A, ∃ b : B, algebraMap B A b - r ∈ maximalIdeal A ^ 2 := by
    intro r
    obtain ⟨t,b,ht,hb,hb'⟩ := hj (r*a)
    have hmem : b*u ∈ B := by
      intro P hp
      rw [map_mul]
      have hratio : ι b * ι u = t/s := by
        apply (eq_div_iff hs0).mpr
        apply mul_left_cancel₀ hf0
        calc
          _ = ι b * (ι a * ι u) := by rw [show ι a = _ from ha]; ring
          _ = f*t := by rw [← map_mul, hu', map_one, mul_one]; exact hb
      rw [hratio]
      by_cases h : t = 0
      · simp [h,ord]
      have ht' := (unroundedSectionTest D ⊤ 1 _ h).mp ht P trivial
      rw [Nat.cast_one,one_mul] at ht'
      rw [ord,Scheme.ord_div _ h hs0]
      exact sub_nonneg.mpr (by exact_mod_cast (show (ord P s : ℝ) ≤ ord P t by linarith))
    refine ⟨⟨b*u,hmem⟩,?_⟩
    change b*u-r ∈ _
    simpa only [sub_mul,mul_assoc,hu',mul_one] using (maximalIdeal A ^ 2).mul_mem_right u hb'
  let : Algebra B F := (ι.comp B.val.toRingHom).toAlgebra
  have hTower : IsScalarTower B A F := IsScalarTower.of_algebraMap_eq' rfl
  have hBF : Function.Injective (algebraMap B F) := hinj.comp Subtype.val_injective
  have hFaith : FaithfulSMul B F := (faithfulSMul_iff_algebraMap_injective B F).mpr hBF
  have : Algebra.EssFiniteType B A := Algebra.EssFiniteType.of_comp k B A
  have : Algebra.IsAlgebraic B F := @algebraicOfJets B A F _ _ _ _ _ _ _ _ _ _ hTower _ hFaith hB
  intro P hp
  obtain ⟨b,hb⟩ := contractPrime hx P B hBF (fun b => b.property P hp)
  exact ⟨ι b.val,hb,b.property⟩

end BCHM.BB
end

/-! From first jets to the ample plus effective criterion for bigness. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical
namespace BCHM.BB
open Session1
variable {k : Type u} [Field k] {X Y : Variety k} {π : X.S ⟶ Y.S}
    {D E G : Divisor X} {t : X.F}

private theorem ampleMinusPrincipal (ha : AmpleCartier π E) (ht : Principal G t) :
    AmpleCartier π (E-G) := by
  constructor
  · intro x
    obtain ⟨V,g,hx,hg,he⟩ := ha.1 x
    refine ⟨V,g/t,hx,div_ne_zero hg ht.1,fun P hP => ?_⟩
    simp only [Finsupp.sub_apply,he P hP,ht.2,ord,Scheme.ord_div _ hg ht.1, Int.cast_sub]
  intro V x hx
  obtain ⟨m,f,U,hm,hf,hxU,hu,he⟩ := ha.2 V x hx
  have hf0 := ((he x).mp hxU).2.1
  have h₀ := mul_ne_zero hf0 (pow_ne_zero m ht.1)
  have h (P : Prime X) : (ord P (f*t^m) : ℝ) + m * (E-G) P =
      (ord P f : ℝ) + m * E P := by
    simp only [ord,Scheme.ord_mul hf0 (pow_ne_zero m ht.1),Scheme.ord_pow,Int.cast_add,
      Int.cast_mul, Int.cast_natCast, Finsupp.sub_apply,ht.2]
    ring
  refine ⟨m,f*t^m,U,hm,?_,hxU,hu,fun y => ?_⟩
  · refine (unroundedSectionTest _ _ _ _ h₀).mpr fun P hp => ?_
    rw [h]
    exact (unroundedSectionTest _ _ _ _ hf0).mp hf P hp
  · simp only [he, GeneratesAt,h]
    exact and_congr_right fun _ => and_congr_left fun _ => iff_of_true hf0 h₀

private theorem memberAt (D : Divisor X) (s : X.F) (hs : s ≠ 0)
    (he : ∀ P : Prime X, 0 ≤ (ord P s : ℝ) + D P)
    (h : ∀ P : Prime X, (ord P s : ℝ) + D P = 0 →
      ∃ t : X.F, 0 < ord P t ∧ ∀ Q : Prime X, (ord Q s : ℝ) + D Q = 0 → 0 ≤ ord Q t)
    (P : Prime X) :
    ∃ (m : ℕ) (u : X.F), u ≠ 0 ∧ (∀ Q : Prime X, 0 ≤ (ord Q u : ℝ) + m * D Q) ∧
      0 < (ord P u : ℝ) + m * D P := by
  by_cases hP : (ord P s : ℝ) + D P = 0
  · obtain ⟨t,ht,hreg⟩ := h P hP
    have ht0 : t ≠ 0 := fun h' => by simp [h',ord] at ht
    have hQ (Q : Prime X) : ∀ᶠ m : ℕ in atTop,
        0 ≤ (ord Q t : ℝ) + m * ((ord Q s : ℝ) + D Q) := by
      rcases (he Q).eq_or_lt with he' | he'
      · exact Eventually.of_forall fun m => add_nonneg (by exact_mod_cast hreg Q he'.symm)
          (mul_nonneg (Nat.cast_nonneg _) (he Q))
      have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const he'
      exact (h.eventually (eventually_ge_atTop (-(ord Q t : ℝ)))).mono
        fun _ hg => neg_le_iff_add_nonneg'.mp hg
    obtain ⟨m,hm⟩ := ((finiteOrderSupport t).eventually_all.mpr fun Q _ => hQ Q).exists
    have heq (Q : Prime X) : (ord Q (t*s^m) : ℝ) + m * D Q =
        (ord Q t : ℝ) + m * ((ord Q s : ℝ) + D Q) := by
      simp only [ord, Scheme.ord_mul ht0 (pow_ne_zero m hs), Scheme.ord_pow, Int.cast_add,
        Int.cast_mul, Int.cast_natCast]
      ring
    refine ⟨m,t*s^m,mul_ne_zero ht0 (pow_ne_zero m hs),fun Q => ?_,?_⟩
    · rw [heq]
      by_cases hn : ord Q t = 0
      · exact add_nonneg (by simp [hn]) (mul_nonneg (Nat.cast_nonneg _) (he Q))
      exact hm Q hn
    · rw [heq,hP,mul_zero,add_zero]
      exact_mod_cast ht
  exact ⟨1,s,hs,fun Q => by simpa using he Q,by simpa using (he P).lt_of_ne (Ne.symm hP)⟩

private theorem dominate (D E : Divisor X) (s : X.F) (hs : s ≠ 0)
    (he : ∀ P : Prime X, 0 ≤ (ord P s : ℝ) + D P)
    (h : ∀ P : Prime X, (ord P s : ℝ) + D P = 0 →
      ∃ t : X.F, 0 < ord P t ∧ ∀ Q : Prime X, (ord Q s : ℝ) + D Q = 0 → 0 ≤ ord Q t) :
    ∃ (m : ℕ) (u : X.F), 0 < m ∧ u ≠ 0 ∧ ∀ Q : Prime X, E Q ≤ (ord Q u : ℝ) + m * D Q := by
  have aux (S : Finset (Prime X)) :
      ∃ (m : ℕ) (u : X.F), 0 < m ∧ u ≠ 0 ∧ ∀ Q : Prime X,
        0 ≤ (ord Q u : ℝ) + m * D Q ∧ (Q ∈ S → E Q ≤ (ord Q u : ℝ) + m * D Q) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨1,s,one_pos,hs,fun Q => by simp [he Q]⟩
    | @insert P S _ ih =>
      obtain ⟨m,u,hm,hu,hle⟩ := ih
      obtain ⟨r,v,hv,hpos,hP⟩ := memberAt D s hs he h P
      obtain ⟨n,hn⟩ := exists_nat_gt (E P / ((ord P v : ℝ) + r * D P))
      refine ⟨m+n*r,u*v^n,by omega,mul_ne_zero hu (pow_ne_zero _ hv),fun Q => ?_⟩
      have hq : (ord Q (u*v^n) : ℝ) + ((m+n*r : ℕ) : ℝ) * D Q =
          (ord Q u : ℝ) + m * D Q + n * ((ord Q v : ℝ) + r * D Q) := by
        simp only [ord, Scheme.ord_mul hu (pow_ne_zero n hv), Scheme.ord_pow, Int.cast_add,
          Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul]
        ring
      rw [hq]
      have hr := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hpos Q)
      refine ⟨add_nonneg (hle Q).1 hr,fun hmem => ?_⟩
      rcases Finset.mem_insert.mp hmem with rfl|hmem
      · exact ((div_lt_iff₀ hP).mp hn).le.trans (le_add_of_nonneg_left (hle _).1)
      exact ((hle Q).2 hmem).trans (le_add_of_nonneg_right hr)
  obtain ⟨m,u,hm,hu,h⟩ := aux E.support
  refine ⟨m,u,hm,hu,fun Q => ?_⟩
  by_cases hQ : Q ∈ E.support
  · exact (h Q).2 hQ
  rw [Finsupp.notMem_support_iff.mp hQ]
  exact (h Q).1

private def fieldPoint (k : Type u) [Field k] : Variety k where
  S := Spec (.of k)
  toSpec := 𝟙 _
  quasiProjective := IsHProjective.isHQuasiProjective
    ⟨0, (projectiveSpaceOver.zeroIsoBase _).inv, inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩

theorem bigOfJets (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (D : Divisor X) (x : X.S) (f : X.F)
    (hj : ∀ t : X.S.presheaf.stalk x,
      ∃ (s : X.F) (a : X.S.presheaf.stalk x), IsSection D ⊤ 1 s ∧
        algebraMap _ X.S.functionField a = f*s ∧ a-t ∈ IsLocalRing.maximalIdeal _ ^ 2) :
    AbsBig D := by
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  let π : X.S ⟶ (fieldPoint k).S := X.toSpec
  have hπ : ProjectiveOver π := ⟨hp, Category.comp_id _⟩
  obtain ⟨E,ha,_⟩ := effectiveAmple hx hπ
  obtain ⟨s,hs,he,h⟩ := separatesPrimes hx D x f hj
  obtain ⟨m,t,hm,ht,hdom⟩ := dominate D E s hs he h
  obtain ⟨G,hG,_⟩ := principalExists t ht
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  refine ⟨(m : ℝ)⁻¹ • (E-G),⟨fieldPoint k,π,inferInstanceAs (IsIso (𝟙 (Spec (.of k)))),hπ,
    0,fun _ => (m : ℝ)⁻¹,fun _ => E-G,
    fun _ => ⟨inv_pos.mpr hm',ampleMinusPrincipal ha hG⟩,by simp⟩,fun P => ?_⟩
  rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.sub_apply,hG.2,inv_mul_le_iff₀ hm']
  linarith [hdom P]

end BCHM.BB
end
