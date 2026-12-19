module
public import BCHM.Valuations
public import BCHM.Session2.ResolutionGraph
import Mathlib.RingTheory.Adjoin.Tower
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import StacksFrontier.RingTheory.UniqueFactorizationDomain.HeightOneOrders
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.AffineBase

/-!
The affine curve obtained by identifying 0 with 1 on the affine line.
Its coordinate ring consists of polynomials with equal values at the
two points. Reflection exchanges the two branches of the node. Thus
the orders of x t and x (1-t), for x = t (1-t), are equal there.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open scoped Classical
universe u
namespace BCHM.Graphs.Nodal

variable (k : Type u) [Field k]

def ring : Subalgebra k k[X] where
  carrier := {a | a.eval 0 = a.eval 1}
  add_mem' := by intro a b ha hb; rw [Set.mem_ofPred_eq,eval_add,eval_add];exact congrArg₂ (·+·) ha hb
  mul_mem' := by intro a b ha hb; rw [Set.mem_ofPred_eq,eval_mul,eval_mul];exact congrArg₂ (·*·) ha hb
  algebraMap_mem' c := by change (C c).eval 0 = (C c).eval 1; simp

abbrev A := ↥(ring k)

def x : A k := ⟨Polynomial.X * (1-Polynomial.X),by change (Polynomial.X * (1-Polynomial.X) : k[X]).eval 0 = (Polynomial.X * (1-Polynomial.X) : k[X]).eval 1; simp⟩

def mulX (a : k[X]) : A k :=
  ⟨(x k).val * a,by
    change ((Polynomial.X * (1-Polynomial.X)) * a).eval 0 = ((Polynomial.X * (1-Polynomial.X)) * a).eval 1
    simp⟩

def y := mulX k Polynomial.X
def z := mulX k (1-Polynomial.X)

private lemma neq : (1:k[X]) ≠ Polynomial.X := by simpa using (X_ne_C (1 : k)).symm

theorem nz : (x k).val ≠ 0 := mul_ne_zero X_ne_zero (sub_ne_zero.mpr (neq k))

theorem y_ne : y k ≠ 0 := fun h =>
  mul_ne_zero (nz k) X_ne_zero (congrArg Subtype.val h)

theorem z_ne : z k ≠ 0 := fun h =>
  mul_ne_zero (nz k) (sub_ne_zero.mpr (neq k)) (congrArg Subtype.val h)

def swapPoly (a : A k) : A k :=
  ⟨a.val.comp (1-Polynomial.X),by
    change (a.val.comp (1-Polynomial.X)).eval 0 = (a.val.comp (1-Polynomial.X)).eval 1
    simpa [eval_comp] using (show a.val.eval 1 = a.val.eval 0 from Eq.symm a.property)⟩

lemma swapPoly_swapPoly (a : A k) : swapPoly k (swapPoly k a) = a := by
  apply Subtype.ext
  change (a.val.comp (1-Polynomial.X)).comp (1-Polynomial.X) = _
  simp [comp_assoc]

def reflection : A k ≃+* A k where
  toFun := swapPoly k
  invFun := swapPoly k
  left_inv := swapPoly_swapPoly k
  right_inv := swapPoly_swapPoly k
  map_mul' _ _ := Subtype.ext (mul_comp ..)
  map_add' _ _ := Subtype.ext (add_comp ..)

theorem reflects : reflection k (y k) = z k := by
  apply Subtype.ext
  change ((Polynomial.X * (1-Polynomial.X)) * Polynomial.X : k[X]).comp (1-Polynomial.X) = Polynomial.X * (1-Polynomial.X) * (1-Polynomial.X)
  simp [mul_comp,mul_comm]

private theorem fixes (P : Ideal (A k)) [P.IsPrime] (hz : z k ∈ P) (a : A k) :
    reflection k a - a ∈ P := by
  have hm : y k * z k = x k ^ 3 := by
    apply Subtype.ext
    change Polynomial.X*(1-Polynomial.X)*Polynomial.X*(Polynomial.X*(1-Polynomial.X)*(1-Polynomial.X)) = (Polynomial.X*(1-Polynomial.X) : k[X])^3
    ring
  have hx : x k ∈ P := Ideal.IsPrime.mem_of_pow_mem (inferInstance : P.IsPrime)
    3 (hm ▸ P.mul_mem_left (y k) hz)
  let b := reflection k a - a
  have he : b.val.eval 0 = 0 := by
    change (a.val.comp (1-Polynomial.X)-a.val).eval 0 = 0
    simp [eval_comp,show a.val.eval 0 = a.val.eval 1 from a.property]
  have he' : b.val.eval 1 = 0 := (show b.val.eval 0 = b.val.eval 1 from b.property).symm.trans he
  have hd : Polynomial.X - C (0 : k) ∣ b.val := dvd_iff_isRoot.mpr he
  rw [map_zero,sub_zero] at hd
  obtain ⟨r,hr⟩ := hd
  rw [hr,eval_mul,eval_X,one_mul] at he'
  obtain ⟨s,hs⟩ := (dvd_iff_isRoot.mpr he' : Polynomial.X - C (1 : k) ∣ r)
  have hb : b ^ 2 = x k * mulX k (s^2) := by
    apply Subtype.ext
    change b.val^2 = Polynomial.X*(1-Polynomial.X)*(Polynomial.X*(1-Polynomial.X)*(s^2))
    rw [hr,hs,map_one]
    ring
  exact Ideal.IsPrime.mem_of_pow_mem (inferInstance : P.IsPrime)
    2 (hb.symm ▸ P.mul_mem_right (mulX k (s^2)) hx)

theorem stable (P : Ideal (A k)) [P.IsPrime] (hz : z k ∈ P) :
    P.primeCompl.map (reflection k).toMonoidHom = P.primeCompl := by
  ext a
  have he (t : A k) : reflection k t ∈ P ↔ t ∈ P := by
    have h := fixes k P hz t
    exact ⟨fun h' => by simpa using P.sub_mem h' h,
      fun h' => by simpa using P.add_mem h h'⟩
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact fun h => hb ((he b).mp h)
  · exact fun h => ⟨(reflection k).symm a,
      fun h' => h (by simpa using (he _).mpr h'), (reflection k).apply_symm_apply _⟩

instance : Module.Finite (A k) k[X] := by
  refine ⟨⟨{1,Polynomial.X},?_⟩⟩
  apply top_unique
  intro a _
  let c := a.eval 1 - a.eval 0
  let b : A k := ⟨a-C c*Polynomial.X,by
    change (a-C c*Polynomial.X).eval 0 = (a-C c*Polynomial.X).eval 1
    simp [c]⟩
  let d := algebraMap k (A k) c
  have he : a = b • (1 : k[X]) + d • Polynomial.X := by
    change a = (a-C c*Polynomial.X)*1 + C c*Polynomial.X
    rw [mul_one,sub_add_cancel]
  rw [he]
  exact Submodule.add_mem _ (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ d (Submodule.subset_span (by simp)))

instance : Algebra.FiniteType k (A k) :=
  ⟨fg_of_fg_of_fg k (A k) k[X] (Algebra.FiniteType.out) Module.Finite.fg_top
    (fun _ _ h => Subtype.ext h)⟩

instance : IsNoetherianRing (A k) :=
  isNoetherianRing_of_fg ((ring k).fg_iff_finiteType.mpr inferInstance)

abbrev affine (R : Type u) [CommRing R] [Algebra k R] [IsDomain R]
    [Algebra.FiniteType k R] : Variety k := by
  let p := Spec.map (CommRingCat.ofHom (algebraMap k R))
  have : LocallyOfFiniteType p := HasRingHomProperty.Spec_iff.mpr
    (show RingHom.FiniteType (algebraMap k R) from RingHom.finiteType_algebraMap.mpr inferInstance)
  have : IsLocallyNoetherian (Spec (.of R)) := LocallyOfFiniteType.isLocallyNoetherian p
  have h := Stacks.HProjective.isHQuasiProjective_of_isQuasiProjective_of_isAffine
    Stacks.VeryAmplePowersUniformDegree.immersionTwistGapUniform p
    (Stacks.HProjective.isQuasiProjective_of_isQuasiAffineHom p inferInstance)
  exact ⟨Spec (.of R),p,h⟩

abbrev curve := affine k (A k)
abbrev line := affine k k[X]

lemma regular_line : Regular (line k) := by
  intro t
  let P : PrimeSpectrum k[X] := t
  have := isRegularRing_iff.mp (inferInstance : IsRegularRing k[X]) P.asIdeal
  exact IsRegularLocalRing.of_ringEquiv (StructureSheaf.stalkIso k[X] P).toRingEquiv

section
variable (R : CommRingCat.{u}) [IsDomain R]

abbrev fieldMap := algebraMap R (Spec R).functionField

lemma field_ne {a : R} (ha : a ≠ 0) : fieldMap R a ≠ 0 :=
  IsFractionRing.to_map_eq_zero_iff.not.mpr ha

abbrev atPoint (P : Spec R) : R →+* ((Spec R).presheaf.stalk P) :=
  (StructureSheaf.toStalk R P).hom

lemma to_generic (P : Spec R) (a : R) :
    algebraMap ((Spec R).presheaf.stalk P) (Spec R).functionField
      (atPoint R P a) = fieldMap R a := by
  have hs := (genericPoint_spec (Spec R)).specializes (Set.mem_univ P)
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (StructureSheaf.toStalk_stalkSpecializes hs)) a

omit [IsDomain R] in
lemma is_unit_iff (P : PrimeSpectrum R) (a : R) :
    IsUnit (atPoint R P a) ↔ a ∉ P.asIdeal :=
  IsLocalization.AtPrime.isUnit_to_map_iff ((Spec.structureSheaf R).presheaf.stalk P) P.asIdeal a

abbrev idealOf (P : Spec R) : Ideal R := (show PrimeSpectrum R from P).asIdeal

instance (P : Spec R) : (idealOf R P).IsPrime := (show PrimeSpectrum R from P).isPrime

lemma order_invariant [IsNoetherianRing R] (P : Spec R)
    (hP : Order.coheight P = 1) (e : R ≃+* R)
    (hs : (idealOf R P).primeCompl.map e.toMonoidHom = (idealOf R P).primeCompl) (a : R) :
    (Spec R).ord (fieldMap R (e a)) P = (Spec R).ord (fieldMap R a) P := by
  let S := (Spec R).presheaf.stalk P
  let : Algebra R S := StructureSheaf.stalkAlgebra R P
  have hloc : IsLocalization (idealOf R P).primeCompl S := StructureSheaf.IsLocalization.to_stalk R P
  let σ := IsLocalization.ringEquivOfRingEquiv S S e hs
  have : Ring.KrullDimLE 1 S := krullDimLE_of_coheight_le hP.le
  have he : Ring.ordFrac S (fieldMap R (e a)) = Ring.ordFrac S (fieldMap R a) := by
    rw [← to_generic R P (e a),← to_generic R P a,Ring.ordFrac_eq_ord,Ring.ordFrac_eq_ord]
    have hh := Stacks.RingTheory.HeightOneOrders.ordMonoidWithZeroHom_ringEquiv σ (algebraMap R S a)
    rw [show σ (algebraMap R S a) = algebraMap R S (e a) from
      IsLocalization.ringEquivOfRingEquiv_eq (S := S) (Q := S) hs a] at hh
    exact hh
  rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hP,Scheme.ord_eq_ordHom_of_coheight_eq_one hP]
  change Multiplicative.toAdd ((Ring.ordFrac S (fieldMap R (e a))).unzeroD 1) = _
  rw [he]
  rfl

lemma regular_order [IsNoetherianRing R] (P : Spec R)
    {a b : R} (ha : a ≠ 0) (hb : b ∉ idealOf R P) :
    (Spec R).ord (fieldMap R b) P ≤ (Spec R).ord (fieldMap R a) P := by
  have h : atPoint R P a ≠ 0 := by
    intro hg
    exact field_ne R ha ((to_generic R P a).symm.trans (by rw [hg,map_zero]))
  rw [← to_generic R P b,← to_generic R P a]
  have hu := (is_unit_iff R P b).mpr hb
  rw [Scheme.ord_algebraMap_eq_zero_of_isUnit (x := P) hu]
  exact Scheme.ord_algebraMap_nonneg (x := P) h

lemma birational (S : CommRingCat.{u}) [IsDomain S] (i : R →+* S)
    (hi : Function.Injective i) (h : ∀ a : S, ∃ b c : R, i c ≠ 0 ∧ i b = i c * a) :
    ∃ e : (Spec R).functionField ≃+* (Spec S).functionField,
      (∀ a, e (fieldMap R a) = fieldMap S (i a)) ∧
      (Spec S).fromSpecStalk (genericPoint (Spec S)) ≫ Spec.map (CommRingCat.ofHom i) =
        Spec.map (CommRingCat.ofHom e.toRingHom) ≫
          (Spec R).fromSpecStalk (genericPoint (Spec R)) := by
  let g := (fieldMap S).comp i
  have hg : Function.Injective g := (IsFractionRing.injective S (Spec S).functionField).comp hi
  let j : (Spec R).functionField →+* (Spec S).functionField := IsFractionRing.lift hg
  have he (a : R) : j (fieldMap R a) = fieldMap S (i a) :=
    IsFractionRing.lift_algebraMap (K := (Spec R).functionField) hg a
  have hpre (a : S) : ∃ b, j b = fieldMap S a := by
    obtain ⟨b,c,hc,hb⟩ := h a
    refine ⟨fieldMap R b / fieldMap R c,?_⟩
    rw [map_div₀,he,he,hb,map_mul,mul_comm, mul_div_cancel_right₀ _ (field_ne S hc)]
  have hs : Function.Surjective j := by
    intro t
    obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective S t
    obtain ⟨r,hr⟩ := hpre a
    obtain ⟨s,hs⟩ := hpre b
    exact ⟨r/s,by rw [map_div₀,hr,hs];exact h⟩
  refine ⟨RingEquiv.ofBijective j ⟨j.injective,hs⟩,he,?_⟩
  rw [Spec.fromSpecStalk_eq,Spec.fromSpecStalk_eq,← Spec.map_comp,← Spec.map_comp]
  congr 1
  ext a : 2
  exact (he a).symm

end

abbrev down := fieldMap (.of (A k))
abbrev up := fieldMap (.of k[X])
abbrev fraction : (curve k).F := down k (y k) / down k (z k)

theorem downstairs : IsSection (0 : Divisor (curve k)) ⊤ 1 (fraction k) := by
  right
  intro P _
  let q : Spec (.of (A k)) := P.val
  have hy : down k (y k) ≠ 0 := field_ne (.of (A k)) (y_ne k)
  have hz : down k (z k) ≠ 0 := field_ne (.of (A k)) (z_ne k)
  simp only [Finsupp.zero_apply,mul_zero,Int.floor_zero,add_zero,ord,fraction]
  rw [Scheme.ord_div (X := Spec (.of (A k))) q hy hz,sub_nonneg]
  by_cases h : z k ∈ idealOf (.of (A k)) q
  · rw [← reflects]
    exact (order_invariant (.of (A k)) q P.property (reflection k) (stable k _ h) (y k)).le
  · exact regular_order (.of (A k)) q (y_ne k) h

theorem modification : ∃ a : Modification (line k) (curve k),
    ∀ b : A k, a.pull (down k b) = up k b.val := by
  let h := algebraMap (A k) k[X]
  let f := Spec.map (CommRingCat.ofHom h)
  have hf : AlgebraicGeometry.IsFinite f := (AlgebraicGeometry.IsFinite.SpecMap_iff _).mpr
    (show RingHom.Finite h from (inferInstance : Module.Finite (A k) k[X]))
  have hp : ProjectiveOver (X := line k) (U := curve k) f := by
    refine ⟨Resolution.finiteProjective (X := curve k) f,?_⟩
    change Spec.map (CommRingCat.ofHom h) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A k))) =
      Spec.map (CommRingCat.ofHom (algebraMap k k[X]))
    rw [← Spec.map_comp]
    rfl
  obtain ⟨e,he,hg⟩ := birational (.of (A k)) (.of k[X]) h (fun _ _ he => Subtype.ext he)
    (fun a => ⟨mulX k a,x k,nz k,rfl⟩)
  exact ⟨⟨f,hp,e,hg⟩,he⟩

theorem upstairs (a : Modification (line k) (curve k))
    (he : ∀ b : A k, a.pull (down k b) = up k b.val) :
    ¬ IsSection (0 : Divisor (line k)) ⊤ 1 (a.pull (fraction k)) := by
  let t := a.pull (fraction k)
  have ht : t * up k (1-Polynomial.X) = up k Polynomial.X := by
    have hn : up k (x k).val ≠ 0 := field_ne (.of k[X]) (nz k)
    apply mul_left_cancel₀ hn
    rw [mul_left_comm,← map_mul,← map_mul]
    have hz : down k (z k) ≠ 0 := field_ne (.of (A k)) (z_ne k)
    change a.pull (fraction k) * up k (z k).val = up k (y k).val
    rw [← he,← he,← map_mul,fraction,div_mul_cancel₀ _ hz]
  have ht' : t ≠ 0 := fun h =>
    (field_ne (.of k[X]) X_ne_zero : up k Polynomial.X ≠ 0)
      (ht.symm.trans (by rw [h,zero_mul]))
  intro hs
  let P : Spec (.of k[X]) := (⟨RingHom.ker (evalRingHom 1),RingHom.ker_isPrime _⟩ : PrimeSpectrum k[X])
  let g : k[X] →+* (line k).S.presheaf.stalk P := atPoint (.of k[X]) P
  obtain ⟨u,hu⟩ := pullRegularGerm (Modification.identity (line k)) (regular_line k).normal
    ⊤ P trivial t (fun Q h => by
      simpa only [Finsupp.zero_apply,mul_zero,Int.floor_zero,add_zero] using hs.resolve_left ht' Q h)
  change germ (line k) P u = t at hu
  have hx : IsUnit (g Polynomial.X) := (is_unit_iff (.of k[X]) P Polynomial.X).mpr (by
    change (evalRingHom (1:k)) Polynomial.X ≠ 0
    simp)
  have hn : ¬ IsUnit (g (1-Polynomial.X)) := fun h =>
    (is_unit_iff (.of k[X]) P (1-Polynomial.X)).mp h (by
      change (evalRingHom (1:k)) (1-Polynomial.X) = 0
      simp)
  have h : u * g (1-Polynomial.X) = g Polynomial.X := by
    apply IsFractionRing.injective ((line k).S.presheaf.stalk P) (line k).S.functionField
    rw [map_mul]
    change germ (line k) P u * germ (line k) P (g (1-Polynomial.X)) = germ (line k) P (g Polynomial.X)
    rw [hu]
    exact (congrArg (t * ·) (to_generic (.of k[X]) P (1-Polynomial.X))).trans
      (ht.trans (to_generic (.of k[X]) P Polynomial.X).symm)
  exact hn (isUnit_of_mul_isUnit_right (h.symm ▸ hx))

/-- The lower half of the proposed estimate forces regularity upstairs,
already by testing primes on the source. For a regular source those primes
themselves supply the discrepancy test, so this argument needs no resolution. -/
theorem section_of_lower [IsAlgClosed k] {U : Variety k} (hU : Regular U)
    {K B : Divisor U} (hs : SubPair K B) (g : U.F)
    (h : ∀ v d, PairDiscrepancy K B v d → 0 ≤ v g) :
    IsSection (0 : Divisor U) ⊤ 1 g := by
  right
  intro P _
  let i := Modification.identity U
  have hk : PushesTo i K K := fun Q E h => congrArg K (Subtype.ext h)
  have hd : PullbackCoeff i (K+B) P ((K+B) P) := by
    obtain ⟨V,n,c,f,hV,hf,hD⟩ := hs.2.2.localData P.val
    exact ⟨V,n,c,f,hV,hf,hD,hD _ hV⟩
  have hp : PairDiscrepancy K B (fun f => (ord P (i.pull f) : ℝ)) (1+K P-(K+B) P) :=
    ⟨hs,centered_prime i hs.1 P,
      fun _ ht => prime_test_upper i hs.1 K B hs K hs.2.1 hk P _ hd ht,
      fun _ hu => hu (test_of_regular_prime i hU hs.1 K B K hs.2.1 hk hs.2.2 P _ hd)⟩
  have h' : (0:ℝ) ≤ (ord P g : ℝ) := h _ _ hp
  norm_cast at h'
  simpa using h'

/-- A normal source and affine nonnormal target satisfying all hypotheses
of the proposed order bound, but with no such bound. -/
theorem counterexample [IsAlgClosed k] :
    ∃ (U W : Variety k) (a : Modification U W) (_ : IsAffine W.S)
      (K B : Divisor U) (_ : SubPair K B) (_ : Klt K B) (f : W.F),
      IsSection (0 : Divisor W) ⊤ 1 f ∧
      ¬ (∃ C : ℝ, 0 ≤ C ∧ ∀ v d, PairDiscrepancy K B v d →
        0 ≤ v (a.pull f) ∧ v (a.pull f) ≤ C*d) := by
  obtain ⟨a,he⟩ := modification k
  have h := regular_line k
  obtain ⟨K,hK⟩ := canonicalExists (line k) h.normal
  have hs : SubPair K 0 := ⟨h.normal,hK,h.realCartier _⟩
  have hpush : PushesTo (.identity (line k)) K K := fun Q E h => congrArg K (Subtype.ext h)
  have hpull : PullsTo (.identity (line k)) (K+0) (K+0) := by
    intro P
    obtain ⟨V,r,c,f,hv,hf,hD⟩ := hs.2.2.localData P.val
    exact ⟨V,r,c,f,hv,hf,hD,hD P hv⟩
  have hk := (kltOnResolution K 0 hs (.identity (line k)) h.normal K 0 hK hpush hpull
    h.snc_zero).mpr (fun _ => zero_lt_one)
  refine ⟨line k,curve k,a,inferInstance,K,0,hs,hk,fraction k,downstairs k,?_⟩
  rintro ⟨_,_,hc⟩
  exact upstairs k a he (section_of_lower k h hs _ (fun v d hd => (hc v d hd).1))

end BCHM.Graphs.Nodal
end
