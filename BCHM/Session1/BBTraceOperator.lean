module

public import BCHM.Comparison
public import BCHM.Session1.BBJetBig
public import BCHM.Session1.BBRegularFrame
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSpecialization

section


/-! Monomial expansions in local parameters over the image of Frobenius. -/
@[expose] public noncomputable section
open IsLocalRing
open scoped Classical
universe u
namespace BCHM.BB
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {n q : ℕ}

theorem invertInPowerRing {S : Type u} [CommRing S] [Algebra S A]
    (T : Subalgebra S A) (hq : 0 < q) (h : ∀ b : A, b^q ∈ T)
    {b c : A} (hb : b ∈ T) (he : b*c = 1) : c ∈ T := by
  have e : b^(q-1) * c^q = c := by
    nth_rw 2 [← Nat.sub_add_cancel hq]
    rw [pow_succ, ← mul_assoc, ← mul_pow, he, one_pow, one_mul]
  exact e ▸ T.mul_mem (T.pow_mem hb _) (h c)

theorem fgOverPowers [Algebra.EssFiniteType k A] (R : Subalgebra k A)
    (hq : 0 < q) (h : ∀ b : A, b^q ∈ R) : Module.Finite R A := by
  have hf : Algebra.EssFiniteType R A := Algebra.EssFiniteType.of_comp k R A
  obtain ⟨s,hs⟩ := (Algebra.essFiniteType_iff R A).mp hf
  let T := Algebra.adjoin R (s : Set A)
  have he : T = ⊤ := by
    refine eq_top_iff.mpr fun a _ => ?_
    obtain ⟨b,hb,hu,ha⟩ := hs a
    obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp hu
    have hT : ∀ d : A, d^q ∈ T := fun d => T.algebraMap_mem (⟨d^q,h d⟩ : R)
    have hc' : c ∈ T := invertInPowerRing T hq hT hb hc
    simpa only [mul_assoc,hc,mul_one] using T.mul_mem ha hc'
  have hi (b : A) (_ : b ∈ (s : Set A)) : IsIntegral R b :=
    IsIntegral.of_pow hq (show IsIntegral R (algebraMap R A (⟨b^q,h b⟩ : R)) from
      isIntegral_algebraMap)
  have ht : T.toSubmodule.FG := fg_adjoin_of_finite s.finite_toSet hi
  rw [he,Algebra.top_toSubmodule] at ht
  exact ⟨ht⟩

private theorem adjoinParameters [Algebra.EssFiniteType k A] [IsLocalRing A]
    (hz : ∀ a : A, ∃ c : k, a-algebraMap k A c ∈ maximalIdeal A)
    (x : Fin n → A) (hx : Ideal.span (Set.range x) = maximalIdeal A)
    (hq : 0 < q) :
    Algebra.adjoin k (Set.range x ∪ Set.range fun b : A => b^q) = ⊤ := by
  let R := Algebra.adjoin k (Set.range x ∪ Set.range fun b : A => b^q)
  have h (b : A) : b^q ∈ R := Algebra.subset_adjoin (Or.inr ⟨b,rfl⟩)
  have := fgOverPowers R hq h
  have hunit (r : R) (hu : IsUnit (r : A)) : IsUnit r := by
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hu
    exact isUnit_iff_exists_inv.mpr ⟨⟨b,invertInPowerRing R hq h r.property hb⟩,Subtype.ext hb⟩
  have : IsLocalRing R := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a =>
    (IsLocalRing.isUnit_or_isUnit_one_sub_self (a : A)).imp (hunit a) (hunit (1-a))
  let N := LinearMap.range (Algebra.linearMap R A)
  have hm : maximalIdeal A ≤ (maximalIdeal R).map (algebraMap R A) := by
    rw [← hx]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    let t : R := ⟨x i,Algebra.subset_adjoin (Or.inl (Set.mem_range_self i))⟩
    have ht : t ∈ maximalIdeal R := by
      rw [mem_maximalIdeal,mem_nonunits_iff]
      intro hu
      have hi : x i ∈ maximalIdeal A := hx ▸ Ideal.subset_span (Set.mem_range_self i)
      exact (mem_nonunits_iff.mp hi) (hu.map (algebraMap R A))
    exact Ideal.mem_map_of_mem (algebraMap R A) ht
  have hle : (⊤ : Submodule R A) ≤ N ⊔ maximalIdeal R • (⊤ : Submodule R A) := by
    intro a _
    obtain ⟨c,hc⟩ := hz a
    refine Submodule.mem_sup.mpr ⟨_,⟨algebraMap k R c,rfl⟩,_,?_,
      show algebraMap k A c + (a-algebraMap k A c) = a by ring⟩
    rw [Ideal.smul_top_eq_map]
    exact hm hc
  have e : (⊤ : Submodule R A) ≤ N :=
    Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (ringJacobson_eq_maximalIdeal R).symm.le hle
  refine eq_top_iff.mpr fun a _ => ?_
  obtain ⟨b,rfl⟩ := e (show a ∈ (⊤ : Submodule R A) from trivial)
  exact b.property

def expands (x : Fin n → A) (q : ℕ) (a : A) : Prop :=
  ∃ b : (Fin n → Fin q) → A, a = ∑ i, b i ^ q * ∏ j, x j ^ (i j).val

theorem expandsTerm (x : Fin n → A) (hq : 0 < q) (a : A) (i : Fin n → ℕ) :
    expands x q (a^q * ∏ j, x j ^ i j) := by
  let r (j) : Fin q := ⟨i j % q,Nat.mod_lt _ hq⟩
  let b := a * ∏ j, x j ^ (i j / q)
  refine ⟨fun l => if l = r then b else 0,?_⟩
  rw [Finset.sum_eq_single r]
  · unfold b
    simp only [↓reduceIte]
    rw [mul_pow, ← Finset.prod_pow, mul_assoc,
      ← Finset.prod_mul_distrib]
    refine congrArg (a^q * ·) (Finset.prod_congr rfl fun j _ => ?_)
    rw [← pow_mul,← pow_add]
    exact congrArg (fun m : ℕ => x j ^ m) (by
      change i j = (i j / q)*q + i j%q
      rw [Nat.mul_comm,add_comm,Nat.mod_add_div])
  · intro l _ hl
    simp [hl, zero_pow hq.ne']
  · simp

theorem powerExpansion [Algebra.EssFiniteType k A] [IsLocalRing A]
    (hz : ∀ a : A, ∃ c : k, a-algebraMap k A c ∈ maximalIdeal A)
    (x : Fin n → A) (hx : Ideal.span (Set.range x) = maximalIdeal A)
    (hq : 1 < q) (hc : ∀ a b : A, (a+b)^q = a^q + b^q)
    (hp : ∀ c : k, ∃ t : k, t^q = c) (a : A) :
    ∃ b : (Fin n → Fin q) → A, a = ∑ i, b i ^ q * ∏ j, x j ^ (i j).val := by
  have hq' : 0 < q := Nat.zero_lt_of_lt hq
  have hzero (a : A) : expands x q (a^q) := by
    simpa using expandsTerm x hq' a (fun _ => 0)
  have hadd {a b : A} (h : expands x q a) (h' : expands x q b) : expands x q (a+b) := by
    obtain ⟨f,rfl⟩ := h
    obtain ⟨g,rfl⟩ := h'
    exact ⟨fun i => f i+g i,by simp only [hc,add_mul,Finset.sum_add_distrib]⟩
  have hsum {ι : Type} [Fintype ι] (f : ι → A) (h : ∀ i, expands x q (f i)) :
      expands x q (∑ i, f i) := by
    suffices ∀ s : Finset ι, expands x q (∑ i ∈ s, f i) from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [zero_pow hq'.ne'] using hzero 0
    | @insert i s hi ih => rw [Finset.sum_insert hi]; exact hadd (h i) ih
  have hmem : a ∈ Algebra.adjoin k (Set.range x ∪ Set.range fun b : A => b^q) :=
    (adjoinParameters hz x hx hq').ge trivial
  change expands x q a
  induction hmem using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ⟨i,rfl⟩ | ⟨a,rfl⟩
    · simpa using expandsTerm x hq' 1 (fun j => if j = i then 1 else 0)
    exact hzero a
  | algebraMap c =>
    obtain ⟨t,rfl⟩ := hp c
    rw [map_pow]
    exact hzero _
  | add z w _ _ h h' => exact hadd h h'
  | mul z w _ _ h h' =>
    obtain ⟨f,rfl⟩ := h
    obtain ⟨g,rfl⟩ := h'
    rw [Finset.sum_mul]
    apply hsum
    intro i
    rw [Finset.mul_sum]
    apply hsum
    intro j
    rw [mul_mul_mul_comm, ← mul_pow, ← Finset.prod_mul_distrib]
    simp only [← pow_add]
    exact expandsTerm x hq' _ _

end BCHM.BB
end
end

section


/-! Frobenius coordinates give generators of the top differential lattice. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.BB
variable {A R : Type u} [CommRing A] [CommRing R] {n q : ℕ}

def PowerCoordinates (x : Fin n → A) (q : ℕ) : Prop :=
  ∀ a : A, ∃ b : (Fin n → Fin q) → A, a = ∑ i, b i ^ q * ∏ j, x j ^ (i j).val

theorem PowerCoordinates.localize [Algebra A R] (M : Submonoid A) [IsLocalization M R]
    (hq : 0 < q) {x : Fin n → A} (h : PowerCoordinates x q) :
    PowerCoordinates (fun i => algebraMap A R (x i)) q := by
  intro z
  let f := algebraMap A R
  obtain ⟨⟨a,t⟩,he⟩ := IsLocalization.surj M z
  change z * f t = f a at he
  obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp (IsLocalization.map_units R t)
  obtain ⟨b,hb⟩ := h (a * t.val^(q-1))
  refine ⟨fun i => c * f (b i),?_⟩
  calc
    z = c^q * f (a * t.val^(q-1)) := by
      have hq' : q = (q-1)+1 := (Nat.sub_add_cancel hq).symm
      rw [map_mul,map_pow,← he,mul_assoc, ← pow_succ', ← hq',mul_left_comm,
        ← mul_pow,mul_comm c,show f t * c = 1 from hc, one_pow,mul_one]
    _ = _ := by
      rw [hb,map_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [f,map_mul,map_prod,map_pow,mul_pow,mul_assoc]

variable (k : Type u) [Field k] {F : Type u} [Field F] [Algebra k F]

def wedgeDeriv (x : Fin n → F) :=
  exteriorPower.ιMulti F n fun i => KaehlerDifferential.D k F (x i)

private theorem wedgeCombination (x : Fin n → F) (c : Fin n → Fin n → F) :
    exteriorPower.ιMulti F n (fun i => ∑ j, c i j • KaehlerDifferential.D k F (x j)) =
      (Matrix.of c).det • wedgeDeriv k x := by
  let e := Pi.basisFun F (Fin n)
  let v := fun i => KaehlerDifferential.D k F (x i)
  let f := (exteriorPower.ιMulti F n).compLinearMap (e.constr F v)
  have he : f e = wedgeDeriv k x := by simp [f, Function.comp_def, wedgeDeriv, v]
  have hf : f = e.det.smulRight (f e) := by
    refine Module.Basis.ext_alternating e fun i h => ?_
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change f (e ∘ σ) = (e.det.smulRight (f e)) (e ∘ σ)
    simp [AlternatingMap.map_perm,Module.Basis.det_self]
  have hc : f c = (Matrix.of c).det • wedgeDeriv k x := by
    conv_lhs => rw [hf]
    simp only [AlternatingMap.smulRight_apply,he]
    rw [show e.det c = _ from Pi.basisFun_det_apply c]
  change exteriorPower.ιMulti F n _ = _ at hc
  convert hc using 2
  ext i
  change _ = e.constr F v (c i)
  rw [Module.Basis.constr_apply_fintype]
  simp [e,v]

theorem PowerCoordinates.wedge [Algebra R F] (hq : (q : F) = 0)
    {x : Fin n → R} (h : PowerCoordinates x q) (w : Fin n → R) :
    ∃ d : R, wedgeDeriv k (fun i => algebraMap R F (w i)) =
      algebraMap R F d • wedgeDeriv k (fun i => algebraMap R F (x i)) := by
  let ι := algebraMap R F
  let D := KaehlerDifferential.D k F
  letI : Module R Ω[F⁄k] := Module.compHom _ ι
  let M := Submodule.span R (Set.range fun i => D (ι (x i)))
  have smul (a : R) {v : Ω[F⁄k]} (hv : v ∈ M) : ι a • v ∈ M := by
    exact M.smul_mem a hv
  have prod (a b : R) (ha : D (ι a) ∈ M) (hb : D (ι b) ∈ M) : D (ι (a*b)) ∈ M := by
    rw [map_mul,Derivation.leibniz]
    exact M.add_mem (smul _ hb) (smul _ ha)
  have pow (j : Fin n) (r : ℕ) : D (ι (x j ^ r)) ∈ M := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ]
      exact prod _ _ ih (Submodule.subset_span (Set.mem_range_self _))
  have mono (i : Fin n → Fin q) (S : Finset (Fin n)) :
      D (ι (∏ j ∈ S, x j ^ (i j).val)) ∈ M := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact prod _ _ (pow _ _) ih
  have hall (a : R) : D (ι a) ∈ M := by
    obtain ⟨b,hb⟩ := h a
    rw [hb,map_sum,map_sum]
    apply M.sum_mem
    intro i _
    refine prod _ _ ?_ (mono _ _)
    rw [map_pow,Derivation.leibniz_pow,← Nat.cast_smul_eq_nsmul F,hq,zero_smul]
    exact M.zero_mem
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun R).mp (hall (w i))
  refine ⟨(Matrix.of c).det,?_⟩
  have he (i) : D (ι (w i)) = ∑ j, ι (c i j) • D (ι (x j)) := by
    rw [← hc]
    rfl
  change exteriorPower.ιMulti F n (fun i => D (ι (w i))) =
    ι (Matrix.of c).det • wedgeDeriv k (fun i => ι (x i))
  rw [funext he, RingHom.map_det]
  exact wedgeCombination k (fun i => ι (x i)) (fun i j => ι (c i j))

theorem PowerCoordinates.frame (hq : (q : F) = 0)
    {x : Fin n → F} (h : PowerCoordinates x q) (ω : ⋀[F]^n Ω[F⁄k]) :
    ∃ a : F, ω = a • wedgeDeriv k x := by
  have htop : (⊤ : Submodule F (⋀[F]^n Ω[F⁄k])) ≤ F ∙ wedgeDeriv k x := by
    rw [← exteriorPower.ιMulti_span_of_span F n _ (KaehlerDifferential.span_range_derivation k F),
      Submodule.span_le]
    rintro _ ⟨v,hv,rfl⟩
    choose w hw using fun i => (show Set.range v ⊆ _ from hv) (Set.mem_range_self i)
    rw [← funext hw]
    obtain ⟨d,hd⟩ := h.wedge k hq w
    exact Submodule.mem_span_singleton.mpr ⟨d,hd.symm⟩
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (htop (show ω ∈ ⊤ from trivial))
  exact ⟨a,ha.symm⟩

end BCHM.BB
end
end

section


/-! Frobenius coordinates on a regular local ring and its localizations. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical nonZeroDivisors
universe u
namespace BCHM.BB
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}
    [LocallyOfFiniteType X.toSpec] {p n q : ℕ}

private theorem residueLift (x : X.S) (hc : IsClosed ({x} : Set X.S)) :
    ∀ a : X.S.presheaf.stalk x, ∃ c : k, a - baseStalk x c ∈ maximalIdeal _ := by
  let f := pointOfClosedPoint X.toSpec x hc
  have he : f (closedPoint k) = x := pointOfClosedPoint_apply ..
  have hf : f ≫ X.toSpec = 𝟙 _ := pointOfClosedPoint_comp ..
  rw [← he]
  intro a
  let ρ := Scheme.stalkClosedPointTo f
  let c : k := ρ a
  let t := (Scheme.ΓSpecIso (.of k)).inv c
  let y := closedPoint k
  let b := X.S.presheaf.germ ⊤ (f y) (Opens.mem_top _) (X.toSpec.appTop t)
  have hb : ρ b = c := by
    change (stalkClosedPointIso (.of k)).hom (f.stalkMap y b) = c
    unfold b
    refine (congrArg (stalkClosedPointIso (.of k)).hom
      (f.germ_stalkMap_apply ⊤ y (Opens.mem_top _) (X.toSpec.appTop t))).trans ?_
    change (stalkClosedPointIso (.of k)).hom ((Spec (.of k)).presheaf.germ ⊤ y
      (Opens.mem_top _) ((f ≫ X.toSpec).appTop t)) = c
    rw [hf]
    change ((Spec (.of k)).presheaf.germ ⊤ y trivial ≫
      (stalkClosedPointIso (.of k)).hom) t = c
    rw [germ_stalkClosedPointIso_hom]
    exact (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.apply_symm_apply c
  refine ⟨c,?_⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  apply (hu.map ρ.hom).ne_zero
  change ρ.hom (a-b) = 0
  rw [map_sub, show ρ.hom b = c from hb]
  exact sub_self _

theorem coordinatesAtClosed [CharP k p] (hp : p.Prime) (hd : topologicalKrullDim X.S = n)
    (x : X.S) (hs : IsRegularLocalRing (X.S.presheaf.stalk x))
    (hc : IsClosed ({x} : Set X.S)) (e : ℕ) (he : 0 < e) :
    ∃ w : Fin n → X.S.presheaf.stalk x, PowerCoordinates w (p^e) := by
  let A := X.S.presheaf.stalk x
  let I := maximalIdeal A
  obtain ⟨S,hcard,hS⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank I.fg_of_isNoetherianRing
  have hdim : (S.card : WithBot ℕ∞) ≤ n := by
    rw [hcard, IsRegularLocalRing.spanFinrank_maximalIdeal, ringKrullDim_stalk_eq_coheight,
      ← hd, topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
    exact Order.coheight_le_krullDim x
  have hle : S.card ≤ n := by exact_mod_cast hdim
  let t : Fin n → A := fun i => if h : i.val < S.card then (S.equivFin.symm ⟨i.val,h⟩).val else 0
  have ht : Ideal.span (Set.range t) = I := by
    refine le_antisymm (Ideal.span_le.mpr ?_) ?_
    · rintro _ ⟨i,rfl⟩
      dsimp [t]
      split
      · rw [← hS]
        exact Submodule.subset_span (S.equivFin.symm _).property
      exact I.zero_mem
    · rw [← hS]
      apply Submodule.span_mono
      intro y hy
      let i := S.equivFin ⟨y,hy⟩
      refine ⟨⟨i.val,i.isLt.trans_le hle⟩,?_⟩
      change (if h : i.val < S.card then (S.equivFin.symm ⟨i.val,h⟩).val else 0) = y
      rw [dif_pos i.isLt]
      exact congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨y,hy⟩)
  let : Algebra k A := (baseStalk x).toAlgebra
  have : Algebra.EssFiniteType k A := RingHom.essFiniteType_algebraMap.mp (finiteStalk x)
  have : Fact p.Prime := ⟨hp⟩
  have : CharP A p := CharP.of_ringHom_of_ne_zero (algebraMap k A) p hp.ne_zero
  refine ⟨t,powerExpansion (k := k) (residueLift x hc) t ht
    (one_lt_pow₀ hp.one_lt he.ne') (fun a b => add_pow_char_pow ..) ?_⟩
  intro c
  obtain ⟨b,hb⟩ := (IsAlgClosed.exists_pow_nat_eq c (pow_pos hp.pos e))
  exact ⟨b,hb⟩

omit [LocallyOfFiniteType X.toSpec] [IsAlgClosed k] in
theorem localizedCoordinates {x : X.S} {w : Fin n → X.S.presheaf.stalk x}
    (hq : 0 < q) (h : PowerCoordinates w q) {y : X.S} (hy : y ⤳ x) :
    ∃ v : Fin n → X.S.presheaf.stalk y, PowerCoordinates v q ∧
      (fun i => algebraMap _ X.S.functionField (v i)) =
        (fun i => algebraMap _ X.S.functionField (w i)) := by
  let A := X.S.presheaf.stalk x
  let R := X.S.presheaf.stalk y
  let : Algebra A R := (X.S.presheaf.stalkSpecializes hy).hom.toAlgebra
  have : IsLocalization.AtPrime R ((maximalIdeal R).under A) :=
    Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes hy
  refine ⟨_,h.localize ((maximalIdeal R).under A).primeCompl hq,?_⟩
  ext i
  have e := X.S.presheaf.stalkSpecializes_comp (genericPoint_specializes y) hy
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) (w i)

omit [LocallyOfFiniteType X.toSpec] [IsAlgClosed k] in
theorem genericCoordinates {x : X.S} {w : Fin n → X.S.presheaf.stalk x}
    (hq : 0 < q) (h : PowerCoordinates w q) :
    PowerCoordinates (fun i => algebraMap _ X.S.functionField (w i)) q :=
  h.localize (X.S.presheaf.stalk x)⁰ hq

end BCHM.BB
end
end

section


/-! Rational trace in a system of Frobenius coordinates.
Uniqueness of the rational Cartier operator lets one compute in different
regular charts at different primes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BB
open Comparison
variable {k : Type u} [Field k] {X : Variety k} {n p q : ℕ}
attribute [local instance] Variety.scalars

private theorem valueOfChart (hx : IsNormal X.S) (K : Frame X n) {x : X.S}
    (w : Fin n → X.S.presheaf.stalk x) (hq : 0 < q) (hchar : (q : X.F) = 0)
    (hw : PowerCoordinates w q) (a : X.F) (ha : K.ω = a • wedge X
      (fun i => algebraMap _ X.S.functionField (w i))) : LocalEquation K.K x a := by
  have ha0 : a ≠ 0 := fun h => K.nz (by rw [ha,h,zero_smul])
  apply equationOfOrder K.K x a ha0
  intro P hp
  obtain ⟨v,hv,he⟩ := localizedCoordinates hq hw hp
  rw [← he] at ha
  let R := X.S.presheaf.stalk P.val
  let ι := algebraMap R X.S.functionField
  let z := fun i => ι (v i)
  have hω : wedge X z = a⁻¹ • K.ω := by rw [ha,inv_smul_smul₀ ha0]
  obtain ⟨m,hm,hmin⟩ := K.coeff P
  have hge := hmin.2 (show ord P a⁻¹ ∈ _ from
    ⟨z,a⁻¹,fun i => ⟨v i,rfl⟩,inv_ne_zero ha0,hω,rfl⟩)
  obtain ⟨y,b,hy,hb,hb',he'⟩ := hmin.1
  choose t ht using fun i => hy i
  obtain ⟨d,hd⟩ := hv.wedge (F := X.F) k hchar t
  have h : b = ι d * a⁻¹ := by
    apply smul_left_injective X.F K.nz
    change b • K.ω = (ι d * a⁻¹) • K.ω
    rw [← hb',mul_smul,← hω,← funext ht]
    exact hd
  have hd0 : d ≠ 0 := by intro hd'; apply hb; rw [h,hd',map_zero,zero_mul]
  have hnonneg : 0 ≤ ord P (ι d) := Scheme.ord_algebraMap_nonneg hd0
  rw [h,ord,Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero hd0) (inv_ne_zero ha0),
    Scheme.ord_inv] at he'
  rw [ord,Scheme.ord_inv] at hge
  unfold ord ι R at hnonneg
  rw [hm,ord]
  exact congrArg Int.cast (show m = Scheme.ord a P.val by omega)

def Extracts (K : Frame X n) (q : ℕ) (T : X.F →+ X.F) : Prop :=
  (∀ s t, T (s^q*t) = s*T t) ∧
  ∀ (z : Fin n → X.F) (a : X.F), K.ω = a • wedge X z →
    ∀ (s : X.F) (b : (Fin n → Fin q) → X.F) (j : Fin q), j.val+1 = q →
      a*s = ∑ i, (b i)^q * ∏ l, z l ^ (i l).val → a*T s = b (fun _ => j)

variable [IsAlgClosed k] [LocallyOfFiniteType X.toSpec] [CharP k p]

theorem rationalOperator (hp : p.Prime) (K : Frame X n)
    (e : ℕ) (he : 0 < e) (x : X.S) (hs : IsRegularLocalRing (X.S.presheaf.stalk x))
    (hc : IsClosed ({x} : Set X.S)) :
    ∃ T : X.F →+ X.F, Extracts K (p^e) T := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP X.F p := CharP.of_ringHom_of_ne_zero (algebraMap k X.F) p hp.ne_zero
  let q := p^e
  have hq : 0 < q := pow_pos hp.pos e
  have hchar : (q : X.F) = 0 := by simp [q,CharP.cast_eq_zero X.F p,zero_pow he.ne']
  choose T hT using fun s => (traceUnique hp K e s).exists
  have rule (z : Fin n → X.F) (a : X.F) (ha : K.ω = a • wedge X z)
      (s : X.F) (b : (Fin n → Fin q) → X.F) (j : Fin q) (hj : j.val+1 = q)
      (h : a*s = ∑ i, (b i)^q * ∏ l, z l ^ (i l).val) : a*T s = b (fun _ => j) := by
    have h₀ : a ≠ 0 := fun h₀ => K.nz (by rw [ha,h₀,zero_smul])
    have ht : Trace K q s (b (fun _ => j)/a) :=
      ⟨z,a,b,j,hj,ha,h,mul_div_cancel₀ _ h₀⟩
    rw [(traceUnique hp K e s).unique (hT s) ht,mul_div_cancel₀ _ h₀]
  obtain ⟨w,hw⟩ := coordinatesAtClosed hp K.dim x hs hc e he
  let z := fun i => algebraMap _ X.S.functionField (w i)
  have hz : PowerCoordinates z q := genericCoordinates hq hw
  obtain ⟨a,ha⟩ := hz.frame k hchar K.ω
  have ha0 : a ≠ 0 := fun h => K.nz (by rw [ha,h,zero_smul])
  let j : Fin q := ⟨q-1,by omega⟩
  have hj : j.val + 1 = q := Nat.sub_add_cancel hq
  have hadd (s t : X.F) : T (s+t) = T s + T t := by
    obtain ⟨b,hb⟩ := hz (a*s)
    obtain ⟨c,hc⟩ := hz (a*t)
    apply mul_left_cancel₀ ha0
    rw [mul_add,rule z a ha s b j hj hb,rule z a ha t c j hj hc]
    apply rule z a ha (s+t) (fun i => b i+c i) j hj
    simp only [mul_add,hb,hc,q,add_pow_char_pow,add_mul,Finset.sum_add_distrib]
  let T' : X.F →+ X.F := {
    toFun := T
    map_add' := hadd
    map_zero' := by simpa using (add_left_cancel (show T 0 + T 0 = T 0 + 0 by
      rw [← hadd,zero_add,add_zero])) }
  refine ⟨T',?_,rule⟩
  intro s t
  change T (s^q*t) = s*T t
  obtain ⟨b,hb⟩ := hz (a*t)
  apply mul_left_cancel₀ ha0
  rw [mul_left_comm a s,rule z a ha t b j hj hb]
  apply rule z a ha _ (fun i => s*b i) j hj
  rw [mul_left_comm,hb,Finset.mul_sum]
  simp only [mul_pow,mul_assoc]

omit [IsAlgClosed k] [LocallyOfFiniteType X.toSpec] [CharP k p] in
theorem Extracts.onStalk (K : Frame X n) {T : X.F →+ X.F} (hT : Extracts K q T)
    (hq : 0 < q) (x : X.S) (w : Fin n → X.S.presheaf.stalk x) (hw : PowerCoordinates w q)
    (a : X.F) (ha : K.ω = a • wedge X (fun i => algebraMap _ X.S.functionField (w i))) :
    let R := X.S.presheaf.stalk x
    let ι := algebraMap R X.S.functionField
    (∀ r : R, T (a^(q-1)*ι r) ∈ Set.range ι) ∧ (∃ v : R, T (a^(q-1)*ι v) = 1) := by
  let R := X.S.presheaf.stalk x
  let ι := algebraMap R X.S.functionField
  let j : Fin q := ⟨q-1,by omega⟩
  let J : Fin n → Fin q := fun _ => j
  have hj : j.val + 1 = q := Nat.sub_add_cancel hq
  have ha0 : a ≠ 0 := fun h => K.nz (by rw [ha,h,zero_smul])
  have h (r : R) (b : (Fin n → Fin q) → R) (hb : r = ∑ i, (b i)^q * ∏ l, w l ^ (i l).val) :
      T (a^(q-1)*ι r) = ι (b J) := by
    apply mul_left_cancel₀ ha0
    apply hT.2 _ a ha _ (fun i => a * ι (b i)) j hj
    rw [← mul_assoc,← pow_succ', Nat.sub_add_cancel hq,hb,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ι,R,map_mul,map_prod,map_pow,mul_pow,mul_assoc]
  constructor
  · intro r
    obtain ⟨b,hb⟩ := hw r
    exact ⟨b J,(h r b hb).symm⟩
  · let b : (Fin n → Fin q) → R := fun i => if i = J then 1 else 0
    exact ⟨_,(h _ b rfl).trans (by simp [b])⟩

theorem chartAtRegular (hx : IsNormal X.S) (hp : p.Prime)
    (K : Frame X n) (e : ℕ) (he : 0 < e) (x : X.S)
    (hs : IsRegularLocalRing (X.S.presheaf.stalk x)) (hc : IsClosed ({x} : Set X.S)) :
    ∃ (a : X.F) (w : Fin n → X.S.presheaf.stalk x), PowerCoordinates w (p^e) ∧
      K.ω = a • wedge X (fun i => algebraMap _ X.S.functionField (w i)) ∧ LocalEquation K.K x a := by
  have : CharP X.F p := CharP.of_ringHom_of_ne_zero (algebraMap k X.F) p hp.ne_zero
  have hq : 0 < p^e := pow_pos hp.pos e
  have hchar : ((p^e : ℕ) : X.F) = 0 := by simp [CharP.cast_eq_zero X.F p,zero_pow he.ne']
  obtain ⟨w,hw⟩ := coordinatesAtClosed hp K.dim x hs hc e he
  have h := genericCoordinates hq hw
  obtain ⟨a,ha⟩ := h.frame k hchar K.ω
  exact ⟨a,w,hw,ha,valueOfChart hx K w hq hchar hw a ha⟩

end BCHM.BB
end
end
