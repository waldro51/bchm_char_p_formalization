module

public import BCHM.Divisors
public import BCHM.Session3.ParameterForms
import BCHM.Session4.Perturb
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Abel
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

/-! A logarithmic differential with a simple pole on a prime over the
centre detects the SNC locus of a dlt pair. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}
    {K B : Divisor X} {n : ℕ}
attribute [local instance] Variety.scalars

private theorem local_nonnegative {a : Modification Y X} (hx : IsNormal X.S) {E : Prime Y}
    {D : Divisor X} {d : ℝ} (h : PullbackCoeff a D E d)
    (hn : ∀ Q : Prime X, a.f E.val ∈ Q.locus → 0 ≤ D Q) : 0 ≤ d := by
  let V : X.S.Opens := ⟨(support ((-D) ⊔ 0))ᶜ,
    (Session4.supportClosed ((-D) ⊔ 0)).isOpen_compl⟩
  have hv : a.f E.val ∈ V := by
    intro he
    obtain ⟨Q,hQ,hm⟩ := Set.mem_iUnion₂.mp he
    exact Finsupp.mem_support_iff.mp hQ (by
      rw [Finsupp.sup_apply,Finsupp.neg_apply,Finsupp.zero_apply,sup_eq_right.mpr
        (neg_nonpos.mpr (hn Q hm))])
  obtain ⟨W,r,c,f,hw,hf,he,hd⟩ := h
  have h' : PullbackCoeff a (D ⊔ 0) E d := by
    refine ⟨V ⊓ W,r,c,f,⟨hv,hw⟩,hf,fun Q hQ => ?_,hd⟩
    have hge : 0 ≤ D Q := by
      by_contra! hlt
      apply hQ.1
      refine Set.mem_iUnion₂.mpr ⟨Q,Finsupp.mem_support_iff.mpr ?_,subset_closure rfl⟩
      rw [Finsupp.sup_apply,Finsupp.neg_apply,Finsupp.zero_apply,sup_eq_left.mpr
        (neg_nonneg.mpr hlt.le)]
      exact (neg_pos.mpr hlt).ne'
    rw [Finsupp.sup_apply,Finsupp.zero_apply,sup_eq_left.mpr hge,he Q hQ.2]
  exact h'.nonneg hx le_sup_right

theorem snc_of_contact (h : Dlt K B) (hd : topologicalKrullDim X.S = n)
    (ω : ⋀[X.F]^n (KaehlerDifferential k X.F)) (hω : ω ≠ 0)
    (hK : ∀ P : Prime X, ∃ m : ℤ, K P = (m : ℝ) ∧ IsLeast (frameOrders P ω) (-m))
    (a : Modification Y X) (hy : IsNormal Y.S)
    (L : Divisor Y) (hL : IsCanonical L) (hl : PushesTo a L K)
    (E : Prime Y) (t : Fin n → X.F) (ht : ∀ i, t i ≠ 0) (f : X.F) (hf : f ≠ 0)
    (hw : exteriorPower.ιMulti X.F n (fun i => D k X.F (t i)) = (f * ∏ i, t i) • ω)
    (hgood : ∀ P : Prime X, a.f E.val ∈ P.locus → B P ≠ 1 → ∀ i,
      t i ∈ Set.range (algebraMap (X.S.presheaf.stalk P.val) X.S.functionField) ∧ ord P (t i) = 0)
    (hcontact : 1 + L E + (ord E (a.pull f) : ℝ) ≤ 0) : SNCAt B (a.f E.val) := by
  have hx := h.1.2.1.1
  have hprod : ∏ i, t i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ht i)
  obtain ⟨D,hD,_⟩ := principalExists f hf
  have hloc (P : Prime X) (hP : a.f E.val ∈ P.locus) : 0 ≤ (K+B+D) P := by
    have := primeStalkDVR hx P
    obtain ⟨m,he,hm⟩ := hK P
    have ho : ord P (f * ∏ i, t i) = ord P f + ∑ i, ord P (t i) := by
      rw [ord,Scheme.ord_mul hf hprod,Scheme.ord_prod _ _ _ (fun i _ => ht i)]
      rfl
    rw [Finsupp.add_apply,Finsupp.add_apply,hD.2,he]
    by_cases h1 : B P = 1
    · have hh := determinant_order_bound hd P ω hω (-m) hm t _ (mul_ne_zero hf hprod) hw
      rw [ho] at hh
      have he' : (0 : ℤ) ≤ m + 1 + ord P f := by omega
      rw [h1]
      exact_mod_cast he'
    have hh := hm.2 (show ord P (f * ∏ i, t i) ∈ frameOrders P ω from
      ⟨t,_,fun i => (hgood P hP h1 i).1,mul_ne_zero hf hprod,hw,rfl⟩)
    rw [ho,Finset.sum_eq_zero (fun i _ => (hgood P hP h1 i).2),add_zero] at hh
    have hle : (-(m:ℝ)) ≤ ord P f := by exact_mod_cast hh
    have hpos : 0 ≤ B P := h.1.1 P
    linarith
  have heq : EquationOn D ⊤ f := ⟨hf,fun P _ => hD.2 P⟩
  obtain ⟨d,⟨M,hM,hm,hdisc⟩,hpos⟩ := h.1.2.2 Y hy a E
  have hh := (canonicalLift a hx hy K h.1.2.1.2.1).unique ⟨hM,hm⟩ ⟨hL,hl⟩
  subst M
  have hp := hdisc.add_smul (heq.pullCoeff a E trivial) 1
  rw [one_smul,one_mul] at hp
  have hnon := local_nonnegative hx hp hloc
  have hz : d = 0 := by linarith
  obtain ⟨V,hV,hzero⟩ := h.2
  exact hV _ (hzero Y hy a E ⟨L,hL,hl,hz ▸ hdisc⟩)

end BCHM.Directed
end

/-! A logarithmic coordinate of nonzero order in residue characteristic
zero, together with differential coordinates on the residue field, gives
a logarithmic differential of order exactly minus one. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}
    {K B : Divisor X} {n : ℕ}
attribute [local instance] Variety.scalars

private theorem wedge_split {M F : Type u} [Field F] [AddCommGroup M] [Module F M]
    (w : M [⋀^Fin (n+1)]→ₗ[F] (⋀[F]^(n+1) M))
    (v : Fin n → M) (x y : M) (a b : F) :
    w (Fin.cons (a • (b • x + y)) v) =
      a • (b • w (Fin.cons x v) + w (Fin.cons y v)) := by
  rw [← Fin.update_cons_zero (x := x),AlternatingMap.map_update_smul,
    AlternatingMap.map_update_add,AlternatingMap.map_update_smul,Fin.update_cons_zero,Fin.update_cons_zero]

set_option maxHeartbeats 1000000 in
private theorem dvr_contact [CharZero k] (hy : IsNormal Y.S)
    (hd : topologicalKrullDim Y.S = (n+1 : ℕ)) (E : Prime Y)
    (ω : ⋀[Y.F]^(n+1) (KaehlerDifferential k Y.F)) (hω : ω ≠ 0)
    (r : ℤ) (hr : IsLeast (frameOrders E ω) (-r))
    (p b : Y.S.presheaf.stalk E.val) (u : Fin n → Y.S.presheaf.stalk E.val)
    (hp : Irreducible p) (hb : IsUnit b) (hu : ∀ i, IsUnit (u i))
    (hs : letI := Y.stalkScalars E.val
          Submodule.span (Y.S.presheaf.stalk E.val)
            (Set.range fun i => D k _ (Fin.cons (α := fun _ => Y.S.presheaf.stalk E.val) p u i)) = ⊤)
    (z : ℤ) (hz : z ≠ 0)
    (t : Fin (n+1) → Y.F)
    (ht : t 0 = algebraMap _ Y.S.functionField b * algebraMap _ Y.S.functionField p ^ z)
    (hu' : ∀ i, t i.succ = algebraMap _ Y.S.functionField (u i))
    (f : Y.F)
    (hf : exteriorPower.ιMulti Y.F (n+1) (fun i => D k Y.F (t i)) =
      (f * ∏ i, t i) • ω) :
    f ≠ 0 ∧ 1 + r + ord E f = 0 := by
  have := primeStalkDVR hy E
  let R := Y.S.presheaf.stalk E.val
  let := Y.stalkScalars E.val
  have : IsScalarTower k R Y.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (Y.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top E.val) _).symm
  let j := algebraMap R Y.S.functionField
  let w := exteriorPower.ιMulti Y.F (n+1) (M := KaehlerDifferential k Y.F)
  let d := fun x : R => D k Y.F (j x)
  let v := fun i => d (u i)
  have hv (x : R) : (fun i => d (Fin.cons (α := fun _ => R) x u i)) = Fin.cons (d x) v := by
    funext i
    cases i using Fin.cases <;> simp [v]
  obtain ⟨g,hg⟩ := exists_smul_eq_of_finrank_eq_one (Y.topLine _ hd) hω (w (Fin.cons (d p) v))
  have hg' : g ≠ 0 := by
    have hne : w (Fin.cons (d p) v) ≠ 0 := by
      rw [← hv]
      exact generator_nonzero (Fin.cons p u) hs (Y.topLine _ hd)
    intro he
    exact hne (by rw [← hg,he,zero_smul])
  have hs' : w (fun i => d (Fin.cons (α := fun _ => Y.S.presheaf.stalk E.val) p u i)) = g • ω := by rw [hv,hg]
  have ho := hr.unique (parameter_frame_order hy E.val (Fin.cons p u) hs ω hω hg' hs' E
    (specializes_refl _))
  obtain ⟨c,hc⟩ := stalk_frame_unit E.val (Fin.cons p u) hs E (specializes_refl _) (Fin.cons b u)
  change w (fun i => d (Fin.cons (α := fun _ => R) b u i)) = j c • w (fun i => d (Fin.cons (α := fun _ => Y.S.presheaf.stalk E.val) p u i)) at hc
  rw [hv,hv] at hc
  let e : R := z * b + p*c
  have he : IsUnit e := by
    have hz' : IsUnit (z : R) := by
      simpa only [map_intCast] using (isUnit_iff_ne_zero.mpr
        (show (z : k) ≠ 0 by exact_mod_cast hz)).map (algebraMap k R)
    have hpc : p*c ∈ IsLocalRing.maximalIdeal R :=
      Ideal.mul_mem_right _ _ (show p ∈ IsLocalRing.maximalIdeal R from hp.not_isUnit)
    by_contra hn
    have hsub := (IsLocalRing.maximalIdeal R).sub_mem (show e ∈ IsLocalRing.maximalIdeal R from hn) hpc
    rw [show e - p*c = z * b by unfold e; abel] at hsub
    exact hsub (hz'.mul hb)
  have hp' : j p ≠ 0 := Scheme.algebraMap_functionField_ne_zero hp.ne_zero
  have he' : j e ≠ 0 := Scheme.algebraMap_functionField_ne_zero he.ne_zero
  have ht' : (fun i => D k Y.F (t i)) =
      Fin.cons (j p ^ z • ((j (z * b) / j p) • d p + d b)) v := by
    funext i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero,ht]
      exact logarithmic_expansion p b hp' z
    | succ i => rw [hu' i,Fin.cons_succ]
  change w _ = _ at hf
  rw [ht',wedge_split,hc,← hg,smul_smul,smul_smul,← add_smul,smul_smul] at hf
  have heq : f * ∏ i, t i = j p ^ z / j p * j e * g := by
    rw [smul_left_injective Y.F hω hf.symm]
    unfold e
    rw [map_add j,map_mul j p]
    field_simp
    <;> ring
  have hne := mul_ne_zero (mul_ne_zero (div_ne_zero (zpow_ne_zero z hp') hp') he') hg'
  have hff : f ≠ 0 := left_ne_zero_of_mul (heq.symm ▸ hne)
  have ht0 : t 0 ≠ 0 := by
    rw [ht]
    exact mul_ne_zero (Scheme.algebraMap_functionField_ne_zero hb.ne_zero) (zpow_ne_zero z hp')
  have ht1 (i : Fin n) : t i.succ ≠ 0 := by
    rw [hu']
    exact Scheme.algebraMap_functionField_ne_zero (hu i).ne_zero
  have hprod : ∏ i, t i ≠ 0 := right_ne_zero_of_mul (heq.symm ▸ hne)
  have hprod' : ord E (∏ i, t i) = z := by
    rw [Fin.prod_univ_succ,ord,Scheme.ord_mul ht0 (Finset.prod_ne_zero_iff.mpr (fun i _ => ht1 i)),
      Scheme.ord_prod _ _ _ (fun i _ => ht1 i),Finset.sum_eq_zero (fun i _ => by
        rw [hu' i, Scheme.ord_algebraMap_eq_zero_of_isUnit (hu i)]),add_zero,ht,
      Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero hb.ne_zero) (zpow_ne_zero z hp'),
      Scheme.ord_algebraMap_eq_zero_of_isUnit hb,zero_add,Scheme.ord_zpow_algebraMap_irreducible hp]
  have heo := congrArg (ord E) heq
  simp only [ord] at heo hprod' ho ⊢
  rw [Scheme.ord_mul hff hprod,hprod',Scheme.ord_mul
      (mul_ne_zero (div_ne_zero (zpow_ne_zero z hp') hp') he') hg',
    Scheme.ord_mul (div_ne_zero (zpow_ne_zero z hp') hp') he',
    Scheme.ord_div _ (zpow_ne_zero z hp') hp',Scheme.ord_zpow_algebraMap_irreducible hp,
    Scheme.ord_algebraMap_irreducible hp,Scheme.ord_algebraMap_eq_zero_of_isUnit he] at heo
  exact ⟨hff,by omega⟩

end BCHM.Directed
end

/-! Lifts of a transcendence basis and a uniformizer give differential
coordinates on a divisorial valuation ring in characteristic zero. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Directed
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {n : ℕ}

open Polynomial in
private theorem span_of_basis [CharZero k] (u : Fin n → F) (h : IsTranscendenceBasis k u) :
    Submodule.span F (Set.range fun i => D k F (u i)) = ⊤ := by
  let M := Submodule.span F (Set.range fun i => D k F (u i))
  let Q := M.mkQ
  let L := IntermediateField.adjoin k (Set.range u)
  have : Algebra.IsAlgebraic L F := h.isAlgebraic_field
  have hc (a : L) : Q (D k F (algebraMap L F a)) = 0 := by
    obtain ⟨a,ha⟩ := a
    change Q (D k F a) = 0
    induction ha using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact (Submodule.Quotient.mk_eq_zero M).mpr (Submodule.subset_span (Set.mem_range_self i))
    | algebraMap x => rw [Derivation.map_algebraMap,map_zero]
    | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,zero_add]
    | mul x y _ _ hx hy =>
      rw [Derivation.leibniz,map_add,map_smul,map_smul,hx,hy,smul_zero,smul_zero,zero_add]
    | inv x _ hx => rw [Derivation.leibniz_inv,map_smul,hx,smul_zero]
  have hd (x : F) (p : L[X]) :
      Q (D k F (aeval x p)) = aeval x (derivative p) • Q (D k F x) := by
    induction p using Polynomial.induction_on with
    | C a => rw [aeval_C,hc,derivative_C,map_zero,zero_smul]
    | add p q hp hq => rw [map_add,map_add,map_add,hp,hq,map_add,map_add,add_smul]
    | monomial n a hi =>
      rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,
        map_add (aeval x),map_mul (aeval x) _ Polynomial.X,aeval_X,
        map_mul (aeval x) _ Polynomial.X,aeval_X,
        Derivation.leibniz,map_add,map_smul,map_smul,hi,add_smul,
        smul_smul,mul_comm x,add_comm]
  apply top_unique
  rw [← span_range_derivation,Submodule.span_le]
  rintro _ ⟨x,rfl⟩
  have hn := Polynomial.Separable.aeval_derivative_ne_zero
    (Algebra.IsSeparable.isSeparable L x) (minpoly.aeval L x)
  have hz := hd x (minpoly L x)
  rw [minpoly.aeval,map_zero,map_zero] at hz
  exact (Submodule.Quotient.mk_eq_zero M).mp ((smul_eq_zero.mp hz.symm).resolve_left hn)

variable {Y : Variety k} [IsAlgClosed k]
attribute [local instance] Variety.scalars

private theorem parameters_dvr [CharZero k] (E : Prime Y) (hy : IsNormal Y.S)
    (p : Y.S.presheaf.stalk E.val) (hp : Irreducible p)
    (u : Fin n → Y.S.presheaf.stalk E.val)
    (hu : letI := Y.stalkScalars E.val
          letI : Algebra k (IsLocalRing.ResidueField (Y.S.presheaf.stalk E.val)) :=
            ((Scheme.ΓSpecIso (.of k)).inv ≫ Y.toSpec.appTop ≫ Y.S.Γevaluation E.val).hom.toAlgebra
          IsTranscendenceBasis k (fun i => IsLocalRing.residue _ (u i))) :
    letI := Y.stalkScalars E.val
    Submodule.span (Y.S.presheaf.stalk E.val)
      (Set.range fun i => D k _ (Fin.cons p u i)) = ⊤ := by
  have := primeStalkDVR hy E
  let R := Y.S.presheaf.stalk E.val
  let := Y.stalkScalars E.val
  have := Y.stalk_essFinite E.val
  let κ := IsLocalRing.ResidueField R
  let : Algebra k κ :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ Y.toSpec.appTop ≫ Y.S.Γevaluation E.val).hom.toAlgebra
  have : IsScalarTower k R κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let a := fun _ : Unit => p
  have ha : Ideal.span (Set.range a) = IsLocalRing.maximalIdeal R := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hp]
    simp [a]
  have hs := local_spanning_differentials (k := k) a ha u (span_of_basis _ hu)
  apply top_unique
  rw [← hs, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  apply Submodule.subset_span
  cases i with
  | inl j => exact ⟨0,by simp [a]⟩
  | inr j => exact ⟨j.succ,by simp⟩

end BCHM.Directed
end

/-! The contact criterion in terms of independent residues on a prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Directed.Contact
variable {k : Type u} [Field k] {X Y : Variety k}
    {K B : Divisor X} {n d : ℕ}
attribute [local instance] Variety.scalars

abbrev scalar (X : Variety k) (x : X.S) : Algebra k (X.S.residueField x) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra

def residue (X : Variety k) (x : X.S) :
    letI := X.stalkScalars x
    letI := scalar X x
    X.S.presheaf.stalk x →ₐ[k] X.S.residueField x :=
  letI := X.stalkScalars x
  letI := scalar X x
  { (X.S.residue x).hom with commutes' _ := rfl }

def incl (X : Variety k) (x : X.S) :
    letI := X.stalkScalars x
    X.S.presheaf.stalk x →ₐ[k] X.F :=
  letI := X.stalkScalars x
  { algebraMap (X.S.presheaf.stalk x) X.F with
    commutes' c := X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x)
      (X.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c)) }

theorem residue_dimension (x : X.S)
    (hc : Order.coheight x = d) (hd : topologicalKrullDim X.S = (n+d : ℕ)) :
    letI := scalar X x
    Algebra.trdeg k (X.S.residueField x) = n := by
  letI := scalar X x
  have := X.locallyFiniteType
  have H := hd
  rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X.S X.toSpec x,
    topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X.S X.toSpec x,
    ringKrullDim_stalk_eq_coheight,hc] at H
  change (Cardinal.toENat (Algebra.trdeg k (X.S.residueField x)) : WithBot ℕ∞) +
    ↑(d : ℕ∞) = ↑(n+d : ℕ) at H
  have h' : Cardinal.toENat (Algebra.trdeg k (X.S.residueField x)) + d = (n : ℕ∞) + d := by
    exact_mod_cast H
  exact Cardinal.toENat_eq_natCast.mp ((ENat.add_le_add_iff_right
    (ENat.natCast_ne_top d)).mp h'.le |>.antisymm ((ENat.add_le_add_iff_right
    (ENat.natCast_ne_top d)).mp h'.ge))

theorem lift_basis (x : X.S)
    (hc : Order.coheight x = d) (hd : topologicalKrullDim X.S = (n+d : ℕ)) :
    letI := scalar X x
    letI := X.stalkScalars x
    ∃ u : Fin n → X.S.presheaf.stalk x, AlgebraicIndependent k (residue X x ∘ u) := by
  letI := scalar X x
  letI := X.stalkScalars x
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis k (X.S.residueField x)
  have hcard := (hs.cardinalMk_eq_trdeg.trans (residue_dimension x hc hd))
  have : Finite s := Cardinal.lt_aleph0_iff_finite.mp (hcard.trans_lt Cardinal.natCast_lt_aleph0)
  letI := Fintype.ofFinite s
  have hc' : Fintype.card s = n := by rw [Cardinal.mk_fintype] at hcard; exact_mod_cast hcard
  let e := (Fintype.equivFinOfCardEq hc').symm
  choose u hu using fun i => X.S.residue_surjective x (e i).val
  refine ⟨u,?_⟩
  convert hs.1.comp e e.injective using 1
  exact funext hu

variable [IsAlgClosed k] [CharZero k]

theorem dvr_snc (h : Dlt K B) (hd : topologicalKrullDim X.S = (n+1 : ℕ))
    (a : Modification Y X) (hy : IsNormal Y.S) (E : Prime Y)
    (t : Fin (n+1) → X.F) (ht : ∀ i, t i ≠ 0)
    (hpos : 0 < ord E (a.pull (t 0)))
    (u : Fin n → Y.S.presheaf.stalk E.val)
    (hu : ∀ i, a.pull (t i.succ) = algebraMap _ Y.S.functionField (u i))
    (hi : letI := scalar Y E.val
          letI := Y.stalkScalars E.val
          AlgebraicIndependent k (residue Y E.val ∘ u))
    (hgood : ∀ P : Prime X, a.f E.val ∈ P.locus → B P ≠ 1 → ∀ i,
      t i ∈ Set.range (algebraMap (X.S.presheaf.stalk P.val) X.S.functionField) ∧ ord P (t i) = 0) :
    SNCAt B (a.f E.val) := by
  have hx := h.1.2.1.1
  have := primeStalkDVR hy E
  obtain ⟨m,hm,ω,hω,hK⟩ := h.1.2.1.2.1
  have hm' : m = n+1 := by exact_mod_cast hm.symm.trans hd
  subst m
  obtain ⟨hd',ν,hν,hform,hcomp⟩ := a.liftFrame hx hy hd ω hω
  obtain ⟨L,hL⟩ := canonicalFromFrame hy hd' ν hν
  have hpush : PushesTo a L K := by
    intro P F he
    obtain ⟨m,hm,hs⟩ := hL F
    obtain ⟨z,hz,hz'⟩ := hK P
    rw [hcomp F P he] at hs
    rw [hm,hz,neg_inj.mp (hs.unique hz')]
  letI := scalar Y E.val
  letI := Y.stalkScalars E.val
  have hb : IsTranscendenceBasis k (residue Y E.val ∘ u) :=
    hi.isTranscendenceBasis_of_lift_trdeg_le_of_finite
      (by simp [residue_dimension E.val (d := 1) (by simpa using E.property) hd'])
  have hu' (i) : IsUnit (u i) := by
    by_contra hn
    exact hi.ne_zero i ((IsLocalRing.residue_eq_zero_iff _).mpr hn)
  obtain ⟨p,hp⟩ := IsDiscreteValuationRing.exists_irreducible (Y.S.presheaf.stalk E.val)
  have hs := parameters_dvr E hy p hp u hb
  obtain ⟨y,hy'⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr hpos.le
  have hne : y ≠ 0 := by
    intro hz
    exact (map_ne_zero_iff _ a.pull.injective).mpr (ht 0) (by rw [← hy',hz,map_zero])
  obtain ⟨z,b,he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hp
  have hz : 0 < (z : ℤ) := by
    rwa [← Scheme.ord_algebraMap_eq_of_eq_unit_mul_pow y b hp z he,hy']
  obtain ⟨r,hr,hr'⟩ := hL E
  obtain ⟨g,hg⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine _ hd) hω
    (exteriorPower.ιMulti X.F (n+1) (fun i => D k X.F (t i)))
  have hnprod : ∏ i, t i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ht i)
  let f := g / ∏ i, t i
  have hf : exteriorPower.ιMulti X.F (n+1) (fun i => D k X.F (t i)) = (f * ∏ i, t i) • ω := by
    rw [show (f * ∏ i, t i) = g from div_mul_cancel₀ g hnprod,hg]
  have heq := hform t _ hf
  rw [map_mul,map_prod] at heq
  let j := algebraMap (Y.S.presheaf.stalk E.val) Y.S.functionField
  have ht₀ : a.pull (t 0) = j b * j p ^ (z : ℤ) := by
    unfold j
    rw [← hy',he,map_mul,map_pow,zpow_natCast]
  obtain ⟨hf',ho⟩ := dvr_contact hy hd' E ν hν r hr' p b u hp b.isUnit hu' hs z hz.ne'
    (fun i => a.pull (t i)) ht₀ hu (a.pull f) heq
  apply snc_of_contact h hd ω hω hK a hy L ⟨_,hd',ν,hν,hL⟩ hpush E t ht f
    ((map_ne_zero_iff _ a.pull.injective).mp hf') hf hgood
  rw [hr]
  exact_mod_cast ho.le

end BCHM.Directed.Contact
end
