module

public import BCHM.Session1.BoundedPowers
import BCHM.Session3.Frames
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.MvPolynomial.Variables
public import BCHM.Session1.BoundedHilbert
import BCHM.Session1.Restriction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import BCHM.Session1.BoundedChart
import BCHM.Session1.BBAffine
import BCHM.Session1.ChartClearing
import BCHM.Session1.FrameRelations
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import BCHM.Session1.JetLength

/-! Controlling the affine degree necessary to span over Frobenius.

For each subset of more than d affine coordinates fix a polynomial relation.
Reduction by their leading terms ensures that at most d exponents of an
unreduced monomial exceed a fixed constant. Removing q-th powers therefore
leaves a monomial of degree at most d q plus a constant.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Generation
variable {k : Type u} [Field k] {X : Variety k} {n d q : ℕ}
attribute [local instance] Variety.scalars

private theorem dependent (hd : topologicalKrullDim X.S = d)
    (y : Fin n → X.F) (S : Finset (Fin n)) (hs : d < S.card) :
    ∃ g : Poly n k, g ≠ 0 ∧ MvPolynomial.aeval y g = 0 ∧ g.vars ⊆ S := by
  let i := (Subtype.val : ↥S → Fin n)
  have hi : Function.Injective i := Subtype.val_injective
  have h : ¬AlgebraicIndependent k (y ∘ i) := by
    intro h
    obtain ⟨hf,hX⟩ := X.genericDimension
    have hc : Cardinal.toNat (Algebra.trdeg k X.F) = d := by exact_mod_cast hX.symm.trans hd
    have hle := h.lift_cardinalMk_le_trdeg
    rw [← Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k X.F),hc] at hle
    exact hs.not_ge (by simpa using hle)
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨g,hg,hg'⟩ := h
  refine ⟨MvPolynomial.rename i g,?_,by rw [MvPolynomial.aeval_rename,hg],?_⟩
  · exact (map_ne_zero_iff _ (MvPolynomial.rename_injective i hi)).mpr hg'
  · intro j hj
    obtain ⟨a,_,rfl⟩ := MvPolynomial.mem_vars_rename i g hj
    exact a.property

private theorem eliminate (y : Fin n → X.F) (P : Submodule k X.F)
    (m : MonomialOrder (Fin n)) (a : Fin n →₀ ℕ)
    (ih : ∀ b : Fin n →₀ ℕ, m.toSyn b < m.toSyn a → monomial y b ∈ P)
    (g : Poly n k) (hg : g ≠ 0) (he : MvPolynomial.aeval y g = 0)
    (hle : m.degree g ≤ a) : monomial y a ∈ P := by
  let t := m.degree g
  let r := a-t
  have htr : t+r = a := add_tsub_cancel_of_le hle
  have ht : t ∈ g.support := m.degree_mem_support hg
  let f := fun b : Fin n →₀ ℕ => g.coeff b • monomial y (⇑(b+r : Fin n →₀ ℕ))
  have hsum : ∑ b ∈ g.support, f b = 0 := by
    have hz := congrArg (MvPolynomial.aeval y) g.support_sum_monomial_coeff
    rw [map_sum,he] at hz
    have hz' := congrArg (· * monomial y r) hz
    simp only [zero_mul,Finset.sum_mul] at hz'
    refine Eq.trans (Finset.sum_congr rfl (fun b _ => ?_)) hz'
    rw [MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [f,monomial,Finsupp.add_apply,Pi.add_apply,pow_add,Finset.prod_mul_distrib,
      Algebra.smul_def,mul_assoc]
  have hrest : ∑ b ∈ g.support.erase t, f b ∈ P := by
    apply P.sum_mem
    intro b hb
    have hlt : m.toSyn b < m.toSyn t := lt_of_le_of_ne
      (m.le_degree (Finset.mem_erase.mp hb).2)
      (fun e => (Finset.mem_erase.mp hb).1 (m.toSyn.injective e))
    refine P.smul_mem _ (ih (b+r) ?_)
    rw [← htr,map_add,map_add]
    exact add_lt_add_left hlt _
  rw [← Finset.add_sum_erase _ _ ht] at hsum
  have ht' : f t ∈ P := by rw [eq_neg_of_add_eq_zero_left hsum]; exact P.neg_mem hrest
  have hunit := P.smul_mem (g.coeff t)⁻¹ ht'
  simpa only [f,htr,inv_smul_smul₀ (MvPolynomial.mem_support_iff.mp ht)] using hunit

private theorem rem_bound (a : Fin n → ℕ) (B : ℕ) (hq : 0 < q)
    (h : (Finset.univ.filter fun i => B ≤ a i).card ≤ d) :
    ∑ i, a i % q ≤ d*q + n*B := by
  let S := Finset.univ.filter fun i => B ≤ a i
  have hs : (∑ i ∈ S, a i % q) ≤ d*q := by
    calc
      _ ≤ ∑ _i ∈ S, q := Finset.sum_le_sum fun _ _ => (Nat.mod_lt _ hq).le
      _ = S.card*q := by simp
      _ ≤ d*q := Nat.mul_le_mul_right _ h
  have hc : (∑ i ∈ Sᶜ, a i % q) ≤ n*B := by
    calc
      _ ≤ ∑ _i ∈ Sᶜ, B := by
        apply Finset.sum_le_sum
        intro i hi
        have ht : a i < B := by simpa [S] using hi
        exact (Nat.mod_le _ _).trans ht.le
      _ = Sᶜ.card*B := by simp
      _ ≤ n*B := Nat.mul_le_mul_right _ (by simpa using Sᶜ.card_le_univ)
  rw [← Finset.sum_add_sum_compl S]
  exact Nat.add_le_add hs hc

theorem reduce (hd : topologicalKrullDim X.S = d) (y : Fin n → X.F) :
    ∃ B : ℕ, ∀ q : ℕ, 0 < q → ∀ P : Submodule k X.F,
      (∀ a b : Fin n → ℕ, (∑ j,b j) ≤ d*q+B → monomial y a ^ q * monomial y b ∈ P) →
      (Algebra.adjoin k (Set.range y) : Set X.F) ⊆ P := by
  let J := {S : Finset (Fin n) // d < S.card}
  choose g hg he hv using fun S : J => dependent hd y S.val S.property
  let B := Finset.univ.sup fun S : J => (g S).totalDegree
  let m : MonomialOrder (Fin n) := .lex
  refine ⟨n*B,fun q hq P hP => ?_⟩
  have h (a : Fin n →₀ ℕ) : monomial y a ∈ P := by
    induction a using (InvImage.wf m.toSyn wellFounded_lt).induction with
    | h a ih =>
      let S := Finset.univ.filter fun i => B ≤ a i
      by_cases hs : d < S.card
      · let j : J := ⟨S,hs⟩
        apply eliminate y P m a ih (g j) (hg j) (he j)
        intro i
        have ht := m.degree_mem_support (hg j)
        by_cases h₀ : m.degree (g j) i = 0
        · rw [h₀]; exact Nat.zero_le _
        have hi : i ∈ S := hv j ((MvPolynomial.mem_vars_iff_mem_support i).mpr
          ⟨_,ht,Finsupp.mem_support_iff.mpr h₀⟩)
        exact (MvPolynomial.monomial_le_degreeOf i ht).trans
          ((MvPolynomial.degreeOf_le_totalDegree _ _).trans
            ((Finset.le_sup (f := fun S : J => (g S).totalDegree) (Finset.mem_univ j)).trans
            (Finset.mem_filter.mp hi).2))
      · have hrem := rem_bound a B hq (not_lt.mp hs)
        have hdecomp : (a : Fin n → ℕ) = fun i => a i / q * q + a i % q :=
          funext fun i => (Nat.div_add_mod' _ _).symm
        rw [hdecomp,Powers.monomial_split]
        exact hP _ _ hrem
  intro x hx
  rw [Algebra.adjoin_range_eq_range_aeval] at hx
  obtain ⟨p,rfl⟩ := hx
  rw [← p.support_sum_monomial_coeff,map_sum]
  apply P.sum_mem
  intro a _
  change MvPolynomial.aeval y (MvPolynomial.monomial a (p.coeff a)) ∈ P
  rw [MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    ← Algebra.smul_def]
  exact P.smul_mem _ (h a)

end BCHM.Bounded.Generation
end
end

/-! Frobenius generation in affine charts. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Generation
open GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {D E H : Divisor X} {n d : ℕ} {s : Fin n → X.F}
attribute [local instance] Variety.scalars

def Free (D : Divisor X) := ∀ x : X.S, ∃ z ∈ complete D 1, GeneratesAt D 1 z x

def representation (hx : IsNormal X.S) (D : Divisor X) (x : X.S) (q : ℕ)
    (t : X.F) : Submodule k X.F where
  carrier := {z | ∃ (m : ℕ) (a : Fin m → X.S.presheaf.stalk x) (w : Fin m → X.F),
    (∀ i, w i ∈ complete D 1) ∧ z = ∑ i, (algebraMap _ X.S.functionField (a i))^q * (w i / t)}
  zero_mem' := ⟨0,Fin.elim0,Fin.elim0,fun i => i.elim0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨n,a,b,ha,rfl⟩ ⟨m,c,d,hc,rfl⟩
    refine ⟨n+m,Fin.append a c,Fin.append b d,?_,?_⟩
    · exact Fin.addCases (fun i => by simpa using ha i) (fun i => by simpa using hc i)
    · simp [Fin.sum_univ_add]
  smul_mem' := by
    rintro r _ ⟨n,a,b,hb,rfl⟩
    refine ⟨n,a,fun i => r • b i,fun i => ?_,?_⟩
    · apply Session1.section_span_mem hx
      exact Submodule.smul_mem _ _ (Submodule.subset_span (hb i))
    · rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Algebra.smul_def]; ring

private theorem multiply_power (hx : IsNormal X.S) (D : Divisor X) (x : X.S) (q : ℕ)
    (t : X.F) (r : X.S.presheaf.stalk x) (z : X.F) (hz : z ∈ representation hx D x q t) :
    (algebraMap _ X.S.functionField r)^q * z ∈ representation hx D x q t := by
  obtain ⟨n,a,b,hb,rfl⟩ := hz
  refine ⟨n,fun i => r * a i,b,hb,?_⟩
  simp only [Finset.mul_sum,map_mul,mul_pow,mul_assoc]

private theorem on_chart (hx : IsNormal X.S) (he : Embedding H s) (i : Fin n)
    (x : X.S) (hi : GeneratesAt H 1 (s i) x) (q : ℕ) (hq : 0 < q) (M : ℕ)
    (hM : ∀ P : Submodule k X.F,
      (∀ a b : Fin n → ℕ, (∑ j,b j) ≤ M →
        monomial (fun j => s j / s i) a ^ q * monomial (fun j => s j / s i) b ∈ P) →
      (Algebra.adjoin k (Set.range fun j => s j / s i) : Set X.F) ⊆ P) :
    ∀ r : X.S.presheaf.stalk x, algebraMap _ X.S.functionField r ∈
      representation hx (M • H) x q ((s i)^M) := by
  let R := X.S.presheaf.stalk x
  let ι := algebraMap R X.S.functionField
  obtain ⟨U,hU,ha,hg,h⟩ := he.2.2.2 i
  let y := fun j => s j / s i
  let P := representation hx (M • H) x q ((s i)^M)
  let f := X.S.germToFunctionField U
  have hxU := (hg x).mpr hi
  let v : U := ⟨x,hxU⟩
  let γ := X.S.presheaf.germ U x hxU
  have hγ (t : Γ(X.S,U)) : ι (γ t) = f t := X.S.algebraMap_germ_eq_germToFunctionField hxU _
  have hA : (Algebra.adjoin k (Set.range y) : Set X.F) ⊆ P := by
    apply hM
    intro a b hb
    have hae : monomial y a ∈ Algebra.adjoin k (Set.range y) :=
      Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _
        (Algebra.subset_adjoin (Set.mem_range_self j)) _
    obtain ⟨t,ht⟩ := (Set.ext_iff.mp h _).mpr hae
    let b' := Finsupp.equivFunOnFinite.symm b
    have hb' : (MvPolynomial.monomial b' (1:k)).totalDegree ≤ M := by
      rw [MvPolynomial.totalDegree_monomial _ one_ne_zero,
        Finsupp.sum_fintype _ _ (by simp)]
      exact hb
    have hsec : (s i)^M * monomial y b ∈ complete (M • H) 1 := by
      have hq := bounded_eval hx he i y (fun l => ⟨l,rfl⟩) M _ hb'
      rw [MvPolynomial.aeval_monomial,map_one,one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)] at hq
      exact hq
    refine ⟨1,fun _ => γ t,fun _ => (s i)^M * monomial y b,fun _ => hsec,?_⟩
    rw [Fin.sum_univ_one, mul_div_cancel_left₀ _ (pow_ne_zero _ hi.1)]
    exact congrArg (fun z : X.F => z^q * monomial y b) (hγ t |>.trans ht).symm
  have hP (t : Γ(X.S,U)) : ι (γ t) ∈ P := by
    rw [hγ]
    exact hA ((Set.ext_iff.mp h _).mp ⟨t,rfl⟩)
  let := X.S.presheaf.algebra_section_stalk v
  have := ha.isLocalization_stalk v
  intro r
  obtain ⟨⟨a,c⟩,hr⟩ := IsLocalization.surj (ha.primeIdealOf v).asIdeal.primeCompl r
  obtain ⟨b,hb⟩ := (IsLocalization.map_units R c).exists_left_inv
  change r * γ c.val = γ a at hr
  change b * γ c.val = 1 at hb
  have ht : r = b^q * γ (a * c.val^(q-1)) := by
    rw [map_mul,map_pow,← hr,mul_assoc,← pow_succ',Nat.sub_add_cancel hq,
      mul_left_comm,← mul_pow,hb,one_pow,mul_one]
  rw [ht,map_mul,map_pow]
  exact multiply_power hx _ _ q _ b _ (hP _)

theorem free_of_frobenius (hx : IsNormal X.S) (hd : topologicalKrullDim X.S = d)
    (he : Embedding H s) :
    ∃ B : ℕ, ∀ q : ℕ, 0 < q → ∀ D : Divisor X,
      Free (D - (d*q+B) • H) → ∀ x : X.S, ∀ t, LocalEquation D x t →
      ∀ u : X.S.presheaf.stalk x, ∃ (m : ℕ) (a : Fin m → X.S.presheaf.stalk x)
        (z : Fin m → X.F), (∀ i, z i ∈ complete D 1) ∧
        algebraMap _ X.S.functionField u =
          ∑ i, (algebraMap _ X.S.functionField (a i))^q * (t * z i) := by
  choose b hb using fun i => reduce hd (fun j => s j / s i)
  let B := Finset.univ.sup b
  refine ⟨B,fun q hq D hf x t ht r => ?_⟩
  let M := d*q+B
  let E := D-M • H
  obtain ⟨i,hi⟩ := he.2.2.1 x
  obtain ⟨u,hu,hu'⟩ := hf x
  have hw : LocalEquation D x (u*(s i)^M)⁻¹ := by
    obtain ⟨hs,U,hU,hg⟩ := hi
    obtain ⟨hu,V,hV,hf⟩ := hu'
    refine ⟨V ⊓ U,⟨hV,hU⟩,inv_ne_zero (mul_ne_zero hu (pow_ne_zero _ hs)),fun P hP => ?_⟩
    have h₁ := hg P hP.2
    have h₂ := hf P hP.1
    change (ord P u : ℝ) + (1 : ℕ) * (D-M • H) P = 0 at h₂
    rw [Nat.cast_one,one_mul,Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul] at h₂
    rw [Nat.cast_one,one_mul] at h₁
    rw [ord,Scheme.ord_inv,Scheme.ord_mul hu (pow_ne_zero _ hs),Scheme.ord_pow]
    push_cast
    unfold ord at h₁ h₂
    linarith only [h₂,congrArg (fun a : ℝ => (M:ℝ)*a) h₁]
  obtain ⟨v,_,hv⟩ := Session1.ratio_unit hx hw ht
  have ht' : t ≠ 0 := by obtain ⟨_,_,h,_⟩ := ht; exact h
  have hy := on_chart hx he i x hi q hq M (fun P hP => hb i q hq P
    (fun a c h => hP a c (h.trans (Nat.add_le_add_left (Finset.le_sup (f := b)
      (Finset.mem_univ i)) _)))) (v*r)
  obtain ⟨m,a,w,hw,heq⟩ := hy
  refine ⟨m,a,fun j => u*w j,fun j => ?_,?_⟩
  · have z := multiply hu (hw j)
    simpa only [M,sub_add_cancel] using z
  · rw [map_mul,hv] at heq
    have hu0 := hu'.1
    have hs0 := pow_ne_zero M hi.1
    calc
      _ = (t*u*(s i)^M) * ((u*(s i)^M)⁻¹/t * algebraMap _ X.S.functionField r) := by field_simp
      _ = _ := by
        rw [heq,Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by field_simp

end BCHM.Bounded.Generation
end
end

/-! Global generation after absorbing a fixed twist into large ample multiples. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Bounded.Generation
open GrowthBound
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S} {D E H : Divisor X}

theorem zeroFree : Free (0 : Divisor X) := by
  intro x
  exact ⟨1,Or.inr (fun P _ => by simp [ord]),one_ne_zero,⊤,trivial,fun P _ => by simp [ord]⟩

theorem Free.add (hD : Free D) (hE : Free E) : Free (D+E) := by
  intro x
  obtain ⟨s,hs,hs'⟩ := hD x
  obtain ⟨t,ht,ht'⟩ := hE x
  exact ⟨s*t,multiply hs ht,(ProductChart.gen_mul hs'.1 ht'.1 hs ht x).mpr ⟨hs',ht'⟩⟩

theorem Free.nsmul (hD : Free D) (n : ℕ) : Free (n • D) := by
  induction n with
  | zero => rw [zero_smul]; exact zeroFree
  | succ n ih => rw [succ_nsmul]; exact ih.add hD

theorem Free.principal (hD : Free D) {t : X.F} (h : Principal E t) : Free (D-E) := by
  intro x
  obtain ⟨s,hs,hs',U,hU,hu⟩ := hD x
  have ht : t ≠ 0 := h.1
  have ht' : t ∈ complete (-E) 1 := by
    refine (unroundedSectionTest _ _ _ _ ht).mpr fun P _ => ?_
    simp [h.2]
  refine ⟨s*t,by rw [sub_eq_add_neg]; exact multiply hs ht',mul_ne_zero hs' ht,U,hU,
    fun P hP => ?_⟩
  rw [Nat.cast_one,one_mul,Finsupp.sub_apply,h.2,ord,Scheme.ord_mul hs' ht,Int.cast_add]
  have := hu P hP
  unfold ord at *
  rw [Nat.cast_one,one_mul] at this
  linarith

theorem cartier_nat (hD : Cartier D) (n : ℕ) : Cartier (n • D) := by
  induction n with
  | zero =>
    rw [zero_smul]
    exact fun _ => ⟨⊤,1,trivial,one_ne_zero,fun P _ => by simp [ord]⟩
  | succ n ih => rw [succ_nsmul]; exact Session1.cartier_add ih hD

theorem cartier_sub (hD : Cartier D) (hE : Cartier E) : Cartier (D-E) := by
  rw [sub_eq_add_neg]
  exact Session1.cartier_add hD (Session1.cartier_neg hE)

private theorem generating_power (H : Divisor X) {s : X.F} (hs : s ≠ 0)
    (m n : ℕ) (hn : 0 < n) (x : X.S) :
    GeneratesAt H m s x ↔ GeneratesAt (n • H) m (s^n) x := by
  have h (P : Prime X) : (ord P (s^n) : ℝ) + m*(n • H) P =
      (n:ℝ) * ((ord P s:ℝ) + m*H P) := by
    rw [ord,ord,Scheme.ord_pow,Finsupp.smul_apply,nsmul_eq_mul]
    push_cast
    ring
  constructor
  · rintro ⟨_,V,hV,hg⟩
    exact ⟨pow_ne_zero _ hs,V,hV,fun P hP => by rw [h,hg P hP,mul_zero]⟩
  · rintro ⟨_,V,hV,hg⟩
    refine ⟨hs,V,hV,fun P hP => ?_⟩
    have h₀ := hg P hP
    rw [h] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

private theorem ample_power (hH : AmpleCartier π H) (n : ℕ) (hn : 0 < n) :
    AmpleCartier π (n • H) := by
  refine ⟨cartier_nat hH.1 n,fun V x hx => ?_⟩
  obtain ⟨m,s,A,hm,hs,hA,ha,hgen⟩ := hH.2 V x hx
  have hs' := ((hgen x).mp hA).2.1
  refine ⟨m,s^n,A,hm,?_,hA,ha,fun y => ?_⟩
  · apply (unroundedSectionTest _ _ _ _ (pow_ne_zero _ hs')).mpr
    intro P hp
    have h := (unroundedSectionTest _ _ _ _ hs').mp hs P hp
    rw [ord,Scheme.ord_pow,Finsupp.smul_apply,nsmul_eq_mul]
    push_cast
    unfold ord at h
    linarith only [mul_nonneg (Nat.cast_nonneg n) h]
  · rw [hgen,generating_power H hs' m n hn]

private theorem free_power [h : IsIso U.toSpec] (hH : AmpleCartier π H) :
    ∃ n : ℕ, 0 < n ∧ Free (n • H) := by
  obtain ⟨n,hn,_,hgen⟩ := BB.affinePower h hH
  refine ⟨n,hn,fun x => ?_⟩
  obtain ⟨z,V,hV,_,hz,_,he⟩ := hgen x
  exact ⟨z,hz,(he x).mp hV⟩

private theorem eventual_add_free [IsIso U.toSpec] (hx : IsNormal X.S)
    (hH : AmpleCartier π H) (hf : Free H) (hd : Cartier D) :
    ∀ᶠ n : ℕ in atTop, Free (D+n • H) := by
  have := X.compact
  have := IsAffine.of_isIso U.toSpec
  let V : U.S.affineOpens := ⟨⊤,isAffineOpen_top _⟩
  choose m t A hA _ ht hg using fun x => Session1.local_section hx hd hH V x trivial
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (A x : Set X.S)) (fun x => (A x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hA x⟩)
  filter_upwards [eventually_ge_atTop (S.sup m)] with n hn y
  obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ y))
  have hmn : m x ≤ n := (Finset.le_sup (f := m) hx).trans hn
  have h₁ := hg x y hxy
  have h₂ : t x ∈ complete (D+m x • H) 1 := (ht x).imp_right fun h P _ => h P trivial
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hmn
  obtain ⟨z,hz,hz'⟩ := hf.nsmul r y
  rw [hr,add_smul,← add_assoc]
  exact ⟨_,multiply h₂ hz,(ProductChart.gen_mul h₁.1 hz'.1 h₂ hz y).mpr ⟨h₁,hz'⟩⟩

theorem free_presentation (hx : IsNormal X.S) (ha : AbsoluteAmple H) :
    ∃ (n : ℕ) (c : Fin (n+1) → ℝ) (A : Fin (n+1) → Divisor X),
      (∀ i, 0 < c i ∧ Free (A i) ∧ Cartier (A i)) ∧ H = ∑ i, c i • A i ∧
      (∀ D : Divisor X, Cartier D → ∀ᶠ m : ℕ in atTop, Free (D + m • A 0)) := by
  obtain ⟨U,π,hiso,_,n,c,A,h,rfl⟩ := ha
  choose m hm hfree using fun i => free_power (h i).2
  have h' (i) := ample_power (h i).2 (m i) (hm i)
  refine ⟨n,fun i => c i / m i,fun i => m i • A i,fun i =>
    ⟨div_pos (h i).1 (Nat.cast_pos.mpr (hm i)),hfree i,(h' i).1⟩,?_,fun D hd =>
      eventual_add_free hx (h' 0) (hfree 0) hd⟩
  apply Finset.sum_congr rfl
  intro i _
  change c i • A i = (c i / m i) • (m i • A i)
  rw [← Nat.cast_smul_eq_nsmul ℝ,← mul_smul,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (hm i).ne')]

end BCHM.Bounded.Generation
end
end

/-! Uniform generation for integral classes differing from an ample ray by bounded coefficients. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Bounded.Generation
variable {k : Type u} [Field k] {X : Variety k} {H : Divisor X}

private theorem finite_residues (B : Divisor X) :
    {D : Divisor X | Cartier D ∧ ∀ P, |D P| ≤ B P}.Finite := by
  let S := {D : Divisor X | Cartier D ∧ ∀ P, |D P| ≤ B P}
  let C := fun P : ↥B.support => ⌊B P.val⌋
  let E := fun P : ↥B.support => ⌊-B P.val⌋
  let f := fun D : Divisor X => fun P : ↥B.support => ⌊D P.val⌋
  have h₁ (D : Divisor X) (hD : D ∈ S) (P : Prime X) : (⌊D P⌋ : ℝ) = D P := by
    obtain ⟨_,_,hv,_,he⟩ := hD.1 P.val
    rw [he P hv,Int.floor_intCast]
  have h₂ (D : Divisor X) (hD : D ∈ S) (P : Prime X) (hP : P ∉ B.support) : D P = 0 :=
    abs_nonpos_iff.mp (by simpa [Finsupp.notMem_support_iff.mp hP] using hD.2 P)
  refine Set.Finite.of_injOn (f := f) (t := Set.Icc E C) ?_ ?_ (Set.finite_Icc _ _)
  · intro D hD
    exact ⟨fun P => Int.floor_mono (abs_le.mp (hD.2 P.val)).1,
      fun P => Int.floor_mono (abs_le.mp (hD.2 P.val)).2⟩
  · intro D hD F hF h
    ext P
    by_cases hP : P ∈ B.support
    · rw [← h₁ D hD P,← h₁ F hF P]
      exact congrArg Int.cast (congrFun h ⟨P,hP⟩)
    rw [h₂ D hD P hP,h₂ F hF P hP]

private theorem free_sum {n : ℕ} (A : Fin n → Divisor X) (c : Fin n → ℕ)
    (h : ∀ i, Free (A i) ∧ Cartier (A i)) (T : Finset (Fin n)) :
    Free (∑ i ∈ T, c i • A i) ∧ Cartier (∑ i ∈ T, c i • A i) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨zeroFree,fun _ => ⟨⊤,1,trivial,one_ne_zero,fun P _ => by simp [ord]⟩⟩
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi]
    exact ⟨((h i).1.nsmul _).add ih.1, Session1.cartier_add (cartier_nat (h i).2 _) ih.2⟩

theorem ample_shift (hx : IsNormal X.S) (ha : AbsoluteAmple H)
    (D : ℕ → Divisor X) (hD : ∀ q, Cartier (D q)) (B : Divisor X)
    (hB : ∀ q : ℕ, ∀ P, |D q P - q*H P| ≤ B P) :
    ∀ᶠ q in atTop, Free (D q) := by
  obtain ⟨n,c,A,h,hA,hfree⟩ := free_presentation hx ha
  let N (q : ℕ) := fun i => ⌊(q:ℝ)*c i⌋₊
  let F (q : ℕ) := ∑ i, N q i • A i
  let R (q : ℕ) := D q - F q
  let C : Divisor X := B + ∑ i, (A i ⊔ -A i)
  let S := {E : Divisor X | Cartier E ∧ ∀ P, |E P| ≤ C P}
  have hR (q : ℕ) : R q ∈ S := by
    refine ⟨cartier_sub (hD _) (free_sum A _ (fun i => (h i).2) _).2,fun P => ?_⟩
    have he : R q P = (D q P - q*H P) + ∑ i, ((q:ℝ)*c i - N q i)*A i P := by
      simp only [R,F,hA,Finsupp.sub_apply,Finsupp.finsetSum_apply,Finsupp.smul_apply,
        nsmul_eq_mul,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
      ring
    rw [he,Finsupp.add_apply,Finsupp.finsetSum_apply]
    refine (abs_add_le _ _).trans (add_le_add (hB q P)
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)))
    intro i _
    have hc := (h i).1
    have hn : (0:ℝ) ≤ q*c i - N q i :=
      sub_nonneg.mpr (Nat.floor_le (by positivity))
    have hn' : (q:ℝ)*c i - N q i ≤ 1 := by
      unfold N
      linarith only [Nat.lt_floor_add_one ((q:ℝ)*c i)]
    rw [abs_mul,abs_of_nonneg hn,Finsupp.sup_apply,Finsupp.neg_apply,← abs_eq_max_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) hn'
  have hlim : Tendsto (fun q => N q 0) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (h 0).1)
  have hgen : ∀ᶠ m : ℕ in atTop, ∀ E ∈ S, Free (E + m • A 0) :=
    (finite_residues C).eventually_all.mpr fun E hE => hfree E hE.1
  filter_upwards [hlim.eventually hgen] with q hq
  have h₁ := hq (R q) (hR q)
  have h₂ := (free_sum A (N q) (fun i => (h i).2) (Finset.univ.erase 0)).1
  have he : R q + N q 0 • A 0 + ∑ i ∈ Finset.univ.erase 0,N q i • A i = D q := by
    rw [add_assoc,Finset.add_sum_erase _ (fun i => N q i • A i) (Finset.mem_univ 0)]
    exact sub_add_cancel _ _
  exact he ▸ h₁.add h₂

end BCHM.Bounded.Generation
end
end
