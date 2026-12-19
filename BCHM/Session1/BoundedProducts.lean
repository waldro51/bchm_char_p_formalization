module

public import BCHM.Types.Bounded
import Mathlib.RingTheory.FiniteType
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Saturation in high degrees of a finitely generated homogeneous coordinate algebra. -/

@[expose] public section
noncomputable section
open Filter Polynomial
open scoped Classical
universe u
namespace BCHM.Bounded.Homogeneous
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {n : ℕ}

def gen (s : Fin n → F) (i : Fin n) := Polynomial.monomial 1 (s i)
def ring (k : Type u) [Field k] [Algebra k F] (s : Fin n → F) :=
  Algebra.adjoin k (Set.range (gen s))

private theorem generator (k : Type u) [Field k] [Algebra k F] (s : Fin n → F) (i : Fin n) :
    gen s i ∈ ring k s :=
  Algebra.subset_adjoin (Set.mem_range_self i)

private theorem word (s : Fin n → F) (x : F[X]) (hx : x ∈ Submonoid.closure (Set.range (gen s))) :
    ∃ e : Fin n → ℕ, x = ∏ i, gen s i ^ e i := by
  induction hx using Submonoid.closure_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    refine ⟨fun j => if j = i then 1 else 0,?_⟩
    simp [apply_ite]
  | one => exact ⟨0,by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,by simp [pow_add,Finset.prod_mul_distrib]⟩

private theorem homogeneous (s : Fin n → F) (e : Fin n → ℕ) :
    (∏ i, gen s i ^ e i) = Polynomial.monomial (∑ i, e i) (∏ i, s i ^ e i) := by
  suffices ∀ S : Finset (Fin n), (∏ i ∈ S, gen s i ^ e i) =
      Polynomial.monomial (∑ i ∈ S, e i) (∏ i ∈ S, s i ^ e i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,Finset.prod_insert hi,ih,
      gen,monomial_pow,monomial_mul_monomial,one_mul]

private def divides (k : Type u) [Field k] [Algebra k F]
    (s : Fin n → F) (i : Fin n) (x : F[X]) :=
  ∃ y ∈ ring k s, x = y * gen s i

private theorem divides.zero (s : Fin n → F) (i : Fin n) : divides k s i 0 :=
  ⟨0,(ring k s).zero_mem,by simp⟩

private theorem divides.add {s : Fin n → F} {i : Fin n} {x y : F[X]}
    (hx : divides k s i x) (hy : divides k s i y) : divides k s i (x+y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨_,(ring k s).add_mem ha hb,by rw [add_mul]⟩

private theorem divides.left {s : Fin n → F} {i : Fin n} {x y : F[X]}
    (hx : divides k s i x) (hy : y ∈ ring k s) : divides k s i (y*x) := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨_,(ring k s).mul_mem hy ha,(mul_assoc _ _ _).symm⟩

private def sat (s : Fin n → F) (i : Fin n) : Set (ring k s) :=
  {x | (∃ m z, x.val = Polynomial.monomial m z) ∧
    ∀ j, ∃ a : ℕ, divides k s i (gen s j ^ a * x.val)}

private theorem tail (s : Fin n → F) (i : Fin n) (x : ring k s)
    (hx : x ∈ sat s i) :
    ∀ᶠ d : ℕ in atTop, ∀ a ∈ ring k s,
      divides k s i (Polynomial.monomial d ((a * x.val).coeff d)) := by
  obtain ⟨⟨m,z,he⟩,h⟩ := hx
  choose l hl using h
  filter_upwards [eventually_gt_atTop ((∑ j, l j) + m)] with d hd a ha
  change a ∈ (Algebra.adjoin k (Set.range (gen s))).toSubmodule at ha
  rw [Algebra.adjoin_eq_span] at ha
  induction ha using Submodule.span_induction with
  | zero => simp [divides.zero]
  | add a b _ _ ha hb => rw [add_mul,coeff_add,map_add]; exact ha.add hb
  | smul c a _ ha =>
    rw [smul_mul_assoc,Polynomial.coeff_smul,← Polynomial.smul_monomial,Algebra.smul_def]
    exact ha.left ((ring k s).algebraMap_mem _)
  | mem a ha =>
    obtain ⟨e,rfl⟩ := word s a ha
    by_cases heq : (∑ j, e j) + m = d
    · have he' : ∃ j, l j ≤ e j := by
        by_contra! hne
        exact hd.not_ge (heq ▸ Nat.add_le_add_right (Finset.sum_le_sum
          (fun j _ => (hne j).le)) m)
      obtain ⟨j,hj⟩ := he'
      have hb : divides k s i ((∏ u, gen s u ^ e u) * x.val) := by
        have hp : (∏ u ∈ Finset.univ.erase j, gen s u ^ e u) * gen s j ^ (e j-l j)
            ∈ ring k s :=
          (ring k s).mul_mem ((ring k s).prod_mem (fun u _ =>
            (ring k s).pow_mem (generator k s u) _)) ((ring k s).pow_mem (generator k s j) _)
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
          show gen s j ^ e j = gen s j ^ (e j-l j) * gen s j ^ l j by
            rw [← pow_add,Nat.sub_add_cancel hj],← mul_assoc,mul_assoc]
        exact (hl j).left hp
      rw [homogeneous,he,monomial_mul_monomial,heq] at hb ⊢
      simpa using hb
    · rw [homogeneous,he,monomial_mul_monomial,coeff_monomial_apply,ite_eq_right heq,
        Polynomial.monomial_zero_right]
      exact divides.zero _ _

private theorem uniform (k : Type u) [Field k] [Algebra k F] (s : Fin n → F) (i : Fin n) :
    ∀ᶠ d : ℕ in atTop, ∀ x ∈ sat (k := k) s i,
      divides k s i (Polynomial.monomial d (x.val.coeff d)) := by
  have : Algebra.FiniteType k (ring k s) := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  have : IsNoetherianRing (ring k s) := Algebra.FiniteType.isNoetherianRing k _
  let J := sat (k := k) s i
  obtain ⟨S,hS,hJ⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ring k s) J).mp
    (IsNoetherian.noetherian _)
  have ht : ∀ᶠ d : ℕ in atTop, ∀ x ∈ S, ∀ a ∈ ring k s,
      divides k s i (Polynomial.monomial d ((a * x.val).coeff d)) :=
    S.finite_toSet.eventually_all.mpr fun x hx => tail s i x (hS hx)
  filter_upwards [ht] with d hd x hx
  have hmem : x ∈ Submodule.span (ring k s) (S : Set (ring k s)) :=
    hJ ▸ Submodule.subset_span (R := ring k s) (show x ∈ J from hx)
  suffices ∀ a : ring k s, divides k s i (Polynomial.monomial d ((a.val * x.val).coeff d)) by
    simpa using this 1
  clear hx
  induction hmem using Submodule.span_induction with
  | mem y hy => exact fun a => hd y hy _ a.property
  | zero => intro; simp [divides.zero]
  | add x y _ _ hx hy =>
    intro a
    change divides k s i (Polynomial.monomial d ((a.val * (x.val + y.val)).coeff d))
    rw [mul_add,coeff_add,map_add]
    exact (hx a).add (hy a)
  | smul r x _ hx =>
    intro a
    change divides k s i (Polynomial.monomial d ((a.val * (r.val * x.val)).coeff d))
    rw [← mul_assoc]
    exact hx (a*r)

/-- Saturation at the irrelevant ideal adds no terms in high degrees. This
follows by killing the irrelevant torsion modulo any one coordinate and
reducing the required power of that coordinate one step at a time. -/
theorem saturation (k : Type u) [Field k] [Algebra k F] (s : Fin n → F) (i : Fin n)
    (hi : s i ≠ 0) :
    ∀ᶠ d : ℕ in atTop, ∀ z : F,
      (∀ j, ∃ a : ℕ, Polynomial.monomial d z * gen s j ^ a ∈ ring k s) →
      Polynomial.monomial d z ∈ ring k s := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (uniform k s i)
  filter_upwards [eventually_ge_atTop N] with d hd z hz
  have hgen : gen s i ≠ 0 := fun h => hi (by simpa [gen] using congrArg (fun P : F[X] => P.coeff 1) h)
  obtain ⟨a,ha⟩ := hz i
  induction a with
  | zero => simpa using ha
  | succ a ih =>
    let x : ring k s := ⟨_,ha⟩
    have he : x.val = Polynomial.monomial (d+(a+1)) (z * s i^(a+1)) := by
      change Polynomial.monomial d z * (Polynomial.monomial 1 (s i)) ^ (a+1) = _
      rw [monomial_pow,one_mul,monomial_mul_monomial]
    have hx : x ∈ sat s i := by
      refine ⟨⟨_,_,he⟩,fun j => ?_⟩
      obtain ⟨b,hb⟩ := hz j
      refine ⟨b,_,(ring k s).mul_mem hb ((ring k s).pow_mem (generator k s i) a),?_⟩
      change gen s j ^ b * (Polynomial.monomial d z * gen s i ^ (a+1)) = _
      ring
    have hx' := hN _ (hd.trans (Nat.le_add_right _ (a+1))) x hx
    rw [he,coeff_monomial_same,← he] at hx'
    obtain ⟨y,hy,he'⟩ := hx'
    apply ih
    have he'' : Polynomial.monomial d z * gen s i ^ a = y := by
      apply mul_right_cancel₀ hgen
      rw [mul_assoc,← pow_succ]
      exact he'
    exact he''.symm ▸ hy

private theorem denominators (s : Fin n → F) (i : Fin n) (hi : s i ≠ 0)
    (y : F) (hy : y ∈ Algebra.adjoin k (Set.range fun j => s j / s i)) :
    ∃ a : ℕ, Polynomial.monomial a (y*s i^a) ∈ ring k s := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    exact ⟨1,by rw [pow_one,div_mul_cancel₀ _ hi]; exact generator k s j⟩
  | algebraMap a =>
    refine ⟨0,?_⟩
    rw [pow_zero,mul_one,monomial_zero_left]
    exact (ring k s).algebraMap_mem a
  | mul x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a+b,?_⟩
    rw [pow_add,mul_mul_mul_comm,← monomial_mul_monomial]
    exact (ring k s).mul_mem ha hb
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    have h₁ := (ring k s).mul_mem ha ((ring k s).pow_mem (generator k s i) b)
    have h₂ := (ring k s).mul_mem hb ((ring k s).pow_mem (generator k s i) a)
    simp only [gen,monomial_pow,one_mul,monomial_mul_monomial,mul_assoc,← pow_add] at h₁ h₂
    rw [add_comm b a] at h₂
    refine ⟨a+b,?_⟩
    rw [add_mul,map_add]
    exact (ring k s).add_mem h₁ h₂

theorem eventual_mem (k : Type u) [Field k] [Algebra k F] (s : Fin n → F) (i : Fin n)
    (hs : ∀ j, s j ≠ 0) :
    ∀ᶠ d : ℕ in atTop, ∀ z : F,
      (∀ j, z / (s j)^d ∈ Algebra.adjoin k (Set.range fun l => s l / s j)) →
      Polynomial.monomial d z ∈ ring k s := by
  filter_upwards [saturation k s i (hs i)] with d hd z hz
  refine hd z fun j => ?_
  obtain ⟨a,ha⟩ := denominators s j (hs j) _ (hz j)
  have h := (ring k s).mul_mem ha ((ring k s).pow_mem (generator k s j) d)
  rw [gen,monomial_pow,one_mul,monomial_mul_monomial,mul_right_comm,div_mul_cancel₀ _ (pow_ne_zero d (hs j)),
    add_comm] at h
  exact ⟨a,by rwa [gen,monomial_pow,one_mul,monomial_mul_monomial]⟩

private theorem word_member {V : ℕ → Set F} {h : ℕ} (hg : Multiplicative V)
    (s : Fin n → F) (hs : Set.range s ⊆ V h)
    (x : F[X]) (hx : x ∈ Submonoid.closure (Set.range (gen s))) :
    ∃ d : ℕ, ∃ z ∈ V (d*h), x = Polynomial.monomial d z := by
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨1,s i,by simpa using hs (Set.mem_range_self i),rfl⟩
  | one => exact ⟨0,1,by simpa using hg.1,by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨d,z,hz,rfl⟩ := hx
    obtain ⟨e,w,hw,rfl⟩ := hy
    exact ⟨d+e,z*w,by rw [Nat.add_mul]; exact hg.2 _ _ _ hz _ hw,monomial_mul_monomial ..⟩

theorem coefficient {V : ℕ → Set F} {h : ℕ} (hg : Multiplicative V)
    (hv : ∀ i, ∀ x ∈ V i, ∀ y ∈ V i, x+y ∈ V i ∧ ∀ a : k, a • x ∈ V i)
    (s : Fin n → F) (i : Fin n) (hs : Set.range s ⊆ V h)
    (d : ℕ) (x : F[X]) (hx : x ∈ ring k s) : x.coeff d ∈ V (d*h) := by
  have hpow : (s i)^d ∈ V (d*h) := by
    induction d with
    | zero => simpa using hg.1
    | succ d ih =>
      rw [pow_succ,Nat.succ_mul]
      exact hg.2 _ _ _ ih _ (hs (Set.mem_range_self i))
  have hzero : 0 ∈ V (d*h) := by simpa using (hv _ _ hpow _ hpow).2 0
  change x ∈ (Algebra.adjoin k (Set.range (gen s))).toSubmodule at hx
  rw [Algebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e,w,hw,rfl⟩ := word_member hg s hs _ hx
    rw [coeff_monomial_apply]
    split
    · subst e; exact hw
    · exact hzero
  | zero => simpa using hzero
  | add x y _ _ hx hy => rw [coeff_add]; exact (hv _ _ hx _ hy).1
  | smul c x _ hx => rw [Polynomial.coeff_smul]; exact (hv _ _ hx _ hx).2 c

end BCHM.Bounded.Homogeneous

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace BCHM.Bounded
variable {k : Type u} [Field k] {X : Variety k}
attribute [local instance] Variety.scalars

/-- On a normal variety each complete section is regular on the charts
of the embedding, and hence is a product combination in large degree. -/
theorem embeddingProductsNormal (V : ℕ → Set X.F) (h : ℕ) (hn : IsNormal X.S)
    (hg : Multiplicative V) (hs : ∀ i, ∀ x ∈ V i, ∀ y ∈ V i, x+y ∈ V i ∧ ∀ a : k, a • x ∈ V i)
    (J : Divisor X) (hemb : CanEmbed (V h) J) :
    ∀ᶠ u : ℕ in atTop, complete J u ⊆ V (u*h) := by
  obtain ⟨n,s,he,hmem⟩ := hemb
  obtain ⟨i,_⟩ := he.2.2.1 (genericPoint X.S)
  filter_upwards [Homogeneous.eventual_mem k s i (fun j => (he.2.1 j).1)] with d hd z hz
  have hx : Polynomial.monomial d z ∈ Homogeneous.ring k s := by
    refine hd z fun j => ?_
    obtain ⟨U,hU,_,hchart,hr⟩ := he.2.2.2 j
    change z / (s j)^d ∈ ((Algebra.adjoin k (Set.range fun l => s l / s j)) : Set X.F)
    rw [← hr]
    apply ExistsUnique.exists
    apply regularInCodimensionOne hn
    intro P hP
    by_cases h0 : z = 0
    · simp [h0,ord]
    obtain ⟨hj,_,hV,h⟩ := (hchart P.val).mp hP
    have hP' := h P hV
    have hy := (unroundedSectionTest J ⊤ d z h0).mp hz P trivial
    rw [ord,Scheme.ord_div _ h0 (pow_ne_zero _ hj),Scheme.ord_pow]
    have h' : 0 ≤ (ord P z : ℝ) - d * (ord P (s j) : ℝ) := by
      rw [Nat.cast_one,one_mul] at hP'
      rw [show J P = -(ord P (s j) : ℝ) by linarith,mul_neg,← sub_eq_add_neg] at hy
      exact hy
    exact_mod_cast h'
  simpa using Homogeneous.coefficient hg hs s i hmem d _ hx

end BCHM.Bounded
