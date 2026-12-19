module

public import BCHM.Session3.ValOrder
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A rationally commensurable tuple has only one possible logarithmic
differential with a pole once its weight-zero ratios become units. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory KaehlerDifferential
open scoped Classical nonZeroDivisors
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X : Variety k} {v : X.F → ℝ} {n : ℕ}

lemma common_weight (hv : Weight X v) (hr : ∀ f, ∃ r : ℚ, v f = r)
    (s : Fin n → X.F) (hs : ∀ i, s i ≠ 0) :
    ∃ (t : X.F) (a : Fin n → ℤ), t ≠ 0 ∧ ∀ i, v (s i) = (a i : ℝ) * v t := by
  choose c hc using fun i => hr (s i)
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) c
  have hn : ∀ i, ∃ z : ℤ, (z : ℚ) = (d.val : ℚ) * c i := by
    intro i
    obtain ⟨z,hz⟩ := hd i
    exact ⟨z,by simpa [zsmul_eq_mul] using hz⟩
  choose m hm using hn
  have he (i) : (m i : ℝ) = (d.val : ℝ) * v (s i) := by rw [hc]; exact_mod_cast hm i
  have hd0 : (d.val : ℝ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero d.property
  obtain ⟨b,hb⟩ := Finset.univ.gcd_eq_sum_mul m
  let t := ∏ i, s i ^ b i
  have ht (i) : s i ^ b i ≠ 0 := zpow_ne_zero _ (hs i)
  have ht' : ((Finset.univ.gcd m : ℤ) : ℝ) = (d.val : ℝ) * v t := by
    unfold t
    rw [hb,Int.cast_sum,hv.prod _ _ (fun i _ => ht i),Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul, he i, hv.zpow _ (hs i)]
    ring
  choose a ha using fun i => Finset.gcd_dvd (f := m) (Finset.mem_univ i)
  refine ⟨t,a,Finset.prod_ne_zero_iff.mpr (fun i _ => ht i),fun i => ?_⟩
  apply mul_left_cancel₀ hd0
  rw [← he i,ha i,Int.cast_mul,ht']
  ring

section Logarithmic
variable {R K S : Type u} [CommRing R] [Field K] [Algebra k K]
    [CommRing S] [Algebra S K] [Algebra R K]

def logIntegral (L : Submodule S (KaehlerDifferential k K)) (b t : K) : Prop :=
  (b / t) • D k K t ∈ L

lemma logIntegral.mul {L : Submodule S (KaehlerDifferential k K)} {b x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : logIntegral L b x) (h' : logIntegral L b y) :
    logIntegral L b (x*y) := by
  unfold logIntegral
  rw [Derivation.leibniz, smul_add, smul_smul, smul_smul,
    show b / (x*y) * x = b / y by field_simp, show b / (x*y) * y = b / x by field_simp]
  exact L.add_mem h' h

lemma logIntegral.zpow {L : Submodule S (KaehlerDifferential k K)} {b x : K}
    (hx : x ≠ 0) (h : logIntegral L b x) (z : ℤ) : logIntegral L b (x^z) := by
  unfold logIntegral at *
  have hn := L.smul_mem (z : S) h
  rw [← IsScalarTower.algebraMap_smul K, map_intCast, smul_smul] at hn
  rw [Derivation.leibniz_zpow, ← Int.cast_smul_eq_zsmul K, smul_smul, smul_smul,
    zpow_sub₀ hx, zpow_one]
  convert hn using 2
  have := zpow_ne_zero z hx
  field_simp

lemma logIntegral.prod {L : Submodule S (KaehlerDifferential k K)} {b : K}
    {ι : Type*} (s : Finset ι) (t : ι → K) (ht : ∀ i, t i ≠ 0)
    (h : ∀ i, logIntegral L b (t i)) : logIntegral L b (∏ i ∈ s, t i) := by
  induction s using Finset.induction_on with
  | empty => simp [logIntegral]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact logIntegral.mul (ht i) (Finset.prod_ne_zero_iff.mpr (fun j _ => ht j)) (h i) ih

/-- A weighted denominator clears the sole logarithmic column of the determinant. -/
lemma determinant_one_log (u : Fin n → R) (t : K) (ht : t ≠ 0) (a : Fin n → ℤ)
    (b : S) (hb : algebraMap S K b ≠ 0) (hRS : ∀ x : R, ∃ y : S,
      algebraMap S K y = algebraMap R K x)
    (w : ⋀[K]^n (KaehlerDifferential k K))
    (hg : ∀ f : Fin n → R, ∃ c : R,
      exteriorPower.ιMulti K n (fun i => D k K (algebraMap R K (f i))) = algebraMap R K c • w)
    (hlog : logIntegral (Submodule.span S (Set.range fun x : R => D k K (algebraMap R K x)))
      (algebraMap S K b) t) :
    ∃ c : S, algebraMap S K b • exteriorPower.ιMulti K n
      (fun i => D k K (algebraMap R K (u i) * t ^ a i)) =
        ((∏ i, t ^ a i) * algebraMap S K c) • w := by
  let G (x : R) := D k K (algebraMap R K x)
  let L := Submodule.span S (Set.range G)
  let d := (algebraMap S K b / t) • D k K t
  have hdet (v : Fin n → KaehlerDifferential k K) (hv : ∀ i, v i ∈ L) :
      ∃ c : S, exteriorPower.ιMulti K n v = algebraMap S K c • w := by
    have hG (f : Fin n → R) : ∃ c : S, (1:K) • exteriorPower.ιMulti K n (G ∘ f) =
        algebraMap S K c • w := by
      obtain ⟨c,hc⟩ := hg f
      obtain ⟨z,hz⟩ := hRS c
      exact ⟨z,by rw [one_smul,hz]; exact hc⟩
    obtain ⟨c,hc⟩ := integral_determinants G 1 w hG v hv
    exact ⟨c,by simpa using hc⟩
  have hu (i) : G (u i) ∈ L := Submodule.subset_span (Set.mem_range_self _)
  have hd (i j : Fin n) : Function.update (G ∘ u) i d j ∈ L := by
    by_cases h : j = i
    · rw [h, Function.update_self]
      exact hlog
    rw [Function.update_of_ne h]
    exact hu j
  choose A hA using fun i => hRS ((a i:R) * u i)
  obtain ⟨c,hc⟩ := determinant_simple_pole b hb (G ∘ u) d A w
    (hdet _ hu) (fun i => hdet _ (hd i))
  let v := fun i => (algebraMap S K (A i) / algebraMap S K b) • d + (G ∘ u) i
  have he (i) : D k K (algebraMap R K (u i) * t^a i) = t^a i • v i := by
    change D k K (_ * t^a i) = t^a i •
      ((algebraMap S K (A i) / algebraMap S K b) •
        ((algebraMap S K b / t) • D k K t) + D k K (algebraMap R K (u i)))
    rw [hA, map_mul (algebraMap R K), map_intCast, Derivation.leibniz, Derivation.leibniz_zpow,
      ← Int.cast_smul_eq_zsmul K, smul_add, smul_smul, smul_smul, smul_smul,
      smul_smul, zpow_sub₀ ht, zpow_one]
    congr 2
    field_simp
  refine ⟨c,?_⟩
  simp_rw [he]
  rw [AlternatingMap.map_smul_univ, smul_comm, show algebraMap S K b •
    exteriorPower.ιMulti K n v = _ from hc,smul_smul]

end Logarithmic

attribute [local instance] Variety.scalars
open CrossingChart

/-- A local equation of a principal simple-crossings divisor factors as
a unit times the integer powers of its crossing parameters. -/
private lemma CrossingChart.product (hn : IsNormal X.S) {x : X.S} {A : Divisor X}
    (C : CrossingChart X A x) {f : X.F} (hf : Principal A f) :
    letI := indices A x
    ∃ z : X.S.presheaf.stalk x, IsUnit z ∧ f = germ X x z *
      ∏ i : Indices A x, germ X x (C.t (C.j i)) ^ ord i.val f := by
  letI := indices A x
  let a (i : Indices A x) := germ X x (C.t (C.j i))
  have ha (i) : a i ≠ 0 := by
    obtain ⟨_,_,h,_⟩ := C.eqn i
    exact h
  let d := ∏ i, a i ^ ord i.val f
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (ha i))
  have hl : LocalEquation (0 : Divisor X) x (f/d) := by
    refine equation_of_generization _ _ (div_ne_zero hf.1 hd) fun P hP => ?_
    have he (i : Indices A x) : ord P (a i) = if i.val = P then 1 else 0 := by
      obtain ⟨V,hV,_,hh⟩ := C.eqn i
      have hz : (ord P (a i) : ℝ) = i.val.divisor P := (hh P (hP.mem_open V.isOpen hV)).symm
      by_cases h : i.val = P
      · simpa [Prime.divisor,h] using hz
      · simpa [Prime.divisor,h] using hz
    have hpd : ord P d = ord P f := by
      unfold d ord
      rw [Scheme.ord_prod _ _ _ (fun i _ => zpow_ne_zero _ (ha i))]
      change ∑ i, ord P (a i ^ ord i.val f) = ord P f
      have hz (i : Indices A x) : ord P (a i ^ ord i.val f) =
          ord i.val f * (if i.val = P then 1 else 0) := by
        rw [← he,ord,Scheme.ord_zpow]
        rfl
      simp_rw [hz]
      by_cases h : A P = 0
      · have hne (i : Indices A x) : i.val ≠ P := fun e => i.property.1 (e.symm ▸ h)
        have h0 : ord P f = 0 := by exact_mod_cast (hf.2 P).symm.trans h
        simp [hne,h0]
      let j : Indices A x := ⟨P,h,specializes_iff_mem_closure.mp hP⟩
      rw [Finset.sum_eq_single j]
      · simp [j]
      · intro i _ hi
        simp [show i.val ≠ P from fun e => hi (Subtype.ext e)]
      · simp
    rw [Finsupp.zero_apply,ord,Scheme.ord_div P.val hf.1 hd,
      show Scheme.ord d P.val = Scheme.ord f P.val from hpd,sub_self,Int.cast_zero]
  obtain ⟨U,hx,hne,he⟩ := hl
  obtain ⟨z,hu,hz⟩ := Session3.ChartDivisor.germ_unit_of_order_zero hn hx (f/d) hne
    (fun P hp => by simpa using (he P hp).symm)
  exact ⟨z,hu,(div_eq_iff hd).mp hz.symm⟩

lemma CrossingChart.log_integral (hn : IsNormal X.S) {x : X.S} {A : Divisor X}
    (C : CrossingChart X A x) {f : X.F} (hf : Principal A f)
    (h : Weight X v) (hc : Center X v x)
    (b : h.ring) (hb : b.val ≠ 0) (hmax : ∀ i, C.parameters v i ≤ v b.val) :
    logIntegral (Submodule.span h.ring (Set.range fun r : X.S.presheaf.stalk x =>
      D k X.F (germ X x r))) b.val f := by
  letI := indices A x
  let L := Submodule.span h.ring (Set.range fun r : X.S.presheaf.stalk x =>
    D k X.F (germ X x r))
  have hreg (z : X.S.presheaf.stalk x) (hz : z ≠ 0) (hle : v (germ X x z) ≤ v b.val) :
      logIntegral L b.val (germ X x z) := by
    have hnz := Scheme.algebraMap_functionField_ne_zero hz
    have he : b.val / germ X x z ∈ h.ring := by
      change 0 ≤ v (b.val / germ X x z)
      rw [div_eq_mul_inv,h.2.2.1 _ _ hb (inv_ne_zero hnz),h.inverse,← sub_eq_add_neg]
      exact sub_nonneg.mpr hle
    have hs := L.smul_mem (⟨_,he⟩ : h.ring)
      (show D k X.F (germ X x z) ∈ L from Submodule.subset_span (Set.mem_range_self z))
    rw [← IsScalarTower.algebraMap_smul X.F] at hs
    exact hs
  obtain ⟨z,hu,hz⟩ := C.product hn hf
  have hne (i : Indices A x) : germ X x (C.t (C.j i)) ≠ 0 := by
    obtain ⟨_,_,h,_⟩ := C.eqn i
    exact h
  have he := hreg z hu.ne_zero (le_trans (le_of_not_gt fun h' =>
    (hc z hu.ne_zero).2.mp h' hu) (show 0 ≤ v b.val from b.property))
  rw [hz]
  refine logIntegral.mul (Scheme.algebraMap_functionField_ne_zero hu.ne_zero)
    (Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (hne i))) he
    (logIntegral.prod _ _ (fun i => zpow_ne_zero _ (hne i)) (fun i =>
      logIntegral.zpow (hne i) (hreg _ (fun h => hne i (by rw [h,map_zero])) (hmax _)) _))

end BCHM.Graphs
end
