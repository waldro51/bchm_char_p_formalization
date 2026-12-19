module

public import BCHM.Types.Bounded
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import StacksFrontier.RingTheory.IntegrallyClosed.Stability

/-! The local trace calculation for a surviving effective cut. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Pairing
variable {k : Type u} [Field k] {X : Variety k}
  {K D E : Divisor X} {q : ℕ} {T : X.F →+ X.F}

theorem normal (h : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x)) : IsNormal X.S :=
  ⟨fun _ => inferInstance,fun x => by
    have := h x
    exact isIntegrallyClosed_of_isRegularLocalRing _⟩

theorem sub_cartier (h : Cartier D) (g : Cartier E) : Cartier (D-E) := by
  intro x
  obtain ⟨U,a,hu,ha,he⟩ := h x
  obtain ⟨V,b,hv,hb,hf⟩ := g x
  refine ⟨U ⊓ V,a/b,⟨hu,hv⟩,div_ne_zero ha hb,fun P hP => ?_⟩
  rw [Finsupp.sub_apply,he P hP.1,hf P hP.2]
  unfold ord
  rw [Scheme.ord_div _ ha hb,Int.cast_sub]

private theorem equation {x : X.S} (hq : 0 < q) {f t z : X.F}
    (hf : LocalEquation K x f) (ht : LocalEquation D x t) (hz : LocalEquation E x z) :
    LocalEquation (((1 : ℤ)-q) • K + q • D - E) x (t^q / (f^(q-1)*z)) := by
  obtain ⟨U,hu,hf,he⟩ := hf
  obtain ⟨V,hv,ht,hg⟩ := ht
  obtain ⟨W,hw,hz,hh⟩ := hz
  refine ⟨U ⊓ V ⊓ W,⟨⟨hu,hv⟩,hw⟩,div_ne_zero (pow_ne_zero _ ht)
    (mul_ne_zero (pow_ne_zero _ hf) hz),fun P hP => ?_⟩
  rw [Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
    zsmul_eq_mul,nsmul_eq_mul,he P hP.1.1,hg P hP.1.2,hh P hP.2]
  unfold ord
  rw [Scheme.ord_div _ (pow_ne_zero _ ht) (mul_ne_zero (pow_ne_zero _ hf) hz),
    Scheme.ord_mul (pow_ne_zero _ hf) hz,Scheme.ord_pow,Scheme.ord_pow]
  push_cast [Nat.cast_sub hq]
  ring

theorem section_germ (hx : IsNormal X.S) {x : X.S} {t s : X.F}
    (ht : LocalEquation D x t) (hs : s ∈ complete D 1) :
    ∃ u : X.S.presheaf.stalk x, algebraMap _ X.S.functionField u = t * s := by
  by_cases hz : s = 0
  · exact ⟨0,by simp [hz]⟩
  obtain ⟨U,hu,ht,he⟩ := ht
  have : Nonempty U := ⟨⟨x,hu⟩⟩
  suffices h : ∀ P : Prime X, P.val ∈ U → 0 ≤ ord P (t*s) by
    obtain ⟨a,ha,_⟩ := regularInCodimensionOne hx U _ h
    exact ⟨X.S.presheaf.germ _ _ hu a,(X.S.algebraMap_germ_eq_germToFunctionField hu _).trans ha⟩
  intro P hP
  have h := (unroundedSectionTest D ⊤ 1 s hz).mp hs P trivial
  rw [Nat.cast_one,one_mul,he P hP,add_comm] at h
  unfold ord at *
  rw [Scheme.ord_mul ht hz]
  exact_mod_cast h

theorem unit_generates {x : X.S} {t s : X.F}
    (ht : LocalEquation D x t)
    (u : X.S.presheaf.stalk x) (hu : IsUnit u)
    (he : algebraMap _ X.S.functionField u = t*s) : GeneratesAt D 1 s x := by
  obtain ⟨U,hU,ht,hD⟩ := ht
  have hs : s ≠ 0 := fun h => (Scheme.algebraMap_functionField_ne_zero hu.ne_zero)
    (by rw [he,h,mul_zero])
  obtain ⟨V,hv,a,ha⟩ := X.S.presheaf.exists_germ_eq u
  have : Nonempty V := ⟨⟨x,hv⟩⟩
  have hg : X.S.germToFunctionField V a = t*s := by
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hv,ha,he]
  refine ⟨hs,U ⊓ X.S.basicOpen a,⟨hU,(X.S.mem_basicOpen _ _ hv).mpr (ha.symm ▸ hu)⟩,fun P hP => ?_⟩
  obtain ⟨hV,hu'⟩ := (X.S.mem_basicOpen'' a P.val).mp hP.2
  have ho := Scheme.ord_algebraMap_eq_zero_of_isUnit hu'
  rw [X.S.algebraMap_germ_eq_germToFunctionField hV,hg,Scheme.ord_mul ht hs] at ho
  rw [hD P hP.1,Nat.cast_one,one_mul,add_comm]
  unfold ord
  exact_mod_cast ho

private theorem traced_germ (hx : IsNormal X.S) (hq : 0 < q) (hT : PerfectTrace K q T)
    {x : X.S} {f t : X.F} {z : X.S.presheaf.stalk x} (hf : LocalEquation K x f)
    (ht : LocalEquation D x t) (hz : LocalEquation E x (algebraMap _ X.S.functionField z))
    {s : X.F} (hs : s ∈ complete (((1 : ℤ)-q) • K + q • D - E) 1) :
    ∃ u : X.S.presheaf.stalk x, algebraMap _ X.S.functionField u = t * T s := by
  let R := X.S.presheaf.stalk x
  let a := algebraMap R X.S.functionField
  obtain ⟨v,hv⟩ := section_germ hx (equation hq hf ht hz) hs
  obtain ⟨u,hu⟩ := (hT.2 x f hf).1 (z*v)
  have hf0 : f ≠ 0 := by obtain ⟨_,_,h,_⟩ := hf; exact h
  have hz0 : a z ≠ 0 := by obtain ⟨_,_,h,_⟩ := hz; exact h
  refine ⟨u,hu.trans ?_⟩
  change T (f^(q-1)*a (z*v)) = _
  change a v = _ / (_ * a z) * _ at hv
  rw [map_mul a,hv,← hT.1]
  congr 1
  field_simp

theorem trace_sections (hx : IsNormal X.S) (hq : 0 < q) (hT : PerfectTrace K q T)
    (hk : Cartier K) (hd : Cartier D)
    (he : ∀ x : X.S, ∃ z : X.S.presheaf.stalk x, LocalEquation E x (algebraMap _ X.S.functionField z)) :
    T '' complete (((1 : ℤ)-q) • K + q • D - E) 1 ⊆ complete D 1 := by
  rintro _ ⟨s,hs,rfl⟩
  by_cases h : T s = 0
  · exact Or.inl h
  apply (unroundedSectionTest _ _ _ _ h).mpr
  intro P _
  obtain ⟨U,f,hU,hf⟩ := hk P.val
  obtain ⟨V,t,hV,ht⟩ := hd P.val
  obtain ⟨z,hz⟩ := he P.val
  obtain ⟨u,hu⟩ := traced_germ hx hq hT ⟨U,hU,hf⟩ ⟨V,hV,ht⟩ hz hs
  have hu0 : u ≠ 0 := fun h0 => mul_ne_zero ht.1 h (by rw [← hu,h0,map_zero])
  have ho := Scheme.ord_algebraMap_nonneg (X := X.S) (x := P.val) hu0
  rw [hu,Scheme.ord_mul ht.1 h] at ho
  rw [ht.2 P hV,Nat.cast_one,one_mul,add_comm]
  unfold ord
  exact_mod_cast ho

theorem trace_generatesAt (hx : IsNormal X.S) (hq : 0 < q) (hT : PerfectTrace K q T)
    (hk : Cartier K) (hd : Cartier D)
    (x : X.S) (hs : ∃ z : X.S.presheaf.stalk x,
      LocalEquation E x (algebraMap _ X.S.functionField z) ∧
      z ∉ Ideal.span {w | ∃ y ∈ IsLocalRing.maximalIdeal (X.S.presheaf.stalk x), w = y^q})
    (hg :
      let B := ((1 : ℤ)-q) • K + q • D - E
      let R := X.S.presheaf.stalk x
      ∀ t, LocalEquation B x t → ∀ u : R,
        ∃ (m : ℕ) (a : Fin m → R) (z : Fin m → X.F), (∀ i, z i ∈ complete B 1) ∧
          algebraMap R X.S.functionField u =
            ∑ i, (algebraMap R X.S.functionField (a i))^q * (t * z i)) :
    ∃ s ∈ T '' complete (((1 : ℤ)-q) • K + q • D - E) 1, GeneratesAt D 1 s x := by
  let R := X.S.presheaf.stalk x
  let a := algebraMap R X.S.functionField
  obtain ⟨U,f,hU,hf⟩ := hk x
  obtain ⟨V,t,hV,ht⟩ := hd x
  obtain ⟨z,hz,hs⟩ := hs
  have hf' : LocalEquation K x f := ⟨U,hU,hf⟩
  have ht' : LocalEquation D x t := ⟨V,hV,ht⟩
  obtain ⟨v,hv⟩ := (hT.2 x f hf').2 z hs
  obtain ⟨m,b,w,hw,h⟩ := hg _ (equation hq hf' ht' hz) v
  choose u hu using fun i => traced_germ hx hq hT hf' ht' hz (hw i)
  have hz0 : a z ≠ 0 := by obtain ⟨_,_,h,_⟩ := hz; exact h
  have hf0 := hf.1
  have he : ∑ i, b i * u i = 1 := by
    apply FaithfulSMul.algebraMap_injective R X.S.functionField
    change a _ = a _
    rw [map_sum,map_one,← hv]
    change ∑ i, a (b i * u i) = T (f^(q-1)*a (v*z))
    change a v = ∑ i, a (b i)^q * (t^q / (f^(q-1)*a z) * w i) at h
    rw [map_mul a v,h,Finset.sum_mul,Finset.mul_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hu' : a (u i) = t * T (w i) := hu i
    rw [map_mul,hu',← mul_assoc,← hT.1]
    congr 1
    field_simp
    rw [mul_pow]
    ring
  have hex : ∃ i, IsUnit (u i) := by
    by_contra! hn
    have hmem : ∑ i, b i*u i ∈ IsLocalRing.maximalIdeal R :=
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hn i)
    rw [he] at hmem
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr hmem)
  obtain ⟨i,hi⟩ := hex
  exact ⟨_,⟨_,hw i,rfl⟩,unit_generates ht' (u i) hi (hu i)⟩

theorem trace_generates (hx : IsNormal X.S) (hq : 0 < q) (hT : PerfectTrace K q T)
    (hk : Cartier K) (hd : Cartier D)
    (hs : ∀ x : X.S, ∃ z : X.S.presheaf.stalk x,
      LocalEquation E x (algebraMap _ X.S.functionField z) ∧
      z ∉ Ideal.span {w | ∃ y ∈ IsLocalRing.maximalIdeal (X.S.presheaf.stalk x), w = y^q})
    (hg : ∀ x : X.S,
      let B := ((1 : ℤ)-q) • K + q • D - E
      let R := X.S.presheaf.stalk x
      ∀ t, LocalEquation B x t → ∀ u : R,
        ∃ (m : ℕ) (a : Fin m → R) (z : Fin m → X.F), (∀ i, z i ∈ complete B 1) ∧
          algebraMap R X.S.functionField u =
            ∑ i, (algebraMap R X.S.functionField (a i))^q * (t * z i)) (x : X.S) :
    ∃ s ∈ T '' complete (((1 : ℤ)-q) • K + q • D - E) 1, GeneratesAt D 1 s x := by
  exact trace_generatesAt hx hq hT hk hd x (hs x) (hg x)

end BCHM.Bounded.Pairing
