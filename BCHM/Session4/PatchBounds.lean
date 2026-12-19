module

public import BCHM.Session4.PatchPosition
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {k : Type u} [Field k] {X Y : Variety k}

theorem primeSupport (E : Divisor X) (P : Prime X) : P.val ∈ support E ↔ P ∈ E.support := by
  constructor
  · intro hp
    obtain ⟨Q,hQ,h⟩ := Set.mem_iUnion₂.mp hp
    have hl : P.val ≤ Q.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr h)
    have he : P.val = Q.val := by
      by_contra hn
      have hlt : P.val < Q.val := lt_of_le_not_ge hl fun hge => hn
        (((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hl)).eq)
      have hh := Order.coheight_add_one_le hlt
      rw [P.property,Q.property] at hh
      exact (by decide : ¬ (1 + 1 : ℕ∞) ≤ 1) hh
    rwa [show P = Q from Subtype.ext he]
  · exact fun hp => Set.mem_iUnion₂.mpr ⟨P,hp,subset_closure (Set.mem_singleton _)⟩

theorem scaleSupport {m : ℕ} (hm : 0 < m) (E : Divisor X) :
    support (m • E) = support E := by
  have he : (m • E).support = E.support := by
    ext P
    simp only [Finsupp.mem_support_iff,Finsupp.smul_apply,nsmul_eq_mul,
      mul_ne_zero_iff,ne_eq,Nat.cast_eq_zero,hm.ne',not_false_eq_true,true_and]
  unfold support
  rw [he]

theorem framePower {y : Y.S} {H : Divisor Y} {s : Y.F} (h : LocalEquation H y s) (d : ℕ) :
    LocalEquation (d • H) y (s^d) := by
  obtain ⟨V,hv,h0,he⟩ := h
  refine ⟨V,hv,pow_ne_zero _ h0,fun Q hQ => ?_⟩
  rw [Finsupp.smul_apply,nsmul_eq_mul,he Q hQ,ord,ord,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast]

theorem frameSubtract {y : Y.S} {H S : Divisor Y} {s t : Y.F}
    (h : LocalEquation H y s) (g : LocalEquation S y t) :
    LocalEquation (H-S) y (s/t) := by
  obtain ⟨V,hv,h0,he⟩ := h
  obtain ⟨U,hu,ht,ht'⟩ := g
  refine ⟨V ⊓ U,⟨hv,hu⟩,div_ne_zero h0 ht,fun Q hQ => ?_⟩
  rw [Finsupp.sub_apply,he Q hQ.1,ht' Q hQ.2,ord,ord,ord,Scheme.ord_div _ h0 ht,Int.cast_sub]

theorem frameAdd {y : Y.S} {H S : Divisor Y} {s t : Y.F}
    (h : LocalEquation H y s) (g : LocalEquation S y t) :
    LocalEquation (H+S) y (s*t) := by
  obtain ⟨V,hv,h0,he⟩ := h
  obtain ⟨U,hu,ht,ht'⟩ := g
  refine ⟨V ⊓ U,⟨hv,hu⟩,mul_ne_zero h0 ht,fun Q hQ => ?_⟩
  rw [Finsupp.add_apply,he Q hQ.1,ht' Q hQ.2,ord,ord,ord,Scheme.ord_mul h0 ht,Int.cast_add]

/-- A single order bound controls all powers. Only the prime components
of E need a choice of centre, and every such centre lies over S. -/
theorem compareSections (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (e : Y.F ≃+* X.F) (V : X.S.Opens) (U : Y.S.Opens)
    (E F : Divisor X) (H S : Divisor Y) (hh : Cartier H) (hc : Cartier S) (hs : 0 ≤ S)
    (hon : ∀ P : Prime X, P.val ∈ support E →
      ∃ y ∈ U, y ∈ support S ∧ Centre e P y)
    (hoff : ∀ P : Prime X, P.val ∈ V → P.val ∉ support E →
      ∃ Q : Prime Y, Q.val ∈ U ∧ S Q = 0 ∧ F P = H Q ∧ ∀ t, ord P (e t) = ord Q t) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ d : ℕ, ∀ t : Y.F, IsSection (d • (H-b • S)) U 1 t →
      IsSection (d • F) V 1 (e t) := by
  have he : ∀ᶠ b : ℕ in atTop, ∀ P ∈ E.support, ∀ d : ℕ, ∀ t : Y.F, t ≠ 0 →
      IsSection (d • (H-b • S)) U 1 t → 0 ≤ (ord P (e t) : ℝ) + (d • F) P := by
    refine (eventually_all_finset _).mpr fun P hp => ?_
    obtain ⟨y,hyU,hsy,he⟩ := hon P ((primeSupport E P).mpr hp)
    obtain ⟨A,a,hA,ha,ha'⟩ := hh y
    obtain ⟨B,u,hB,hu,hu'⟩ := hc y
    have h1 : LocalEquation H y a := ⟨A,hA,ha,ha'⟩
    have h2 : LocalEquation S y u := ⟨B,hB,hu,hu'⟩
    have hpos : (1:ℝ) ≤ ord P (e u) := by
      exact_mod_cast (show (1:ℤ) ≤ ord P (e u) from he.positive hx hy hs hsy h2)
    obtain ⟨b₀,hb₀⟩ := exists_nat_gt ((ord P (e a) : ℝ) - F P)
    filter_upwards [eventually_ge_atTop b₀] with b hb
    intro d t ht hsec
    have hb' : (b₀:ℝ) ≤ b := by exact_mod_cast hb
    have hcap : (ord P (e (a / u^b)) : ℝ) ≤ F P := by
      rw [map_div₀,map_pow,ord,Scheme.ord_div _ ((map_ne_zero _).mpr ha)
        (pow_ne_zero b ((map_ne_zero _).mpr hu)),Scheme.ord_pow,Int.cast_sub,Int.cast_mul,
        Int.cast_natCast]
      have hm := mul_le_mul_of_nonneg_left hpos (Nat.cast_nonneg (α := ℝ) b)
      unfold ord at hb₀ hm
      linarith
    rw [Finsupp.smul_apply,nsmul_eq_mul]
    exact (he.sectionBound hy hyU ht hsec (frameSubtract h1 (framePower h2 b))).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg _)))
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.1 he
  refine ⟨b₀,fun b hb d t ht => ?_⟩
  by_cases h0 : t = 0
  · exact .inl (by rw [h0,map_zero])
  apply (sectionOrders ((map_ne_zero e).mpr h0)).mpr
  intro P hp
  by_cases hP : P.val ∈ support E
  · exact hb₀ b hb P ((primeSupport E P).mp hP) d t h0 ht
  obtain ⟨Q,hq,hQ,hF,hord⟩ := hoff P hp hP
  have hg := (sectionOrders h0).mp ht Q hq
  rw [hord,Finsupp.smul_apply,hF]
  simpa only [Finsupp.smul_apply,Finsupp.sub_apply,hQ,smul_zero,sub_zero] using hg

end BCHM.BPF.Patch
end
