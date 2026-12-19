module

public import BCHM.Session2.LocalOrders
import BCHM.Session1.Restriction
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Restrict principal relations and compare them on the common graph. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ} {A : Setup k n}

private theorem markedEffective {L : Prime X} {M : Divisor X} {f : X.F}
    (hx : IsNormal X.S) (hreg : ∀ x ∉ L.locus, Reg x f)
    (hM : Principal (M + ord L f • L.divisor) f) : 0 ≤ M ∧ M L = 0 := by
  have h0 := hM.2 L
  simp [Prime.divisor, zsmul_eq_mul] at h0
  refine ⟨fun Q => ?_, h0⟩
  by_cases h : L = Q
  · subst Q
    simp [h0]
  have hQ : Q.val ∉ L.locus := by
    intro hmem
    have hle := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hmem)
    have hlt := lt_of_le_not_ge hle (fun hge => h (Subtype.ext
      ((Scheme.le_iff_specializes.mp hle).antisymm (Scheme.le_iff_specializes.mp hge)).eq))
    have := Order.coheight_add_one_le hlt
    rw [L.property, Q.property] at this
    norm_num at this
  have := primeDVR hx Q
  have hf : 0 ≤ ord Q f := (Scheme.exists_algebraMap_eq_iff_ord_nonneg f).mp (hreg Q.val hQ)
  have he := hM.2 Q
  simp [Prime.divisor, h] at he
  simpa [he] using Int.cast_nonneg (R := ℝ) hf

/-- Two rational equations of the same divisor have restrictions with
the same orders, even on a birational model of the normalized prime. -/
theorem transportOrder (T : Target A) (D : Divisor A.X) (x y : A.X.F) (s t : A.S.F)
    (hx : Principal D x) (hy : Principal D y) (hs : RestrictsFunction A.ν.ι x s)
    (ht : RestrictsFunction A.ν.ι y t) (ht0 : t ≠ 0) (E : Prime T.T) :
    ord E (T.transport s) = ord E (T.transport t) := by
  obtain ⟨P, hp, _⟩ := T.π.primeOver T.normal E
  have comp (z : A.S.F) : ord E (T.transport z) = ord P (T.r.pull z) := by
    rw [← T.π.ord_pull T.normal T.normalV P E hp]
    simp [Target.transport]
  rw [comp, comp]
  let z := T.r.f P.val
  obtain ⟨u, hu, he⟩ := Session1.ratio_unit (x := A.ν.ι z) A.normalX
    (show LocalEquation D _ x from ⟨⊤, trivial, hx.1, fun Q _ => hx.2 Q⟩)
    (show LocalEquation D _ y from ⟨⊤, trivial, hy.1, fun Q _ => hy.2 Q⟩)
  have h := Session1.restrict_germ A.ν.ι z u
  rw [he] at h
  have h' := restrictMul h ht
  rw [div_mul_cancel₀ _ hy.1] at h'
  have hunit := (hu.map (A.ν.ι.stalkMap z).hom).map (T.r.f.stalkMap P.val).hom
  rw [restrictUnique hs h', map_mul, ← T.r.pull_stalk,
    ord, Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero hunit.ne_zero)
      ((map_ne_zero _).mpr ht0), Scheme.ord_algebraMap_eq_zero_of_isUnit hunit, zero_add]
  rfl

theorem shiftPrincipal (T : Target A) (M : Divisor A.X) (c : ℚ) (G : Divisor T.T)
    (hG : Shifted T M c G) (f : A.X.F) (b : A.S.F)
    (hf : Principal (M - (c : ℝ) • A.P) f) (hb : RestrictsFunction A.ν.ι f b) (hb0 : b ≠ 0) :
    Principal (G - (c : ℝ) • T.H) (T.transport b) := by
  obtain ⟨_, _, _, _, _, _, _, _, d, y, s, hd, hy, hs, he⟩ := hG
  have hp : Principal (d • (M - (c : ℝ) • A.P)) (f^d) := by
    refine ⟨pow_ne_zero _ hf.1, fun Q => ?_⟩
    rw [Finsupp.smul_apply, hf.2]
    simp [ord, nsmul_eq_mul]
  refine ⟨(map_ne_zero _).mpr hb0, fun E => ?_⟩
  have eq := he.2 E
  rw [transportOrder T _ _ _ _ _ hy hp hs (restrictPow hb d) (pow_ne_zero d hb0) E,
    map_pow] at eq
  simp only [Finsupp.smul_apply, nsmul_eq_mul, ord, Scheme.ord_pow, Int.cast_mul,
    Int.cast_natCast] at eq
  exact mul_left_cancel₀ (by positivity : (d : ℝ) ≠ 0) eq

theorem removeOrder (T : Target A) {p : ℕ} (hc : FullComparison p T)
    (t f : A.X.F) (ht : Principal (A.L.divisor - A.P) t)
    (hf : f ≠ 0) (hreg : ∀ x ∉ A.L.locus, Reg x f)
    (M : Divisor A.X) (hM : Principal (M + ord A.L f • A.L.divisor) f) :
    ∃ (b : A.S.F) (G : Divisor T.T), RestrictsFunction A.ν.ι (f * t ^ (-ord A.L f)) b ∧
      Principal (G + ord A.L f • T.H) (T.transport b) ∧ 0 ≤ G ∧
      Shifted T M (-(ord A.L f : ℚ)) G := by
  obtain ⟨hm, hz⟩ := markedEffective A.normalX hreg hM
  let j := ord A.L f
  let c : ℚ := -j
  let g := f * t ^ (-j)
  have hg : Principal (M - (c : ℝ) • A.P) g := by
    refine ⟨mul_ne_zero hf (zpow_ne_zero _ ht.1), fun Q => ?_⟩
    have h1 := hM.2 Q
    have h2 := ht.2 Q
    simp only [Finsupp.add_apply, Finsupp.smul_apply, zsmul_eq_mul] at h1
    rw [Finsupp.sub_apply] at h2
    rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    unfold c g
    rw [ord, Scheme.ord_mul hf (zpow_ne_zero _ ht.1), Scheme.ord_zpow]
    push_cast
    unfold ord at h1 h2
    change M Q + (j : ℝ) * A.L.divisor Q = _ at h1
    rw [← h1, ← h2]
    ring
  have hi : IntegralDiv M := by
    intro Q
    obtain ⟨a, ha⟩ := primeIntegral A.L Q
    have he := hM.2 Q
    simp only [Finsupp.add_apply, Finsupp.smul_apply, zsmul_eq_mul, ha] at he
    exact ⟨ord Q f - ord A.L f * a, by push_cast; linarith⟩
  let J : Shift A := ⟨M, c, hi, hz, ⟨1, g, one_pos, by rwa [one_smul]⟩⟩
  obtain ⟨G, hG, hpos, _⟩ := hc.2.1 J
  have ho : ord A.L g = 0 := by
    have he := hg.2 A.L
    simp [hz, A.Pavoids] at he
    exact_mod_cast he.symm
  have := primeDVR A.normalX A.L
  obtain ⟨b, hb⟩ := restrictOfReg A.ν (show Reg A.L.val g from
    (Scheme.exists_algebraMap_eq_iff_ord_nonneg g).mpr ho.ge)
  have hb0 := (restrictInvOfOrdZero A.normalX hg.1 ho hb).1
  refine ⟨b, G, hb, ?_, hpos hm, hG⟩
  simpa [c, j, Int.cast_smul_eq_zsmul] using shiftPrincipal T M c G hG g b hg hb hb0

end BCHM.Comparison
end
end

