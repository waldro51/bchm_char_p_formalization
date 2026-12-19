module

public import BCHM.Session1.Restriction
public import BCHM.Adjunction
import BCHM.Numerical

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.BPF
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

theorem cartierPrincipal {D : Divisor X} {f : X.F} (h : Principal D f) : Cartier D :=
  fun x => ⟨⊤, f, Opens.mem_top x, h.1, fun P _ => h.2 P⟩

private theorem cartierAdd {D E : Divisor X} (hD : Cartier D) (hE : Cartier E) : Cartier (D + E) := by
  intro x
  obtain ⟨V, f, hx, hf, hlocalD⟩ := hD x
  obtain ⟨W, g, hx', hg, hlocalE⟩ := hE x
  refine ⟨V ⊓ W, f * g, ⟨hx, hx'⟩, mul_ne_zero hf hg, fun P hP => ?_⟩
  simp only [Finsupp.add_apply, hlocalD P hP.1, hlocalE P hP.2, ord, Scheme.ord_mul hf hg, Int.cast_add]

theorem isClosedDivisorSupport (D : Divisor X) : IsClosed (support D) :=
  isClosed_biUnion_finset fun _ _ => isClosed_closure

private theorem orderZeroOffSupport {D : Divisor X} {P : Prime X} (h : P.val ∉ support D) :
    D P = 0 := by
  apply Finsupp.notMem_support_iff.mp
  exact fun hP => h (Set.mem_iUnion₂.mpr ⟨P, hP, subset_closure (Set.mem_singleton _)⟩)

theorem unitOfFrame (hn : IsNormal X.S) {D : Divisor X} {x : X.S} {a : X.F}
    {b : X.S.presheaf.stalk x} (hab : algebraMap (X.S.presheaf.stalk x) X.F b = a)
    (ha : LocalEquation D x a) : IsUnit b ↔ x ∉ support D := by
  obtain ⟨V, hx, ha⟩ := ha
  constructor
  · intro hu hxD
    obtain ⟨P, hP, hxP⟩ := Set.mem_iUnion₂.mp hxD
    obtain ⟨W, hxW, s, hs⟩ := X.S.presheaf.exists_germ_eq b
    have hxB : x ∈ X.S.basicOpen s := (X.S.mem_basicOpen s x hxW).mpr (hs ▸ hu)
    have hsp : P.val ⤳ x := specializes_iff_mem_closure.mpr hxP
    have hPB := hsp.mem_open (X.S.basicOpen s).isOpen hxB
    have hPV := hsp.mem_open V.isOpen hx
    have hPW : P.val ∈ W := X.S.basicOpen_le s hPB
    have : Nonempty W := ⟨⟨x, hxW⟩⟩
    have hsa : X.S.germToFunctionField W s = a := by
      rw [← X.S.algebraMap_germ_eq_germToFunctionField hxW, hs, hab]
    have hzero : ord P a = 0 := by
      rw [← hsa, ord, ← X.S.algebraMap_germ_eq_germToFunctionField hPW]
      exact Scheme.ord_algebraMap_eq_zero_of_isUnit ((X.S.mem_basicOpen s P.val hPW).mp hPB)
    exact (Finsupp.mem_support_iff.mp hP) (by simp [ha.2 P hPV, hzero])
  · intro hnD
    let O : X.S.Opens := ⟨(support D)ᶜ, (isClosedDivisorSupport D).isOpen_compl⟩
    obtain ⟨u, hu, hu'⟩ := Session1.germ_unit_of_order_zero hn (V := V ⊓ O) ⟨hx, hnD⟩ a ha.1
      (fun P hP => Int.cast_eq_zero.mp ((ha.2 P hP.1).symm.trans (orderZeroOffSupport hP.2)))
    exact ((IsFractionRing.injective (X.S.presheaf.stalk x) X.F) (hu'.trans hab.symm)) ▸ hu

theorem properEffectiveCartier (hx : IsNormal X.S) (hn : IsNormal U.S)
    {P : Divisor U} (hq : Cartier P) (he : 0 ≤ P) (hη : π (genericPoint X.S) ∉ support P) :
    ∃ G : Divisor X, RestrictsCartier π P G ∧ ProperRestriction π P G ∧
      0 ≤ G ∧ support G = π ⁻¹' support P := by
  obtain ⟨G, _, hG, t, s, ⟨V, hV, ht⟩, hs, hframes⟩ := Session1.restrictCartier_exists hn π hq
  let O : U.S.Opens := ⟨(support P)ᶜ, (isClosedDivisorSupport P).isOpen_compl⟩
  obtain ⟨t₀, ht₀, ht₁⟩ := Session1.germ_unit_of_order_zero hn
      (V := V ⊓ O) ⟨hV, hη⟩ t ht.1 (fun E hE => by
    exact Int.cast_eq_zero.mp ((ht.2 E hE.1).symm.trans (orderZeroOffSupport hE.2)))
  let r := π.stalkMap (genericPoint X.S) t₀
  have hr : r ≠ 0 := (ht₀.map (π.stalkMap _).hom).ne_zero
  obtain ⟨F, hF, _⟩ := principalExists (r / s) (div_ne_zero hr hs)
  have hlocal (E : Prime X) : ∃ (a : U.F) (b : X.F),
      LocalEquation P (π E.val) a ∧ RestrictsFunction π (a / t) b ∧ b ≠ 0 ∧
      (G + F) E = (ord E (r * b) : ℝ) ∧ 0 ≤ ord E (r * b) := by
    obtain ⟨a, b, ha, hb, hbne, hGE⟩ := hframes E
    have hform : (G + F) E = (ord E (r * b) : ℝ) := by
      rw [Finsupp.add_apply, hGE, hF.2, ← Int.cast_add, add_comm]
      simp only [ord, ← Scheme.ord_mul (div_ne_zero hr hs) (mul_ne_zero hs hbne), ← mul_assoc,
        div_mul_cancel₀ _ hs]
    obtain ⟨W, hW, ha'⟩ := ha
    obtain ⟨u, hu⟩ := Session1.germ_of_order_nonneg hn hW a (fun Q hQ => by
      have hpos : 0 ≤ P Q := he Q
      rw [ha'.2 Q hQ] at hpos
      exact_mod_cast hpos)
    have hrestrict := Session1.restrict_germ π E.val u
    rw [hu] at hrestrict
    have htres : RestrictsFunction π t r := ⟨t₀, ht₁, rfl⟩
    have hmul := Session1.restrict_mul htres hb
    rw [mul_comm t, div_mul_cancel₀ _ ht.1] at hmul
    have hEq := Session1.restrict_unique hmul hrestrict
    refine ⟨a, b, ⟨W, hW, ha'⟩, hb, hbne, hform, ?_⟩
    rw [hEq, ord]
    apply Scheme.ord_algebraMap_nonneg
    exact fun hz => mul_ne_zero hr hbne (by rw [hEq, hz, map_zero])
  refine ⟨G + F, ⟨hq, cartierAdd hG (cartierPrincipal hF), t, r,
    ⟨V, hV, ht⟩, hr, fun E => ?_⟩, ?_, fun E => ?_, ?_⟩
  · obtain ⟨a, b, ha, hb, hn, hE, _⟩ := hlocal E
    exact ⟨a, b, ha, hb, hn, hE⟩
  · refine ⟨1, fun _ => 1, fun _ => P, fun _ => hq, by simp, fun E => ?_⟩
    obtain ⟨a, b, ha, hb, hn, hE, _⟩ := hlocal E
    have hr' := Session1.restrict_mul (show RestrictsFunction π t r from ⟨t₀, ht₁, rfl⟩) hb
    rw [mul_comm t, div_mul_cancel₀ _ ht.1] at hr'
    exact ⟨fun _ => a, fun _ => r*b, fun _ => ⟨ha, hr', mul_ne_zero hr hn⟩, by simpa using hE⟩
  · obtain ⟨a, b, _, _, _, hE, he⟩ := hlocal E
    rw [Finsupp.zero_apply, hE]
    exact_mod_cast he
  · ext x
    obtain ⟨W, a, hW, ha⟩ := hq (π x)
    obtain ⟨a₀, ha₀⟩ := Session1.germ_of_order_nonneg hn hW a (fun Q hQ => by
      have hpos : 0 ≤ P Q := he Q
      rw [ha.2 Q hQ] at hpos
      exact_mod_cast hpos)
    let b₀ := π.stalkMap x a₀
    let b := algebraMap (X.S.presheaf.stalk x) X.F b₀
    have hres : RestrictsFunction π a b := by
      simpa only [ha₀] using Session1.restrict_germ π x a₀
    have hbn : b ≠ 0 := by
      obtain ⟨z, hz, hz'⟩ := hres
      have hunit : IsUnit z := (unitOfFrame hn hz ⟨W,
        ((genericPoint_specializes x).map π.continuous).mem_open W.isOpen hW, ha⟩).mpr hη
      exact hz' ▸ (hunit.map (π.stalkMap _).hom).ne_zero
    have hb : LocalEquation (G + F) x b := by
      refine ⟨π ⁻¹ᵁ W, hW, hbn, fun E hE => ?_⟩
      obtain ⟨q, s', hq', hs', hsne, hE', _⟩ := hlocal E
      have hres' := Session1.restrict_mul (show RestrictsFunction π t r from ⟨t₀, ht₁, rfl⟩) hs'
      rw [mul_comm t, div_mul_cancel₀ _ ht.1] at hres'
      have horder := Session1.order_agreement (t := 1) hn E hq' ⟨W, hE, ha⟩ ha.1
        (by simpa only [div_one] using hres') (by simpa only [div_one] using hres) hbn
      rw [hE', horder]
    exact not_iff_not.mp ((unitOfFrame hx (show algebraMap _ _ b₀ = b from rfl) hb).symm.trans
      ((isUnit_map_iff (π.stalkMap x).hom a₀).trans (unitOfFrame hn ha₀ ⟨W, hW, ha⟩)))

theorem restrictEffectiveCartier (hx : IsNormal X.S) (hn : IsNormal U.S)
    {P : Divisor U} (hq : Cartier P) (he : 0 ≤ P) (hη : π (genericPoint X.S) ∉ support P) :
    ∃ G : Divisor X, RestrictsCartier π P G ∧ 0 ≤ G ∧ support G = π ⁻¹' support P := by
  obtain ⟨G, hg, _, he', hs⟩ := properEffectiveCartier hx hn hq he hη
  exact ⟨G, hg, he', hs⟩

theorem degreePrincipal [IsAlgClosed k] (hn : IsNormal X.S) (C : Curve X)
    {D : Divisor X} {f : X.F} (h : Principal D f) : degree C D = 0 := by
  have hc := cartierPrincipal h
  have hz : Cartier (0 : Divisor C.T) := fun x =>
    ⟨⊤, 1, Opens.mem_top x, one_ne_zero, by simp [ord]⟩
  have hchart (x : X.S) : LocalEquation D x f :=
    ⟨⊤, Opens.mem_top x, h.1, fun P _ => h.2 P⟩
  have hr : RestrictsCartier C.f D 0 := by
    refine ⟨hc, hz, f, 1, hchart _, one_ne_zero, fun P => ⟨f, 1, hchart _, ?_, one_ne_zero, ?_⟩⟩
    · exact ⟨1, by rw [div_self h.1, map_one], by simp⟩
    · simp [ord]
  have hr' : Restricts C.f D 0 :=
    ⟨1, fun _ => 1, fun _ => D, fun _ => 0, fun _ => hr, by simp, by simp⟩
  simpa using (degreeRestriction C D (Session1.realCartier hc) hn).2 0 hr'

end BCHM.BPF
end
end
