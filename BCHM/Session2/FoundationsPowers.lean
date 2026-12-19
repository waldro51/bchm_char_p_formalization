module

public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Affine.InvertPrime
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! A finite map bijective on algebraically closed points factors an iterate of Frobenius. -/

open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Foundations

variable {R S : Type u} [CommRing R] [CommRing S]

private theorem universalOfGeometric (f : R →+* S) (hf : f.Finite)
    (hb : ∀ (K : Type u) [Field K] [IsAlgClosed K],
      Function.Bijective (fun g : S →+* K => g.comp f)) :
    UniversalHomeomorphism (Scheme.Spec.map (CommRingCat.ofHom f).op) := by
  let g := Spec.map (CommRingCat.ofHom f)
  refine (universalHomeomorphism_iff_integral_universallyInjective_surjective g).mpr
    ⟨IsIntegralHom.SpecMap_iff.mpr hf.to_isIntegral, ?_, ?_⟩
  · apply ((tfae_universallyInjective g).out 2 1).mp
    intro K _ α β h
    obtain ⟨a, rfl⟩ := Scheme.Spec.map_surjective α
    obtain ⟨b, rfl⟩ := Scheme.Spec.map_surjective β
    have he : a ≫ (CommRingCat.ofHom f).op = b ≫ (CommRingCat.ofHom f).op :=
      Scheme.Spec.map_injective (by simpa only [Scheme.Spec.map_comp] using! h)
    have hab : a.unop.hom.comp f = b.unop.hom.comp f :=
      congrArg (fun z => z.unop.hom) he
    let j := algebraMap K (AlgebraicClosure K)
    have h' : j.comp a.unop.hom = j.comp b.unop.hom :=
      (hb (AlgebraicClosure K)).1 (by
        change (j.comp a.unop.hom).comp f = (j.comp b.unop.hom).comp f
        rw [RingHom.comp_assoc, RingHom.comp_assoc, hab])
    have ht : a.unop.hom = b.unop.hom :=
      RingHom.ext fun x => j.injective (DFunLike.congr_fun h' x)
    exact congrArg Scheme.Spec.map (congrArg Quiver.Hom.op (CommRingCat.hom_ext ht))
  · rw [surjective_iff]
    intro x
    let X := Spec (.of R)
    let K := X.residueField x
    let L := AlgebraicClosure K
    let y := Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ X.fromSpecResidueField x
    obtain ⟨a, ha⟩ := Scheme.Spec.map_surjective y
    obtain ⟨b, hb'⟩ := (hb L).2 a.unop.hom
    let z := Spec.map (CommRingCat.ofHom b)
    have hz : z ≫ g = y := by
      rw [← ha]
      change Scheme.Spec.map (CommRingCat.ofHom b).op ≫
        Scheme.Spec.map (CommRingCat.ofHom f).op = _
      rw [← Scheme.Spec.map_comp]
      exact congrArg Scheme.Spec.map (congrArg Quiver.Hom.op (CommRingCat.hom_ext hb'))
    let t : Spec (.of L) := IsLocalRing.closedPoint L
    refine ⟨z t, ?_⟩
    change (z ≫ g) t = x
    rw [hz]
    exact Scheme.fromSpecResidueField_apply x _

private theorem awayZero {A : Type u} [CommRing A] {x : A} (hx : x = 0) :
    Subsingleton (Localization.Away x) :=
  IsLocalization.subsingleton (M := Submonoid.powers x) ⟨1, by simp [hx]⟩

private theorem uniformExponent {p : ℕ} [CharP S p] (hp : p.Prime)
    (f : R →+* S) (hf : f.Finite)
    (h : ∀ b : S, ∃ n : ℕ, b^(p^n) ∈ Set.range f) :
    ∃ e : ℕ, ∀ b : S, b^(p^e) ∈ Set.range f := by
  have : Fact p.Prime := ⟨hp⟩
  let := f.toAlgebra
  have : Module.Finite R S := hf
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := S)
  choose n hn using h
  let e := s.sup n
  refine ⟨e, fun b => ?_⟩
  have hb : b ∈ Submodule.span R (s : Set S) := hs.symm ▸ Submodule.mem_top
  induction hb using Submodule.span_induction with
  | mem x hx =>
    have hle : n x ≤ e := Finset.le_sup (f := n) hx
    obtain ⟨a, ha⟩ := hn x
    refine ⟨a^(p^(e - n x)), ?_⟩
    rw [map_pow, ha, ← pow_mul, ← pow_add, Nat.add_sub_of_le hle]
  | zero => exact ⟨0, by simp [zero_pow (pow_ne_zero e hp.ne_zero)]⟩
  | add x y _ _ h₁ h₂ =>
    obtain ⟨a, ha⟩ := h₁
    obtain ⟨b, hb⟩ := h₂
    exact ⟨a + b, by rw [map_add, ha, hb, add_pow_char_pow]⟩
  | smul a x _ h₁ =>
    obtain ⟨b, hb⟩ := h₁
    refine ⟨a^(p^e)*b, ?_⟩
    rw [map_mul, map_pow, hb, Algebra.smul_def, mul_pow, RingHom.algebraMap_toAlgebra]

/-- The pointwise exponent from Tag 0CNF is bounded on module generators. A second
Frobenius iterate eliminates the nilpotent ambiguity of lifts. -/
public theorem frobeniusFactor [IsNoetherianRing R] {p : ℕ} [CharP R p] [CharP S p]
    (hp : p.Prime) (f : R →+* S) (hf : f.Finite)
    (hb : ∀ (K : Type u) [Field K] [IsAlgClosed K],
      Function.Bijective (fun g : S →+* K => g.comp f)) :
    ∃ (e : ℕ) (g : S →+* R), (∀ x, g (f x) = x^(p^e)) ∧ (∀ y, f (g y) = y^(p^e)) := by
  have : Fact p.Prime := ⟨hp⟩
  have := awayZero (CharP.cast_eq_zero R p)
  have := awayZero (congrArg f (CharP.cast_eq_zero R p) |>.trans (map_zero f))
  obtain ⟨hker, hpow⟩ :=
    (universalHomeomorphism_iff_locallyNilpotent_ker_and_pow_mem_range f p hp
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩).mp
        (universalOfGeometric f hf hb)
  obtain ⟨e, he⟩ := uniformExponent hp f hf (fun b => by
    obtain ⟨n, _, hn⟩ := hpow b
    exact ⟨n, hn⟩)
  obtain ⟨m, hm⟩ := (Ideal.fg_of_isNoetherianRing (RingHom.ker f)).isNilpotent_iff_le_nilradical.mpr
    (fun x hx => mem_nilradical.mpr (hker x hx))
  have heq (x y : R) (h : f x = f y) : x^(p^m) = y^(p^m) := by
    have hxy : x - y ∈ RingHom.ker f := RingHom.mem_ker.mpr (by rw [map_sub, h, sub_self])
    have h0 := Ideal.pow_mem_pow hxy m
    rw [hm, Ideal.zero_eq_bot, Ideal.mem_bot] at h0
    rw [← sub_eq_zero, ← sub_pow_char_pow]
    exact pow_eq_zero_of_le (Nat.lt_pow_self hp.one_lt).le h0
  choose a ha using he
  let g : S →+* R :=
    { toFun := fun y => (a y)^(p^m)
      map_zero' := by
        rw [heq _ 0 (by simp [ha, zero_pow (pow_ne_zero e hp.ne_zero)])]
        exact zero_pow (pow_ne_zero m hp.ne_zero)
      map_one' := by rw [heq _ 1 (by simp [ha]), one_pow]
      map_add' := by
        intro x y
        rw [← add_pow_char_pow]
        exact heq _ _ (by simp [ha, add_pow_char_pow])
      map_mul' := by
        intro x y
        rw [← mul_pow]
        exact heq _ _ (by simp [ha, mul_pow]) }
  refine ⟨e+m, g, fun x => ?_, fun y => ?_⟩
  · change (a (f x))^(p^m) = _
    rw [pow_add, pow_mul]
    exact heq _ _ (by simp [ha])
  · change f ((a y)^(p^m)) = _
    rw [map_pow, ha, ← pow_mul, ← pow_add]

end BCHM.Foundations
