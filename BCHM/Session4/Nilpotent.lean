module

public import BCHM.Types.BasePointFree
public import StacksFrontier.AlgebraicGeometry.Frobenius
import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.IdealPowerAnnihilation
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.Frobenius
open scoped Classical
universe u
namespace BCHM.BPF

variable {S T B : Scheme.{u}}

/-- Restrict a family of generating sections further along a scheme map. -/
theorem Generates.pullTop {L : Line S} {g : T ⟶ S} {n : ℕ}
    (h : Generates L g n ⊤) (f : B ⟶ T) : Generates L (f ≫ g) n ⊤ := by
  intro x _
  obtain ⟨s,hs,i,hi,hu⟩ := h (f x) trivial
  refine ⟨fun j => f.app _ (s j),fun j l y hy hj hl => ?_,i,hi,?_⟩
  · have he := congrArg (f.stalkMap y) (hs j l (f y) trivial hj hl)
    erw [map_mul,map_pow, Scheme.Hom.germ_stalkMap_apply f _ y,
      Scheme.Hom.germ_stalkMap_apply f _ y] at he
    erw [Scheme.Hom.stalkMap_comp,CommRingCat.comp_apply]
    exact he
  · have he := hu.map (f.stalkMap x).hom
    change IsUnit (f.stalkMap x (T.presheaf.germ _ (f x) hi (s i))) at he
    erw [Scheme.Hom.germ_stalkMap_apply] at he
    exact he

variable {p : ℕ} [Fact p.Prime]

private theorem frobeniusStalk (hb : IsInCharacteristic S p) (x : S)
    (z : S.presheaf.stalk x) : (absoluteFrobenius S p hb).stalkMap x z = z^p := by
  obtain ⟨V,hV,t,rfl⟩ := S.presheaf.exists_germ_eq z
  erw [Scheme.Hom.germ_stalkMap_apply, absoluteFrobenius_app_apply, map_pow]
  exact rfl

/-- Absorb the absolute Frobenius into the tensor exponent. -/
private theorem frobeniusPower (hb : IsInCharacteristic S p) (f : S ⟶ B) (L : Line B)
    (n : ℕ) (h : Generates L (absoluteFrobenius S p hb ≫ f) n ⊤) :
    Generates L f (p*n) ⊤ := by
  intro x hx
  obtain ⟨s,hs,i,hi,hu⟩ := h x hx
  refine ⟨s,fun j l y hy hj hl => ?_,i,hi,hu⟩
  have he := hs j l y hy hj hl
  erw [Scheme.Hom.stalkMap_comp,CommRingCat.comp_apply,frobeniusStalk,← pow_mul] at he
  exact he

private theorem iteratePower (hb : IsInCharacteristic S p) (e : ℕ) :
    ∃ f : S ⟶ S, (∀ (V : S.Opens) (t : Γ(S,V)), t^(p^e) = 0 → f.app V t = 0) ∧
      ∀ {B : Scheme.{u}} (g : S ⟶ B) (L : Line B) (n : ℕ),
        Generates L (f ≫ g) n ⊤ → Generates L g (p^e*n) ⊤ := by
  induction e with
  | zero =>
    refine ⟨𝟙 S, fun V t h => ?_, fun g L n h => ?_⟩
    · change t = 0
      simpa using h
    · simpa using h
  | succ e ih =>
    obtain ⟨f,hf,hh⟩ := ih
    refine ⟨absoluteFrobenius S p hb ≫ f,fun V t ht => ?_,fun g L n h => ?_⟩
    · erw [Scheme.Hom.comp_app,CommRingCat.comp_apply,absoluteFrobenius_app_apply,← map_pow]
      exact hf _ _ (by rw [← pow_mul,← pow_succ']; exact ht)
    · rw [pow_succ,mul_assoc]
      apply hh g L (p*n)
      exact frobeniusPower hb (f ≫ g) L n (by simpa only [Category.assoc] using h)

/-- A uniform Frobenius power kills the defining ideal of a surjective
closed immersion, so generators of a pulled back line bundle extend after a power. -/
theorem thickeningPullPower [IsLocallyNoetherian S] [CompactSpace S]
    (hb : IsInCharacteristic S p) (i : T ⟶ S) [IsClosedImmersion i] (hs : Function.Surjective i)
    (g : S ⟶ B) (L : Line B) (n : ℕ) (h : Generates L (i ≫ g) n ⊤) :
    ∃ e : ℕ, Generates L g (p^e*n) ⊤ := by
  have hle : i.ker ≤ (⊥ : S.IdealSheafData).radical := by
    rw [Scheme.IdealSheafData.radical_bot,← Scheme.IdealSheafData.vanishingIdeal_top,
      ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
    exact fun x _ => i.range_subset_ker_support (hs x)
  obtain ⟨e,he⟩ := Scheme.IdealSheafData.exists_pow_le_of_le_radical hle
  obtain ⟨f,hf,hh⟩ := iteratePower hb e
  have hk : i.ker ≤ f.ker := by
    intro A
    rw [Scheme.Hom.ker_apply f]
    intro t ht
    have hz : t^e = 0 := he A (Ideal.pow_mem_pow ht e)
    exact hf A.val t (pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le hz)
  have h' := h.pullTop (IsClosedImmersion.lift i f hk)
  rw [← Category.assoc, IsClosedImmersion.lift_fac] at h'
  exact ⟨e, hh g L n h'⟩

/-- Generation after pullback to a nilpotent closed subscheme extends after
a uniform Frobenius power. -/
theorem thickeningPower [IsLocallyNoetherian S] [CompactSpace S]
    (hb : IsInCharacteristic S p) (i : T ⟶ S) [IsClosedImmersion i] (hs : Function.Surjective i)
    (L : Line S) (n : ℕ) (h : Generates L i n ⊤) :
    ∃ e : ℕ, Generates L (𝟙 S) (p^e*n) ⊤ :=
  thickeningPullPower hb i hs (𝟙 S) L n (by simpa using h)

end BCHM.BPF
end
end
