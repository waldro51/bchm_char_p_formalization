module

public import BCHM.Session1.KleimanSupport
public import BCHM.Session1.KleimanFixed
public import BCHM.Session1.KleimanInclusion
public import BCHM.Session1.KleimanAvoid
import StacksFrontier.AlgebraicGeometry.ProjectionFormula.Basic

/-! To compare sections on the fixed divisor we only need ampleness
on its support. The projection formula carries the injection obtained
by avoiding associated points back to the ambient variety. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Filter
open Stacks.Ample Stacks.AlgebraicGeometry.CoherentTFAE
open scoped Classical
universe u
namespace BCHM.Session1.Kleiman
open Foundations.Rational

section Pushforward
variable {X Z : Scheme.{u}} [IsLocallyNoetherian X]
  (L : X.Modules) [IsInvertibleModule X L]

theorem push_injection (i : Z ⟶ X) [IsClosedImmersion i] (G : Z.Modules)
    {n : ℕ} (g : G ⟶ Scheme.Modules.tensorObj (X := Z) G
      (tensorPowModule Z ((Scheme.Modules.pullback i).obj L) (n : ℤ))) [Mono g]
    {F : X.Modules} (e : (Scheme.Modules.pushforward i).obj G ≅ F) :
    ∃ j : F ⟶ Scheme.Modules.tensorObj (X := X) F (tensorPowModule X L (n : ℤ)),
      Mono j := by
  let P := Scheme.Modules.pushforward i
  let M := tensorPowModule X L (n : ℤ)
  have : IsInvertibleModule X M := isInvertibleModule_tensorPowModule X _ _
  let a := tensorCongr (Y := Z) (Iso.refl G)
    (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso i L n).symm
  let b := (Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso i G M).symm
  let c := (P.mapIso a) ≪≫ b ≪≫ tensorCongr (Y := X) e (Iso.refl M)
  exact ⟨e.inv ≫ P.map g ≫ c.hom, mono_comp' (inferInstanceAs (Mono e.inv))
    (mono_comp' (P.map_mono g) (inferInstanceAs (Mono c.hom)))⟩

theorem supported_injection (h : OnSmaller L) (F : X.Modules) [F.IsCoherent]
    (hF : _root_.SheafOfModules.supp F ≠ Set.univ) :
    ∃ n : ℕ, 0 < n ∧ ∃ j : F ⟶ Scheme.Modules.tensorObj (X := X) F
      (tensorPowModule X L (n : ℤ)), Mono j := by
  let i := (annihilatorIdeal F).subschemeι
  have hr : Set.range i.base ≠ Set.univ := by
    rwa [supp_eq_support_annihilatorIdeal F, ← (annihilatorIdeal F).range_subschemeι] at hF
  obtain ⟨G,hG,⟨e⟩⟩ := exists_isCoherent_pushforward_iso_subschemeι_annihilatorIdeal F
  have : IsLocallyNoetherian (annihilatorIdeal F).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian i
  have : IsInvertibleModule (annihilatorIdeal F).subscheme ((Scheme.Modules.pullback i).obj L) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback i L
  have ha := h _ i hr
  obtain ⟨n,hn,g,hg⟩ := ample_injection _ ha G
  exact ⟨n,hn,push_injection L i G g e⟩

end Pushforward

variable {k : Type u} [Field k] {X : Variety k} (hx : IsNormal X.S)
  {T E H : Divisor X} [IsProper X.toSpec]

theorem compare_increments (ht : Cartier T) (h₀ : 0 ≤ T)
    [IsInvertibleModule X.S (sheaf hx T)]
    (hp : Stacks.Ample.IsAmple X.S (sheaf hx T))
    (hh : Cartier H) (he : Cartier E)
    [IsInvertibleModule X.S (sheaf hx E)]
    (ha : OnSmaller (sheaf hx E)) {a d : ℕ} (h : E+a • H = d • T) :
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ m : ℕ in atTop,
      size ((m+1) • T+(q*a) • H) + size ((m+q*d) • T) ≤
      size ((m+1+q*d) • T) + size (m • T+(q*a) • H) := by
  let g := effective_inclusion hx h₀
  have hg : Mono g := mono_inclusion hx h₀
  have := coherent hx T ht
  have := coherent hx 0 (zero_cartier X)
  have := isCoherent_cokernel g
  obtain ⟨q,hq,i,hi⟩ := supported_injection (sheaf hx E) ha (cokernel g) (inclusion_support hx h₀)
  let b := tensorCongr (Y := X.S) (Iso.refl (cokernel g)) (powerIso hx E he q hq)
  have heq : q • E + (q*a) • H = (q*d) • T := by
    rw [mul_smul,← nsmul_add,h,← mul_smul]
  have hm : Mono (i ≫ b.hom) := mono_comp' hi (inferInstanceAs (Mono b.hom))
  exact ⟨q,hq,fixed_increment (hg := hg) (hi := hm) hx ht hp g (multiple_cartier H hh (q*a))
    (multiple_cartier E he q) heq (i ≫ b.hom)⟩

end BCHM.Session1.Kleiman
end
