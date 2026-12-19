module

public import BCHM.Session1.ResidueSpecialization
public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Category.Grp.EpiMono

/-! Fibrewise coefficient sequences. A single choice of connecting
morphisms before taking stalks makes every specialization map commute
with all three maps in the sequence. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v w
namespace BCHM.Session1.Lattice
variable {D : Type u} [Category.{v} D] [Abelian D]

structure Sequence (A : ℕ → ℕ → D) where
  inc : ∀ n q, A 1 q ⟶ A (n+1) q
  red : ∀ n q, A (n+1) q ⟶ A n q
  delta : ∀ n q, A n q ⟶ A 1 (q+1)
  initial : ∀ n, 0 < n → Mono (inc n 0)
  exact : ∀ n, 0 < n → ∀ q,
    (ComposableArrows.mk₅ (inc n q) (red n q) (delta n q)
      (inc n (q+1)) (red n (q+1))).Exact

namespace Sequence

variable {A : ℕ → ℕ → D} (a : Sequence A)
  (F G : D ⥤ AddCommGrpCat.{w})
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem map_exact {S : ShortComplex D} (h : S.Exact) :
    Function.Exact (F.map S.f) (F.map S.g) :=
  (S.map F).ab_exact_iff_function_exact.mp (h.map F)

def fibre : Coefficients (fun n q => (F.obj (A n q) : Type w)) where
  inc n q := (F.map (a.inc n q)).hom
  red n q := (F.map (a.red n q)).hom
  delta n q := (F.map (a.delta n q)).hom
  initial n hn := by
    have := a.initial n hn
    exact (AddCommGrpCat.mono_iff_injective _).mp (F.map_mono (a.inc n 0))
  at_inc n hn q := map_exact F ((a.exact n hn q).exact 2)
  at_red n hn q := map_exact F ((a.exact n hn q).exact 0)
  at_delta n hn q := map_exact F ((a.exact n hn q).exact 1)

def compare (e : F ⟶ G) : Coefficients.Comparison (a.fibre F) (a.fibre G) where
  hom n q := (e.app (A n q)).hom
  inc n _ q := congrArg AddCommGrpCat.Hom.hom (e.naturality (a.inc n q)).symm
  red n _ q := congrArg AddCommGrpCat.Hom.hom (e.naturality (a.red n q)).symm
  delta n _ q := congrArg AddCommGrpCat.Hom.hom (e.naturality (a.delta n q)).symm

end Sequence
end BCHM.Session1.Lattice
end
