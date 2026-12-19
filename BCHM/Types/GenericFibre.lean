module

public import BCHM.Types.Steps
public import BCHM.Intersection
public import Mathlib.AlgebraicGeometry.ResidueField

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

namespace Generic
open CategoryTheory.Limits

variable {Ω : Type u} [Field Ω] {T : Variety Ω}

def point (U : Variety k) (i : U.F →+* Ω) : Spec (CommRingCat.of Ω) ⟶ U.S :=
  Spec.map (CommRingCat.ofHom i) ≫ U.S.fromSpecStalk (genericPoint U.S)

/-- The finite map to the possibly nonreduced geometric generic fibre is
surjective and induces a residue field isomorphism at its generic point. -/
structure Normalized (π : X.S ⟶ U.S) (T : Variety Ω) where
  i : U.F →+* Ω
  algebraic : letI := i.toAlgebra
              Algebra.IsAlgebraic U.F Ω
  normal : IsNormal T.S
  proj : IsHProjective T.toSpec
  j : T.S ⟶ pullback π (point U i)
  finite : AlgebraicGeometry.IsFinite j
  surj : Function.Surjective j
  bir : IsIso (j.residueFieldMap (genericPoint T.S))
  «over» : j ≫ pullback.snd π (point U i) = T.toSpec
  incl : X.F →+* T.F
  generic : T.S.fromSpecStalk (genericPoint T.S) ≫ j ≫ pullback.fst π (point U i) =
    Spec.map (CommRingCat.ofHom incl) ≫ X.S.fromSpecStalk (genericPoint X.S)

variable {π : X.S ⟶ U.S}

def Pull (F : Normalized π T) (D : Divisor X) (D' : Divisor T) : Prop :=
  ∃ (r : ℕ) (A : Fin r → Divisor X) (c : Fin r → ℝ),
    (∀ j, Cartier (A j)) ∧ D = ∑ j, c j • A j ∧ ∀ P : Prime T,
      ∃ t : Fin r → X.F,
        (∀ j, LocalEquation (A j) ((F.j ≫ pullback.fst π (point U F.i)) P.val) (t j)) ∧
        D' P = ∑ j, c j * (ord P (F.incl (t j)) : ℝ)

end Generic

end BCHM
end
end
