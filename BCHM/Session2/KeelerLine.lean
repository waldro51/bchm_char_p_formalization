module

public import BCHM.Session2.FoundationsFormula
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
import StacksFrontier.AlgebraicGeometry.NonvanishingOpen.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! Convert Cartier twists into tensor powers of the corresponding
invertible modules. The affine-base criterion for an ample divisor
gives the required affine nonvanishing opens directly. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.Ample Stacks.RelativeVeryAmple BCHM.Foundations.Rational
open scoped Classical
universe u

namespace BCHM.Comparison.Keeler
variable {k : Type u} [Field k] {X W : Variety k}

def lineAdd (hx : IsNormal X.S) {D E : Divisor X} (hd : Cartier D) (he : Cartier E) :
    sheaf hx (D + E) ≅ tensorModules X.S (sheaf hx D) (sheaf hx E) :=
  (tensorIso hx D E hd he).symm

/-- The tensor square of the module of the zero divisor is itself.
Tensoring this isomorphism by its inverse identifies it with the unit. -/
def lineZero (hx : IsNormal X.S) : sheaf hx 0 ≅ unitModule X.S := by
  let L : X.S.Modules := sheaf hx 0
  letI : IsInvertibleModule X.S L := invertible hx 0 (zero_cartier X)
  let e : tensorPowModule X.S L 2 ≅ L :=
    (powerIso hx 0 (zero_cartier X) 2 (by decide)) ≪≫
      eqToIso (congrArg (fun D => (show X.S.Modules from sheaf hx D)) (smul_zero (2:ℕ)))
  exact (tensorPowModuleOneIso X.S L).symm ≪≫
    tensorPowModuleCongr X.S L (show (1 : ℤ) = -1 + 2 by decide) ≪≫
    (tensorPowModuleAddIso X.S L (-1) 2).symm ≪≫
    tensorModulesMapIso X.S (Iso.refl (tensorPowModule X.S L (-1))) (e ≪≫ (tensorPowModuleOneIso X.S L).symm) ≪≫
    tensorPowModuleAddIso X.S L (-1) 1 ≪≫
    tensorPowModuleCongr X.S L (show (-1 : ℤ) + 1 = 0 by decide) ≪≫ tensorPowModuleZeroIso X.S L

def linePow (hx : IsNormal X.S) {D : Divisor X} (hd : Cartier D) (n : ℕ) :
    letI : IsInvertibleModule X.S (sheaf hx D) := invertible hx D hd
    sheaf hx (n • D) ≅ tensorPowModule X.S (sheaf hx D) (n : ℤ) := by
  letI : IsInvertibleModule X.S (sheaf hx D) := invertible hx D hd
  by_cases hn : n = 0
  · subst n
    rw [zero_smul,Nat.cast_zero]
    exact lineZero hx ≪≫ (tensorPowModuleZeroIso X.S (sheaf hx D)).symm
  exact (powerIso hx D hd n (Nat.pos_of_ne_zero hn)).symm

theorem lineAmple (hx : IsNormal X.S) {π : X.S ⟶ W.S} (hπ : ProjectiveOver π)
    (hw : IsAffine W.S) {D : Divisor X} (hd : AmpleCartier π D) :
    letI : IsInvertibleModule X.S (sheaf hx D) := invertible hx D hd.1
    Stacks.Ample.IsAmple X.S (sheaf hx D) := by
  letI : IsInvertibleModule X.S (sheaf hx D) := invertible hx D hd.1
  refine ⟨X.compact,fun x => ?_⟩
  obtain ⟨m,f,U,hm,hf,hxU,hU,h⟩ := hd.2 ⟨⊤,isAffineOpen_top _⟩ x (Opens.mem_top _)
  have hf' : IsSection (m • D) ⊤ 1 f := by
    simpa [IsSection,nsmul_eq_mul] using (show IsSection D ⊤ m f from hf)
  let e := linePow hx hd.1 m
  let t := topSection hx (m • D) hf'
  refine ⟨m,hm,e.hom.val.app (Opposite.op ⊤) t,U,?_,hxU,hU⟩
  refine Eq.trans ?_ (nonvanishingLocus_congr e t).symm
  refine Set.ext fun y => Iff.trans ?_ (nonvanishing hx _ (multiple_cartier D hd.1 m) hf' y).symm
  have hg : y ∈ U ↔ GeneratesAt D m f y :=
    ⟨fun hy => ((h y).mp hy).2, fun hy => (h y).mpr ⟨Opens.mem_top _,hy⟩⟩
  simpa [GeneratesAt,nsmul_eq_mul] using hg

end BCHM.Comparison.Keeler
end
