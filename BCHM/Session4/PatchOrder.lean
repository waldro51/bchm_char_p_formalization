module

public import BCHM.Session4.PatchField
public import BCHM.Session3.Weil
import StacksFrontier.RingTheory.UniqueFactorizationDomain.HeightOneOrders
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.BPF.Patch
variable {k : Type u} [Field k] {X Y : Variety k}

theorem orderOnOpen (i : X.S ⟶ Y.S) [IsOpenImmersion i] (P : Prime X) (f : Y.F) :
    ord P (fieldPull i f) = Y.S.ord f (i P.val) := by
  have hp : Order.coheight (i P.val) = 1 :=
    (coheight_eq_of_isOpenImmersion i).trans P.property
  let R := Y.S.presheaf.stalk (i P.val)
  let S := X.S.presheaf.stalk P.val
  let e := (asIso (i.stalkMap P.val)).commRingCatIsoToRingEquiv
  have : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hp.le
  have : Ring.KrullDimLE 1 S := krullDimLE_of_coheight_le P.property.le
  have hord (r : R) :
      Ring.ordFrac S (fieldPull i (algebraMap R Y.S.functionField r)) =
        Ring.ordFrac R (algebraMap R Y.S.functionField r) := by
    rw [← fieldPull_stalk, Ring.ordFrac_eq_ord, Ring.ordFrac_eq_ord]
    exact Stacks.RingTheory.HeightOneOrders.ordMonoidWithZeroHom_ringEquiv e r
  have ht : Ring.ordFrac S (fieldPull i f) = Ring.ordFrac R f := by
    obtain ⟨u,v,_,rfl⟩ := IsFractionRing.div_surjective R f
    simp only [map_div₀,hord]
  rw [ord, Scheme.ord_eq_ordHom_of_coheight_eq_one P.property,
    Scheme.ord_eq_ordHom_of_coheight_eq_one hp]
  change Multiplicative.toAdd ((Ring.ordFrac S (fieldPull i f)).unzeroD 1) = _
  rw [ht]
  rfl

theorem primeImage (i : X.S ⟶ Y.S) [IsOpenImmersion i] (P : Prime X) :
    ∃ Q : Prime Y, i P.val = Q.val :=
  ⟨⟨_,(coheight_eq_of_isOpenImmersion i).trans P.property⟩,rfl⟩

theorem primePreimage (i : X.S ⟶ Y.S) [IsOpenImmersion i] (Q : Prime Y)
    (hq : Q.val ∈ Set.range i) : ∃ P : Prime X, i P.val = Q.val := by
  obtain ⟨x,hx⟩ := hq
  exact ⟨⟨x,by rw [← coheight_eq_of_isOpenImmersion i,hx]; exact Q.property⟩,hx⟩

end BCHM.BPF.Patch
end
