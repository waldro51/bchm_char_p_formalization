module

public import BCHM.Session4.GenericFrames
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.NormalExtension.Basic
import StacksFrontier.AlgebraicGeometry.Properties.Normal
import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary.PrincipalCycle

/-! Vanishing orders of rational sections. On a normal integral scheme,
the divisorial test for regularity works at a single point. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
open scoped Classical
universe u
namespace BCHM.BPF.RationalFrames
variable {S T Z : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T]
    {L : Line S} {P : Line Z} {g : T ⟶ S} {f : T ⟶ Z} {m : ℕ}

omit [IsIntegral T] in
theorem discrete (hT : IsNormal T) {x : T} (hx : coheight x = 1) :
    IsDiscreteValuationRing (T.presheaf.stalk x) := by
  have hd : ringKrullDim (T.presheaf.stalk x) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight,hx]
    rfl
  let A := T.presheaf.stalk x
  have hp : IsNoetherianRing A ∧ IsLocalRing A ∧ IsDomain A ∧ IsIntegrallyClosed A ∧
      ringKrullDim A = 1 :=
    ⟨inferInstance,inferInstance,inferInstance,hT.stalk_normal x,hd⟩
  obtain ⟨_,h⟩ := ((isDiscreteValuationRing_tfae A).out 5 1).mp hp
  exact h

theorem regularGerm [CompactSpace T] (hT : IsNormal T) (a : T.functionField) (x : T)
    (h : ∀ y : T, y ⤳ x → coheight y = 1 → 0 ≤ T.ord a y) :
    ∃ u : T.presheaf.stalk x, algebraMap _ T.functionField u = a := by
  let B := {y : T | coheight y = 1 ∧ T.ord a y < 0}
  have : AlgebraicGeometry.IsNoetherian T := ⟨⟩
  obtain ⟨W,hηW,r,hr⟩ := T.presheaf.exists_germ_eq a
  have : Nonempty W := ⟨⟨genericPoint T,hηW⟩⟩
  have hb : B.Finite := by
    refine (Stacks.Chow.finite_notMem_coheight_eq_one W).subset fun y hy => ⟨?_,hy.1⟩
    intro hw
    have he : algebraMap (T.presheaf.stalk y) T.functionField (T.presheaf.germ W y hw r) = a :=
      (T.algebraMap_germ_eq_germToFunctionField hw _).trans hr
    apply hy.2.not_ge
    rw [← he]
    by_cases ho : T.presheaf.germ W y hw r = 0
    · simp [ho,Scheme.ord_zero]
    exact Scheme.ord_algebraMap_nonneg ho
  let C := ⋃ y ∈ B, closure ({y} : Set T)
  have hc : IsClosed C := hb.isClosed_biUnion fun _ _ => isClosed_closure
  let V : T.Opens := ⟨Cᶜ,hc.isOpen_compl⟩
  have hx : x ∈ V := by
    intro hx'
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp hx'
    exact hy.2.not_ge (h y (specializes_iff_mem_closure.mpr hxy) hy.1)
  obtain ⟨A,hA,hx',hAV⟩ := exists_isAffineOpen_mem_and_subset hx
  have hne : Nonempty A := ⟨⟨x,hx'⟩⟩
  have hη : genericPoint T ∈ A := (genericPoint_specializes x).mem_open A.isOpen hx'
  have hn := (isNormal_iff_forall_affineOpen_normal T).mp hT ⟨A,hA⟩ hne
  obtain ⟨s,hs⟩ := hA.exists_germ_eq_of_forall_coheight_eq_one hη hn a
    (fun y hy hc => by
      have := discrete hT hc
      apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg a).mpr
      exact not_lt.mp fun hneg => hAV hy
        (Set.mem_iUnion₂.mpr ⟨y,⟨hc,hneg⟩,subset_closure rfl⟩))
  exact ⟨T.presheaf.germ A x hx' s,(T.algebraMap_germ_eq_germToFunctionField hx' _).trans hs⟩

theorem unitGerm [CompactSpace T] (hT : IsNormal T) {a : T.functionField} (ha : a ≠ 0)
    (x : T) (h : ∀ y : T, y ⤳ x → coheight y = 1 → T.ord a y = 0) :
    ∃ u : T.presheaf.stalk x, IsUnit u ∧ algebraMap _ T.functionField u = a := by
  obtain ⟨u,hu⟩ := regularGerm hT a x (fun y hy hc => (h y hy hc).ge)
  obtain ⟨v,hv⟩ := regularGerm hT a⁻¹ x (fun y hy hc => by
    rw [Scheme.ord_inv,h y hy hc,neg_zero])
  refine ⟨u,isUnit_iff_exists_inv.mpr ⟨v,?_⟩,hu⟩
  apply IsFractionRing.injective _ T.functionField
  rw [map_mul,hu,hv,mul_inv_cancel₀ ha,map_one]

theorem eq_order (r : RationalFrames L g m) (i j : L.I) (x : T)
    (hi : g x ∈ L.V i) (hj : g x ∈ L.V j) :
    T.ord (r.weight i) x = T.ord (r.weight j) x := by
  let u := g.stalkMap x (S.presheaf.germ (L.V i ⊓ L.V j) (g x) ⟨hi,hj⟩ (L.u i j).val)
  have hu : IsUnit u :=
    ((L.u i j).isUnit.map (S.presheaf.germ (L.V i ⊓ L.V j) (g x) ⟨hi,hj⟩).hom).map (g.stalkMap x).hom
  have hv := hu.map (algebraMap _ T.functionField)
  rw [r.trans i j x hi hj,Scheme.ord_mul (hv.pow m).ne_zero (r.ne j),
    Scheme.ord_pow,Scheme.ord_algebraMap_eq_zero_of_isUnit hu,mul_zero,zero_add]

theorem order_zero {r : RationalFrames L g m} {x : T} (h : r.RegularAt x)
    (i : L.I) (hi : g x ∈ L.V i) : T.ord (r.weight i) x = 0 := by
  obtain ⟨a,hu,ha⟩ := h i hi
  rw [← ha,Scheme.ord_algebraMap_eq_zero_of_isUnit hu]

theorem sameOrders_of_eq [CompactSpace T] (hT : IsNormal T)
    {r : RationalFrames L g m} {s : RationalFrames P f m}
    (h : ∀ x : T, coheight x = 1 → ∀ i j, g x ∈ L.V i → f x ∈ P.V j →
      T.ord (r.weight i) x = T.ord (s.weight j) x) : r.SameOrders s := by
  intro i j x hi hj
  refine unitGerm hT (div_ne_zero (r.ne i) (s.ne j)) x fun y hy hc => ?_
  rw [Scheme.ord_div _ (r.ne i) (s.ne j)]
  exact sub_eq_zero.mpr (h y hc i j ((hy.map g.continuous).mem_open (L.V i).isOpen hi)
    ((hy.map f.continuous).mem_open (P.V j).isOpen hj))

end BCHM.BPF.RationalFrames
end
