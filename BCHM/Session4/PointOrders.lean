module

public import BCHM.Session4.Vertical
public import BCHM.Session4.PointModel
public import BCHM.ShortCurve
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.VanishingIdealStalk
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Session4
open BPF Session1
variable {k : Type u} [Field k] {X Z U : Variety k} {π : X.S ⟶ U.S} {L : Divisor X}

/-- The order of a nonzero local function on a normal curve is the largest
exponent of the maximal ideal containing it. -/
private theorem greatestOrder (C : Curve Z) (Q : Prime C.T)
    (a : C.T.S.presheaf.stalk Q.val) (ha : a ≠ 0) :
    IsGreatest {i : ℕ | a ∈ maximalIdeal _ ^ i}
      (ord Q (algebraMap (C.T.S.presheaf.stalk Q.val) C.T.F a)).toNat := by
  have := primeStalkDVR C.normal Q
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (C.T.S.presheaf.stalk Q.val)
  constructor
  · obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha ht
    change a ∈ maximalIdeal _ ^ (Scheme.ord _ _).toNat
    rw [Scheme.ord_algebraMap_eq_of_eq_unit_mul_pow a u ht n hu,
      Int.toNat_natCast,ht.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton,hu]
    exact dvd_mul_left _ _
  · intro i hi
    change a ∈ maximalIdeal _ ^ i at hi
    rw [ht.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hi
    obtain ⟨v,hv⟩ := hi
    have hv' : v ≠ 0 := by intro e; apply ha; rw [hv,e,mul_zero]
    apply Int.ofNat_le.mp
    refine le_trans ?_ (Int.self_le_toNat _)
    rw [hv,map_mul,map_pow,ord,Scheme.ord_mul
      (pow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero ht.ne_zero))
      (Scheme.algebraMap_functionField_ne_zero hv'),Scheme.ord_pow,
      Scheme.ord_algebraMap_irreducible ht,mul_one]
    exact le_add_of_nonneg_right (Scheme.ord_algebraMap_nonneg hv')

private theorem pointStalk {S : Scheme.{u}} (x : S) (hx : IsClosed ({x} : Set S))
    (y : S) (hy : y = x) :
    IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal ⟨{x},hx⟩) y =
      maximalIdeal (S.presheaf.stalk y) := by
  subst y
  have he : (⟨{x},hx⟩ : Closeds S) = Closeds.closure ({x} : Set S) := by
    ext z
    change z ∈ ({x} : Set S) ↔ z ∈ closure ({x} : Set S)
    rw [hx.closure_eq]
  rw [he,Stacks.Divisors.stalk_vanishingIdeal_closure_singleton]

/-- On a noncontracted curve, the pullback of the point ideal is generated at
each branch by the restriction of a local equation of the exceptional divisor. -/
private theorem pulledStalk (g : Modification Z X) (I : X.S.IdealSheafData)
    (C : Curve Z) (Q : Prime C.T) (d : Z.S.presheaf.stalk (C.f Q.val))
    (hd : IdealSheafData.stalk (I.comap g.f) (C.f Q.val) = Ideal.span {d}) :
    (IdealSheafData.stalk I ((C.f ≫ g.f) Q.val)).map ((C.f ≫ g.f).stalkMap Q.val).hom =
      Ideal.span {C.f.stalkMap Q.val d} := by
  rw [stalk_comap] at hd
  have h := congrArg (Ideal.map (C.f.stalkMap Q.val).hom) hd
  rw [Ideal.map_map,Ideal.map_span,Set.image_singleton] at h
  rw [Scheme.Hom.stalkMap_comp]
  exact h

theorem exceptionalPointOrder [IsAlgClosed k] (R : BPF.Quotient π L)
    (g : Modification Z R.Y) (hz : IsNormal Z.S)
    {E : Divisor Z} (he : IdealDivisor ((PointIdeal R).comap g.f) E)
    (C : Curve Z) (hv : ∃ x y, g.f (C.f x) ≠ g.f (C.f y)) :
    ∃ m : ℕ, degree C E = m ∧ NV.pointOrder (curveImage g C hv) R.z m ∧
      (¬ NV.Meets (curveImage g C hv) R.z → m = 0) := by
  let η := genericPoint C.T.S
  have hη : g.f (C.f η) ≠ R.z := by
    intro hh
    have hevery (x : C.T.S) : g.f (C.f x) = R.z :=
      ((genericPoint_specializes x).map (C.f ≫ g.f).continuous).mem_closed R.closed hh
    obtain ⟨x,y,hxy⟩ := hv
    exact hxy ((hevery x).trans (hevery y).symm)
  have hs : support E = g.f ⁻¹' {R.z} := by
    rw [(idealSupport hz he).2,Scheme.IdealSheafData.support_comap]
    change g.f ⁻¹' ((PointIdeal R).support : Set R.Y.S) = _
    rw [PointIdeal,Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hc : Cartier E := by
    intro x
    obtain ⟨A,hx,t,_,he⟩ := he x
    exact ⟨A.val,_,hx,he⟩
  choose d hd hd' using idealFrame he
  have hunit (x : C.T.S) (hx : g.f (C.f x) ≠ R.z) : IsUnit (d (C.f x)) :=
    (unitOfFrame hz rfl (hd' _)).mpr (by rw [hs]; exact hx)
  obtain ⟨G,hpos,hG,hG'⟩ := effectiveAlongCurve hz C hc
    (fun Q => d (C.f Q.val)) (fun Q => hd' _) _ (hunit η hη) (hd' _)
  let a (Q : Prime C.T) := C.f.stalkMap Q.val (d (C.f Q.val))
  let v (Q : Prime C.T) := ord Q (algebraMap (C.T.S.presheaf.stalk Q.val) C.T.F (a Q))
  have hv' (Q : Prime C.T) : 0 ≤ v Q := Scheme.ord_algebraMap_nonneg (hG' Q).1
  have heq (Q : Prime C.T) : G Q = ((v Q).toNat : ℝ) := by
    rw [(hG' Q).2]
    exact_mod_cast (Int.toNat_of_nonneg (hv' Q)).symm
  let w : Prime C.T →₀ ℕ := Finsupp.onFinset G.support (fun Q => (v Q).toNat) (fun Q h =>
    Finsupp.mem_support_iff.mpr (by rw [heq]; exact_mod_cast h))
  have hw (Q : Prime C.T) : G Q = (w Q : ℝ) := heq Q
  have hws : w.support = G.support := by
    ext Q
    rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff,hw]
    exact Nat.cast_ne_zero.symm
  have hz' (Q : Prime C.T) (h : g.f (C.f Q.val) ≠ R.z) : w Q = 0 := by
    change (Scheme.ord _ _).toNat = 0
    rw [Scheme.ord_algebraMap_eq_zero_of_isUnit ((hunit Q.val h).map
      (C.f.stalkMap Q.val).hom),Int.toNat_zero]
  refine ⟨w.sum (fun _ i => i),?_,⟨w,rfl,fun (Q : Prime C.T) => ⟨hz' Q,fun h => ?_⟩⟩,?_⟩
  · rw [hG,Finsupp.sum,Finsupp.sum,hws,Nat.cast_sum]
    exact Finset.sum_congr rfl (fun Q _ => hw Q)
  · have he := pulledStalk g (PointIdeal R) C Q _ (hd _)
    change (C.f ≫ g.f) Q.val = R.z at h
    rw [PointIdeal,pointStalk _ R.closed _ h] at he
    have hset : {i : ℕ | ∀ t ∈ maximalIdeal (R.Y.S.presheaf.stalk ((C.f ≫ g.f) Q.val)),
        (C.f ≫ g.f).stalkMap Q.val t ∈ maximalIdeal _ ^ i} =
        {i : ℕ | a Q ∈ maximalIdeal _ ^ i} := by
      ext i
      change maximalIdeal _ ≤ Ideal.comap ((C.f ≫ g.f).stalkMap Q.val).hom (maximalIdeal _ ^ i) ↔ _
      rw [← Ideal.map_le_iff_le_comap,he,Ideal.span_singleton_le_iff_mem]
      rfl
    have hh := greatestOrder C Q (a Q) (hG' Q).1
    rw [← hset] at hh
    exact hh
  · intro hn
    exact Finset.sum_eq_zero (fun Q _ => hz' Q (fun he => hn ⟨Q.val,he⟩))

end BCHM.Session4
end
end
