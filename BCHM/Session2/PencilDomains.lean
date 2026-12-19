module
import BCHM.Session2.Lattice
public import BCHM.Session2.PencilLocal
import BCHM.Session2.Joint
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.LocalOrders
import BCHM.Session2.Residues
import BCHM.Session1.Restriction
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The principal divisor of the pencil coordinate and its two domains. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilExpansion
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}

theorem regularIff {π : Y.S ⟶ X.S} {a : X.F} {b : Y.F} (y : Y.S)
    (h : RestrictsFunction π a b) (hb : b ≠ 0) (ha : Reg (π y) a ∨ Reg (π y) a⁻¹) :
    Reg y b ↔ Reg (π y) a := by
  refine ⟨fun hr => ?_,restrictAt h⟩
  rcases ha with hr'|⟨u,hu⟩
  · exact hr'
  obtain ⟨v,hv⟩ := hr
  have he := Session1.restrict_germ π y u
  rw [hu] at he
  have hunit : IsUnit (π.stalkMap y u) := by
    refine IsUnit.of_mul_eq_one v ?_
    apply IsFractionRing.injective (Y.S.presheaf.stalk y) Y.S.functionField
    rw [map_mul,restrictUnique he (Session1.restrict_inv h hb),hv,map_one,inv_mul_cancel₀ hb]
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp ((isUnit_map_iff (π.stalkMap y).hom u).mp hunit)
  refine ⟨w,?_⟩
  have hi := inv_eq_of_mul_eq_one_right
    (show algebraMap _ X.S.functionField u * algebraMap _ X.S.functionField w = 1 by
      rw [← map_mul,hw,map_one])
  rwa [hu,inv_inv,eq_comm] at hi

theorem finiteSide (hx : IsNormal X.S) {A M : Prime X} {n : ℕ} (hn : 0 < n)
    {f : X.F} (h : Principal (n • (A.divisor-M.divisor)) f)
    {U V : X.S.Opens} (ha : A.locus = (V : Set X.S)ᶜ) (hm : M.locus = (U : Set X.S)ᶜ)
    (hc : U ⊔ V = ⊤) (x : X.S) : x ∈ U ↔ Reg x f := by
  constructor
  · intro hu
    apply regOfLocal hx
    refine .inr fun P hp => ?_
    have hne : M ≠ P := by
      rintro rfl
      exact (show x ∈ (U : Set X.S)ᶜ from hm ▸ (show x ∈ M.locus from hp.mem_closure)) hu
    rw [← h.2,Finsupp.zero_apply,add_zero,smul_sub,Finsupp.sub_apply,
      show (n • M.divisor) P = 0 by simp [Prime.divisor,hne],sub_zero]
    exact (nsmul_nonneg (primeEffective A) n) P
  · intro hr
    by_contra hn'
    have hv : x ∈ V := (show x ∈ U ∨ x ∈ V from
      show x ∈ U ⊔ V by rw [hc];trivial).resolve_left hn'
    have hm' : x ∈ M.locus := hm.symm ▸ (show x ∈ (U : Set X.S)ᶜ from hn')
    have hne : A ≠ M := fun e => (show x ∈ (V : Set X.S)ᶜ from ha ▸ (show x ∈ A.locus from e.symm ▸ hm')) hv
    have ht := (Lattice.localOfReg hr).resolve_left h.1 M
      (specializes_iff_mem_closure.mpr hm')
    rw [← h.2] at ht
    simp [Prime.divisor,hne,nsmul_eq_mul,hn.ne'] at ht

namespace Frame
variable (T : Frame B G)

theorem coordDiv :
    Principal (J.g • (T.R.Z₀.divisor - T.R.Zᵢ.divisor)) T.coordinate := by
  obtain ⟨N,hN,hζ⟩ := T.R.divisor
  have hz := (map_ne_zero T.R.ι).mpr T.relation.1
  refine ⟨mul_ne_zero (inv_ne_zero hz) (pow_ne_zero _ hζ.1),fun P => ?_⟩
  have hn := restrictionNat hN J.g
  have h₁ := restrictionOrder G.normal T.R.π P _ (inv_ne_zero hz)
    (principalLocal T.relation _) (Session1.restrict_inv (T.R.pull _) hz) hn
  have h₂ := restrictionOrder G.normal T.R.π P _ hz
    (negativeLocal T.relation _) (T.R.pull _)
    (show Restriction T.R.π (-(J.g • Pencil.twist G J)) (-(J.g • N)) by
      simpa using restrictionSub (restrictionNat hn 0) hn)
  have he := hζ.2 P
  rw [coordinate,ord,Scheme.ord_mul (inv_ne_zero hz) (pow_ne_zero _ hζ.1),Scheme.ord_inv,
    Scheme.ord_pow]
  simp only [Finsupp.smul_apply,nsmul_eq_mul,Finsupp.add_apply,Finsupp.neg_apply,
    ord,Scheme.ord_inv,Int.cast_neg,Int.cast_add,Int.cast_mul,Int.cast_natCast] at h₁ h₂ he ⊢
  have he' : (Scheme.ord (T.R.ι T.z) P.val:ℝ) = J.g * N P :=
    by linarith only [h₁,h₂]
  rw [← he,he']
  ring

theorem domains (x : T.R.T.S) :
    (x ∈ T.R.U₀ ↔ Reg x T.coordinate) ∧ (x ∈ T.R.Uᵢ ↔ Reg x T.coordinate⁻¹) := by
  have hg : 0 < J.g := Nat.gcd_pos_of_pos_left _ J.pos.1
  refine ⟨finiteSide T.R.normal hg T.coordDiv T.R.axes.1 T.R.axes.2 T.R.cover x,
    finiteSide T.R.normal hg ?_ T.R.axes.2 T.R.axes.1 (sup_comm _ _ |>.trans T.R.cover) x⟩
  refine ⟨inv_ne_zero T.coordDiv.1,fun P => ?_⟩
  rw [← neg_sub,smul_neg,Finsupp.neg_apply,T.coordDiv.2,ord,ord,Scheme.ord_inv,Int.cast_neg]

theorem regions {π : T.R.T.S ⟶ B.V.S} (h : RestrictsFunction π (base B) T.coordinate) :
    T.R.U₀ = π ⁻¹ᵁ region B true ∧ T.R.Uᵢ = π ⁻¹ᵁ region B false := by
  constructor
  · ext x
    exact (T.domains x).1.trans (regularIff x h T.coordDiv.1 (B.gw.2.1 _))
  · ext x
    apply (T.domains x).2.trans
    exact regularIff x (Session1.restrict_inv h T.coordDiv.1) (inv_ne_zero T.coordDiv.1)
      (by change Reg (π x) (base B)⁻¹ ∨ Reg (π x) (base B)⁻¹⁻¹; rw [inv_inv];exact (B.gw.2.1 _).symm)

end Frame
end BCHM.Comparison.PencilExpansion
end
