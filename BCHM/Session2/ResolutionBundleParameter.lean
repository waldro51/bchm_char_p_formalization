module

public import BCHM.Session2.ResolutionBundleRatios
public import BCHM.Session2.ResolutionBundleFrame
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A rational coordinate and its reciprocal. The extra degree-one
projective coordinate recovers a primitive field parameter. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.BundleModel

variable {k : Type u} [Field k] {S X T : Variety k} {N : Divisor S} {d : ℕ}

variable {K L : Type u} [Field K] [Field L]

structure Parameter (ι : K →+* L) (z : L) : Prop where
  trans : ∀ p : Polynomial K, p.eval₂ ι z = 0 → p = 0
  rational : ∀ x : L, ∃ p q : Polynomial K, q.eval₂ ι z ≠ 0 ∧ x = p.eval₂ ι z / q.eval₂ ι z

variable {ι : K →+* L} {z : L}

theorem Parameter.ne (h : Parameter ι z) : z ≠ 0 :=
  fun he => Polynomial.X_ne_zero (h.trans Polynomial.X (by simpa using he))

theorem Parameter.inv (h : Parameter ι z) : Parameter ι z⁻¹ := by
  have hrev (x : L) (hx : x ≠ 0) (f : Polynomial K) :
      f.reverse.eval₂ ι x⁻¹ * x ^ f.natDegree = f.eval₂ ι x := by
    letI := invertibleOfNonzero hx
    simpa only [invOf_eq_inv] using Polynomial.eval₂_reverse_mul_pow ι x f
  refine ⟨fun p hp => Polynomial.reverse_eq_zero.mp (h.trans _ ?_), fun x => ?_⟩
  · have he := hrev z⁻¹ (inv_ne_zero h.ne) p
    rw [inv_inv,hp] at he
    exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ (inv_ne_zero h.ne))
  obtain ⟨p,q,hq,rfl⟩ := h.rational x
  refine ⟨p.reverse * Polynomial.X^q.natDegree,q.reverse * Polynomial.X^p.natDegree,?_,?_⟩
  · have hh : q.reverse.eval₂ ι z⁻¹ ≠ 0 :=
      fun he => hq (by rw [← hrev _ h.ne,he,zero_mul])
    simpa using mul_ne_zero hh (pow_ne_zero p.natDegree (inv_ne_zero h.ne))
  · simp only [Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_X,inv_pow]
    rw [← hrev _ h.ne p,← hrev _ h.ne q]
    have hn := h.ne
    field_simp
    <;> ring

private theorem parameter_of_map (φ : L →+* RatFunc K) (hφ : φ.comp ι = RatFunc.C)
    (hz : φ z = RatFunc.X) : Parameter ι z := by
  have he (p : Polynomial K) :
      φ (p.eval₂ ι z) = algebraMap (Polynomial K) (RatFunc K) p := by
    rw [Polynomial.hom_eval₂,hφ,hz]
    exact RatFunc.aeval_X_left_eq_algebraMap p
  constructor
  · intro p hp
    apply RatFunc.algebraMap_injective K
    rw [← he,hp,map_zero,map_zero]
  · intro t
    refine ⟨(φ t).num,(φ t).denom,fun h => ?_,φ.injective ?_⟩
    · have hh := he (φ t).denom
      rw [h,map_zero] at hh
      exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _) hh.symm
    · rw [map_div₀,he,he,RatFunc.num_div_denom]

namespace Frame

variable (F : Frame N d)
abbrev Label := Option (Bool × F.I)

def coord {L : Type u} [Field L] (e : S.F →+* L) (z : L) : F.Label → L
  | none => e F.u * z
  | some (true,i) => e (F.s i)
  | some (false,i) => e (F.t i) * z ^ d

theorem nonzero {L : Type u} [Field L] (e : S.F →+* L) {z : L} (hz : z ≠ 0)
    (i : F.Label) : F.coord e z i ≠ 0 := by
  rcases i with _|⟨b,i⟩
  · exact mul_ne_zero ((map_ne_zero e).mpr F.nu) hz
  cases b
  · exact mul_ne_zero ((map_ne_zero e).mpr (F.nt i)) (pow_ne_zero _ hz)
  exact (map_ne_zero e).mpr (F.ns i)

structure Model where
  T : Variety k
  π : T.S ⟶ S.S
  ι : S.F →+* T.F
  ζ : T.F
  normal : IsNormal T.S
  projective : ProjectiveOver π
  dominant : π (genericPoint T.S) = genericPoint S.S
  pull : ∀ f, RestrictsFunction π f (ι f)
  param : Parameter ι ζ
  W : F.Label → T.S.Opens
  affine : ∀ i (V : S.S.affineOpens), IsAffineOpen (W i ⊓ π ⁻¹ᵁ V.val)
  cover : ∀ x : T.S, ∃ i, x ∈ W i
  chart : ∀ i x, x ∈ W i ↔ ∀ j, Reg x (F.coord ι ζ j / F.coord ι ζ i)

theorem model : Nonempty F.Model := by
  letI := F.finite
  let a := F.coord RatFunc.C RatFunc.X
  obtain ⟨M⟩ := marking S RatFunc.C a (F.nonzero _ RatFunc.X_ne_zero)
  obtain ⟨i,_⟩ := F.cover (genericPoint S.S)
  obtain ⟨t,ht,_⟩ := (M.chart _ _).mp (M.live (some (true,i))) none
  let z := t * M.ι (F.s i) / M.ι F.u
  have hι (f : S.F) : M.φ (M.ι f) = RatFunc.C f := DFunLike.congr_fun M.scalar _
  have hz : M.φ z = RatFunc.X := by
    unfold z
    rw [map_div₀,map_mul,hι,hι,ht]
    change RatFunc.C F.u * RatFunc.X / RatFunc.C (F.s i) * RatFunc.C (F.s i) /
      RatFunc.C F.u = _
    rw [div_mul_cancel₀ _ ((map_ne_zero _).mpr (F.ns i)),mul_comm,
      mul_div_cancel_right₀ _ ((map_ne_zero _).mpr F.nu)]
  have hc (j : F.Label) : M.φ (F.coord M.ι z j) = a j := by
    rcases j with _|⟨b,j⟩
    · simp [a,coord,hι,hz]
    cases b <;> simp [a,coord,hι,hz]
  refine ⟨⟨M.T,M.π,M.ι,z,M.normal,M.projective,M.dominant,M.pull,
    parameter_of_map M.φ M.scalar hz,M.W,M.affine,M.cover,fun j x => ?_⟩⟩
  rw [M.chart]
  constructor
  · intro h k
    obtain ⟨f,hf,hr⟩ := h k
    rwa [← M.φ.injective (show M.φ f = M.φ (F.coord M.ι z k / F.coord M.ι z j) by
      rw [map_div₀,hc,hc,hf])]
  intro h k
  exact ⟨_,by rw [map_div₀,hc,hc],h k⟩

end Frame

end BCHM.Comparison.BundleModel
end
