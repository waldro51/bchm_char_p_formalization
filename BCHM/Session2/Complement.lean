module

public import BCHM.Session2.Joint
public import BCHM.Dilution
import BCHM.Session2.DilutionDescent
import BCHM.Session2.SourceWeight
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.LocalOrders
import BCHM.Session1.JetLength
import BCHM.Session1.Linear
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! A free multiple of the negative normalized adjoint suffices for
perturbation, including on a higher model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Complement
variable {k : Type u} [Field k] {X S Z : Variety k} {L : Prime X} {n : ℕ}
attribute [local instance] Variety.scalars

private theorem restrictGenerator (hx : IsNormal X.S) (ν : Normalization L S)
    {D : Divisor X} {H : Divisor S} (hr : Restriction ν.ι D H) (hd : D L = 0)
    (s : X.F) (hs : s ∈ Sections D) (y : S.S) (hg : GeneratesAt D 1 s (ν.ι y)) :
    ∃ t : S.F, IsSection H ⊤ 1 t ∧ GeneratesAt H 1 t y := by
  obtain ⟨hs0,U,hy,he⟩ := hg
  have hL : L.val ∈ U := by
    rw [← ν.generic]
    exact ((genericPoint_specializes y).map ν.ι.continuous).mem_open U.isOpen hy
  have ho : ord L s = 0 := by simpa [hd] using he L hL
  have := primeDVR hx L
  obtain ⟨t,ht⟩ := restrictOfReg ν (show Reg L.val s from
    (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr ho.ge)
  obtain ⟨ht0,hinv⟩ := restrictInvOfOrdZero hx hs0 ho ht
  have hl (Q : Prime S) := restrictionOrder hx ν.ι Q t ht0 (hs _) ht hr
  refine ⟨t,(unroundedSectionTest H ⊤ 1 _ ht0).mpr (fun Q _ => by simpa using hl Q),
    ht0,ν.ι ⁻¹ᵁ U,hy,fun Q hQ => ?_⟩
  have hn : Restriction ν.ι (-D) (-H) := by
    simpa using restrictionSub (restrictionNat hr 0) hr
  have hloc : Local (-D) (ν.ι Q.val) s⁻¹ := by
    refine .inr fun P hP => ?_
    have h := he P (hP.mem_open U.isOpen hQ)
    simp only [Nat.cast_one,one_mul,ord] at h
    simp only [ord, Scheme.ord_inv, Int.cast_neg, Finsupp.neg_apply]
    linarith
  have hu := restrictionOrder hx ν.ι Q _ (inv_ne_zero ht0) hloc hinv hn
  have hb := hl Q
  simp only [Nat.cast_one,one_mul,ord,Scheme.ord_inv,Int.cast_neg,Finsupp.neg_apply] at hu hb ⊢
  linarith

private theorem freeSystem (hx : IsNormal X.S) {H : Divisor X} (hc : Cartier H)
    (h : ∀ x : X.S, ∃ f : X.F, IsSection H ⊤ 1 f ∧ GeneratesAt H 1 f x) :
    ∃ M : Dilution.FreeSystem X, M.D = H := by
  choose s hs hn V hv he using h
  have := X.compact
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (V x : Set X.S)) (fun x => (V x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hv x⟩)
  let J := I.image s
  have hsub : (J : Set X.F) ⊆ {f | IsSection H ⊤ 1 f} := by
    intro f hf
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hf
    exact hs x
  refine ⟨⟨H,hc,Submodule.span k (J : Set X.F),Module.Finite.span_of_finite _ J.finite_toSet,
    fun f hf => Session1.section_span_mem hx H f (Submodule.span_mono hsub hf),?_⟩,rfl⟩
  intro x
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ x))
  exact ⟨s y,Submodule.subset_span (Finset.mem_image_of_mem s hy),hn y,V y,hxy,he y⟩

private theorem freeMultiple (A : Setup k n) :
    Dilution.FreeRational (-(A.R.K+A.Δ)) := by
  let D := A.K.K + A.L.divisor + A.B
  let H := A.R.K+A.Δ
  have hz : D A.L = 0 := by simp [D,Prime.divisor,A.adj.1.1,A.adj.2.1]
  have hr : Restriction A.ν.ι D H := A.adj.2.2.2
  obtain ⟨i,hi,_,hc,_⟩ := id hr
  obtain ⟨d,f,hd,hf⟩ := A.relation
  have hp : QCartier (-A.P) := by
    obtain ⟨e,he,he'⟩ := A.index
    exact ⟨e,he,by rw [smul_neg]; exact Session1.cartier_neg he'⟩
  have := A.affine
  obtain ⟨m,hm,hgen⟩ := finiteSpans A.ample hp
  obtain ⟨_,r,s,hs,h⟩ := hgen m (dvd_refl m)
  let c := A.coeff
  let l := c.den * m * i
  let N := d*l
  let a := c.num.natAbs * d * i
  have hN : 0 < N := Nat.mul_pos hd (Nat.mul_pos (Nat.mul_pos c.den_pos hm) hi)
  have hnum : (c.num.natAbs : ℝ) = (c : ℝ) * c.den := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos (Rat.num_pos.mpr A.positive)]
    rw [← div_eq_iff (by positivity : (c.den : ℝ) ≠ 0)]
    simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using
      congrArg (fun z : ℚ => (z : ℝ)) (Rat.num_div_den c)
  have hrel : Principal (a • (m • (-A.P)) - N • (-D)) (f^l) := by
    have he : a • (m • (-A.P)) - N • (-D) = l • d • (D - (c : ℝ) • A.P) := by
      unfold a N l
      simp only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_mul, hnum]
      module
    rw [he]
    exact principalPow hf l
  have hc' : Cartier (N • (-H)) := by
    unfold N l
    rw [smul_neg,mul_smul,mul_smul]
    exact Session1.cartier_neg (cartierNat (cartierNat hc _) _)
  have hr' : Restriction A.ν.ι (N • (-D)) (N • (-H)) := by
    apply restrictionNat
    simpa using restrictionSub (restrictionNat hr 0) hr
  suffices ∀ y : A.S.S, ∃ t, IsSection (N • (-H)) ⊤ 1 t ∧ GeneratesAt (N • (-H)) 1 t y by
    obtain ⟨M,hM⟩ := freeSystem A.ν.normal hc' this
    exact ⟨N,M,hN,hM⟩
  intro y
  obtain ⟨j,hj,V,hv,he⟩ := h (A.ν.ι y)
  apply restrictGenerator A.normalX A.ν hr' (by simp [hz]) (s j ^ a * f ^ l)
    (fun x => principalTransfer hrel (localPow (hs j x) a)) y
  refine ⟨mul_ne_zero (pow_ne_zero _ hj) hrel.1, V,hv,fun Q hQ => ?_⟩
  have h₁ := hrel.2 Q
  have h₂ := he Q hQ
  rw [ord,Scheme.ord_mul (pow_ne_zero _ hj) hrel.1,Scheme.ord_pow]
  simp only [ord,Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul,
    Int.cast_add,Int.cast_mul,Int.cast_natCast] at h₁ h₂ ⊢
  linarith only [h₁, congrArg ((a : ℝ) * ·) h₂]

theorem negativeFree (A : Setup k n) (g : Modification Z A.S)
    {K Δ : Divisor Z} (h : PullsTo g (A.R.K+A.Δ) (K+Δ)) :
    Dilution.FreeRational (-(K+Δ)) := by
  obtain ⟨m,M,hm,hM⟩ := freeMultiple A
  have hp : PullsTo g M.D (m • (-(K+Δ))) := by
    rw [hM]
    simpa only [neg_smul, one_smul, Nat.cast_smul_eq_nsmul] using
      Dilution.scalePull (Dilution.scalePull h (-1)) (m : ℝ)
  obtain ⟨H,hH,hc⟩ := M.cartier.pull A.ν.normal g
  have he : H = m • (-(K+Δ)) := Finsupp.ext fun E => (hH E).unique (hp E) A.ν.normal
  subst H
  have := M.finite
  obtain ⟨V,hv,hs,hg⟩ := Dilution.pullSystem g A.ν.normal hp M.V M.sections M.free
  exact ⟨m,⟨_,hc,V,hv,hs,hg⟩,hm,rfl⟩

end BCHM.Comparison.Complement
end
