module

public import BCHM.Session2.LatticeDenominator
import BCHM.Session2.SourceWeight
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Ring

/-! Clearing a section of a rational lattice off an ample chart.
The denominator ideal is formed over the affine coordinate ring, so the
power chosen on a chart is independent of its points. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Lattice
variable {k : Type u} [Field k] {X Z : Variety k} {r m : ℕ}
    {x : X.S} {W : X.S.Opens} {v : Fin r → X.F}

variable (M : Lattice X r)

theorem chartPower [Nonempty W] (hw : IsAffineOpen W)
    (w : Fin m → Fin r → X.F)
    (h : ∀ y ∈ W, ∀ z : Fin r → X.F, z ∈ M.stalk y ↔
      ∃ c : Fin m → X.F, (∀ i, Reg y (c i)) ∧ z = ∑ i, c i • w i)
    (f : Γ(X.S,W)) (hv : ∀ y ∈ X.S.basicOpen f, v ∈ M.stalk y) :
    ∃ N : ℕ, ∀ y ∈ W, X.S.germToFunctionField W f ^ N • v ∈ M.stalk y := by
  let φ := X.S.germToFunctionField W
  let I : Ideal Γ(X.S,W) := {
    carrier := {s | ∀ y ∈ W, φ s • v ∈ M.stalk y}
    zero_mem' := fun y _ => by simpa using M.zero y
    add_mem' := fun {s t} hs ht y hy => by
      rw [map_add,add_smul]; exact M.add (hs y hy) (ht y hy)
    smul_mem' := fun s t ht y hy => by
      rw [smul_eq_mul,map_mul,mul_smul]; exact M.mul (regSection hy s) (ht y hy) }
  have hf : f ∈ I.radical := by
    rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
    rintro J ⟨hle,hJ⟩
    obtain ⟨y,hy⟩ := hw.isoSpec.hom.surjective (⟨J,hJ⟩ : PrimeSpectrum Γ(X.S,W))
    have hj : (hw.primeIdealOf ⟨y.val,y.property⟩).asIdeal = J := congrArg PrimeSpectrum.asIdeal hy
    rw [← hj] at hle ⊢
    by_contra hn
    have hym := (hw.mem_basicOpen_iff_notMem_primeIdealOf ⟨y.val,y.property⟩ f).mpr hn
    obtain ⟨c,hc,rfl⟩ := (h y.val y.property _).mp (hv _ hym)
    obtain ⟨s,hs,ha⟩ := clearTuple hw y.property c hc
    apply (hw.mem_basicOpen_iff_notMem_primeIdealOf ⟨y.val,y.property⟩ s).mp hs
    apply hle
    intro z hz
    apply (h z hz _).mpr
    refine ⟨fun i => φ s*c i,fun i => ?_,by simp only [Finset.smul_sum,smul_smul]⟩
    obtain ⟨b,hb⟩ := ha i
    change Reg z (φ s * c i)
    rw [← hb]
    exact regSection hz b
  obtain ⟨N,hN⟩ := hf
  exact ⟨N,fun y hy => by simpa [φ] using hN y hy⟩

theorem extendPower (hx : IsNormal X.S) {D : Divisor X} (hc : Cartier D)
    {s : X.F} (hs : s ∈ Sections D)
    (hv : ∀ y, GeneratesAt D 1 s y → v ∈ M.stalk y) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ y : X.S, Twist M (n • D) y (s^n • v) := by
  by_cases hs0 : s = 0
  · refine ⟨1,fun n hn y => ?_⟩
    obtain ⟨t,ht⟩ := eqnAt hc y
    rw [M.twist_iff hx (eqnPow ht _),hs0,zero_pow (by omega : n ≠ 0),zero_smul,smul_zero]
    exact M.zero _
  have hex (x : X.S) : ∃ (W : X.S.Opens) (N : ℕ), x ∈ W ∧
      ∀ n ≥ N, ∀ y ∈ W, Twist M (n • D) y (s^n • v) := by
    obtain ⟨V,t,hV,ht,hD⟩ := hc x
    obtain ⟨U,m,w,hU,hw⟩ := M.finite x
    obtain ⟨W,hW,hxW,hsub⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ V ⊓ U from ⟨hV,hU⟩)
    have : Nonempty W := ⟨⟨x,hxW⟩⟩
    obtain ⟨f,hf⟩ := (regularInCodimensionOne hx W (t*s) fun P hp => by
      have h := (hs _).resolve_left hs0 P (specializes_refl _)
      rw [hD P (hsub hp).1] at h
      rw [ord,Scheme.ord_mul ht hs0,add_comm]
      exact_mod_cast h).exists
    have hv' (y) (hy : y ∈ X.S.basicOpen f) : v ∈ M.stalk y := by
      refine hv y ⟨hs0,X.S.basicOpen f,hy,fun P hp => ?_⟩
      have he : Scheme.ord (X.S.germToFunctionField W f) P.val = 0 :=
        Scheme.ord_eq_zero_of_mem_basicOpen ⟨P.val,X.S.basicOpen_le f hp⟩ hp
      rw [hf,Scheme.ord_mul ht hs0,add_comm] at he
      rw [Nat.cast_one,one_mul,hD P (hsub (X.S.basicOpen_le f hp)).1]
      exact_mod_cast he
    obtain ⟨N,hN⟩ := M.chartPower hW w (fun y hy => hw _ (hsub hy).2) f hv'
    refine ⟨W,N,hxW,fun n hn y hy => ?_⟩
    have he : LocalEquation D y t := ⟨V,(hsub hy).1,ht,hD⟩
    rw [M.twist_iff hx (eqnPow he n),smul_smul,← mul_pow,← hf]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm,pow_add,mul_smul]
    exact M.mul ((ringAt y).pow_mem (regSection hy f) l) (hN y hy)
  choose U n hu hn using hex
  have := X.compact
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover
    (fun y => (U y : Set X.S)) (fun y => (U y).isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y,hu y⟩)
  refine ⟨S.sup n,fun i hi y => ?_⟩
  obtain ⟨z,hz,hzy⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ y))
  exact hn z i ((Finset.le_sup hz).trans hi) y hzy

theorem nonvanishingPower [IsAffine Z.S] (hx : IsNormal X.S) {π : X.S ⟶ Z.S}
    {H : Divisor X} (ha : AmpleCartier π H) (hv : v ∈ M.stalk x) :
    ∃ (m : ℕ) (s : X.F), GeneratesAt (m • H) 1 s x ∧
      ∀ y, Twist M (m • H) y (s • v) := by
  obtain ⟨V,hV,h⟩ := M.near hv
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨(V : Set X.S)ᶜ,V.isOpen.isClosed_compl⟩)
  have he (y : X.S) : y ∉ (I.support : Set X.S) ↔ y ∈ V := by
    unfold I
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact not_not
  obtain ⟨d,t,_,⟨ht,U,hU,hu⟩,hs,ht'⟩ := awaySection hx ha (I := I) x ((he x).mpr hV)
  have hs' : t ∈ Sections (d • H) := fun y => .inr fun P _ => by
    simpa only [Finsupp.smul_apply,nsmul_eq_mul] using hs P
  obtain ⟨l,hl⟩ := M.extendPower hx (cartierNat ha.1 d) hs' (fun y hy =>
    h y ((he y).mp (ht' y (by simpa [GeneratesAt,nsmul_eq_mul] using hy))))
  refine ⟨l*d,t^l,⟨pow_ne_zero _ ht,U,hU,fun P hp => ?_⟩,?_⟩
  · rw [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul,ord,Scheme.ord_pow,Int.cast_mul,
      Int.cast_natCast,Nat.cast_mul,mul_assoc,← mul_add]
    exact mul_eq_zero_of_right _ (hu P hp)
  · rw [mul_smul]
    exact hl l le_rfl

end BCHM.Comparison.Lattice
end
