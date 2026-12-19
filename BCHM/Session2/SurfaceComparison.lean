module
public import BCHM.Session2.AdjunctionFraction
import Mathlib.Tactic.Linarith

/-! Local surface comparison. The conductor and the sharp trace input
give the extension on every branch at once in positive characteristic.
The right inclusion and the deductions from the two inclusions are
independent of the characteristic. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Surface
open Adjunction
variable {k : Type u} [Field k] {X S : Variety k} {L : Prime X} {n : ℕ}
  {ν : Normalization L S} {x : X.S} {G Θ : Divisor S} {D : Divisor X}

theorem upper (hn : IsNormal X.S) (hc : Order.coheight x = 2)
    (hg : Restriction ν.ι D G) : LocalImage ν D x ⊆ FibreSections ν G x := by
  rintro z ⟨f,hf,hr⟩ y hy
  by_cases hz : z = 0
  · exact .inl hz
  refine .inr fun Q hQ => restrictionOrder hn ν.ι Q z hz ?_ hr hg
  rw [onlyBranchPrimes ν x hc Q (hy ▸ hQ.map ν.ι.continuous)]
  exact hf

theorem fraction (hc : Order.coheight x = 2)
    (lo : FibreSections ν (RoundUp (G-Θ)) x ⊆ LocalImage ν D x)
    (hi : LocalImage ν D x ⊆ FibreSections ν G x)
    (P : Prime S) (hp : ν.ι P.val = x) : G P - (⌊G P⌋ : ℝ) ≤ Θ P := by
  obtain ⟨z,hz,ho,hpos⟩ := prescribedOrder ν P (G-Θ)
  have hl : z ∈ FibreSections ν (RoundUp (G-Θ)) x := by
    intro y hy
    refine .inr fun Q hQ => ?_
    have hh := hpos Q ((onlyBranchPrimes ν x hc Q (hy ▸ hQ.map ν.ι.continuous)).trans hp.symm)
    have h₁ : -1 < ord Q z + ⌈(G-Θ) Q⌉ := by
      apply (Int.cast_lt (R := ℝ)).mp
      rw [Int.cast_add,Int.cast_neg,Int.cast_one]
      linarith only [hh,Int.le_ceil ((G-Θ) Q)]
    rw [RoundUp,Finsupp.mapRange_apply]
    exact_mod_cast (show 0 ≤ ord Q z + ⌈(G-Θ) Q⌉ by omega)
  have h := (hi (lo hl) P.val hp).resolve_left hz P (specializes_refl _)
  rw [ho,Int.cast_neg] at h
  have hfloor : ⌈(G-Θ) P⌉ ≤ ⌊G P⌋ := Int.le_floor.mpr (by linarith only [h])
  have hceil := Int.le_ceil ((G-Θ) P)
  rw [Finsupp.sub_apply] at hceil
  exact sub_le_comm.mp (hceil.trans (Int.cast_le.mpr hfloor))

theorem equalities (hc : Order.coheight x = 2)
    (lo : FibreSections ν (RoundUp (G-Θ)) x ⊆ LocalImage ν D x)
    (hi : LocalImage ν D x ⊆ FibreSections ν G x)
    (ht : ∀ Q : Prime S, ν.ι Q.val = x → Θ Q < 1) :
    FibreSections ν (RoundUp (G-Θ)) x = LocalImage ν D x ∧
    LocalImage ν D x = FibreSections ν G x := by
  have h : FibreSections ν G x ⊆ FibreSections ν (RoundUp (G-Θ)) x := by
    intro z hz y hy
    rcases hz y hy with he | he
    · exact .inl he
    refine .inr fun Q hQ => ?_
    have h₁ := ht Q (onlyBranchPrimes ν x hc Q (hy ▸ hQ.map ν.ι.continuous))
    have h₂ := Int.le_ceil ((G-Θ) Q)
    rw [Finsupp.sub_apply] at h₂
    have hh : -1 < ord Q z + ⌈(G-Θ) Q⌉ := by
      apply (Int.cast_lt (R := ℝ)).mp
      rw [Int.cast_add,Int.cast_neg,Int.cast_one,Finsupp.sub_apply]
      linarith only [h₁,h₂,he Q hQ]
    rw [RoundUp,Finsupp.mapRange_apply]
    exact_mod_cast (show 0 ≤ ord Q z + ⌈(G-Θ) Q⌉ by omega)
  exact ⟨Set.Subset.antisymm lo (hi.trans h),Set.Subset.antisymm hi (h.trans lo)⟩

theorem restrictZero (ν : Normalization L S) : Restriction ν.ι 0 0 :=
  ⟨1,one_pos,by simpa using (cartierZero (X := X)),by simpa using (cartierZero (X := S)),
    fun _ => ⟨1,1,⟨⊤,trivial,one_ne_zero,fun _ _ => by simp [ord]⟩,
      ⟨1,map_one _,map_one (ν.ι.stalkMap _).hom⟩,one_ne_zero,by simp [ord]⟩⟩

variable [IsAlgClosed k]

theorem canonical {p : ℕ} [CharP k p] (hp : p.Prime) (hn : IsNormal X.S)
    (ν : Normalization L S) (K : Frame X (n+1)) (R : Frame S n)
    (hr : Residue ν K R) (x : X.S) (hc : Order.coheight x = 2) (hl : x ∈ L.locus) :
    FibreSections ν R.K x ⊆ LocalImage ν (K.K+L.divisor) x := by
  have : Fact p.Prime := ⟨hp⟩
  have hzero : LocalRestriction ν x (K.K+L.divisor-(K.K+L.divisor+0)) 0 := by
    rw [add_zero,sub_self]
    exact ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,
      fun _ _ => by simp,fun _ _ => by simp⟩
  have hf : FractionBound (K.K+L.divisor) 0 := by
    intro Q
    obtain ⟨z,hz,_⟩ := K.coeff Q
    obtain ⟨a,ha⟩ := primeIntegral L Q
    rw [Finsupp.add_apply,hz,ha,← Int.cast_add]
    simp
  intro z hz
  by_cases he : z = 0
  · exact ⟨0,.inl rfl,0,map_zero _,(map_zero (ν.ι.stalkMap _).hom).trans he.symm⟩
  refine surfaceLift p ν hn K R hr x hc (specializes_iff_mem_closure.mpr hl) 0 _ _
    hzero hf z (fun Q hQ => ?_) (by simp [Prime.divisor,hr.1])
  rw [Finsupp.zero_apply]
  linarith only [(hz Q.val hQ).resolve_left he Q (specializes_refl _)]

theorem lower {p : ℕ} [CharP k p] (hp : p.Prime) (hn : IsNormal X.S)
    (K : Frame X (n+1)) (R : Frame S n) (B : Divisor X) (hB : Adjoins ν K R B Θ)
    (hc : Order.coheight x = 2) (hl : x ∈ L.locus) (hd : D L = 0)
    (hg : Restriction ν.ι D G) (hf : FractionBound D B) :
    FibreSections ν (RoundUp (G-Θ)) x ⊆ LocalImage ν D x := by
  have : Fact p.Prime := ⟨hp⟩
  intro z hz
  by_cases he : z = 0
  · exact ⟨0,.inl rfl,0,map_zero _,(map_zero (ν.ι.stalkMap _).hom).trans he.symm⟩
  have hL := specializes_iff_mem_closure.mpr hl
  by_cases hq : ∃ Q : Prime S, ν.ι Q.val = x
  · obtain ⟨P,rfl⟩ := hq
    have h := (LocalRestriction.ofRational ν hn P hg).sub
      (LocalRestriction.ofRational ν hn P hB.2.2.2)
    refine surfaceLift p ν hn K R hB.1 _ hc hL B D _ h hf z (fun Q hQ => ?_) hd
    have ht := (hz Q.val hQ).resolve_left he Q (specializes_refl _)
    rw [RoundUp,Finsupp.mapRange_apply] at ht
    have hr := Int.ceil_lt_add_one ((G-Θ) Q)
    simp only [Finsupp.sub_apply,Finsupp.add_apply] at ht hr ⊢
    linarith only [ht,hr]
  obtain ⟨_,_,h⟩ := localConductor ν hn x hc hL D hd
  exact h z he (fun Q hQ => (hq ⟨Q,hQ⟩).elim)

theorem localSurfacePositive {p : ℕ} [CharP k p] (hp : p.Prime) (hX : IsNormal X.S)
    (ν : Normalization L S) (K : Frame X (n+1)) (R : Frame S n) (B : Divisor X) (Θ : Divisor S)
    (hB : Adjoins ν K R B Θ) (x : X.S) (hx : Order.coheight x = 2) (hL : x ∈ L.locus)
    (D : Divisor X) (G : Divisor S) (hD : D L = 0) (hd : Restriction ν.ι D G)
    (hfrac : FractionBound D B) :
    FibreSections ν (RoundUp (G - Θ)) x ⊆ LocalImage ν D x ∧
    LocalImage ν D x ⊆ FibreSections ν G x ∧
    (∀ P : Prime S, ν.ι P.val = x → G P - (⌊G P⌋ : ℝ) ≤ Θ P) ∧
    ((∀ P : Prime S, ν.ι P.val = x → 0 ≤ Θ P ∧ Θ P < 1) →
      FibreSections ν (RoundUp (G - Θ)) x = LocalImage ν D x ∧
      LocalImage ν D x = FibreSections ν G x ∧
      LocalImage ν 0 x = FibreSections ν 0 x) := by
  have hi := upper hX hx hd
  have lo := lower hp hX K R B hB hx hL hD hd hfrac
  refine ⟨lo,hi,fraction hx lo hi,fun ht => ?_⟩
  have hl := lower hp hX K R B hB hx hL rfl (restrictZero ν)
    (fun Q => by simpa using hB.2.2.1 Q)
  have he := equalities hx lo hi (fun Q hQ => (ht Q hQ).2)
  exact ⟨he.1,he.2,(equalities hx hl (upper hX hx (restrictZero ν))
    (fun Q hQ => (ht Q hQ).2)).2⟩

end BCHM.Comparison.Surface
end
