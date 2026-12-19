module

public import BCHM.Session2.Leading
import BCHM.Session2.Shifts
import BCHM.Session1.Restriction
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Evaluating a graded section at a prime after removing its permitted
pole. The factor `w` accounts for the ambient choice of frame. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Leading
open BCHM.Residues
attribute [local instance] FiniteCover.topNonempty
variable {k : Type u} [Field k] {X U Y Z : Variety k} {L : Prime X}
  {a : Modification X U} {P : Divisor X} {ι : Y.S ⟶ X.S} {f w : X.F}

theorem restrictScalar (ι : Y.S ⟶ X.S) (g : X.S ⟶ U.S) (c : Γ(U.S,⊤)) :
    RestrictsFunction ι (scalar g ⊤ c) (scalar (ι ≫ g) ⊤ c) := by
  let y := genericPoint Y.S
  refine ⟨X.S.presheaf.germ (g ⁻¹ᵁ ⊤) (ι y) trivial (g.app ⊤ c),
    X.S.algebraMap_germ_eq_germToFunctionField _ _, ?_⟩
  exact ι.germ_stalkMap_apply (g ⁻¹ᵁ ⊤) y trivial (g.app ⊤ c)

private theorem evalAt (hx : IsNormal X.S) (hι : ι (genericPoint Y.S) = L.val)
    (hw : w ≠ 0) (ho : P L = (ord L w : ℝ)) {n : ℕ} (hf : f ∈ Sections (n • P)) :
    ∃ b, RestrictsFunction ι (w^n*f) b := by
  by_cases h0 : f = 0
  · exact ⟨0, 0, by simp [h0], map_zero (ι.stalkMap _).hom⟩
  have := primeDVR hx L
  have h : Reg L.val (w^n*f) := by
    apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
    have h' := sectionAtPrime hf h0 L
    rw [Finsupp.smul_apply, nsmul_eq_mul, ho, ← Int.cast_natCast, ← Int.cast_mul,
      ← Int.cast_add, Int.cast_nonneg_iff] at h'
    rw [Scheme.ord_mul (pow_ne_zero _ hw) h0, Scheme.ord_pow, add_comm]
    exact h'
  rw [← hι] at h
  obtain ⟨u,hu⟩ := h
  exact ⟨_, u, hu, rfl⟩

theorem differenceOfLeads (hx : IsNormal X.S) (hι : ι (genericPoint Y.S) = L.val)
    (hw : w ≠ 0) (ho : P L = (ord L w : ℝ)) {t : X.F}
    (ht : Principal (L.divisor-P) t) (n : ℕ) (f g : X.F)
    (hf : f ∈ Sections ((n+1) • P)) (hg : g ∈ Sections ((n+1) • P))
    {b : Y.F} (hu : RestrictsFunction ι (w^(n+1)*f) b)
    (hv : RestrictsFunction ι (w^(n+1)*g) b) :
    ∃ z ∈ Sections (n • P), f = g + t*z := by
  have hz : RestrictsFunction ι (w^(n+1)*(f-g)) 0 := by
    obtain ⟨x,hx',h⟩ := hu
    obtain ⟨y,hy',h'⟩ := hv
    exact ⟨x-y, by rw [map_sub, hx', hy', mul_sub],
      by rw [map_sub, h, h', sub_self]⟩
  have hsec : f-g ∈ Sections ((n+1) • P-L.divisor) := by
    by_cases h : f-g = 0
    · exact fun _ => .inl h
    intro x
    refine .inr fun Q hQ => ?_
    by_cases he : L = Q
    · subst Q
      have hl := (restrictZeroAt hx ι hι (mul_ne_zero (pow_ne_zero _ hw) h)).mp hz
      rw [ord, Scheme.ord_mul (pow_ne_zero _ hw) h, Scheme.ord_pow] at hl
      rw [Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul, ho]
      have h' : (1 : ℝ) ≤ (((n+1 : ℕ) : ℝ) * (ord L w : ℝ) + ord L (f-g)) := by
        exact_mod_cast hl
      simp only [Prime.divisor,Finsupp.single_eq_same]
      linarith
    simpa [Prime.divisor,he] using
      (localSub hx (hf x) (hg x)).resolve_left h Q hQ
  have ht' : Principal (n • P - ((n+1) • P-L.divisor)) t := by
    rw [succ_nsmul, show n • P - (n • P + P - L.divisor) = L.divisor - P by abel]
    exact ht
  exact ⟨(f-g)/t, fun x => principalReturn ht' (hsec x),
    by rw [mul_div_cancel₀ _ ht.1, add_sub_cancel]⟩

def datum (a : Modification X U) (P : Divisor X) (hx : IsNormal X.S)
    (ι : Y.S ⟶ X.S) (hι : ι (genericPoint Y.S) = L.val)
    (w t : X.F) (hw : w ≠ 0) (ho : P L = (ord L w : ℝ)) (ht : Principal (L.divisor-P) t)
    (π : Z.S ⟶ U.S) (hπ : ProjectiveOver π) (hz : IsNormal Z.S) (H : Divisor Z)
    (e : Y.F ≃+* Z.F)
    (he : ∀ c : Γ(U.S,⊤), e (scalar (ι ≫ a.f) ⊤ c) = scalar π ⊤ c)
    (upper : ∀ n : ℕ, ∀ f ∈ Sections (n • P), ∀ b,
      RestrictsFunction ι (w^n*f) b → e b ∈ Sections (n • H)) : Data a P Z where
  π := π
  projective := hπ
  normal := hz
  H := H
  lead n f b := RestrictsFunction ι (w^n*f) (e.symm b)
  existsLead n f hf := by
    obtain ⟨b,hb⟩ := evalAt hx hι hw ho hf
    exact ⟨e b, by rwa [RingEquiv.symm_apply_apply]⟩
  zero n := ⟨0, by simp, by simp⟩
  add n f g b c hf hg := by rw [mul_add,map_add]; exact restrictAdd hf hg
  mul i j f g b c hf hg := by rw [pow_add,mul_mul_mul_comm,map_mul]; exact restrictMul hf hg
  scalars c := by rw [pow_zero,one_mul,← he,RingEquiv.symm_apply_apply]; exact restrictScalar _ _ _
  upper n f hf b hb := by simpa only [RingEquiv.apply_symm_apply] using upper n f hf _ hb
  t := t
  sect x := by
    have h : -(L.divisor-P) ≤ P := by rw [neg_sub]; exact sub_le_self _ (primeEffective _)
    exact localMono h (negativeLocal ht x)
  difference n f hf g hg b hu hv := differenceOfLeads hx hι hw ho ht n f g hf hg hu hv

variable {D : TwoFloors X U} {C : Crossing D}

theorem side (R : Side C D.S) (hr : R.Valid) (m : ℕ) (hm : 0 < m)
    (hg : ∀ x : R.T.S, ∃ b ∈ R.image m 0, GeneratesAt R.H m b x) :
    FinitelyGeneratedOver D.f.f C.P := by
  have := D.affine
  have he : ∀ c : Γ(U.S,⊤), R.field (scalar (R.ν.ι ≫ D.f.f) ⊤ c) = scalar R.π ⊤ c := by
    intro c
    exact R.s.pull.symm_apply_eq.mpr
      ((scalarPull (π := R.ν.ι ≫ D.f.f) R.r c).trans
        ((scalarCongr R.comm c).trans (scalarPull (π := R.π) R.s c).symm))
  have h0 : C.P D.S = (ord D.S 1 : ℝ) := by
    have hl : C.x ∈ D.S.locus ∩ D.A.locus := by
      rw [C.cut]; exact subset_closure rfl
    rw [show (ord D.S 1 : ℝ) = 0 by simp [ord]]
    by_contra hn
    exact C.avoids.1 (Set.mem_iUnion₂.mpr ⟨D.S,Finsupp.mem_support_iff.mpr hn,hl.1⟩)
  have hu (n : ℕ) : R.field '' Image R.ν (n • C.P) ⊆ Sections (n • R.H) := by
    obtain ⟨_,hh⟩ := hr.2.2.2.2.2.2.2
    simpa [Side.image,Side.weight,Weight] using (hh n 0).1
  let T := datum D.f C.P D.dlt.1.2.1.1 R.ν.ι R.ν.generic 1 C.t one_ne_zero h0 C.divt
    R.π R.projective R.normal R.H R.field he (fun n f hf b hb =>
      hu n ⟨b,⟨f,hf,by simpa using hb⟩,rfl⟩)
  apply T.finite D.dlt.1.2.1.1 hm
  intro x
  obtain ⟨b,hb,hg'⟩ := hg x
  have hb' : b ∈ R.field '' Image R.ν (m • C.P) := by
    simpa [Side.image,Weight] using hb
  obtain ⟨v,⟨f,hf,h⟩,rfl⟩ := hb'
  refine ⟨_, ⟨f,hf,?_⟩, hg'⟩
  change RestrictsFunction R.ν.ι ((1 : X.F)^m*f) (R.field.symm (R.field v))
  simpa using h

end BCHM.Comparison.Leading
end
end
