module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Refinements

/-! For an epimorphism followed by another map, the sequence of
kernels is short exact. This applies to successive Kummer powers. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
namespace BCHM.Session1.Lattice

theorem kernel_sequence {D : Type*} [Category* D] [Abelian D]
    {X Y Z A B C : D} {f : X ⟶ Y} {g : Y ⟶ Z}
    {a : A ⟶ X} {b : B ⟶ X} {c : C ⟶ Y}
    {ha : a ≫ f = 0} {hb : b ≫ f ≫ g = 0} {hc : c ≫ g = 0}
    (s : (ShortComplex.mk a f ha).ShortExact)
    (t : (ShortComplex.mk b (f ≫ g) hb).ShortExact)
    (u : (ShortComplex.mk c g hc).ShortExact) :
    ∃ (i : A ⟶ B) (r : B ⟶ C) (e : i ≫ r = 0), (ShortComplex.mk i r e).ShortExact := by
  have : Mono a := s.mono_f
  have : Mono b := t.mono_f
  have : Mono c := u.mono_f
  have : Epi f := s.epi_g
  obtain ⟨i,hi⟩ := t.exact.lift' a (by
    change a ≫ f ≫ g = 0
    rw [← Category.assoc,ha,zero_comp])
  obtain ⟨r,hr⟩ := u.exact.lift' (b ≫ f) (by rw [Category.assoc]; exact hb)
  change i ≫ b = a at hi
  change r ≫ c = b ≫ f at hr
  have he : i ≫ r = 0 := by
    rw [← cancel_mono c,Category.assoc,hr,← Category.assoc,hi,ha,zero_comp]
  refine ⟨i,r,he,ShortComplex.ShortExact.mk' ?_ (mono_of_mono_fac hi) ?_⟩
  · apply (ShortComplex.exact_iff_exact_up_to_refinements _).mpr
    intro T v hv
    change v ≫ r = 0 at hv
    obtain ⟨w,hw⟩ := s.exact.lift' (v ≫ b) (by
      change (v ≫ b) ≫ f = 0
      rw [Category.assoc,← hr,← Category.assoc,hv,zero_comp])
    change w ≫ a = v ≫ b at hw
    refine ⟨T,𝟙 _,inferInstance,w,?_⟩
    change 𝟙 T ≫ v = w ≫ i
    rw [Category.id_comp,← cancel_mono b,Category.assoc,hi,hw]
  · apply (epi_iff_surjective_up_to_refinements r).mpr
    intro T v
    obtain ⟨T',π,hπ,x,hx⟩ := surjective_up_to_refinements_of_epi f (v ≫ c)
    obtain ⟨w,hw⟩ := t.exact.lift' x (by
      change x ≫ f ≫ g = 0
      rw [← Category.assoc,← hx,Category.assoc,Category.assoc,hc,comp_zero,comp_zero])
    change w ≫ b = x at hw
    exact ⟨T',π,hπ,w,by rw [← cancel_mono c,Category.assoc,Category.assoc,hr,
      ← Category.assoc w,hw,hx]⟩

/-- Kummer kernels at successive coefficient powers. -/
theorem power_kernels {D : Type*} [Category* D] [Abelian D] (G : D) (ℓ : ℕ)
    (A : ℕ → D) (j : ∀ n, A n ⟶ G)
    (w : ∀ n, j n ≫ (ℓ^n • 𝟙 G) = 0)
    (h : ∀ n, (ShortComplex.mk (j n) _ (w n)).ShortExact) (n : ℕ) :
    ∃ (i : A 1 ⟶ A (n+1)) (r : A (n+1) ⟶ A n)
      (e : i ≫ r = 0), (ShortComplex.mk i r e).ShortExact := by
  have eq : (ℓ^1 • 𝟙 G) ≫ (ℓ^n • 𝟙 G) = ℓ^(n+1) • 𝟙 G := by
    rw [Preadditive.comp_nsmul,Category.comp_id,← mul_smul,pow_one,pow_succ]
  have ew : j (n+1) ≫ (ℓ^1 • 𝟙 G) ≫ (ℓ^n • 𝟙 G) = 0 := by rw [eq,w]
  have et : (ShortComplex.mk (j (n+1)) _ ew).ShortExact := by
    revert ew
    rw [eq]
    exact fun _ => h _
  exact kernel_sequence (h 1) et (h n)

end BCHM.Session1.Lattice
end
