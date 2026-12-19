module

public import BCHM.Numerical

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open scoped Classical
universe u
namespace BCHM.Residues
variable {k : Type u} [Field k] {X U W : Variety k} {π : X.S ⟶ U.S}

/-- A coefficient of a real Cartier divisor can be tested for positivity
locally. Replace the divisor by its positive part off the specified open. -/
theorem nonnegOn {a : Modification W X} {D : Divisor X} {E : Prime W} {d : ℝ}
    (h : PullbackCoeff a D E d) (hx : IsNormal X.S) (V : X.S.Opens)
    (hv : a.f E.val ∈ V) (he : ∀ P : Prime X, P.val ∈ V → 0 ≤ D P) : 0 ≤ d := by
  obtain ⟨U, r, c, f, hu, hf, hd, hd'⟩ := h
  have hp : PullbackCoeff a (D ⊔ 0) E d := by
    refine ⟨V ⊓ U, r, c, f, ⟨hv,hu⟩, hf, fun P hP => ?_, hd'⟩
    rw [Finsupp.sup_apply, Finsupp.zero_apply, sup_eq_left.mpr (he P hP.1), hd P hP.2]
  exact hp.nonneg hx le_sup_right

theorem section_up {a : Modification W X} {D : Divisor X} {E : Prime W} {d : ℝ}
    (h : PullbackCoeff a D E d) (hx : IsNormal X.S) {V : X.S.Opens}
    (hv : a.f E.val ∈ V) {m : ℕ} {f : X.F} (hf : f ≠ 0) (hs : IsSection D V m f) :
    0 ≤ (ord E (a.pull f) : ℝ) + m * d := by
  obtain ⟨F, hF, _⟩ := principalExists f hf
  have hp : EquationOn F V f := ⟨hf, fun P _ => hF.2 P⟩
  apply nonnegOn ((hp.pullCoeff a E hv).add_smul h m) hx V hv
  intro P hP
  rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hF.2 P]
  exact (unroundedSectionTest D V m f hf).mp hs P hP

theorem section_down (a : Modification W X) (hx : IsNormal X.S) (hw : IsNormal W.S)
    (D : Divisor X) (V : X.S.Opens) (m : ℕ) (f : X.F)
    (hs : ∀ E : Prime W, a.f E.val ∈ V → Order.coheight (a.f E.val) = 1 →
      ∃ d : ℝ, PullbackCoeff a D E d ∧ 0 ≤ (ord E (a.pull f) : ℝ) + m * d) :
    IsSection D V m f := by
  by_cases hf : f = 0
  · exact .inl hf
  refine (unroundedSectionTest D V m f hf).mpr fun P hP => ?_
  obtain ⟨E, he, _⟩ := a.primeOver hx P
  obtain ⟨d, ⟨U, r, c, g, hu, _, hd, hd'⟩, ht⟩ := hs E (by rwa [he]) (by rw [he, P.property])
  rw [he] at hu
  have ed : d = D P := by
    rw [hd', hd P hu]
    exact Finset.sum_congr rfl fun i _ => by rw [a.ord_pull hx hw E P he]
  rwa [ed, a.ord_pull hx hw E P he] at ht

theorem compareCoeff (hx : IsNormal X.S) (φ : BirationalContraction π)
    (D : Divisor X) (G : Divisor φ.Y) (hn : NonPositive φ D G) (V : U.S.Opens)
    (m : ℕ) (f : X.F) :
    IsSection D (π ⁻¹ᵁ V) m f ↔
      IsSection G (φ.ρ ⁻¹ᵁ V) m ((φ.a.pull.trans φ.b.pull.symm) f) := by
  let g := (φ.a.pull.trans φ.b.pull.symm) f
  have eg : φ.b.pull g = φ.a.pull f := φ.b.pull.apply_symm_apply _
  have hv (E : Prime φ.W) : φ.a.f E.val ∈ π ⁻¹ᵁ V ↔ φ.b.f E.val ∈ φ.ρ ⁻¹ᵁ V := by
    change E.val ∈ (φ.a.f ≫ π) ⁻¹ᵁ V ↔ E.val ∈ (φ.b.f ≫ φ.ρ) ⁻¹ᵁ V
    rw [φ.overBase]
  by_cases hf : f = 0
  · subst f
    simp [IsSection]
  have hg : g ≠ 0 := (map_ne_zero_iff _ (φ.a.pull.trans φ.b.pull.symm).injective).mpr hf
  constructor
  · intro hs
    apply section_down φ.b φ.normal φ.normalW G _ m g
    intro E hE hP
    obtain ⟨d, e, hd, he, _, h⟩ := hn.2 E
    refine ⟨e, he, ?_⟩
    rw [eg, h hP]
    exact section_up hd hx ((hv E).mpr hE) hf hs
  · intro hs
    apply section_down φ.a hx φ.normalW D _ m f
    intro E hE _
    obtain ⟨d, e, hd, he, h, _⟩ := hn.2 E
    refine ⟨d, hd, ?_⟩
    rw [← eg]
    exact (section_up he φ.normal ((hv E).mp hE) hg hs).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) _)

theorem compareSections (hx : IsNormal X.S) (φ : BirationalContraction π)
    (D : Divisor X) (G : Divisor φ.Y) (hn : NonPositive φ D G) (V : U.S.Opens) :
    Polynomial.map (φ.a.pull.trans φ.b.pull.symm).toRingHom '' SectionAlgebra π D V =
      SectionAlgebra φ.ρ G V := by
  let e := Polynomial.mapEquiv (φ.a.pull.trans φ.b.pull.symm)
  change e '' SectionAlgebra π D V = SectionAlgebra φ.ρ G V
  ext g
  obtain ⟨f, rfl⟩ := e.surjective g
  rw [RingEquiv.image_eq_preimage_symm, Set.mem_preimage, RingEquiv.symm_apply_apply]
  change (∀ m, IsSection D (π ⁻¹ᵁ V) m (f.coeff m)) ↔
      ∀ m, IsSection G (φ.ρ ⁻¹ᵁ V) m ((e f).coeff m)
  refine forall_congr' fun m => ?_
  rw [show e f = _ from Polynomial.mapEquiv_apply _ f, Polynomial.coeff_map]
  exact compareCoeff hx φ D G hn V m _

end BCHM.Residues
end
end
