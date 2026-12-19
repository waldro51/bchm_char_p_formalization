module

public import BCHM.Valuations

/-! # Isolation over a nonclosed point

The residue test uses the kernel on the complement. The
algebraic base extension of the image field need not be separable. -/
@[expose] public section
open AlgebraicGeometry
universe u

namespace BCHM.Graphs
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {X W : Variety k}

/-- No finite family of profiles can isolate the horizontal prime among
the valuations which preserve its kernel and are trivial on the base. -/
theorem excludeGenericResidualSequence (hp : p.Prime) (hX : Regular X) (hW : IsNormal W.S)
    (haff : IsAffine W.S) (a : Modification X W) (D : Prime W)
    (J : Prime X) (hJ : SmoothPrime J) (Θ : Divisor X)
    (A : Subring X.F) (hA : ∀ f ∈ A, ∀ P : Prime W, 0 ≤ ord P (a.pull.symm f))
    (H : ResidualData J Θ (Complement a D))
    (hbase : TrivialOn A (primeWeight J Θ)) (hseq : ∀ i, TrivialOn A (H.sequence i))
    (hres : ∀ f ∈ Complement a D, AlgebraicResidue A (primeWeight J Θ) f)
    (hiso : ∀ w q l, SameResidue (Complement a D) (primeWeight J Θ) w →
      TrivialOn A w → Scores J Θ w q l → 0 < q → (∀ i, q ≤ evaluate (H.rows i) w) →
      Proportional w (primeWeight J Θ)) : False := by
  let C := complementRing a D hW
  have hAC : A ≤ C := fun _ h => complement_mem.mpr (fun Q _ => hA _ h Q)
  have hC : (C : Set X.F) ⊆ Localized (Complement a D) A :=
    fun f hf => ⟨1,A.one_mem,one_ne_zero,by rw [one_mul]; exact hf⟩
  obtain ⟨ε,hε,hpert⟩ := perturb_core hp hX hW haff a D J hJ Θ A C hA hAC
    (fun _ h => h) hC H (fun U => compactSublevel hp U.regular U.affine 1) hbase hseq hres
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn hε
  obtain ⟨w,⟨hr,hne,_,q,l,hsc,_,hq,hrows⟩,ht⟩ := hpert s (Rat.cast_pos.mp hs) hs'
  exact hne (hiso w q l hr ht hsc hq hrows)

/-- No finite family of profiles can isolate the horizontal prime on the localization among
the valuations which preserve its kernel and are trivial on the base. -/
theorem excludeLocalizedResidualSequence (hp : p.Prime) (hX : Regular X) (hW : IsNormal W.S)
    (haff : IsAffine W.S) (a : Modification X W) (D : Prime W)
    (J : Prime X) (hJ : SmoothPrime J) (Θ : Divisor X)
    (A : Subring X.F) (hA : ∀ f ∈ A, ∀ P : Prime W, 0 ≤ ord P (a.pull.symm f))
    (H : ResidualData J Θ (Localized (Complement a D) A))
    (hbase : TrivialOn A (primeWeight J Θ)) (hseq : ∀ i, TrivialOn A (H.sequence i))
    (hres : ∀ f ∈ Localized (Complement a D) A, AlgebraicResidue A (primeWeight J Θ) f)
    (hiso : ∀ w q l, SameResidue (Localized (Complement a D) A) (primeWeight J Θ) w →
      TrivialOn A w → Scores J Θ w q l → 0 < q → (∀ i, q ≤ evaluate (H.rows i) w) →
      Proportional w (primeWeight J Θ)) : False := by
  obtain ⟨ε,hε,hpert⟩ := genericPerturbation hp hX hW haff a D J hJ Θ A hA H hbase hseq hres
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn hε
  obtain ⟨w,⟨hr,hne,_,q,l,hsc,_,hq,hrows⟩,ht⟩ := hpert s (Rat.cast_pos.mp hs) hs'
  exact hne (hiso w q l hr ht hsc hq hrows)

end BCHM.Graphs
end
