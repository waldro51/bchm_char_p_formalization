module

public import BCHM.Bridge
import BCHM.Session5.Residues
import BCHM.Session4.DirAmple
import BCHM.Session5.AmpleSums

/-! The section algebra is unchanged under small birational pullback.
An integral polarization carried by a small ample model therefore has a
finitely generated Veronese. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session3
variable {k : Type u} [Field k] {X T : Variety k}

theorem smallSections (a : Modification T X) (hx : IsNormal X.S) (ht : IsNormal T.S)
    (ha : Small a) {D : Divisor X} {G : Divisor T} (hg : PushesTo a G D)
    (V : X.S.Opens) (m n : ℕ) (u : X.F) :
    IsSection (m • D) V n u ↔ IsSection (m • G) (a.f ⁻¹ᵁ V) n (a.pull u) := by
  by_cases hu : u = 0
  · simp [hu,IsSection]
  rw [unroundedSectionTest _ _ _ _ hu,unroundedSectionTest _ _ _ _ ((map_ne_zero _).mpr hu)]
  constructor
  · intro h E hE
    let P : Prime X := ⟨_,ha E⟩
    rw [a.ord_pull hx ht E P rfl,Finsupp.nsmul_apply,hg P E rfl]
    simpa only [Finsupp.nsmul_apply] using h P hE
  · intro h P hP
    obtain ⟨E,he,_⟩ := a.primeOver hx P
    have h' := h E (show a.f E.val ∈ V from he.symm ▸ hP)
    rw [a.ord_pull hx ht E P he,Finsupp.nsmul_apply,hg P E he] at h'
    simpa only [Finsupp.nsmul_apply] using h'

theorem modelGeneration [IsAlgClosed k] (hx : IsNormal X.S)
    (D : Divisor X) (hd : IntegralDiv D)
    (a : Modification T X) (G : Divisor T) (ht : IsNormal T.S) (ha : Small a)
    (hg : PushesTo a G D) (h : Ample a.f G) :
    ∃ m : ℕ, 0 < m ∧ FinitelyGeneratedOver (X := X) (U := X) (𝟙 X.S) (m • D) := by
  have hrat : RationalDiv G := by
    intro E
    let P : Prime X := ⟨_,ha E⟩
    obtain ⟨i,hi⟩ := hd P
    exact ⟨i,by rw [hg P E rfl,hi]; simp⟩
  obtain ⟨m,hm,hA⟩ := Session5.ampleMultiple hrat h
  have hfg := semiampleAlgebra a.projective ht _ (Directed.ample_multiple ht _ hA)
  let φ : BirationalContraction (X := X) (U := X) (𝟙 X.S) :=
    ⟨T,ht,a.f,a.projective,T,ht,a,Modification.identity T,by simp [Modification.identity],
      fun E _ => ha E⟩
  refine ⟨m,hm,Residues.transport φ (m • G) ?_ hfg⟩
  intro V
  let e := Polynomial.mapEquiv a.pull
  change e '' SectionAlgebra (X := X) (U := X) (𝟙 X.S) (m • D) V =
    SectionAlgebra a.f (m • G) V
  ext q
  obtain ⟨p,rfl⟩ := e.surjective q
  simp only [Set.mem_image,e.injective.eq_iff,exists_eq_right]
  change (∀ n, IsSection (m • D) V n (p.coeff n)) ↔
    ∀ n, IsSection (m • G) (a.f ⁻¹ᵁ V) n ((Polynomial.map a.pull.toRingHom p).coeff n)
  simp only [Polynomial.coeff_map]
  exact forall_congr' fun n => smallSections a hx ht ha hg V m n (p.coeff n)

end BCHM.Session3
end
