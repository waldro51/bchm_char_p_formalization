module

public import BCHM.Session4.FibreAffine
public import BCHM.Session4.ConnectedFinite
public import BCHM.Session4.StageLineRestriction
public import BCHM.Numerical
import BCHM.Session1.PrincipalDegree
import BCHM.Session1.Linear
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! A line bundle semiample on the fibres has nonnegative degree on
vertical curves. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
open Session1
variable {k : Type u} [Field k] {X Y : Variety k} {D : Divisor X}
  {L : Line X.S} {π : X.S ⟶ Y.S}

theorem Fibrewise.curve [IsAffine Y.S] (hp : ProjectiveOver π) (h : ∀ y, Fibrewise π L y)
    (C : Curve X) (hv : C.Vertical π) :
    ∃ n : ℕ, 0 < n ∧ Generates L C.f n ⊤ := by
  let y := π (C.f (genericPoint C.T.S))
  have hf : IsProjectiveMorphism (C.f ≫ π) := IsProjectiveMorphism.of_comp _ Y.toSpec
    (by rw [Category.assoc,hp.2,C.overK]; exact C.proper)
  have := isProper_of_isProjectiveMorphism _ hf
  have hy : IsClosed ({y} : Set Y.S) := by
    rw [show ({y} : Set Y.S) = Set.range (C.f ≫ π) by
      ext z
      exact ⟨fun he => ⟨genericPoint C.T.S,(Set.mem_singleton_iff.mp he).symm⟩,
        by rintro ⟨w,rfl⟩; exact hv w _⟩]
    exact (C.f ≫ π).isClosedMap.isClosed_range
  have : IsClosedImmersion (π.fiberι y) := IsClosedImmersion.of_isPreimmersion _ (by
    rw [π.range_fiberι]
    exact hy.preimage π.continuous)
  obtain ⟨g,he⟩ := liftReduced (π.fiberι y) C.f (by
    rw [π.range_fiberι]
    rintro _ ⟨x,rfl⟩
    exact hv x _)
  obtain ⟨n,hn,hg⟩ := h y
  exact ⟨n,hn,he ▸ hg.pullTop g⟩

theorem nonnegTotalOfSection [IsAlgClosed k] (C : Curve X)
    {G : Divisor C.T} {n : ℕ} (hn : 0 < n) (t : C.T.F) (ht : t ≠ 0)
    (hs : IsSection (n • G) ⊤ 1 t) : 0 ≤ total C.T G := by
  obtain ⟨J,hJ,_⟩ := principalExists t ht
  have hp : 0 ≤ J + n • G := by
    intro P
    have hr := (hs.resolve_left ht) P trivial
    have hc := Int.floor_le ((1 : ℕ) * (n • G) P : ℝ)
    rw [Finsupp.zero_apply,Finsupp.add_apply,hJ.2]
    have hh : (0 : ℝ) ≤ (ord P t : ℝ) + (⌊((1 : ℕ) : ℝ) * (n • G) P⌋ : ℝ) :=
      by exact_mod_cast hr
    exact hh.trans (add_le_add_right (by simpa using hc) _)
  have hsum : 0 ≤ total C.T (J + n • G) := by
    rw [total_eq,Finsupp.sum]
    exact Finset.sum_nonneg fun P _ => hp P
  rw [map_add,degree_principal C hJ,zero_add,map_nsmul,nsmul_eq_mul] at hsum
  exact nonneg_of_mul_nonneg_right hsum (Nat.cast_pos.mpr hn)

theorem Fibrewise.nef [IsAlgClosed k] [IsAffine Y.S] (hx : IsNormal X.S) (hp : ProjectiveOver π)
    (hd : Cartier D) (hL : Presents L D) (h : ∀ y, Fibrewise π L y) : Nef π D := by
  refine (nefCurveCriterion π hp hx D (realCartier hd)).mpr ?_
  intro C hv
  obtain ⟨G,hG⟩ := restrictCartier_exists hx C.f hd
  have hr : Restricts C.f D G := ⟨1,fun _ => 1,fun _ => D,fun _ => G,fun _ => hG,
    by simp,by simp⟩
  rw [(degreeRestriction C D (realCartier hd) hx).2 G hr,← total_eq]
  obtain ⟨n,hn,hg⟩ := Fibrewise.curve hp h C hv
  have hg' : Generates (L.pull C.f) (𝟙 C.T.S) n ⊤ :=
    (generatesPull _ _ _ _ _).mpr (by simpa using hg)
  obtain ⟨t,ht,ht'⟩ := sectionOfLine (hL.restrict hx hG) hg' (genericPoint C.T.S) trivial
  exact nonnegTotalOfSection C hn t ht'.1 ht

end BCHM.BPF
end
