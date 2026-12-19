module

public import BCHM.Session4.DirAmple
public import BCHM.Session4.ExRationalLC
public import BCHM.Session1.BBSections
public import BCHM.Session4.FibreDimensions
public import BCHM.Bridge
public import BCHM.Dilution

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1 BPF Dilution
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S} {D : Divisor X}
attribute [local instance] Variety.scalars

/-- Over an affine base the global generating sections contain a
finite-dimensional generating subsystem. -/
private theorem freeOfGenerated (hx : IsNormal X.S) (hu : IsAffine U.S)
    (h : Generated π D) : ∃ M : FreeSystem X, M.D = D := by
  have cover (x : X.S) : ∃ V : X.S.Opens, ∃ s ∈ BB.sectionSpace hx D,
      x ∈ V ∧ ∀ y ∈ V, GeneratesAt D 1 s y := by
    obtain ⟨s,hs,hne,V,hx',hV⟩ := h.2 ⟨⊤,isAffineOpen_top U.S⟩ x trivial
    refine ⟨V,s,?_,hx',fun y hy => ⟨hne,V,hy,hV⟩⟩
    change IsSection D ⊤ 1 s
    simpa using hs
  choose V f hf hV hgen using cover
  have := X.compact
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X.S))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hV x⟩)
  let g (i : I) := f i.val
  let M := Submodule.span k (Set.range g)
  have hM : M ≤ BB.sectionSpace hx D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hf _
  refine ⟨⟨D,h.1,M,Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range g)),
    fun s hs => hM hs,fun x => ?_⟩,rfl⟩
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ x))
  exact ⟨g ⟨y,hy⟩,Submodule.subset_span (Set.mem_range_self _),hgen y x hxy⟩

theorem freeOfRationalAmple [IsAlgClosed k] (hx : IsNormal X.S)
    (hu : IsAffine U.S) (hπ : ProjectiveOver π) (ha : Ample π D) (hr : RationalDiv D) :
    FreeRational D := by
  have hq := rationalCartierOfReal (ampleReal ha) hr
  obtain ⟨m,hm,hg⟩ := clearSemiample hπ hx D hq (Directed.semiample_of_ample hx _ ha)
  obtain ⟨M,hM⟩ := freeOfGenerated hx hu hg
  exact ⟨m,M,hm,hM⟩

end BCHM.Session4
end
end
