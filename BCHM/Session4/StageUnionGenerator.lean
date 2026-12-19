module

public import BCHM.Session4.StageLineGlue
public import BCHM.Session4.ClearLine
import Mathlib.Topology.NoetherianSpace

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Scheme.IdealSheafData
variable {X : Scheme.{u}} {n : ℕ} {L : Line X} {W : X.Opens}
variable {I J : X.IdealSheafData}

theorem uniformPullGenerators {S : Scheme.{u}} (f : S ⟶ X) (P : Line X) (O : S.Opens) (ho : IsCompact (O : Set S))
    (h : ∀ x : S, x ∈ O → ∃ m : ℕ, 0 < m ∧ P.generator f m O x) :
    ∃ m : ℕ, 0 < m ∧ Generates P f m O := by
  choose m hm hgen using fun x : O => h x x.property
  unfold Line.generator at hgen
  choose t ht hi using hgen
  choose i hi hu using hi
  let V (x : O) := S.basicOpen (t x (i x))
  obtain ⟨I,hI⟩ := ho.elim_finite_subcover (fun x => (V x : Set S)) (fun x => (V x).isOpen)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,(S.mem_basicOpen _ _ (hi ⟨x,hx⟩)).mpr (hu _)⟩)
  refine ⟨∏ x ∈ I, m x, Finset.prod_pos (fun x _ => hm x),fun y hy => ?_⟩
  obtain ⟨x,hx,hyx⟩ := Set.mem_iUnion₂.mp (hI hy)
  have hv := S.basicOpen_le (t x (i x)) hyx
  have hunit := (S.mem_basicOpen _ _ hv).mp hyx
  obtain ⟨r,hr⟩ := Finset.dvd_prod_of_mem m hx
  rw [hr]
  exact ⟨fun j => (t x j)^r,fun j l z hz hj hl => by
    rw [map_pow,ht x j l z hz hj hl,mul_pow,pow_mul,map_pow],
    i x,hv,by rw [map_pow]; exact hunit.pow _⟩

set_option backward.isDefEq.respectTransparency false in
theorem generatorOfRestriction (h : I ≤ J) {x : J.subscheme}
    (s : ∀ i, Γ(I.subscheme,I.subschemeι ⁻¹ᵁ L.ambient W i))
    (hs : L.MatchesOn I.subschemeι W n s) (i : L.I) (hx : J.subschemeι x ∈ L.ambient W i)
    (hu : IsUnit (J.subscheme.presheaf.germ _ x hx (quotientSection h _ (s i)))) :
    L.generator I.subschemeι n (I.subschemeι ⁻¹ᵁ W) (inclusion h x) := by
  have hi : I.subschemeι (inclusion h x) ∈ L.ambient W i := by
    rw [← Scheme.Hom.comp_apply,inclusion_subschemeι]
    exact hx
  refine ⟨s,hs,i,hi,?_⟩
  apply (isUnit_map_iff ((inclusion h).stalkMap x).hom _).mp
  unfold quotientSection Scheme.Hom.appLE at hu
  erw [CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply,
    ← Scheme.Hom.germ_stalkMap_apply] at hu
  exact hu

end BCHM.BPF
end
