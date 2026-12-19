module

public import BCHM.Session4.StagePatchSection
public import BCHM.Session4.ConnectedFinite
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {X Y S T : Scheme.{u}}
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def Line.Extendible (P : Line X) : Prop :=
  ∀ {T : Scheme.{u}} (i : T ⟶ X) [IsClosedImmersion i] {n : ℕ}, 0 < n →
    ∀ t : PatchSection P i n, ∃ (r : ℕ) (s : PatchSection P (𝟙 X) (n*r)),
      0 < r ∧ s.pull i (Category.comp_id i) = t.power r

namespace PatchSection

private theorem zeroOutside (U V : T.Opens) (hV : IsClosed (V : Set T))
    (s : Γ(T,U ⊓ V)) :
    ∃ t : Γ(T,U), (∀ (x : T) (h : x ∈ U ⊓ V), T.presheaf.germ U x h.1 t =
        T.presheaf.germ _ x h s) ∧
      ∀ (x : T) (h : x ∈ U), x ∉ V → T.presheaf.germ U x h t = 0 := by
  let W : Bool → T.Opens
    | false => U ⊓ V
    | true => U ⊓ ⟨(V : Set T)ᶜ,hV.isOpen_compl⟩
  let f : ∀ b, Γ(T,W b)
    | false => s
    | true => 0
  have hw (b) : W b ≤ U := by cases b <;> exact inf_le_left
  have hc : U ≤ iSup W := by
    intro x hx
    by_cases h : x ∈ V
    · exact Opens.mem_iSup.mpr ⟨false,hx,h⟩
    exact Opens.mem_iSup.mpr ⟨true,hx,h⟩
  have hf : TopCat.Presheaf.IsCompatible T.presheaf W f := by
    intro a b
    by_cases e : a = b
    · subst b
      rfl
    apply TopCat.Presheaf.section_ext T.sheaf
    intro x hx
    cases a <;> cases b
    · exact (e rfl).elim
    · exact (hx.2.2 hx.1.2).elim
    · exact (hx.1.2 hx.2.2).elim
    · exact (e rfl).elim
  obtain ⟨t,ht,_⟩ := T.sheaf.existsUnique_gluing' W U (fun b => homOfLE (hw b)) hc f hf
  have he (b) (x : T) (h : x ∈ W b) :
      T.presheaf.germ U x (hw b h) t = T.presheaf.germ _ x h (f b) := by
    have hres : T.presheaf.map (homOfLE (hw b)).op t = f b := ht b
    rw [← hres,TopCat.Presheaf.germ_res_apply]
  exact ⟨t,he false,fun x hx h => (he true x ⟨hx,h⟩).trans (map_zero _)⟩

private theorem adjoinPoint (Q : Line Y) (F : Set Y) (hF : IsClosed F) (y : Y)
    (hy : IsClosed ({y} : Set Y)) (hny : y ∉ F)
    (f : T ⟶ Y) (hf : Set.range f = F ∪ {y}) :
    ∃ t : PatchSection Q f 1,
      (∀ x, f x = y → t.NonzeroAt x) ∧
      ∀ x, f x ∈ F → ∀ j hj, t.value j x hj = 0 := by
  obtain ⟨i,hi⟩ := BranchComparison.chart Q y
  let V : T.Opens := ⟨f ⁻¹' Fᶜ,hF.isOpen_compl.preimage f.continuous⟩
  have hv (x : T) : x ∈ V ↔ f x = y := by
    constructor
    · intro h
      have hm : f x ∈ F ∪ {y} := hf ▸ Set.mem_range_self x
      exact hm.resolve_left h
    · intro h
      exact fun hc : f x ∈ F => hny (h ▸ hc)
  have hv' : IsClosed (V : Set T) := by
    have e : (V : Set T) = f ⁻¹' {y} := Set.ext hv
    rw [e]
    exact hy.preimage f.continuous
  let W (j) := Q.window f j ⊓ V
  have hle (j) : W j ≤ f ⁻¹ᵁ (Q.V j ⊓ Q.V i) := by
    intro x hx
    exact ⟨hx.1.2,(hv x).mp hx.2 |>.symm ▸ hi⟩
  let c (j) := f.appLE _ _ (hle j) (Q.u j i).val
  choose t ht hzero using fun j => zeroOutside _ V hv' (c j)
  have he (j) (x : T) (hj : f x ∈ Q.V j) (hx : x ∈ V) :
      T.presheaf.germ (Q.window f j) x ⟨trivial,hj⟩ (t j) =
      f.stalkMap x (Y.presheaf.germ (Q.V j ⊓ Q.V i) (f x)
        (hle j ⟨⟨trivial,hj⟩,hx⟩) (Q.u j i).val) := by
    rw [ht j x ⟨⟨trivial,hj⟩,hx⟩]
    unfold c Scheme.Hom.appLE
    erw [CommRingCat.comp_apply,TopCat.Presheaf.germ_res_apply,
      Scheme.Hom.germ_stalkMap_apply]
    rfl
  refine ⟨⟨t,?_⟩,?_,?_⟩
  · intro j l x hj hl
    by_cases hx : x ∈ V
    · rw [he j x hj hx,he l x hl hx,pow_one,← map_mul]
      exact congrArg (f.stalkMap x) (Q.cocycle j l (f x) ⟨hj,hl⟩ i
        (hle l ⟨⟨trivial,hl⟩,hx⟩).2).symm
    rw [hzero j x _ hx,hzero l x _ hx,mul_zero]
  · intro x hx
    have hx' := (hv x).mpr hx
    have hxi : f x ∈ Q.V i := hx.symm ▸ hi
    refine ⟨i,hxi,?_⟩
    unfold value
    dsimp only
    rw [he i x hxi hx']
    exact ((Q.u i i).isUnit.map (Y.presheaf.germ _ _ _).hom).map (f.stalkMap x).hom
  · intro x hx j hj
    exact hzero j x ⟨trivial,hj⟩ (fun h => h hx)

theorem separate (Q : Line Y) (hQ : Q.Extendible)
    (d : T ⟶ Y) [IsProper d] [IsReduced T]
    (y : Y) (hy : IsClosed ({y} : Set Y)) (hny : y ∉ Set.range d) :
    ∃ (r : ℕ) (s : PatchSection Q (𝟙 Y) (1*r)), 0 < r ∧ s.NonzeroAt y ∧
      s.pull d (Category.comp_id d) = zero Q d (1*r) := by
  have hF := d.isClosedMap.isClosed_range
  let V : Closeds Y := ⟨Set.range d ∪ {y},hF.union hy⟩
  let I := Scheme.IdealSheafData.vanishingIdeal V
  let f := I.subschemeι
  have hf : Set.range f = Set.range d ∪ {y} :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal V
  obtain ⟨t,ht,hz⟩ := adjoinPoint Q _ hF y hy hny f hf
  obtain ⟨r,s,hr,hs⟩ := hQ f one_pos t
  obtain ⟨z,hz'⟩ : y ∈ Set.range f := hf.symm ▸ Or.inr rfl
  refine ⟨r,s,hr,?_,?_⟩
  · rw [← hz',← nonzero_pull s f (Category.comp_id f),hs]
    exact (ht z hz').power r
  obtain ⟨a,ha⟩ := liftReduced f d (by rw [hf]; exact Set.subset_union_left)
  have he := congrArg (fun u : PatchSection Q f (1*r) => u.pull a ha) hs
  rw [pull_comp,pull_eq s _ (Category.comp_id d) ha] at he
  rw [he]
  apply ext
  intro j x hj
  rw [value_pull,value_zero,value_power,hz _ (by
    rw [← Scheme.Hom.comp_apply,ha]; exact Set.mem_range_self _),zero_pow hr.ne',map_zero]

end PatchSection
end BCHM.BPF
end
