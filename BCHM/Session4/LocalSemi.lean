module

public import BCHM.Session4.ClearLine
public import BCHM.Session4.ConnectedDescent
public import BCHM.Session4.StageLineCompare
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Topology.NoetherianSpace

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {X Y B Z : Scheme.{u}} {g : X ⟶ Z} {n : ℕ} {L : Line Z} {O : X.Opens}

theorem Generates.multiple (h : Generates L g n O) {m : ℕ} (hd : n ∣ m) :
    Generates L g m O := by
  obtain ⟨r,rfl⟩ := hd
  intro x hx
  obtain ⟨s,hs,i,hi,hu⟩ := h x hx
  exact ⟨fun j => (s j)^r,fun j l y hy hj hl => by
    rw [map_pow,hs j l y hy hj hl,mul_pow,pow_mul,map_pow],i,hi,by rw [map_pow]; exact hu.pow _⟩

theorem Generates.smaller (h : Generates L g n O) {W : X.Opens} (hw : W ≤ O) :
    Generates L g n W := by
  intro x hx
  obtain ⟨s,hs,i,hi,hu⟩ := h x (hw hx)
  let j (a : L.I) : W ⊓ g ⁻¹ᵁ L.V a ⟶ O ⊓ g ⁻¹ᵁ L.V a := homOfLE (inf_le_inf_right _ hw)
  refine ⟨fun a => X.presheaf.map (j a).op (s a),fun a b y hy ha hb => ?_,i,⟨hx,hi.2⟩,?_⟩
  · erw [TopCat.Presheaf.germ_res_apply,TopCat.Presheaf.germ_res_apply]
    exact hs a b y (hw hy) ha hb
  · erw [TopCat.Presheaf.germ_res_apply]
    exact hu

set_option backward.isDefEq.respectTransparency false in
theorem Generates.ofOpen (i : Y ⟶ X) [IsOpenImmersion i] (ho : Set.range i = (O : Set X))
    (h : Generates L (i ≫ g) n ⊤) : Generates L g n O := by
  intro x hx
  obtain ⟨y,rfl⟩ : x ∈ Set.range i := ho.symm ▸ hx
  obtain ⟨s,hs,j,hj,hu⟩ := h y trivial
  let V (l : L.I) := O ⊓ g ⁻¹ᵁ L.V l
  have hle (l : L.I) : i ⁻¹ᵁ V l ≤ L.window (i ≫ g) l := fun _ h => ⟨trivial,h.2⟩
  have hrest (l : L.I) : ∃ t : Γ(X,V l),
      i.app _ t = Y.presheaf.map (homOfLE (hle l)).op (s l) := by
    have : IsIso (i.app (V l)) := i.isIso_app _ (fun _ h => ho.ge h.1)
    exact (ConcreteCategory.bijective_of_isIso _).2 _
  choose t ht using hrest
  have hg (l : L.I) (z : Y) (hz : i z ∈ V l) :
      i.stalkMap z (X.presheaf.germ _ _ hz (t l)) =
      Y.presheaf.germ (L.window (i ≫ g) l) z ⟨trivial,hz.2⟩ (s l) := by
    erw [Scheme.Hom.germ_stalkMap_apply,ht,TopCat.Presheaf.germ_res_apply]
  refine ⟨t,?_,j,⟨hx,hj.2⟩,?_⟩
  · intro a b w hw ha hb
    obtain ⟨z,rfl⟩ : w ∈ Set.range i := ho.symm ▸ hw
    apply (ConcreteCategory.bijective_of_isIso (i.stalkMap z)).1
    have he := hs a b z trivial ha hb
    erw [Scheme.Hom.stalkMap_comp,CommRingCat.comp_apply] at he
    erw [map_mul,map_pow,hg a z ⟨hw,ha⟩,hg b z ⟨hw,hb⟩]
    exact he
  · apply (isUnit_map_iff (i.stalkMap y).hom _).mp
    change IsUnit (i.stalkMap y (X.presheaf.germ (V j) _ ⟨hx,hj.2⟩ (t j)))
    rw [hg]
    exact hu

/-- Quasicompactness gives one exponent. To test it on any other affine
base open, clear denominators in a smaller principal neighbourhood. -/
theorem semiPullOfAffinePowers [NoetherianSpace X] (π : Z ⟶ B)
    (h : ∀ A : B.affineOpens, ∃ d : ℕ, 0 < d ∧ Generates L g d ((g ≫ π) ⁻¹ᵁ A.1)) :
    SemiPull π L g := by
  have hlocal (x : X) : ∃ A : B.affineOpens, (g ≫ π) x ∈ A.1 := by
    obtain ⟨_,⟨V,hV,rfl⟩,hVx,_⟩ := B.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ ((g ≫ π) x)) isOpen_univ
    exact ⟨⟨V,hV⟩,hVx⟩
  choose A ha using hlocal
  choose d hd hg using fun x => h (A x)
  let V (x : X) := (g ≫ π) ⁻¹ᵁ (A x).1
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,ha x⟩)
  refine ⟨∏ x ∈ I, d x,Finset.prod_pos (fun x _ => hd x),fun W x hx => ?_⟩
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ x))
  obtain ⟨a,hle,hxa⟩ := W.2.exists_basicOpen_le (V := (A y).1) ⟨(g ≫ π) x,hxy⟩ hx
  have he := Scheme.preimage_basicOpen (g ≫ π) a
  have h' := ((hg y).multiple (Finset.dvd_prod_of_mem d hy)).smaller
    ((g ≫ π).preimage_mono hle)
  rw [he] at h'
  exact Line.generator.clear _ (h' x (he ▸ (show x ∈ (g ≫ π) ⁻¹ᵁ B.basicOpen a from hxa)))

/-- Proper connected descent with the compactness hypothesis on the base. -/
theorem connectedDescentCompact {k : Type u} [Field k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (b : B ⟶ Spec (CommRingCat.of k)) (hb : LocallyOfFiniteType b) (hc : CompactSpace B)
    (π : Y ⟶ B) (hπ : IsProper π) (f : X ⟶ Y) (hf : IsProper f)
    (hs : Function.Surjective f) (hconn : ConnectedOver f Set.univ)
    (L : Line Y) (h : SemiPull π L f) : SemiPull π L (𝟙 Y) := by
  have := LocallyOfFiniteType.isLocallyNoetherian b
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have : AlgebraicGeometry.IsNoetherian Y := ⟨⟩
  have : Surjective f := ⟨hs⟩
  obtain ⟨n,hn,hg⟩ := h
  refine semiPullOfAffinePowers π (fun A => ?_)
  rw [Category.id_comp]
  let V := π ⁻¹ᵁ A.1
  let j := V.ι
  let u := pullback.snd f j
  have : IsLocallyNoetherian V.toScheme := LocallyOfFiniteType.isLocallyNoetherian j
  have : CompactSpace V.toScheme := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  have hchar : (p : Γ(V,⊤)) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (j ≫ π ≫ b).appTop) (CharP.cast_eq_zero k p)
  have h' : Generates L (u ≫ j ≫ 𝟙 Y) n ⊤ := by
    rw [Category.comp_id]
    unfold u
    rw [← pullback.condition]
    refine (hg A).pullTopOfRange _ (fun x => ?_)
    change (pullback.fst f j ≫ f) x ∈ V
    rw [pullback.condition]
    exact (pullback.snd f j x).property
  have hc' : ConnectedOver u Set.univ := hconn.baseChange (IsPullback.of_hasPullback f j)
  obtain ⟨m,hm,hgen⟩ := hc'.descendPower hp hchar u.surjective hn h'
  exact ⟨m,hm,Generates.ofOpen j V.range_ι hgen⟩

end BCHM.BPF
end
end
