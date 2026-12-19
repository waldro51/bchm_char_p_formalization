module

public import BCHM.Session4.PowerGeneration
public import BCHM.Session4.Nilpotent
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {X Y Z B : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {p n : ℕ} {L : Line Z}

set_option backward.isDefEq.respectTransparency false in
theorem Generates.restrictTop (h : Generates L g n ⊤) (U : Y.Opens) :
    Generates L g n U := by
  intro x hx
  obtain ⟨s,hs,i,hi,hu⟩ := h x trivial
  let j (a : L.I) : U ⊓ g ⁻¹ᵁ L.V a ⟶ L.window g a := homOfLE (inf_le_inf_right _ le_top)
  refine ⟨fun a => Y.presheaf.map (j a).op (s a),fun a b y hy ha hb => ?_,i,⟨hx,hi.2⟩,?_⟩
  · erw [TopCat.Presheaf.germ_res_apply,TopCat.Presheaf.germ_res_apply]
    exact hs a b y trivial ha hb
  · erw [TopCat.Presheaf.germ_res_apply]
    exact hu

theorem semiPullAffine (q : Z ⟶ B) [IsAffine B] :
    SemiPull q L g ↔ ∃ n : ℕ, 0 < n ∧ Generates L g n ⊤ := by
  constructor
  · rintro ⟨m,hm,h⟩
    exact ⟨m,hm,h ⟨⊤,isAffineOpen_top B⟩⟩
  · rintro ⟨m,hm,h⟩
    exact ⟨m,hm,fun U => h.restrictTop _⟩

/-- The nonreduced case follows by base change to the reduction, followed
by descent across that nilpotent thickening. -/
theorem ConnectedOver.descendPower [IsProper f] [IsLocallyNoetherian Y] [CompactSpace Y]
    (hp : p.Prime) (hchar : (p : Γ(Y,⊤)) = 0)
    (hsur : Function.Surjective f) (hc : ConnectedOver f Set.univ)
    (hn : 0 < n) (h : Generates L (f ≫ g) n ⊤) :
    ∃ m : ℕ, 0 < m ∧ Generates L g m ⊤ := by
  letI : Fact p.Prime := ⟨hp⟩
  have : Surjective f := ⟨hsur⟩
  let I := Scheme.IdealSheafData.vanishingIdeal (⊤ : Closeds Y)
  let i := I.subschemeι
  have hi : Function.Surjective i := Set.range_eq_univ.mp
    (Scheme.IdealSheafData.range_subschemeι_vanishingIdeal ⊤)
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian i
  have : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace i
  have : AlgebraicGeometry.IsNoetherian I.subscheme := ⟨⟩
  have hchar' : (p : Γ(I.subscheme,⊤)) = 0 := by simpa using congrArg i.appTop hchar
  have h' : Generates L (pullback.snd f i ≫ i ≫ g) n ⊤ := by
    rw [← Category.assoc,← pullback.condition,Category.assoc]
    exact h.pullTop _
  have hc' : ConnectedOver (pullback.snd f i) Set.univ :=
    hc.baseChange (IsPullback.of_hasPullback _ _)
  obtain ⟨e,he⟩ := hc'.descendGeneration hp hchar' (pullback.snd f i).surjective h'
  obtain ⟨d,hd⟩ := thickeningPullPower (p := p) hchar i hi g L _ he
  exact ⟨_,Nat.mul_pos (pow_pos hp.pos _) (Nat.mul_pos hn (pow_pos hp.pos _)),hd⟩

/-- Connected descent over a finite type affine base. Unlike the unrestricted
local finite type statement, this only requires one uniform generating power
on a quasicompact source. -/
theorem connectedDescentAffine {k : Type u} [Field k] [CharP k p] (hp : p.Prime)
    (b : B ⟶ Spec (CommRingCat.of k)) (hb : LocallyOfFiniteType b) (ha : IsAffine B)
    (π : Y ⟶ B) (hπ : IsProper π) (f : X ⟶ Y) (hf : IsProper f)
    (hs : Function.Surjective f) (hc : ConnectedOver f Set.univ)
    (L : Line Y) (h : SemiPull π L f) : SemiPull π L (𝟙 Y) := by
  have := LocallyOfFiniteType.isLocallyNoetherian b
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have hchar : (p : Γ(Y,⊤)) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (π ≫ b).appTop) (CharP.cast_eq_zero k p)
  obtain ⟨n,hn,hg⟩ := (semiPullAffine π).mp h
  rw [semiPullAffine]
  exact hc.descendPower hp hchar hs hn (by rwa [Category.comp_id])

end BCHM.BPF
end
end
