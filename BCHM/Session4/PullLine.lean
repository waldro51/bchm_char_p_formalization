module

public import BCHM.Session4.Lines
public import BCHM.Session5.DesDominant
public import BCHM.Session1.Restriction
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {S T R : Scheme.{u}} {k : Type u} [Field k] {X W : Variety k}

set_option backward.isDefEq.respectTransparency false in
def Line.pull (L : Line S) (g : T ⟶ S) : Line T where
  I := L.I
  V i := g ⁻¹ᵁ L.V i
  cover := by
    refine top_unique fun x _ => ?_
    obtain ⟨i,h⟩ := Opens.mem_iSup.mp (show g x ∈ iSup L.V from L.cover.symm ▸ (Opens.mem_top _))
    exact Opens.mem_iSup.mpr ⟨i,h⟩
  u i j := Units.map (g.app (L.V i ⊓ L.V j)).hom.toMonoidHom (L.u i j)
  cocycle := by
    intro i j x h l hl
    have he := congrArg (g.stalkMap x) (L.cocycle i j (g x) h l hl)
    rw [map_mul,Scheme.Hom.germ_stalkMap_apply,Scheme.Hom.germ_stalkMap_apply,
      Scheme.Hom.germ_stalkMap_apply] at he
    exact he

set_option backward.isDefEq.respectTransparency false in
theorem generatesPull (L : Line S) (g : T ⟶ S) (i : R ⟶ T) (n : ℕ) (O : R.Opens) :
    Generates (L.pull g) i n O ↔ Generates L (i ≫ g) n O := by
  constructor
  · intro h x hx
    obtain ⟨s,hs,j,hj,hu⟩ := h x hx
    refine ⟨s,fun a b y hy ha hb => ?_,j,hj,hu⟩
    erw [Scheme.Hom.stalkMap_comp,CommRingCat.comp_apply,
      Scheme.Hom.germ_stalkMap_apply g _ (i y)]
    exact hs a b y hy ha hb
  · intro h x hx
    obtain ⟨s,hs,j,hj,hu⟩ := h x hx
    refine ⟨s,fun a b y hy ha hb => ?_,j,hj,hu⟩
    have he := hs a b y hy ha hb
    erw [Scheme.Hom.stalkMap_comp,CommRingCat.comp_apply,
      Scheme.Hom.germ_stalkMap_apply g _ (i y)] at he
    exact he

set_option backward.isDefEq.respectTransparency false in
/-- The rational trivialization in a Cartier restriction changes every
local equation by the same factor. Hence it cancels in the transition units. -/
theorem Presents.pull {L : Line X.S} {D : Divisor X} {M : Divisor W}
    (h : Presents L D) (hx : IsNormal X.S) {g : W.S ⟶ X.S}
    (hs : Function.Surjective g) (hm : RestrictsCartier g D M) :
    Presents (L.pull g) M := by
  obtain ⟨f,hf,htr⟩ := h
  obtain ⟨_,_,t,s,⟨V,ht,he⟩,hs',hM⟩ := hm
  obtain ⟨φ,hφ,hcomp⟩ := NV.surjectiveFieldMap hs
  have hrat (i : L.I) : φ (f i / t) ≠ 0 := (map_ne_zero φ).mpr (div_ne_zero (hf i).1 he.1)
  refine ⟨fun i => s * φ (f i / t),fun i => ⟨mul_ne_zero hs' (hrat i),fun P hp => ?_⟩,
    fun i j hne => ?_⟩
  · obtain ⟨a,b,ha,hb,hb',hP⟩ := hM P
    have hord := Session1.order_agreement hx P ha ⟨L.V i,hp,hf i⟩ (hf i).1 hb
      ((hφ _ _).mpr rfl) (hrat i)
    unfold ord at *
    rw [hP,Scheme.ord_mul hs' hb',Scheme.ord_mul hs' (hrat i),hord]
  · have ho : Nonempty (g ⁻¹ᵁ (L.V i ⊓ L.V j)) := hne
    obtain ⟨x,hx'⟩ := Classical.choice ho
    have : Nonempty (L.V i ⊓ L.V j : X.S.Opens) := ⟨⟨g x,hx'⟩⟩
    change W.S.germToFunctionField (g ⁻¹ᵁ (L.V i ⊓ L.V j))
      (g.app _ (L.u i j).val) = s * φ (f i / t) / (s * φ (f j / t))
    rw [← W.S.algebraMap_germ_eq_germToFunctionField hx',
      ← Scheme.Hom.germ_stalkMap_apply g _ x hx',← hcomp,
      X.S.algebraMap_germ_eq_germToFunctionField (U := L.V i ⊓ L.V j) (x := g x) hx',
      htr i j]
    have ht' := (map_ne_zero φ).mpr he.1
    have hj := (map_ne_zero φ).mpr (hf j).1
    rw [map_div₀,map_div₀,map_div₀]
    field_simp

variable {B : Scheme.{u}}

theorem Generates.pullOpen {P : Line S} {g : T ⟶ S} {n : ℕ} {O : T.Opens}
    (h : Generates P g n O) (f : B ⟶ T) : Generates P (f ≫ g) n (f ⁻¹ᵁ O) := by
  intro x hx
  obtain ⟨s,hs,i,hi,hu⟩ := h (f x) hx
  refine ⟨fun j => f.app _ (s j),fun j l y hy hj hl => ?_,i,hi,?_⟩
  · have he := congrArg (f.stalkMap y) (hs j l (f y) hy hj hl)
    erw [map_mul,map_pow, Scheme.Hom.germ_stalkMap_apply f _ y,
      Scheme.Hom.germ_stalkMap_apply f _ y] at he
    erw [Scheme.Hom.stalkMap_comp,CommRingCat.comp_apply]
    exact he
  · have he := hu.map (f.stalkMap x).hom
    change IsUnit (f.stalkMap x (T.presheaf.germ _ (f x) hi (s i))) at he
    erw [Scheme.Hom.germ_stalkMap_apply] at he
    exact he

end BCHM.BPF
end
end
