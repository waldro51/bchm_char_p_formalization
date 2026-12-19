module

public import BCHM.Session4.PowerGlue
import Mathlib.Topology.NoetherianSpace

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {p n : ℕ} {L : Line Z}

private theorem matchesPower {s : ∀ i, Γ(Y,L.window g i)} (h : L.Matches g n s) (d : ℕ) :
    L.Matches g (n*d) (fun i => (s i)^d) := by
  intro i j y hi hj
  rw [map_pow,h i j y hi hj,mul_pow,pow_mul,map_pow]

set_option backward.isDefEq.respectTransparency false in
/-- For a proper surjection with connected geometric fibres and reduced
quasicompact locally noetherian target, global generation of the pullback
of a power descends after a common Frobenius iterate. -/
theorem ConnectedOver.descendGeneration [IsProper f] [IsReduced Y] [NoetherianSpace Y]
    (hp : p.Prime) (hchar : (p : Γ(Y,⊤)) = 0)
    (hsur : Function.Surjective f) (hc : ConnectedOver f Set.univ)
    (h : Generates L (f ≫ g) n ⊤) :
    ∃ e : ℕ, Generates L g (n*p^e) ⊤ := by
  have aux (y : Y) : ∃ (e : ℕ) (s : ∀ i, Γ(Y,L.window g i)) (i : L.I),
      L.Matches g (n*p^e) s ∧ y ∈ Y.basicOpen (s i) := by
    obtain ⟨x,rfl⟩ := hsur y
    obtain ⟨s,hs,i,hi,hu⟩ := h x trivial
    have hmat : L.Matches (f ≫ g) n s := fun j l z hj hl => hs j l z trivial hj hl
    obtain ⟨e,t,ht,hm⟩ := hc.descendSection hp hchar hsur hmat
    refine ⟨e,t,i,ht,(Y.mem_basicOpen _ _ (show f x ∈ L.window g i from hi)).mpr ?_⟩
    apply (isUnit_map_iff (f.stalkMap x).hom _).mp
    change IsUnit (f.stalkMap x (Y.presheaf.germ (L.window g i) (f x) hi (t i)))
    erw [Scheme.Hom.germ_stalkMap_apply,hm,map_pow]
    exact hu.pow _
  choose e s i hmatch hgen using aux
  let V (y : Y) := Y.basicOpen (s y (i y))
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun y => (V y : Set Y))
    (fun y => (V y).isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y,hgen y⟩)
  refine ⟨I.sup e,fun x _ => ?_⟩
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ x))
  have hx : x ∈ L.window g (i y) := Y.basicOpen_le _ hxy
  have hu := (Y.mem_basicOpen _ _ hx).mp hxy
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := e) hy)
  rw [hd,pow_add,← mul_assoc]
  exact ⟨_,fun a b z _ => matchesPower (hmatch y) (p^d) a b z,
    i y,hx,by rw [map_pow]; exact hu.pow _⟩

end BCHM.BPF
end
end
