module

public import BCHM.Session4.StageBranchTransport
public import BCHM.Session4.StageSeparatePoint
public import BCHM.Session4.FaceImage
public import StacksFrontier.AlgebraicGeometry.Frobenius
import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Frobenius
open scoped Classical
universe u
namespace BCHM.BPF
variable {X Y T R : Scheme.{u}}
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace PatchSection
variable {P : Line X} {Q : Line Y} {i : R ⟶ X} {g : R ⟶ Y} {p n : ℕ}

def castDegree (s : PatchSection P i n) {m : ℕ} (e : n = m) : PatchSection P i m :=
  ⟨s.coeff,e ▸ s.matching⟩

/-- Descent to the reduced image, followed by power extension from this image. -/
theorem branchExtension [IsLocallyNoetherian Y] [CompactSpace Y]
    (hp : p.Prime) (hchar : IsInCharacteristic Y p) (hQ : Q.Extendible)
    [IsReduced T] (a : T ⟶ R) [IsClosedImmersion a] [IsProper g]
    (hc : ConnectedOver g (Set.range a)) (hn : 0 < n) (t : PatchSection Q (a ≫ g) n) :
    ∃ (r : ℕ) (u : PatchSection Q g (n*r)), 0 < r ∧ u.pull a rfl = t.power r ∧
      ∀ z y, g (a z) = g y → t.NonzeroAt z → u.NonzeroAt y := by
  let V : Closeds Y := ⟨Set.range (a ≫ g),(a ≫ g).isClosedMap.isClosed_range⟩
  let I := Scheme.IdealSheafData.vanishingIdeal V
  let j := I.subschemeι
  have hV : Set.range j = Set.range (a ≫ g) :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal V
  obtain ⟨d,hd⟩ := liftReduced j _ hV.ge
  have : IsProper (d ≫ j) := by rw [hd]; infer_instance
  have := IsProper.of_comp d j
  have hsur : Function.Surjective d := by
    intro y
    obtain ⟨x,hx⟩ := hV.le (Set.mem_range_self y)
    refine ⟨x,j.isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply,hd,hx]
  have hconn := hc.closedImage a rfl j d hd
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian j
  have : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace j
  have : AlgebraicGeometry.IsNoetherian I.subscheme := ⟨⟩
  have hc' : (p : Γ(I.subscheme,⊤)) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg j.appTop
      (cast_eq_zero_of_isInCharacteristic hchar ⊤)
  obtain ⟨r,v,hr,hv⟩ := descend hp hc' d hd hsur hconn t
  obtain ⟨e,s,he,hs⟩ := hQ j (Nat.mul_pos hn hr) v
  let u := s.pull g (Category.comp_id g)
  have hu : u.pull a rfl = (t.power r).power e := by
    have h := congrArg (fun w : PatchSection Q j (n*r*e) => w.pull d hd) hs
    rw [pull_comp,pull_power,hv] at h
    unfold u
    rw [pull_comp,pull_eq s _ _ hd.symm]
    exact h
  have hx (z : T) (y : R) (hy : g (a z) = g y) (hz : t.NonzeroAt z) : u.NonzeroAt y := by
    have h1 : (u.pull a rfl).NonzeroAt z := hu.symm ▸ (hz.power r).power e
    have h2 := (nonzero_pull u a rfl z).mp h1
    unfold u at h2 ⊢
    rw [nonzero_pull,hy] at h2
    rwa [nonzero_pull]
  refine ⟨r*e,u.castDegree (Nat.mul_assoc ..),Nat.mul_pos hr he,?_,hx⟩
  apply ext
  intro l x hl
  change (u.pull a rfl).value l x hl = _
  rw [hu,value_power,value_power,value_power,pow_mul]

end PatchSection
end BCHM.BPF
end
