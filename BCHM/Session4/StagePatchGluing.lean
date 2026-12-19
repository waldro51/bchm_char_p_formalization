module

public import BCHM.Session4.StagePatchSection
public import BCHM.Session4.StageLineGlue

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Frobenius
open scoped Classical
universe u
namespace BCHM.BPF
open Scheme.IdealSheafData
variable {X T : Scheme.{u}}
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace PatchSection
variable {P : Line X} {n : ℕ} {I J : X.IdealSheafData}

/-- Local coordinates on a smaller closed subscheme are the ordinary
restriction maps between ideals. -/
theorem pull_inclusion (s : PatchSection P I.subschemeι n) (h : I ≤ J) (i : P.I) :
    (s.pull (inclusion h) (inclusion_subschemeι h)).coeff i =
      quotientSection h (P.ambient ⊤ i) (s.coeff i) := rfl

theorem glue (I J : X.IdealSheafData) [IsLocallyNoetherian X] [CompactSpace X]
    {p : ℕ} [Fact p.Prime] (hp : IsInCharacteristic (I ⊔ J).subscheme p)
    (a : T ⟶ (I ⊔ J).subscheme) [QuasiCompact a] (ha : Function.Surjective a)
    (s : PatchSection P I.subschemeι n) (t : PatchSection P J.subschemeι n)
    (h : s.pull (g := a ≫ (I ⊔ J).subschemeι) (a ≫ inclusion le_sup_left) (by rw [Category.assoc,inclusion_subschemeι]) =
        t.pull (a ≫ inclusion le_sup_right) (by rw [Category.assoc,inclusion_subschemeι])) :
    ∃ (r : ℕ) (z : PatchSection P (I ⊓ J).subschemeι (n*r)), 0 < r ∧
      z.pull (inclusion inf_le_left) (inclusion_subschemeι _) = s.power r ∧
      z.pull (inclusion inf_le_right) (inclusion_subschemeι _) = t.power r := by
  have : CompactSpace (I ⊔ J).subscheme :=
    QuasiCompact.compactSpace_of_compactSpace (I ⊔ J).subschemeι
  have : IsLocallyNoetherian (I ⊔ J).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (I ⊔ J).subschemeι
  have he (i : P.I) :
      a.app _ (quotientSection (le_sup_left : I ≤ I ⊔ J) (P.ambient ⊤ i) (s.coeff i)) =
        a.app _ (quotientSection (le_sup_right : J ≤ I ⊔ J) (P.ambient ⊤ i) (t.coeff i)) := by
    apply TopCat.Presheaf.section_ext T.sheaf
    intro y hy
    have hv := congrArg (fun u : PatchSection P (a ≫ (I ⊔ J).subschemeι) n => u.value i y hy.2) h
    rw [← pull_comp s _ (inclusion_subschemeι le_sup_left) a rfl,
        ← pull_comp t _ (inclusion_subschemeι le_sup_right) a rfl,
        value_pull _ a rfl,value_pull _ a rfl] at hv
    erw [← Scheme.Hom.germ_stalkMap_apply,← Scheme.Hom.germ_stalkMap_apply]
    exact hv
  obtain ⟨e,z,hz,hs,ht⟩ := glueLineAfterPower (L := P) (n := n) (W := ⊤)
    I J hp a ha s.coeff t.coeff (fun i j y _ => s.matching i j y)
    (fun i j y _ => t.matching i j y) he
  refine ⟨p^e,⟨z,fun i j y => hz i j y trivial⟩,pow_pos (Fact.out : p.Prime).pos _,?_,?_⟩
  · apply ext
    intro i x hi
    unfold value
    rw [pull_inclusion]
    exact congrArg (I.subscheme.presheaf.germ (P.window I.subschemeι i) x ⟨trivial,hi⟩) (hs i)
  · apply ext
    intro i x hi
    unfold value
    rw [pull_inclusion]
    exact congrArg (J.subscheme.presheaf.germ (P.window J.subschemeι i) x ⟨trivial,hi⟩) (ht i)

end PatchSection
end BCHM.BPF
end
