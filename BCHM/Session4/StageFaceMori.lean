module

public import BCHM.Session4.NormalDescent

public import BCHM.BasePointFreeStages
public import BCHM.Session4.QuotientTwist
public import BCHM.Session4.PullLine
import BCHM.Session4.LocalSemi
import BCHM.Session4.Generation
import BCHM.Session4.StageLineCompare

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
open Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {U Z : Variety k}

set_option backward.isDefEq.respectTransparency false in
private theorem semiPullOnComposite {S W B : Scheme.{u}} {f : W ⟶ S} {q : S ⟶ B}
    {L : Line S} (h : SemiPull q L (𝟙 S)) :
    SemiPull (f ≫ q) (L.pull f) (𝟙 W) := by
  obtain ⟨m,hm,h⟩ := h
  refine ⟨m,hm,fun V => ?_⟩
  rw [Category.id_comp,generatesPull,Category.id_comp]
  have hV : Generates L (𝟙 S) m (q ⁻¹ᵁ V.1) := by
    simpa only [Category.id_comp] using h V
  let O := (f ≫ q) ⁻¹ᵁ V.1
  have hgen : Generates L (O.ι ≫ f) m ⊤ := by
    have h' := hV.pullTopOfRange (O.ι ≫ f) (fun x => x.property)
    simpa only [Category.comp_id] using h'
  exact Generates.ofOpen O.ι O.range_ι hgen

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
theorem faceMoriWithNormalDescent
    (normalDescentVariety : ∀ {T : Scheme.{u}} {Z U : Variety k}
      (q : Z.S ⟶ U.S) (i : T ⟶ Z.S), ProjectiveOver q → IsProper i →
      Function.Surjective i → IsNormal Z.S →
      ∀ P : Line Z.S, SemiPull q P i → SemiPull q P (𝟙 Z.S))
    (S : FaceModel U) (g : S.s.X.S ⟶ Z.S) (q : Z.S ⟶ U.S)
    (hc : Contraction g) (hq : ProjectiveOver q) (he : g ≫ q = S.s.π)
    (P : Divisor Z) (hm : QPull g S.M P)
    (hh : g '' FloorLocus S.s.B = Set.univ) : SemiampleQ S.s.π S.M := by
  obtain ⟨_,hp,_,_,_,_,_,_,_,_,hfloor⟩ := S.valid
  have hx := hp.1.2.1.1
  obtain ⟨r,A,T,j,hr,hA,hclosed,_,hrange,hgen⟩ := hfloor
  obtain ⟨m,hm',hP⟩ := hm.exact
  obtain ⟨B,hB⟩ := lineOfCartier hc.2.1 hP.1
  have hB' : Presents (B.pull g) (m • S.M) := hB.pull hc.2.1 hc.2.2.1 hP
  let i := j ≫ g
  have hcomp : i ≫ q = j ≫ S.s.π := by dsimp [i]; rw [Category.assoc,he]
  have hs : Function.Surjective i := by
    intro z
    obtain ⟨y,hy,hyz⟩ := Set.eq_univ_iff_forall.mp hh z
    obtain ⟨x,rfl⟩ := hrange.symm ▸ hy
    exact ⟨x,hyz⟩
  have hBgen : SemiPull q B i := by
    obtain ⟨n,hn,hgen⟩ := hgen
    refine ⟨r*n,Nat.mul_pos hr hn,fun V => ?_⟩
    rw [hcomp]
    exact (generatesPull B g j _ _).mp
      (generatesAcrossPresentations hx hA hB' (hgen V))
  have : IsClosedImmersion j := hclosed
  have : IsProper g := isProper_of_isProjectiveMorphism g hc.1.1
  have hi : IsProper i := by dsimp [i]; infer_instance
  have hsB := normalDescentVariety q i hq hi hs hc.2.1 B hBgen
  have hsemi := semiampleOfLine hP.2.1 hB' (semiPullOnComposite (f := g) hsB)
  obtain ⟨n,hn,hnM⟩ := hsemi
  exact ⟨n*m,Nat.mul_pos hn hm',by rw [mul_smul,← he]; exact hnM⟩

-- @supports bpf:face
-- @proof bpf:faceMori | 9606 | hard
/-- At a Mori endpoint the effective remainder has a horizontal component.
The weight descends to the normal Mori base and its semiampleness follows
from that on the floor. -/
theorem faceMori [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (S : FaceModel U) (g : S.s.X.S ⟶ Z.S) (q : Z.S ⟶ U.S)
    (hc : Contraction g) (hq : ProjectiveOver q) (h : g ≫ q = S.s.π)
    (hr : RankOne g) (hd : topologicalKrullDim Z.S < topologicalKrullDim S.s.X.S)
    (hneg : Ample g (-S.s.D)) (P : Divisor Z) (hp' : QCartier P)
    (hm : QPull g S.M P) : g '' FloorLocus S.s.B = Set.univ ∧ SemiampleQ S.s.π S.M := by
  have hh := faceMoriFloor S g q hc h hd hneg P hm
  exact ⟨hh,faceMoriWithNormalDescent normalDescentVariety S g q hc hq h P hm hh⟩

end BCHM.BPF
end
