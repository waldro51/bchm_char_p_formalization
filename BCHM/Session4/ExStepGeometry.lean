module

public import BCHM.Types.Directed
import BCHM.Numerical
import BCHM.Session3.Frames
import BCHM.Session4.DirMovable
import BCHM.Session1.Linear
import Mathlib.Tactic.Abel

/-! Canonical divisors, relative rank, and the identity case for birational steps. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Scaling
open Session1

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z : Variety k}

theorem canonical_down (a : Modification X Y) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) {K : Divisor X} (h : IsCanonical K) :
    ∃ L, IsCanonical L ∧ PushesTo a K L := by
  obtain ⟨M,hM⟩ := canonicalExists Y hy
  obtain ⟨R,⟨hR,hp⟩,_⟩ := canonicalLift a hy hx M hM
  obtain ⟨s,hs,hD⟩ := canonicalFrames hx K R h hR
  obtain ⟨u,rfl⟩ := a.pull.surjective s
  obtain ⟨F,hF,_⟩ := principalExists u ((map_ne_zero_iff _ a.pull.injective).mp hs)
  refine ⟨M+F,hM.changeFrame hF,fun P E hE => ?_⟩
  have he := hD E
  rw [Finsupp.sub_apply,hp P E hE,a.ord_pull hy hx E P hE] at he
  rw [Finsupp.add_apply,hF.2,← he]
  abel

theorem rank_flip {π : X.S ⟶ Z.S} (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) (hf : QFactorial X) (hr : RankOne π)
    (φ : BirationalContraction π) (hy : QFactorial φ.Y) (hs : SmallMap φ) :
    RankOne φ.ρ := by
  obtain ⟨H,hH,hne,hgen⟩ := hr
  obtain ⟨J,hJ,_⟩ := transformUnique hx φ H
  let ψ : BirationalContraction φ.ρ :=
    ⟨X,hx,π,hπ,φ.W,φ.normalW,φ.b,φ.a,φ.overBase.symm,hs⟩
  have hzero : TransformsTo φ 0 0 := fun _ _ _ _ _ => rfl
  refine ⟨J,realCartierOfFactorial hy _,fun he =>
    hne ((smallNumerical π hπ hx φ hs hf hy _ _ _ _ hJ hzero).1.mpr he),fun G _ => ?_⟩
  obtain ⟨D,hD,_⟩ := transformUnique φ.normal ψ G
  have ht : TransformsTo φ D G := fun E P Q hP hQ => (hD E Q P hQ hP).symm
  obtain ⟨t,he⟩ := hgen D (realCartierOfFactorial hf _)
  have ht' : TransformsTo φ (t • H) (t • J) := fun E P Q hP hQ => by
    rw [Finsupp.smul_apply,Finsupp.smul_apply,hJ E P Q hP hQ]
  exact ⟨t,(smallNumerical π hπ hx φ hs hf hy _ _ _ _ ht ht').1.mp he⟩

theorem ample_id (hx : IsNormal X.S) {D : Divisor X} (hd : RCartier D) :
    Ample (Modification.identity X).f D := by
  let a := Modification.identity X
  obtain ⟨H,hH⟩ := Directed.ample_exists a.projective hx
  apply (ampleConeCriterion _ a.projective hx _ hd).mpr
  intro α hα hne
  have he (C : Curve X) (hv : C.Vertical a.f) : degree C D = degree C H := by
    obtain ⟨x,y,hxy⟩ := C.nonconstant
    exact (hxy (hv x y)).elim
  rw [cone_eq hd (ampleReal hH) he hα]
  exact (ampleConeCriterion _ a.projective hx _ (ampleReal hH)).mp hH α hα hne

end BCHM.Scaling
end
end
