module

public import BCHM.Adjunction
public import BCHM.Session2.RestrictedOrders
import BCHM.Session2.AdjunctionBaseChange
import BCHM.Session2.AdjunctionRestriction
import BCHM.Session2.AdjunctionRelation
import BCHM.Session2.Coefficients
import BCHM.Session1.Linear

/-! Pullback of a properly restricted divisor on a commutative square
of strict transforms, in the prescribed rational frames. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Ambient
variable {k : Type u} [Field k] {X Y S T : Variety k} {L : Prime X} {r : ℕ}

theorem pullSum (g : Modification Y X) (c : Fin r → ℝ) (A : Fin r → Divisor X)
    (B : Fin r → Divisor Y) (h : ∀ i, PullsTo g (A i) (B i)) (s : Finset (Fin r)) :
    PullsTo g (∑ i ∈ s, c i • A i) (∑ i ∈ s, c i • B i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact fun P => ⟨⊤,0,Fin.elim0,Fin.elim0,trivial,fun i => Fin.elim0 i,
      fun _ _ => by simp,by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm,add_comm (c i • B i)]
    exact pullbackLinear g _ _ _ _ ih (h i) (c i)

theorem pullEquation (g : Modification Y X) (hx : IsNormal X.S)
    {A : Divisor X} {B : Divisor Y} {f : X.F} {y : Y.S}
    (h : PullsTo g A B) (he : LocalEquation A (g.f y) f) :
    LocalEquation B y (g.pull f) := by
  obtain ⟨V,hv,hf,h'⟩ := he
  refine ⟨g.f ⁻¹ᵁ V,hv,(map_ne_zero _).mpr hf,fun Q hQ => ?_⟩
  exact (h Q).unique ((show EquationOn A V f from ⟨hf,h'⟩).pullCoeff g Q hQ) hx

theorem properPull (ν : Normalization L S) (g : Modification Y X) (a : Modification T S)
    {i : T.S ⟶ Y.S} (he : i ≫ g.f = a.f ≫ ν.ι)
    (hx : IsNormal X.S) {D : Divisor X} {G : Divisor S}
    {D' : Divisor Y} {G' : Divisor T} (hD : ProperRestriction ν.ι D G)
    (hz : D L = 0) (hd : RCartier D) (hp : PullsTo g D D') (hq : PullsTo a G G') :
    ProperRestriction i D' G' := by
  obtain ⟨r,c,A,H,hA,ha,hH⟩ := Adjunction.properFrames hx ν.generic D hd hz
  have hh : G = ∑ j, c j • H j := by
    refine Adjunction.properUnique hx hD ⟨r,c,A,hA,ha,fun Q => ?_⟩
    choose t s ht hs hu using hH Q.val
    choose V hv heq using hu
    refine ⟨t,s,fun j => ⟨ht j,hs j,(heq j).1⟩,?_⟩
    rw [Finset.sum_apply']
    exact Finset.sum_congr rfl fun j _ => by
      rw [Finsupp.smul_apply,smul_eq_mul,(heq j).2 Q (hv j)]
  have hc (j) : Cartier (H j) := by
    intro x
    obtain ⟨_,s,_,_,U,hx,hs,h⟩ := hH x j
    exact ⟨U,s,hx,hs,h⟩
  choose B hb hB using fun j => (hA j).pull hx g
  choose F hf hF using fun j => (hc j).pull ν.normal a
  have hd' : D' = ∑ j, c j • B j := by
    rw [ha] at hp
    exact Finsupp.ext fun P => (hp P).unique (pullSum g c A B hb _ P) hx
  have hg' : G' = ∑ j, c j • F j := by
    rw [hh] at hq
    exact Finsupp.ext fun P => (hq P).unique (pullSum a c H F hf _ P) ν.normal
  refine ⟨r,c,B,hB,hd',fun Q => ?_⟩
  choose u v hu hv hv' using hH (a.f Q.val)
  have eq : g.f (i Q.val) = ν.ι (a.f Q.val) :=
    congrArg (fun q : T.S ⟶ X.S => q Q.val) he
  have h1 (j) := pullEquation g hx (y := i Q.val) (hb j)
    (show LocalEquation (A j) (g.f (i Q.val)) (u j) by rw [eq];exact hu j)
  have h2 (j) := pullEquation a ν.normal (y := Q.val) (hf j) (hv' j)
  choose V hw hw' using h2
  refine ⟨g.pull ∘ u,a.pull ∘ v,fun j =>
    ⟨h1 j,Adjunction.restrictionSquare a g he (hv j),(hw' j).1⟩,?_⟩
  rw [hg',Finset.sum_apply']
  exact Finset.sum_congr rfl fun j _ => by
    rw [Finsupp.smul_apply,smul_eq_mul,(hw' j).2 Q (hw j)]
    rfl

theorem restrictOff (ν : Normalization L S) (hx : IsNormal X.S) (Q : Prime S)
    {D : Divisor X} {G : Divisor S} (hr : Restriction ν.ι D G)
    (h : ν.ι Q.val ∉ support D) : G Q = 0 := by
  obtain ⟨m,hm,_,_,he⟩ := hr
  obtain ⟨t,s,⟨V,hv,ht,he⟩,hs,hs',ho⟩ := he Q
  have hz := Adjunction.relationOrder (f := ν.ι) hx (fun _ : Fin 1 => 1) Q
    (fun _ => t) (fun _ => s) (fun _ => ⟨ht,hs,hs'⟩) (by
      intro P hp
      have hP : D P = 0 := Finsupp.notMem_support_iff.mp fun hP =>
        h (Set.mem_iUnion₂.mpr ⟨P,hP,specializes_iff_mem_closure.mp hp⟩)
      simpa [hP] using (he P (hp.mem_open V.isOpen hv)).symm)
  simp only [Fin.sum_univ_one,one_mul] at hz
  exact (mul_eq_zero.mp (ho.trans hz)).resolve_left (Nat.cast_pos.mpr hm).ne'

end BCHM.Comparison.Ambient
end
