module

public import BCHM.Session2.ChartMarking
import BCHM.Session3.Crossings
public import BCHM.Session3.GStepsSupport
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Resolve simultaneously over the original affine base. The prescribed
model is one of the markings. The exceptional polarization is thus ample
over the correct base after negation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Refinement
open Resolution
variable {k : Type u} [Field k] {X Y : Variety k} {r : ℕ}

def clearOpen (D : Divisor X) : X.S.Opens := ⟨_,(Graphs.support_closed D).isOpen_compl⟩

theorem principalPull (a : Modification Y X) {D : Divisor X} {f : X.F}
    (hf : Principal D f) : ∃ B : Divisor Y, Principal B (a.pull f) ∧ PullsTo a D B := by
  obtain ⟨B,hB,_⟩ := principalExists _ ((map_ne_zero a.pull).mpr hf.1)
  have he : EquationOn D ⊤ f := ⟨hf.1,fun P _ => hf.2 P⟩
  exact ⟨B,hB,fun E => by rw [hB.2];exact he.pullCoeff a E trivial⟩

theorem resolve [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) {D : Divisor X} {f : X.F} (hf : Principal D f) (hd : 0 ≤ D)
    (hreg : ∀ x ∈ clearOpen D, IsRegularLocalRing (X.S.presheaf.stalk x))
    (u : Modification Y X) (hi : IsIso (u.f ∣_ clearOpen D))
    (I : Fin r → X.S.IdealSheafData) (hoff : ∀ i, ∀ x ∈ clearOpen D, x ∉ (I i).support) :
    ∃ (Z : Variety k) (a : Modification Z X) (h : Modification Z Y) (B E : Divisor Z),
      IsNormal Z.S ∧ IsIso (a.f ∣_ clearOpen D) ∧ h.f ≫ u.f = a.f ∧
      (∀ i, Stacks.Divisors.IsEffectiveCartierDivisor ((I i).comap a.f)) ∧
      PullsTo a D B ∧ Cartier B ∧ 0 ≤ B ∧ (∀ z, SNCAt B z) ∧
      support B = a.f ⁻¹' support D ∧ QCartier E ∧ 0 ≤ E ∧ E ≤ B ∧
      E.support = B.support ∧ Ample a.f (-E) := by
  let V := clearOpen D
  have hgen : genericPoint X.S ∈ V := Session3.genericOutside D
  let C : Closeds X.S := ⟨_,Graphs.support_closed D⟩
  have hn : C ≠ ⊤ := fun e => hgen (show genericPoint X.S ∈ C by rw [e]; trivial)
  have hsub : ∀ J ∈ Finset.univ.image I, J.support ≤ C := by
    intro J hJ
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hJ
    exact fun x h => by_contra fun hv => hoff i x hv h
  let M : Markings X := ⟨{C},fun Z hZ => (Finset.mem_singleton.mp hZ).symm ▸ hn,
    Finset.univ.image I,fun J hJ e => hn (top_unique (e ▸ hsub J hJ)),
    {⟨Y,u⟩},∅,by simp⟩
  have hM : M.closedUnion = C := by
    change Finset.sup {C} id ⊔ (Finset.univ.image I).sup (fun J => J.support) = C
    rw [Finset.sup_singleton,id_eq,sup_eq_left]
    exact Finset.sup_le hsub
  have hgood : M.GoodOn V := by
    refine ⟨fun x h => strictAway (by rw [hM];exact h) (hreg x h),?_,?_,by simp [M]⟩
    · intro J hJ x hx'
      exact offIdeal J x fun hxJ => hx' (hsub J hJ hxJ)
    · intro Z hZ
      obtain rfl := Finset.mem_singleton.mp hZ
      exact hi
  have : Fact p.Prime := ⟨hp⟩
  have hfin : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  obtain ⟨Z,a,ha,hz,hdom,_,hideal,⟨T,hT,_,hstrict⟩,G,hc,hg,ham,hexc⟩ :=
    simultaneousResolution hfin hx M V hgood
  obtain ⟨g,hg'⟩ := hdom ⟨Y,u⟩ (Finset.mem_singleton_self _)
  obtain ⟨h,rfl⟩ := factor a u g hg'
  obtain ⟨B,hB,hpull⟩ := principalPull a hf
  have hbc : Cartier B := fun _ => ⟨⊤,_,trivial,hB.1,fun P _ => hB.2 P⟩
  have hb : 0 ≤ B := fun E => (hpull E).nonneg hx hd
  have hdc : Cartier D := fun _ => ⟨⊤,_,trivial,hf.1,fun P _ => hf.2 P⟩
  have hs := Graphs.pull_support_eq hx hz ⟨1,one_pos,by rwa [one_smul]⟩ hd hpull
  have hBsub : support B ⊆ T := by rw [hs];rw [hM] at hT;exact hT
  have hsub' : G.support ⊆ B.support := by
    intro P hp'
    have hmem : a.f P.val ∈ support D := by
      by_contra hV
      exact (hexc P).mp (Finsupp.mem_support_iff.mp hp')
        ((localHeight ha _ hV).trans P.property)
    have hm : P.val ∈ support B := by rw [hs]; exact hmem
    obtain ⟨Q,hQ,hPQ⟩ := Set.mem_iUnion₂.mp hm
    have hq : P = Q := by
      apply Subtype.ext
      by_contra hne
      have hle : P.val ≤ Q.val := specializes_iff_mem_closure.mpr hPQ
      have hc' := Order.coheight_add_one_le (lt_iff_le_not_ge.mpr ⟨hle,fun e => hne
        ((Scheme.le_iff_specializes.mp e).antisymm (Scheme.le_iff_specializes.mp hle)).eq⟩)
      rw [P.property,Q.property] at hc'
      norm_num at hc'
    exact hq.symm ▸ hQ
  obtain ⟨E,hE,h0,hle,hse,hamp⟩ := polarFull a hz hB hb hc hg ham hsub'
  refine ⟨Z,a,h,B,E,hz,ha,hg',?_,hpull,hbc,hb,fun z =>
    Session3.sncAtOfStrictAt finiteOrderSupport hz T B hBsub z (hstrict z),
    hs,hE,h0,hle,hse,hamp⟩
  intro i
  apply Stacks.Divisors.isEffectiveCartierDivisor_of_forall_exists_affineOpen
  intro z
  obtain ⟨U,hu,t,ht,he⟩ := hideal (I i) (Finset.mem_image_of_mem I (Finset.mem_univ _)) z
  exact ⟨_,U.property,hu,t,isRegular_iff_mem_nonZeroDivisors.mpr ht,he⟩

end BCHM.Comparison.Refinement
end
