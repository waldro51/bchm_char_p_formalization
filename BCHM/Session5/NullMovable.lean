module

public import BCHM.Session5.NullTwist
public import BCHM.Session5.DesFibreLimit
public import BCHM.Session5.DesFreePull
import BCHM.Session2.DilutionRegular
import BCHM.Session1.BoundedAmple
import BCHM.Session1.ProjectiveAmple
import BCHM.Session4.DirAmple
import Mathlib.Tactic.Abel

/-! An ample perturbation of the trace of an absolutely nef system on
a regular model is a nonnegative sum of systems without fixed primes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
open Session1 Dimension.CurveTheory
variable {k : Type u} [Field k] {X Y Z W U : Variety k}

def MovingSum (D : Divisor W) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℝ) (A : Fin n → Divisor W),
    (∀ i, 0 ≤ c i ∧ Cartier (A i) ∧ ∀ P : Prime W,
      ∃ s, IsSection (A i) ⊤ 1 s ∧ GeneratesAt (A i) 1 s P.val) ∧
    D = ∑ i, c i • A i

theorem MovingSum.add {D E : Divisor W} (hd : MovingSum D) (he : MovingSum E) :
    MovingSum (D+E) := by
  obtain ⟨n,c,A,hA,rfl⟩ := hd
  obtain ⟨m,d,B,hB,rfl⟩ := he
  refine ⟨n+m,Fin.append c d,Fin.append A B,?_,?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [hA,hB]
  simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right]

private theorem generatedGlobal {π : X.S ⟶ U.S} (hi : IsIso U.toSpec)
    {D : Divisor X} (h : Generated π D) (x : X.S) :
    ∃ s, IsSection D ⊤ 1 s ∧ GeneratesAt D 1 s x := by
  obtain ⟨V,hv,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (π x))
  have he : π ⁻¹ᵁ V = ⊤ := by
    refine top_unique fun y _ => ?_
    have hh : π y = π x :=
      U.toSpec.homeomorph.injective (Subsingleton.elim (α := PrimeSpectrum k) _ _)
    change π y ∈ V
    rwa [hh]
  obtain ⟨s,hs,hg⟩ := h.2 ⟨V,hv⟩ x hx
  exact ⟨s,by rwa [← he],hg⟩

private theorem movingOfAmple [IsAlgClosed k] (hx : IsNormal X.S)
    {D : Divisor X} (hd : AbsAmple D) : MovingSum D := by
  obtain ⟨U,π,hi,_,ha⟩ := hd
  obtain ⟨n,c,A,hA,he⟩ := generatedPresentation hx (Directed.semiample_of_ample hx _ ha)
  exact ⟨n,c,A,fun j => ⟨(hA j).1,(hA j).2.1,fun P =>
    generatedGlobal hi (hA j).2 P.val⟩,he⟩

private theorem generatedPush (b : Modification Y W) (hw : IsNormal W.S)
    {D : Divisor Y} {T : Divisor W} (ht : PushesTo b D T)
    (h : Generated (absoluteMap Y) D) (P : Prime W) :
    ∃ s, IsSection T ⊤ 1 s ∧ GeneratesAt T 1 s P.val := by
  obtain ⟨Q,hQ⟩ := liftPrime b hw P
  obtain ⟨s,hs,hs0,O,ho,hg⟩ :=
    generatedGlobal (inferInstanceAs (IsIso (𝟙 _))) h Q.val
  let t := b.pull.symm s
  have ht0 : t ≠ 0 := (map_ne_zero b.pull.symm).mpr hs0
  have he (E : Prime Y) (F : Prime W) (hE : b.f E.val = F.val) :
      (ord F t : ℝ) + T F = (ord E s : ℝ) + D E := by
    have h' := Resolution.ord_pull b hw E.val (by rw [hE,F.property]) t
    rw [hE,show b.pull t = s from b.pull.apply_symm_apply s] at h'
    rw [← ht F E hE,ord,ord,h']
  refine ⟨t,(unroundedSectionTest _ _ _ _ ht0).mpr ?_,Bounded.generatesAtPrime ht0 ?_⟩
  · intro F _
    obtain ⟨E,hE⟩ := liftPrime b hw F
    have hp := (unroundedSectionTest _ _ _ _ hs0).mp hs E trivial
    simpa only [Nat.cast_one,one_mul,he E F hE] using hp
  simpa only [Nat.cast_one,one_mul,he Q P hQ] using hg Q ho

private theorem movingOfTraceAmple [IsAlgClosed k] (b : Modification Y W) (c : Modification Y Z)
    (hw : Regular W) (hy : IsNormal Y.S) (hz : IsNormal Z.S)
    {D : Divisor Z} {L : Divisor Y} {T : Divisor W}
    (hd : Ample (absoluteMap Z) D) (hl : PullsTo c D L) (ht : PushesTo b L T) :
    MovingSum T := by
  have hn := normalOfRegular hw
  obtain ⟨n,r,A,hA,he⟩ := generatedPresentation hz (Directed.semiample_of_ample hz _ hd)
  choose G B hG hB hc using fun i => GeneralFibre.trace b c hw hy hz (hA i).2.1
  refine ⟨n,r,B,fun i => ⟨(hA i).1,hc i,generatedPush b hn (hB i) ?_⟩,?_⟩
  · have hg := generatedPull c hz hy (hA i).2 (hG i)
    have e : c.f ≫ absoluteMap Z = absoluteMap Y := c.projective.2
    rwa [e] at hg
  have hL : L = ∑ i, r i • G i := by
    apply equalPulls hz hy (ampleReal hd) hl
    rw [he]
    exact pullsSum c hG r Finset.univ
  rw [hL] at ht
  ext P
  obtain ⟨E,hE⟩ := liftPrime b hn P
  rw [← ht P E hE,Finsupp.finsetSum_apply,Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => by simp only [Finsupp.smul_apply,hB i P E hE]

theorem movingOfTraceNef [IsAlgClosed k] (b : Modification Y W) (c : Modification Y Z)
    (hw : Regular W) (hy : IsNormal Y.S) (hz : IsNormal Z.S) (hp : IsHProjective Z.toSpec)
    {D : Divisor Z} {L : Divisor Y} {T : Divisor W}
    (hd : Nef (absoluteMap Z) D) (hl : PullsTo c D L) (ht : PushesTo b L T)
    {A : Divisor W} (ha : AbsAmple A) : MovingSum (T+A) := by
  have hn := normalOfRegular hw
  obtain ⟨H,hH,_⟩ := effectiveAmple hz (absoluteProjective hp)
  obtain ⟨J,B,hJ,hB,hc⟩ := GeneralFibre.trace b c hw hy hz hH.1
  obtain ⟨U,π,hi,hπ,hA⟩ := ha
  obtain ⟨δ,hδ,ho⟩ := ampleOpen π hπ hn A B hA (realCartier hc)
  let t := δ / 2
  have hpos : 0 < t := half_pos hδ
  have hsm : |-t| < δ := by rw [abs_neg,abs_of_pos hpos]; exact half_lt_self hδ
  have hm := movingOfAmple hn (D := A + (-t) • B) ⟨U,π,hi,hπ,ho _ hsm⟩
  have h : PushesTo b (L+t • J) (T+t • B) := fun P E hE => by
    simp only [Finsupp.add_apply,Finsupp.smul_apply,ht P E hE,hB P E hE]
  have h' := movingOfTraceAmple b c hw hy hz (hd.2 H (ampleOfCartier hH) t hpos)
    (pullbackLinear c _ _ _ _ hl hJ t) h
  have hh := h'.add hm
  rwa [neg_smul,show T+t • B + (A + -(t • B)) = T+A by abel] at hh

end BCHM.NV
end
