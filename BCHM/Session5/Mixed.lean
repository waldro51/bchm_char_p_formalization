module

public import BCHM.Session5.MovStrict
public import BCHM.Session5.DesMixed
public import BCHM.Session5.MovNef
public import BCHM.Types.NefReduction
import BCHM.Session1.BBVeryAmple
import Mathlib.Analysis.SpecificLimits.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve
import Mathlib.Tactic.Linarith

/-! Comparison of mixed degrees for a fixed ample class and a very
ample polarization. The modification may vary at every index. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NR
open Session1 BCHM.NV
variable {k : Type u} [Field k] [IsAlgClosed k] {X W T U : Variety k} {π : X.S ⟶ U.S}

private theorem absNefPull (hw : IsNormal W.S) (ht : IsNormal T.S)
    (a : Modification T W) {A : Divisor W} {B : Divisor T}
    (ha : AbsAmple A) (hb : PullsTo a A B) : AbsNef B := by
  have hn := Increment.absNef hw ha
  obtain ⟨U,f,hu,hf,ha⟩ := ha
  have : Subsingleton U.S := U.toSpec.homeomorph.injective.subsingleton
  obtain ⟨B',hb',hc,_⟩ := pullbackExists hw ht a A hn.1
  rw [equalPulls hw ht hn.1 hb' hb] at hc
  refine ⟨hc,fun C => ?_⟩
  rcases degreeAlong a hw ht (a.f ≫ f) f (𝟙 _) (Category.comp_id _)
    hn.1 hb C (fun _ _ => Subsingleton.elim _ _) with h|⟨D,_,hD⟩
  · exact h.ge
  exact (hn.2 D).trans_eq hD.symm

private theorem mixedDecrease (hπ : ProjectiveOver π) (hu : IsIso U.toSpec)
    (hw : IsNormal W.S) (hp : IsHProjective W.toSpec) (f : W.S ⟶ X.S)
    (hk : f ≫ X.toSpec = W.toSpec) (G : Polarized π)
    {A B : Divisor W} (ha : AbsAmple A) (hb : AbsAmple B)
    {c : ℝ} (hc : 0 < c) (hab : AbsAmple (A + (-c) • B))
    {m : ℕ} (hdim : topologicalKrullDim W.S = (m+1 : ℕ))
    {d : ℝ} (h : MixedDegree G f A d) :
    ∃ e, MixedDegree G f B e ∧ 0 ≤ e ∧ e ≤ d / c^m := by
  obtain ⟨T,a,g,L,P,n,I,ht,hg,ho,hl,hp',rfl⟩ := h
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have htn : topologicalKrullDim T.S = (m+1 : ℕ) :=
    (a.birational.topologicalKrullDim_eq_of_isClosedMap a.f.isClosedMap).trans hdim
  have he : n+1 = m+1 := by exact_mod_cast I.dimension.symm.trans htn
  have he' : m = n := (Nat.succ.inj he).symm
  subst m
  have hpt : IsHProjective T.toSpec := by
    rw [← a.projective.2]
    exact IsProjectiveMorphism.comp a.projective.1 hp
  have hL : AbsNef L := by
    have hk' : (g ≫ G.b) ≫ G.Y.toSpec = T.toSpec := by
      rw [← G.projective.2,Category.assoc,← Category.assoc G.b,G.compatible,
        Category.assoc,← Category.assoc g G.a.f,hg,Category.assoc,hπ.2,hk,a.projective.2]
    have hn := Increment.absNef G.normalY
      (show AbsAmple G.L from ⟨U,G.ρ,hu,G.projective,G.ample⟩)
    have hreal : RCartier L := by
      obtain ⟨r,t,F,R,hfr,_,hr⟩ := hl
      exact ⟨r,t,R,fun i => (hfr i).2.1,hr⟩
    refine ⟨hreal,fun C => ?_⟩
    rcases restrictDegree G.normalY ht _ hk' hl C with h|⟨D,_,hD⟩
    · exact h.ge
    exact (hn.2 D).trans_eq hD.symm
  obtain ⟨R,hR,hr,_⟩ := pullbackExists hw ht a B (Increment.absReal hb)
  have hP := absNefPull hw ht a ha hp'
  have hR' := absNefPull hw ht a hb hR
  have hcR : AbsNef (c • R) := by
    refine ⟨realSmul hr c,fun C => ?_⟩
    rw [degree_smul ht C hr]
    exact mul_nonneg hc.le (hR'.2 C)
  have hdiff := absNefPull hw ht a hab (pullbackLinear a _ _ _ _ hp' hR (-c))
  have hs : c • R + (P + (-c) • R) = P := by rw [neg_smul, add_left_comm,add_neg_cancel,add_zero]
  refine ⟨Increment.q I L R,⟨T,a,g,L,R,n,I,ht,hg,ho,hl,hR,rfl⟩,?_,?_⟩
  · apply mixedNef ht hpt
    simp [Fin.forall_fin_succ,hL,hR']
  have hmono := Increment.monoNef ht hpt I hcR hdiff (hs.symm ▸ hP) hL
  rw [hs,Increment.qScale I hL.1 hr,mul_comm] at hmono
  exact (le_div_iff₀ (pow_pos hc n)).mpr hmono

theorem changeMixedPolarization (hπ : ProjectiveOver π) (hu : IsIso U.toSpec)
    (hw : IsNormal W.S) (hp : IsHProjective W.toSpec) (f : W.S ⟶ X.S)
    (hk : f ≫ X.toSpec = W.toSpec) (G : ℕ → Polarized π)
    {A : Divisor W} (ha : AbsAmple A) (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0))
    (hm : ∀ i, MixedDegree (G i) f A (d i)) :
    ∃ (B : Divisor W) (e : ℕ → ℝ), VeryAmple B ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ i, MixedDegree (G i) f B (e i) := by
  obtain ⟨m,hdim⟩ : ∃ m : ℕ, topologicalKrullDim W.S = (m+1 : ℕ) := by
    obtain ⟨T,a,_,_,_,n,I,_⟩ := hm 0
    have := isProper_of_isProjectiveMorphism a.f a.projective.1
    exact ⟨n,(a.birational.topologicalKrullDim_eq_of_isClosedMap a.f.isClosedMap).symm.trans
      I.dimension⟩
  obtain ⟨V,ρ,hi,hρ,r,c,F,hF,hA⟩ := ha
  have ha : AbsAmple A := ⟨V,ρ,hi,hρ,r,c,F,hF,hA⟩
  obtain ⟨j,hj,hj'⟩ := BB.veryAmplePower hw hp (BB.affinePower hi (hF 0).2)
  have hB : AbsAmple (j • F 0) := ⟨V,ρ,hi,hρ,0,fun _ => (j : ℝ),fun _ => F 0,
    fun _ => ⟨Nat.cast_pos.mpr hj,(hF 0).2⟩,by simp [Nat.cast_smul_eq_nsmul]⟩
  obtain ⟨ε,hε,hs⟩ := ampleOpen ρ hρ hw A _ ⟨r,c,F,hF,hA⟩ (Increment.absReal hB)
  have ht : AbsAmple (A + (-(ε/2)) • (j • F 0)) := by
    refine ⟨V,ρ,hi,hρ,hs _ ?_⟩
    rw [abs_neg,abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  choose e he hnn hle using fun i => mixedDecrease hπ hu hw hp f hk (G i) ha hB
    (half_pos hε) ht hdim (hm i)
  refine ⟨_,e,hj',?_,he⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun i => d i / (ε/2)^m) ?_ hnn hle
  simpa using hd.div_const ((ε/2)^m)

end BCHM.NR
end
