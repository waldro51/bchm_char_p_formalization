module

public import BCHM.Session4.ExGraph
import BCHM.Session5.Vertical
import BCHM.Session5.Principal
import BCHM.Session5.DescendTwists
import BCHM.Session1.ProjectiveAmple

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

private def VanishesNear (D : Divisor X) (x : X.S) : Prop :=
  ∃ V : X.S.Opens, x ∈ V ∧ ∀ P : Prime X, P.val ∈ V → D P = 0

private theorem ampleCartierAvoids (hx : IsNormal X.S) {D : Divisor X}
    (hD : AmpleCartier π D) (x : X.S) :
    ∃ G, RCartier G ∧ 0 ≤ G ∧ RelLinEq π G D ∧ VanishesNear G x := by
  obtain ⟨H, hH, hframes⟩ := Session5.affineBaseTwist hx π
  obtain ⟨V, g, hxV, hg, hHz, hHpos⟩ := hframes x
  obtain ⟨I, hI, _⟩ := principalExists g hg
  have hIt := Session5.principalTwist hI π
  let T := H+I
  have hTr : RCartier T :=
    Session1.realAdd (Session1.realCartier hH.1) (Session1.realCartier hIt.1)
  have hTlin : RelLinEq π T 0 := by
    simpa only [add_zero] using (RelLinEq.ofTwist hH).add (RelLinEq.ofTwist hIt)
  have hTz (P : Prime X) (hp : π P.val ∈ V.val) : T P = 0 := by
    change (H+I) P = 0
    rw [Finsupp.add_apply, hI.2, add_comm]
    exact hHz P hp
  have hTpos (P : Prime X) (hp : π P.val ∉ V.val) : 1 ≤ T P := by
    change 1 ≤ (H+I) P
    rw [Finsupp.add_apply, hI.2, add_comm]
    exact hHpos P hp
  have hTeff : 0 ≤ T := by
    intro P
    by_cases hp : π P.val ∈ V.val
    · exact (hTz P hp).ge
    · exact zero_le_one.trans (hTpos P hp)
  obtain ⟨m, f, A, hm, hf, hxA, _, hA⟩ := hD.2 V x hxV
  obtain ⟨hf0, O, hxO, heq⟩ := ((hA x).mp hxA).2
  obtain ⟨L, hL, _⟩ := principalExists f hf0
  let F := D + (m : ℝ)⁻¹ • L
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hs (P : Prime X) (hp : π P.val ∈ V.val) : 0 ≤ F P := by
    have he := (unroundedSectionTest _ _ _ _ hf0).mp hf P hp
    change 0 ≤ (D + (m : ℝ)⁻¹ • L) P
    rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hL.2,
      ← mul_nonneg_iff_of_pos_left hm', mul_add, mul_inv_cancel_left₀ hm'.ne', add_comm]
    exact he
  have hz (P : Prime X) (hp : P.val ∈ O) : F P = 0 := by
    change (D + (m : ℝ)⁻¹ • L) P = 0
    rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hL.2,
      ← mul_right_inj' hm'.ne', mul_add, mul_inv_cancel_left₀ hm'.ne', mul_zero, add_comm]
    exact heq P hp
  obtain ⟨a, ha⟩ := (F.support.finite_toSet.image (fun P => - F P)).bddAbove
  let t := max a 0
  have ht : 0 ≤ t := le_max_right _ _
  have hprincipal := Session5.principalTwist hL π
  have hFr : RCartier F := Session1.realAdd (Session1.realCartier hD.1)
    (Session1.realSmul (Session1.realCartier hprincipal.1) (m : ℝ)⁻¹)
  refine ⟨F + t • T, Session1.realAdd hFr (Session1.realSmul hTr _),
    ?_, ?_, O ⊓ π ⁻¹ᵁ V.val, ⟨hxO, hxV⟩, fun P hp => ?_⟩
  · intro P
    rw [Finsupp.zero_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hP : P ∈ F.support
    · by_cases hPV : π P.val ∈ V.val
      · exact add_nonneg (hs P hPV) (mul_nonneg ht (hTeff P))
      rw [add_comm]
      exact neg_le_iff_add_nonneg.mp
        ((ha (Set.mem_image_of_mem _ hP)).trans
          ((le_max_left a 0).trans (le_mul_of_one_le_right ht (hTpos P hPV))))
    rw [Finsupp.notMem_support_iff.mp hP, zero_add]
    exact mul_nonneg ht (hTeff P)
  · simpa only [F, add_zero, smul_zero] using
      ((RelLinEq.refl π D).add ((RelLinEq.ofTwist hprincipal).smul (m : ℝ)⁻¹)).add
        (hTlin.smul t)
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, hz P hp.1, hTz P hp.2, smul_zero, zero_add]

private theorem ampleAvoids (hx : IsNormal X.S) {D : Divisor X}
    (hD : Ample π D) (x : X.S) :
    ∃ G, RCartier G ∧ 0 ≤ G ∧ RelLinEq π G D ∧ VanishesNear G x := by
  obtain ⟨n, c, A, ha, rfl⟩ := hD
  choose G hGr hGe hGl hGz using fun i => ampleCartierAvoids hx (ha i).2 x
  have hsum (s : Finset (Fin (n+1))) :
      RCartier (∑ i ∈ s, c i • G i) ∧ 0 ≤ (∑ i ∈ s, c i • G i) ∧
        VanishesNear (∑ i ∈ s, c i • G i) x := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        (show RCartier (0 : Divisor X) ∧ 0 ≤ (0 : Divisor X) ∧ VanishesNear 0 x from
          ⟨Session1.realZero, le_rfl, ⊤, trivial, fun _ _ => rfl⟩)
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      obtain ⟨O, hxO, hO⟩ := hGz i
      obtain ⟨V, hxV, hV⟩ := ih.2.2
      refine ⟨Session1.realAdd (Session1.realSmul (hGr i) _) ih.1,
        add_nonneg (smul_nonneg (ha i).1.le (hGe i)) ih.2.1,
        O ⊓ V, ⟨hxO, hxV⟩, fun P hP => ?_⟩
      simp only [Finsupp.add_apply, Finsupp.smul_apply, hO P hP.1, hV P hP.2, smul_zero, zero_add]
  obtain ⟨hR, he, hz⟩ := hsum Finset.univ
  exact ⟨_, hR, he, RelLinEq.sum _ (fun i => (hGl i).smul (c i)), hz⟩

private theorem pullbackAvoids {W : Variety k} (a : Modification W X)
    (hx : IsNormal X.S) (hw : IsNormal W.S)
    {D : Divisor X} (hD : RCartier D) {A : Divisor W} (hA : PullsTo a D A)
    (P : Prime W) (hz : VanishesNear D (a.f P.val)) : A P = 0 := by
  obtain ⟨V, hV, hz⟩ := hz
  have hc : PullbackCoeff a D P 0 := by
    refine ⟨V, 0, Fin.elim0, Fin.elim0, hV, fun i => Fin.elim0 i, fun Q hQ => ?_, by simp⟩
    simp [hz Q hQ]
  exact (pullbackCoeffUnique hx hw a P D hD).unique (hA P) hc

private theorem upRelation {W : Variety k} (a : Modification W X)
    (hx : IsNormal X.S) (hw : IsNormal W.S)
    {D H : Divisor X} (hD : RCartier D) (hH : RCartier H)
    {A B : Divisor W} (hA : PullsTo a D A) (hB : PullsTo a H B)
    (hlin : RelLinEq π D H) : RelLinEq (a.f ≫ π) A B := by
  obtain ⟨n, c, T, hT, hdiff⟩ := hlin
  choose J hJ hJp using fun i => Session5.upTwist a hx hw (hT i)
  have hp : PullsTo a (D-H) (∑ i, c i • J i) := by
    rw [hdiff]
    exact Session5.sumPull Finset.univ c hJp
  exact ⟨n, c, J, hJ, samePullback a hx hw (Session1.realSub hD hH) (pullsSub a hA hB) hp⟩

/-- A zero graph coefficient allows every positive ample perturbation to
be represented by an effective divisor missing the source prime. -/
theorem avoidsOfZeroCoefficient [IsAlgClosed k] (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) (hf : QFactorial X) (φ : BirationalContraction π)
    (hy : QFactorial φ.Y) (D H : Divisor X) (ha : Ample π H)
    (G : Divisor φ.W) (hg : GraphDifference φ D G) (he : 0 ≤ G) (hn : NefOn φ D)
    (P : Prime X) (E : Prime φ.W) (hp : φ.a.f E.val = P.val) (hz : G E = 0) :
    Avoidable π D H P := by
  obtain ⟨L, hL, hLn⟩ := hn
  obtain ⟨L', M, N, hL', hM, hN, rfl⟩ := hg
  have hSame : L' = L := (transformUnique hx φ D).unique hL' hL
  subst L'
  have hrD := realCartierOfFactorial hf D
  obtain ⟨A, hA, _⟩ := Session1.effectiveAmple φ.normal φ.projective
  have hAr := Session1.realCartier hA.1
  obtain ⟨J, hJ, _, _⟩ := pullbackExists φ.normal φ.normalW φ.b A hAr
  obtain ⟨T, hT, _⟩ := pushforwardUnique φ.a hx φ.normalW J
  -- Allocate a small part of the perturbation to the nef transform.
  obtain ⟨δ, hδ, hδ'⟩ := ampleOpen π hπ hx H T ha (realCartierOfFactorial hf T)
  let c := δ / 2
  have hc : 0 < c := half_pos hδ
  have hRAm : Ample π (H-c • T) := by
    rw [sub_eq_add_neg, ← neg_smul]
    exact hδ' (-c) (by rw [abs_neg, abs_of_pos hc]; exact half_lt_self hδ)
  obtain ⟨R, _, hR, hRlin, W, hW, hWz⟩ := ampleAvoids hx hRAm P.val
  intro ε hε
  let b := ε*c
  have hAm := hLn.2 _ (Session1.ampleOfCartier hA) b (mul_pos hε hc)
  obtain ⟨S, hSr, hSe, hSlin, hSz⟩ := ampleAvoids φ.normal hAm (φ.b.f E.val)
  obtain ⟨F, hF, _, _⟩ := pullbackExists φ.normal φ.normalW φ.b S hSr
  have hFe := effectivePullback φ.b φ.normal φ.normalW S F hSr hSe hF
  have hFz := pullbackAvoids φ.b φ.normal φ.normalW hSr hF E hSz
  have hlin : RelLinEq (φ.b.f ≫ φ.ρ) F (N+b • J) :=
    upRelation φ.b φ.normal φ.normalW hSr
      (Session1.realAdd hLn.1 (Session1.realSmul hAr _))
      hF (pullbackLinear _ _ _ _ _ hN hJ b) hSlin
  have hadd : RelLinEq (φ.a.f ≫ π) (F+(M-N)) (M+b • J) := by
    rw [φ.overBase]
    exact hlin.congrDiff (by abel)
  obtain ⟨C, hC, hCpush⟩ := Session5.downDifference φ.a hx φ.normalW hadd
  obtain ⟨Z, hZ, _⟩ := pushforwardUnique φ.a hx φ.normalW (F+(M-N))
  have hZeff : 0 ≤ Z := by
    intro Q
    obtain ⟨Q', hQ'⟩ := (φ.a.primeOver hx Q).exists
    rw [← hZ Q Q' hQ', Finsupp.add_apply]
    exact add_nonneg (hFe Q') (he Q')
  have hZlin : RelLinEq π Z (D+b • T) := hC.congrDiff (by
    ext Q
    obtain ⟨Q', hQ'⟩ := (φ.a.primeOver hx Q).exists
    have hMpush := pullPush φ.a hx φ.normalW hrD hM
    rw [sub_zero, ← hCpush Q Q' hQ', Finsupp.sub_apply, ← hZ Q Q' hQ']
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, hMpush Q Q' hQ', hT Q Q' hQ'])
  refine ⟨Z+ε • R, add_nonneg hZeff (smul_nonneg hε.le hR), ?_, ?_⟩
  · have hh : D+b • T + ε • (H-c • T) = D+ε • H := by
      simp only [b, smul_sub, smul_smul]
      abel
    simpa only [hh] using hZlin.add (hRlin.smul ε)
  · rw [Finsupp.add_apply, ← hZ P E hp, Finsupp.add_apply, hFz, hz,
      Finsupp.smul_apply, hWz P hW, smul_zero, add_zero, zero_add]

end BCHM.Session4
