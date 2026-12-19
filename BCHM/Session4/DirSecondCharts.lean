module

public import BCHM.Session4.DirSecondCrepant
import BCHM.Session3.GStepsSupport
import BCHM.Session3.AmpleModels
public import BCHM.Session3.OpenModel
import BCHM.Session4.DirMarked
import BCHM.Session4.DirSupport
import BCHM.Session5.Vertices
import Mathlib.Tactic.Module

/-! Recover the marked open from the comparison of polarizations.
For each affine section chart on one model the principal correction
produces an effective divisor on the other model. Its vanishing set
has the same inverse image on the common graph over the puncture. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Second
open Session1 Session4 Session5 Session3.Open
variable {k : Type u} [Field k] {X Y W U : Variety k} {π : X.S ⟶ U.S}
    {ρ : Y.S ⟶ U.S} {a : Modification W X} {b : Modification W Y}
    {D : Divisor X} {G : Divisor Y} {L N : Divisor W}

private theorem shifted (hd : QCartier D) {J : Divisor X} {s : X.F}
    (hj : Principal J s) (m : ℕ) : QCartier (J + m • D) := by
  have hJ := NV.principalCartier hj
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  apply rationalCartierOfReal (realAdd (realCartier hJ) (realSmul (realOfQ hd) _))
  refine ratAdd (ratOfQC ⟨1,one_pos,by simpa using hJ⟩) (fun P => ?_)
  obtain ⟨q,hq⟩ := ratOfQC hd P
  exact ⟨m*q,by simp [hq]⟩

private theorem affinePowerChart [IsAffine U.S] (hd : QCartier D) (ha : Ample π D)
    (x : X.S) : ∃ (J : Divisor X) (s : X.F) (n : ℕ) (V : X.S.Opens),
      Principal J s ∧ 0 ≤ J+n • D ∧ x ∈ V ∧ IsAffineOpen V ∧
      ∀ y : X.S, y ∈ V ↔ y ∉ support (J+n • D) := by
  obtain ⟨r,_,hr⟩ := Session3.Models.ampleMultiple (ratOfQC hd) ha
  obtain ⟨m,s,V,_,hs,hx,hV,hg⟩ := hr.2 ⟨⊤,isAffineOpen_top _⟩ x trivial
  have h₀ := ((hg x).mp hx).2.1
  obtain ⟨J,hJ,_⟩ := principalExists s h₀
  have hp (Q : Prime X) : (J+(m*r) • D) Q = (ord Q s : ℝ) + m * (r • D) Q := by
    rw [mul_smul,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,hJ.2]
  refine ⟨J,s,m*r,V,hJ,fun Q => ?_,hx,hV,fun y => ?_⟩
  · rw [Finsupp.zero_apply,hp]
    exact (unroundedSectionTest _ _ _ _ h₀).mp hs Q trivial
  rw [hg]
  constructor
  · rintro ⟨_,_,O,hy,hO⟩ h
    obtain ⟨Q,hQ,hyQ⟩ := Set.mem_iUnion₂.mp h
    exact (Finsupp.mem_support_iff.mp hQ) ((hp Q).trans
      (hO Q ((specializes_iff_mem_closure.mpr hyQ).mem_open O.isOpen hy)))
  · intro h
    refine ⟨trivial,h₀,⟨_,(Graphs.support_closed _).isOpen_compl⟩,h,fun Q hQ => ?_⟩
    rw [← hp]
    exact Finsupp.notMem_support_iff.mp fun ht => hQ
      (Set.mem_iUnion₂.mpr ⟨Q,ht,subset_closure (Set.mem_singleton _)⟩)

private theorem supportCongruent (O : W.S.Opens) (h : ∀ E : Prime W, E.val ∈ O → L E = N E)
    {w : W.S} (hw : w ∈ O) : w ∈ support L ↔ w ∈ support N := by
  simp only [support,Set.mem_iUnion,Finsupp.mem_support_iff]
  exact exists_congr fun E => by
    by_cases he : w ∈ E.locus
    · rw [h E ((specializes_iff_mem_closure.mpr he).mem_open O.isOpen hw)]
    · simp [he]

/-- Work on arbitrary open subsets of the two models with the same
inverse image. The section chart on Y is taken over the full affine base. -/
theorem compareChart [IsAffine U.S] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hw : IsNormal W.S) (hd : QCartier D) (hg : QCartier G) (ha : Ample ρ G)
    (hl : PullsTo a D L) (hn : PullsTo b G N) (hle : N ≤ L)
    (O : W.S.Opens) (he : ∀ E : Prime W, E.val ∈ O → L E = N E)
    (w : W.S) (how : w ∈ O) :
    ∃ (A : X.S.Opens) (B : Y.S.Opens), a.f w ∈ A ∧ IsAffineOpen B ∧
      ∀ z ∈ O, a.f z ∈ A → b.f z ∈ B := by
  obtain ⟨K,u,m,B,hK,hB,hwB,hBa,hb⟩ := affinePowerChart hg ha (b.f w)
  let v := a.pull.symm (b.pull u)
  obtain ⟨J,hJ,_⟩ := principalExists v ((map_ne_zero _).mpr ((map_ne_zero _).mpr hK.1))
  obtain ⟨T,hT,_⟩ := principalExists (b.pull u) ((map_ne_zero _).mpr hK.1)
  have haT : PullsTo a J T := Directed.principal_pull a hJ (by simpa [v] using hT)
  have hbT := Directed.principal_pull b hK hT
  have hA' : PullsTo a (J+m • D) (T+m • L) := by
    simpa only [Nat.cast_smul_eq_nsmul] using pullbackLinear a _ _ _ _ haT hl (m : ℝ)
  have hB' : PullsTo b (K+m • G) (T+m • N) := by
    simpa only [Nat.cast_smul_eq_nsmul] using pullbackLinear b _ _ _ _ hbT hn (m : ℝ)
  have hT0 := effectivePullback b hy hw _ _ (realOfQ (shifted hg hK m)) hB hB'
  have hT1 : 0 ≤ T+m • L := by
    refine hT0.trans (add_le_add le_rfl ?_)
    rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_le_smul_of_nonneg_left hle (Nat.cast_nonneg m)
  have hA : 0 ≤ J+m • D := by
    intro P
    obtain ⟨E,hE⟩ := (a.primeOver hx P).exists
    rw [← hA'.pushesTo hx hw P E hE]
    exact hT1 E
  have hs (z : W.S) (hz : z ∈ O) : a.f z ∉ support (J+m • D) ↔ b.f z ∈ B := by
    rw [hb]
    change z ∉ a.f ⁻¹' support (J+m • D) ↔ z ∉ b.f ⁻¹' support (K+m • G)
    rw [← Graphs.pull_support_eq hx hw (shifted hd hJ m) hA hA',
      ← Graphs.pull_support_eq hy hw (shifted hg hK m) hB hB']
    exact not_congr (supportCongruent O (fun E hE => by simp [he E hE]) hz)
  exact ⟨⟨_,(Graphs.support_closed _).isOpen_compl⟩,B,(hs w how).mpr hwB,hBa,
    fun z hz => (hs z hz).mp⟩

theorem restrictModification (a : Modification W X) {V : X.S.Opens} {O : W.S.Opens}
    (hv : (V : Set X.S).Nonempty) (ho : (O : Set W.S).Nonempty) (h : a.f ⁻¹ᵁ V = O) :
    ∃ c : Modification (openPart W O ho) (openPart X V hv), c.f ≫ V.ι = O.ι ≫ a.f := by
  subst O
  obtain ⟨c,hc⟩ := openModel a V hv ho
  exact ⟨c,by rw [hc,morphismRestrict_ι]⟩

theorem descendOpen [IsAffine U.S] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hw : IsNormal W.S) (hd : QCartier D) (hg : QCartier G) (ha : Ample ρ G)
    (hl : PullsTo a D L) (hn : PullsTo b G N) (hle : N ≤ L)
    {O : W.S.Opens} (he : ∀ E : Prime W, E.val ∈ O → L E = N E)
    {V : X.S.Opens} {T : Y.S.Opens}
    {ho : (O : Set W.S).Nonempty} {hv : (V : Set X.S).Nonempty}
    {ht : (T : Set Y.S).Nonempty}
    (c : Modification (openPart W O ho) (openPart X V hv))
    (d : Modification (openPart W O ho) (openPart Y T ht))
    (hc : c.f ≫ V.ι = O.ι ≫ a.f) (hd' : d.f ≫ T.ι = O.ι ≫ b.f) :
    ∃ i : V.toScheme ⟶ T.toScheme, c.f ≫ i = d.f := by
  have hp (w : O.toScheme) : V.ι (c.f w) = a.f (O.ι w) := by
    rw [← Scheme.Hom.comp_apply,hc,Scheme.Hom.comp_apply]
  obtain ⟨i,hi⟩ := Directed.descend_graph c (O.ι ≫ b.f) (normalOpenPart X hx V)
    (fun x => by
      obtain ⟨w,rfl⟩ := Resolution.surjective c x
      obtain ⟨A,B,hwA,hBa,hAB⟩ := compareChart hx hy hw hd hg ha hl hn hle O he
        (O.ι w) w.property
      refine ⟨V.ι ⁻¹ᵁ A,B,?_,hBa,fun z hz => ?_⟩
      · change V.ι (c.f w) ∈ A
        rwa [hp]
      · exact hAB (O.ι z) z.property ((hp z) ▸ hz))
  have hr : Set.range (⇑i) ⊆ Set.range (⇑T.ι) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨w,rfl⟩ := Resolution.surjective c x
    exact ⟨d.f w,by rw [← Scheme.Hom.comp_apply,hd',← hi,Scheme.Hom.comp_apply]⟩
  exact ⟨IsOpenImmersion.lift T.ι i hr,by
    rw [← cancel_mono T.ι,Category.assoc,IsOpenImmersion.lift_fac,hi,hd']⟩

end BCHM.BPF.Second
end
