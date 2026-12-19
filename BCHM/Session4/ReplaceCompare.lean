module

public import BCHM.Session4.ReplaceLocal
public import BCHM.Session4.DirSecondGraph
public import BCHM.Session4.ExDimension
public import BCHM.Session4.ExPullback
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Patch
open Session3.Open Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W Z U : Variety k}
    {π : X.S ⟶ U.S} {K Θ L : Divisor X} {R : Quotient π L} {A : LocalStart R}
    {T : LocalReplacement A}

theorem onProgram (P : ReplacementGraph T) (h : CompatiblePlace A K Θ) (hcanonical : IsCanonical K)
    [IsOpenImmersion A.i] (hr : RCartier (divisor A.i (K+Θ)))
    {M D : Divisor P.W} (hm : IsCanonical M)
    (hM : PushesTo (composeModification P.a A.extract) M (divisor A.i K))
    (hD : PullsTo (composeModification P.a A.extract) (divisor A.i (K+Θ)) D) :
    PushesTo P.b M T.K ∧ PushesTo P.b D (T.K + T.B + (1/2 : ℝ) • T.S) := by
  obtain ⟨hK,ha⟩ := h
  have hx := A.originalNormal
  have hy := A.pair.2.1.1
  obtain ⟨N,hn,hN,hb⟩ := P.canonical
  have hN' := pushesComposite P.a A.extract hx hN hK
  constructor
  · have hm' := canonical A.i A.openSource.2 hcanonical
    have he := (canonicalLift (composeModification P.a A.extract) hx P.normal _ hm').unique
      ⟨hm,hM⟩ ⟨hn,hN'⟩
    rwa [he]
  · have hd : PullsTo P.a (A.K + (A.S.divisor + A.Λ)) D :=
      fun E => (pullCoeffComposite (b := P.a) (c := composeModification P.a A.extract)
        rfl hx hy hr ha E _).mpr (hD E)
    obtain ⟨D',G,hD',hG,_,he⟩ := P.comparison
    intro Q E hQ
    have hb' : ¬ Exceptional P.b E := by
      change ¬ Order.coheight (P.b.f E.val) ≠ 1
      rw [hQ,Q.property]
      simp
    have hp : Order.coheight (P.a.f E.val) = 1 := not_not.mp (P.noExtraction E hb')
    let F : Prime A.X₁ := ⟨P.a.f E.val,hp⟩
    have h₁ := hd.pushesTo hy P.normal F E rfl
    have h₂ := hD'.pushesTo hy P.normal F E rfl
    have h₃ := hG.pushesTo T.pair.1.1.1 P.normal Q E hQ
    rw [Finsupp.add_apply,← h₃,he E hb',h₂,h₁,Finsupp.smul_apply,P.marked E F Q rfl hQ]
    simp only [LocalStart.adjoint,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    ring

theorem pushChart (c : Modification Z W) (b : Modification Z Y)
    (j : X.S ⟶ W.S) (i : U.S ⟶ Y.S) [IsOpenImmersion j] [IsOpenImmersion i]
    (f : Modification X U) (hw : IsNormal W.S) (hu : IsNormal U.S)
    (he : ∀ z x, c.f z = j x → b.f z = i (f.f x))
    {N : Divisor Z} {M : Divisor W} {D : Divisor Y} {G : Divisor U}
    (hm : PushesTo c N M) (hd : PushesTo b N D)
    (hg : PushesTo f (divisor j M) G) : divisor i D = G := by
  ext Q
  obtain ⟨E,hE⟩ := (f.primeOver hu Q).exists
  obtain ⟨F,hF⟩ := (c.primeOver hw (prime j E)).exists
  have hQ : b.f F.val = (prime i Q).val := by
    rw [he _ _ hF,hE]
    rfl
  rw [coeff,← hd _ F hQ,hm _ F hF,← hg Q E hE,coeff]

theorem onNew (P : ReplacementGraph T) (h : CompatiblePlace A K Θ) (hcanonical : IsCanonical K)
    [IsOpenImmersion A.i] (hr : RCartier (divisor A.i (K+Θ)))
    (g : Modification W X) (m : P.W.S ⟶ W.S) [IsOpenImmersion m]
    (he : m ≫ g.f = (composeModification P.a A.extract).f ≫ A.i)
    (hw : IsNormal W.S) (hz : IsNormal Z.S)
    (c : Modification Z W) (b : Modification Z Y)
    (t : T.T.S ⟶ Y.S) [IsOpenImmersion t]
    (ht : ∀ z x, c.f z = m x → b.f z = t (P.b.f x))
    {M D : Divisor W} {N H : Divisor Z} {K' B' : Divisor Y}
    (hm : IsCanonical M) (hM : PushesTo g M K) (hD : PullsTo g (K+Θ) D)
    (hN : PushesTo c N M) (hH : PullsTo c D H)
    (hk : PushesTo b N K') (hd : PushesTo b H B') :
    divisor t K' = T.K ∧ divisor t B' = T.K + T.B + (1/2 : ℝ) • T.S := by
  let a := composeModification P.a A.extract
  have hmk : m ≫ W.toSpec = P.W.toSpec := by
    rw [← g.projective.2,← Category.assoc,he,Category.assoc,A.openSource.2,a.projective.2]
  have hm' := canonical m hmk hm
  have hk' := pushOpen a g A.i m he hM
  have hd' : PullsTo a (divisor A.i (K+Θ)) (divisor m D) :=
    fun E => coeffOnOpen a g A.i m he (hD (prime m E))
  obtain ⟨hkT,hdT⟩ := onProgram P h hcanonical hr hm' hk' hd'
  exact ⟨pushChart c b m t P.b hw T.pair.1.1.1 ht hN hk hkT,
    pushChart c b m t P.b hw T.pair.1.1.1 ht (hH.pushesTo hw hz) hd hdT⟩

end BCHM.BPF.Patch
end
