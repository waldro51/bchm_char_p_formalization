module

public import BCHM.Session5.WitnessData
import BCHM.Session2.DilutionRegular
import BCHM.Session5.DesGenerator
import BCHM.Session5.MovBases
import BCHM.Session5.MovCompare
import Mathlib.Tactic.Linarith

/-! A coefficientwise upper bound on the fixed part of an approximating
system, valid on every common model and for every later moving part. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.NV.FreeLimit.Series
variable {k : Type u} [Field k] {X U Z W Y : Variety k}
  {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
  {S : MovingSequence P} {Q : MapGraph π} {D : FreeLimit S Q}

private lemma pullAdd {a : Modification Y W} {A B : Divisor W} {L M : Divisor Y}
    (h : PullsTo a A L) (g : PullsTo a B M) : PullsTo a (A + B) (L + M) := by
  simpa only [one_smul] using pullbackLinear a _ _ _ _ h g 1

private lemma pullThrough (a : Modification W X) (b : Modification Y W)
    (c : Modification Y X) (h : b.f ≫ a.f = c.f)
    (hx : IsNormal X.S) (hw : IsNormal W.S) (hy : IsNormal Y.S)
    {A : Divisor X} {B : Divisor W} {L : Divisor Y} (ha : RCartier A)
    (hb : PullsTo a A B) (hl : PullsTo c A L) : PullsTo b B L := by
  obtain ⟨B',hB',hc,_⟩ := pullbackExists hx hw a A ha
  obtain rfl := equalPulls hx hw ha hb hB'
  obtain ⟨G,hG,_,_⟩ := pullbackExists hw hy b B hc
  rwa [equalPulls hx hy ha hl (pullbackComposite a b c h hx hw hy A B G ha hb hG)]

variable (J : D.Series) {j i : ℕ}

/-- The first inequality of the comparison applies to the chosen pullback of
the twist, independently of the frames used to construct that comparison. -/
private lemma partsBound (a : Modification Y (D.trace (J.index j)).Y)
    (r : Y.S ⟶ (J.part j).Y.S) (hy : IsNormal Y.S)
    (hr : r ≫ (J.part j).a.f = a.f ≫ (D.trace (J.index j)).a.f ≫ D.g)
    {G : Divisor D.W} (hg : ProperRestriction D.g J.G G) {L F N : Divisor Y}
    (hl : PullsTo a (D.trace (J.index j)).P L) (hf : ProperRestriction r (J.part j).F F)
    (hn : PullsTo (chainMod a (D.trace (J.index j)).a)
      (D.E + (D.trace (J.index j)).T + J.t j • G) N) : F ≤ N - L := by
  let b := chainMod a (D.trace (J.index j)).a
  have hw := normalOfRegular D.regW
  have hv := normalOfRegular D.regV
  have hc := Dilution.realCartierOnRegular hw D.regW
  have hs := D.contraction.2.2.1
  have hs' := surjectiveLift (J.part j).a r b D.g D.contraction.1 hs
    (hr.trans (Category.assoc _ _ _).symm)
  obtain ⟨B,G',_,hg',h⟩ := J.cmp j
  obtain rfl := properUnique hs hv hg hg'
  have hq : RCartier (J.part j).Q := by
    have hh := Session1.realSmul (realOfCartier (J.part j).freeCartier) ((J.part j).m : ℝ)⁻¹
    rwa [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr (J.part j).pos.ne')] at hh
  obtain ⟨A,_,ha⟩ := properExists (Resolution.surjective b) hw (hc J.A)
  obtain ⟨R,_,hR⟩ := properExists (Resolution.surjective b) hw
    (hc (B + J.t j • J.A - (D.trace (J.index j)).T - D.E))
  obtain ⟨E,_,he⟩ := properExists hs' (J.part j).normal hq
  exact (h.2 Y a r hy hr L E F A R N hl he hf ha hR (pullProper b hw hy (hc _) hn)).1

variable [IsAlgClosed k]

/-- Apply the comparison of positive parts at the later parameter. The
untwisted polarization lies below both transformed polarizations, so the
difference in parameters contributes with the required sign. -/
private lemma later (h : j ≤ i) (a : Modification Y X) (hy : IsNormal Y.S)
    (b : Modification Y (S.T j).φ.W) (c : Modification Y (S.T i).φ.W)
    (hb : b.f ≫ (S.T j).φ.a.f = a.f) (hc : c.f ≫ (S.T i).φ.a.f = a.f)
    {H L A : Divisor Y} (hh : PullsTo a P.H H)
    (hl : PullsTo (chainMod b (S.T j).φ.b) ((S.T j).D + S.t j • (S.T j).H) L)
    (ha : PullsTo (chainMod c (S.T i).φ.b) (S.T i).D A) :
    A + S.t j • H ≤ L := by
  let d := chainMod b (S.T j).φ.b
  let e := chainMod c (S.T i).φ.b
  have hj := realCartierOfFactorial (S.T j).model.1
  have hi := realCartierOfFactorial (S.T i).model.1
  obtain ⟨B,hB,_,_⟩ := pullbackExists (S.T j).φ.normal hy d _ (hj (S.T j).D)
  obtain ⟨K,hK,_,_⟩ := pullbackExists (S.T j).φ.normal hy d _ (hj (S.T j).H)
  obtain ⟨I,hI,_,_⟩ := pullbackExists (S.T i).φ.normal hy e _ (hi (S.T i).H)
  have hu := polarizationComparison P (S.T j) a d hy b ⟨hb,rfl⟩ hh hK
  have hv := polarizationComparison P (S.T i) a e hy c ⟨hc,rfl⟩ hh hI
  have hm := perturbationComparison P (S.T j) (S.T i) a d e hy b c ⟨hb,rfl⟩ ⟨hc,rfl⟩
    hh ⟨hB,hK⟩ ⟨ha,hI⟩
  rw [equalPulls (S.T j).φ.normal hy (hj _) hl (pullbackLinear d _ _ _ _ hB hK (S.t j))]
  have h₁ := smul_le_smul_of_nonneg_left hv (S.T i).pos.le
  have h₂ := smul_le_smul_of_nonneg_left hu (sub_nonneg.mpr (S.decreasing.antitone h))
  intro F
  have h₃ := hm F
  have h₄ := h₁ F
  have h₅ := h₂ F
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at h₃ h₄ h₅ ⊢
  linarith only [h₃,h₄,h₅]

private lemma aboveTrace (hi : J.index j ≤ i) (a : Modification Y (D.trace (J.index j)).Y)
    (c : Modification Y (S.T i).φ.W) (r : Y.S ⟶ (J.part j).Y.S)
    (hy : IsNormal Y.S)
    (hc : (chainMod a (D.trace (J.index j)).a).f ≫ D.a.f = c.f ≫ (S.T i).φ.a.f)
    (hr : r ≫ (J.part j).a.f = a.f ≫ (D.trace (J.index j)).a.f ≫ D.g)
    {G : Divisor D.W} (hg : ProperRestriction D.g J.G G)
    {L F T A R : Divisor Y}
    (hl : PullsTo (chainMod a (D.trace (J.index j)).a) (D.L.limit - D.E) L)
    (hf : ProperRestriction r (J.part j).F F)
    (ht : PullsTo (chainMod (chainMod a (D.trace (J.index j)).a) D.a) P.D T)
    (ha : PullsTo (chainMod c (S.T i).φ.b) (S.T i).D A)
    (hR : PullsTo (chainMod a (D.trace (J.index j)).a) (J.R + G) R) :
    L + F ≤ T - A + J.t j • R := by
  let n := J.index j
  let τ := D.trace n
  let b := chainMod a τ.a
  let x := chainMod b D.a
  have hw := normalOfRegular D.regW
  have hW := Dilution.realCartierOnRegular hw D.regW
  have hd := pullThrough D.a b x rfl P.normal hw hy (realCartierOfFactorial P.qfact _) D.L.d ht
  obtain ⟨H,hH,_,_⟩ := pullbackExists hw hy b D.L.H (hW _)
  obtain ⟨M,hM,_,_⟩ := pullbackExists hw hy b D.M (hW _)
  obtain ⟨N,hN,_,_⟩ := pullbackExists hw hy b (D.E + τ.T + J.t j • G) (hW _)
  obtain ⟨v,M₀,K₀,hv,hτ,hm,hk⟩ := D.corrected n
  let w := chainMod a v
  let z := chainMod w (S.T n).φ.b
  have h₀ := (S.T n).neg.1.1
  obtain ⟨K,hK,_,_⟩ := pullbackExists (S.T n).φ.normal hy z _ h₀
  have hM' := pullThrough τ.a a b rfl hw τ.normal hy (hW _) hm hM
  have hK' := pullThrough (chainMod v (S.T n).φ.b) a z (Category.assoc _ _ _).symm
    (S.T n).φ.normal τ.normal hy h₀ hk hK
  have hτ' : PullsTo a τ.P (K + M) := by
    rw [show τ.P = K₀ + M₀ from hτ]
    exact pullAdd hK' hM'
  have he := J.partsBound a r hy hr hg hτ' hf hN
  have hH' := pullbackComposite D.a b x rfl P.normal hw hy _ _ _
    (realCartierOfFactorial P.qfact _) D.L.h hH
  have hcomm : w.f ≫ (S.T n).φ.a.f = x.f := by
    change (a.f ≫ v.f) ≫ _ = (a.f ≫ τ.a.f) ≫ _
    rw [Category.assoc,Category.assoc,← hv]
  have hs := later hi x hy w c hcomm hc.symm hH' hK ha
  have hbound : D.L.limit - D.E + (D.E + τ.T + J.t j • G) ≤
      D.L.D + S.t n • D.L.H + D.M + J.t j • (J.R + G) := by
    rw [show τ.T = _ from D.eq n]
    intro E
    have hj := J.bound j E
    simp only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul] at hj ⊢
    change D.L.limit E - D.L.N n E ≤ J.t j * J.R E at hj
    linarith only [hj]
  have hup : L + N ≤ T + S.t n • H + M + J.t j • R := by
    apply le_of_sub_nonneg
    refine effectivePullback b hw hy _ _ (hW _) (sub_nonneg.mpr hbound) ?_
    simpa only [neg_one_smul,← sub_eq_add_neg] using pullbackLinear b _ _ _ _
      (pullbackLinear b _ _ _ _ (pullAdd (pullbackLinear b _ _ _ _ hd hH (S.t n)) hM) hR
        (J.t j)) (pullAdd hl hN) (-1)
  intro E
  have h₁ := he E
  have h₂ := hs E
  have h₃ := hup E
  simp only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

/-- The fixed part on the quotient is controlled, up to the uniformly
scaled error, by every later unperturbed moving error. The chosen model
need not dominate the model carrying the corrected semiample system. -/
theorem error (hi : J.index j ≤ i) (b : Modification Y D.W)
    (c : Modification Y (S.T i).φ.W) (r : Y.S ⟶ (J.part j).Y.S)
    (hy : IsNormal Y.S) (hc : b.f ≫ D.a.f = c.f ≫ (S.T i).φ.a.f)
    (hr : r ≫ (J.part j).a.f = b.f ≫ D.g)
    {G : Divisor D.W} (hg : ProperRestriction D.g J.G G)
    {L F T A R : Divisor Y} (hl : PullsTo b (D.L.limit - D.E) L)
    (hf : ProperRestriction r (J.part j).F F) (ht : PullsTo (chainMod b D.a) P.D T)
    (ha : PullsTo (chainMod c (S.T i).φ.b) (S.T i).D A) (hR : PullsTo b (J.R + G) R) :
    L + F ≤ T - A + J.t j • R := by
  have hw := normalOfRegular D.regW
  have hW := Dilution.realCartierOnRegular hw D.regW
  let τ := D.trace (J.index j)
  obtain ⟨V,q,a,hv,hq⟩ := commonModel hw b τ.a
  let d := chainMod a τ.a
  let v := chainMod q c
  have hv' : d.f ≫ D.a.f = v.f ≫ (S.T i).φ.a.f := by
    change (a.f ≫ τ.a.f) ≫ _ = (q.f ≫ c.f) ≫ _
    rw [← hq,Category.assoc,Category.assoc,hc]
  have hr' : (q.f ≫ r) ≫ (J.part j).a.f = a.f ≫ τ.a.f ≫ D.g := by
    rw [Category.assoc,hr,← Category.assoc, hq,Category.assoc]
  obtain ⟨L',hl',_,_⟩ := pullbackExists hw hv d (D.L.limit - D.E) (hW _)
  obtain ⟨R',hR',_,_⟩ := pullbackExists hw hv d (J.R + G) (hW _)
  obtain ⟨T',ht',_,_⟩ := pullbackExists P.normal hv (chainMod d D.a) P.D
    (realCartierOfFactorial P.qfact _)
  obtain ⟨A',ha',_,_⟩ := pullbackExists (S.T i).φ.normal hv (chainMod v (S.T i).φ.b)
    (S.T i).D (realCartierOfFactorial (S.T i).model.1 _)
  have hs := surjectiveLift (J.part j).a r b D.g D.contraction.1 D.contraction.2.2.1 hr
  have hf₀ : RCartier (J.part j).F := by
    obtain ⟨n,t,B,hB,h,_⟩ := hf
    exact ⟨n,t,B,hB,h⟩
  obtain ⟨E,hE,hgE⟩ := properExists hs (J.part j).normal hf₀
  obtain rfl := properUnique hs (J.part j).normal hf hgE
  obtain ⟨F',hF',_,hp⟩ := pullbackExists hy hv q F hE
  have hf' := properComposition hs (Resolution.surjective q) (J.part j).normal hy hf
    (pullProper q hy hv hE hF')
  have h := J.aboveTrace hi a v _ hv hv' hr' hg hl' hf' ht' ha' hR'
  have hL := equalImages (b := q) hw hy hv hq (hW _) hl hl'
  have hR'' := equalImages (b := q) hw hy hv hq (hW _) hR hR'
  have hT := equalImages (b := q) P.normal hy hv
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ D.a.f) hq))
    (realCartierOfFactorial P.qfact _) ht ht'
  have hA := equalImages (b := q) (S.T i).φ.normal hy hv (Category.assoc _ _ _).symm
    (realCartierOfFactorial (S.T i).model.1 _) ha ha'
  intro E
  obtain ⟨E',he⟩ := liftPrime q hy E
  simp only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.smul_apply]
  rw [← hL E E' he,← hp E E' he,← hT E E' he,← hA E E' he,← hR'' E E' he]
  exact h E'

end BCHM.NV.FreeLimit.Series
end
