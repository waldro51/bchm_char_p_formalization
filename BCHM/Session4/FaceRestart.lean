module

public import BCHM.Session4.FaceValid
public import BCHM.Session4.ExComposeComparison
public import BCHM.Session4.ExRestartRun
public import BCHM.Session4.Mobile
import BCHM.Session4.ExGraph
import BCHM.Session4.DirRestart
import BCHM.Session5.Vertices
import BCHM.Session1.Linear

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {U : Variety k}
  {S : FaceModel U} {v : ℝ}

/-- Start the discrepancy comparison at zero with a rational portion of
the reserve. -/
theorem restartZero (S : FaceModel U) (ha : Ample S.s.π S.s.C)
    (hc : ∃ δ : ℝ, 0 < δ ∧ δ • S.s.C ≤ Fraction S.s.B) : Restart S.s 0 := by
  obtain ⟨δ,hδ,hb⟩ := hc
  obtain ⟨d,hd,hd'⟩ := exists_rat_btwn hδ
  let A := (d : ℝ) • S.s.C
  have hA : A ≤ Fraction S.s.B := (smul_le_smul_of_nonneg_right hd'.le S.scaling.2).trans hb
  have hq : QCartier A := by
    refine qcOfRat S.s.fac fun P => ?_
    obtain ⟨e,he⟩ := ratOfQC S.scaling.1 P
    exact ⟨d*e,by rw [Rat.cast_mul,← he]; rfl⟩
  let i := Modification.identity S.s.X
  have hx := S.s.pair.1.2.1.1
  obtain ⟨M,hM,_⟩ := pullbackExists hx hx i S.s.D S.s.pair.1.2.1.2.2
  have same (D : Divisor S.s.X) : SameTransform i i D D := by
    intro E P Q hp hq
    rw [show Q = P from Subtype.ext (hq.symm.trans hp)]
  refine ⟨S.s.X,S.s.X,S.s.π,i,i,S.s.K,S.s.B,A,A,hx,S.s.proj,S.s.fac,S.s.pair,
    rfl,fun _ h => h,same _,?_,⟨M,M,hM,?_,le_rfl⟩,smul_nonneg hd.le S.scaling.2,hq,
    ampleScale ha hd,hA,same _,hA⟩
  · simpa using same S.s.B
  · simpa using hM

private theorem comparison {X : Variety k} {q : X.S ⟶ U.S} (φ : BirationalContraction q)
    (ψ : BirationalContraction φ.ρ) {R : Variety k}
    (a : Modification R φ.W) (b : Modification R ψ.W) (hR : IsNormal R.S)
    (he : a.f ≫ φ.b.f = b.f ≫ ψ.a.f) (hx : IsNormal X.S)
    {D : Divisor X} {G : Divisor φ.Y} {H : Divisor ψ.Y}
    (hD : RCartier D) (hG : RCartier G) (hH : RCartier H)
    {M N : Divisor φ.W} {V W : Divisor ψ.W}
    (hm : PullsTo φ.a D M) (hn : PullsTo φ.b G N) (hle : N ≤ M)
    (hv : PullsTo ψ.a G V) (hw : PullsTo ψ.b H W) (hl : W ≤ V) :
    ∃ A B, PullsTo (composeModification a φ.a) D A ∧
      PullsTo (composeModification b ψ.b) H B ∧ B ≤ A := by
  have hMr := pullRCartier φ.a hx φ.normalW hD hm
  have hNr := pullRCartier φ.b φ.normal φ.normalW hG hn
  have hVr := pullRCartier ψ.a φ.normal ψ.normalW hG hv
  have hWr := pullRCartier ψ.b ψ.normal ψ.normalW hH hw
  obtain ⟨M',hM',_⟩ := pullbackExists φ.normalW hR a M hMr
  obtain ⟨N',hN',_⟩ := pullbackExists φ.normalW hR a N hNr
  obtain ⟨V',hV',_⟩ := pullbackExists ψ.normalW hR b V hVr
  obtain ⟨W',hW',_⟩ := pullbackExists ψ.normalW hR b W hWr
  let i := composeModification a φ.b
  let j := composeModification b ψ.a
  have hi := pullbackComposite φ.b a i rfl φ.normal φ.normalW hR _ _ _ hG hn hN'
  have hj := pullbackComposite ψ.a b j rfl φ.normal ψ.normalW hR _ _ _ hG hv hV'
  rw [← modificationEqOfMap i j he] at hj
  have hmid := samePullback i φ.normal hR hG hi hj
  have ha : N' ≤ M' := sub_nonneg.mp (effectivePullback a φ.normalW hR (M-N) (M'-N')
    (realSub hMr hNr) (sub_nonneg.mpr hle) (pullsSub a hM' hN'))
  have hb : W' ≤ V' := sub_nonneg.mp (effectivePullback b ψ.normalW hR (V-W) (V'-W')
    (realSub hVr hWr) (sub_nonneg.mpr hl) (pullsSub b hV' hW'))
  exact ⟨M',W',pullbackComposite φ.a a _ rfl hx φ.normalW hR _ _ _ hD hm hM',
    pullbackComposite ψ.b b _ rfl ψ.normal ψ.normalW hR _ _ _ hH hw hW',hb.trans (hmid ▸ ha)⟩

/-- Preserve the comparison with the original ample part, even when
the scaling divisor itself ceases to be ample. -/
theorem Bare.restart (w : Bare S v) (h : Restart S.s 0) : Restart w.t 0 := by
  obtain ⟨X,T,q,l,r,L,G,A,A',hn,hq,hf,hd,he,hsmall,ht,hB,⟨M,N,hm,hn',hle⟩,
    ha,hAc,hA,hAf,htA,hA'⟩ := h
  rw [zero_smul,add_zero] at hB hn'
  let φ : BirationalContraction q :=
    ⟨S.s.X,S.s.pair.1.2.1.1,S.s.π,S.s.proj,T,hn,l,r,he,
      fun E hE => by_contra fun hh => hsmall E hh hE⟩
  let ψ := w.graph
  have hx := hd.1.2.1.1
  obtain ⟨R,a,b,hR,hcomm⟩ := commonModel φ.normal φ.b ψ.a
  let θ := composedContraction φ ψ a b hR hcomm
  have htrans {D : Divisor X} {B : Divisor S.s.X} {F : Divisor w.t.X}
      (h₁ : TransformsTo φ D B) (h₂ : TransformsTo ψ B F) : TransformsTo θ D F :=
    transformsComposed φ ψ a b hR hcomm h₁ h₂
  let χ : BirationalContraction w.f.f :=
    ⟨w.t.X,ψ.normal,w.g.f,w.g.projective,w.W,w.normal,w.a,w.b,w.comm,ψ.noExtraction⟩
  obtain ⟨V,hV,_⟩ := pullbackExists φ.normal w.normal w.a S.s.D S.s.pair.1.2.1.2.2
  obtain ⟨W,hW,_⟩ := pullbackExists ψ.normal w.normal w.b w.t.D w.t.pair.1.2.1.2.2
  have htD : TransformsTo χ (-S.s.D) (-w.t.D) := by
    intro E P Q hp hq'
    simp only [Stage.D,Finsupp.neg_apply,Finsupp.add_apply,w.canonical E P Q hp hq',
      w.transform.1 E P Q hp hq']
  have hl : W ≤ V := neg_le_neg_iff.mp (Directed.compare_ample χ w.f.projective φ.normal
    w.t.fac htD w.signs.1 (by simpa only [neg_one_smul] using pullsSmul w.a hV (-1))
    (by simpa only [neg_one_smul] using pullsSmul w.b hW (-1)))
  obtain ⟨M',N',hm',hn'',hle'⟩ := comparison φ ψ a b hR hcomm hx hd.1.2.1.2.2
    S.s.pair.1.2.1.2.2 w.t.pair.1.2.1.2.2 hm hn' hle hV hW hl
  obtain ⟨A'',hAt,_⟩ := transformUnique φ.normal ψ A'
  refine restartFromComparison θ hq hf w.t.fac L G A hd w.t.K w.t.B w.t.C A'' w.t.pair 0
    (htrans ht w.canonical) ?_ M' N' hm' ?_ hle' ha hAc hA hAf (htrans htA hAt) ?_
  · simpa using htrans hB w.transform.1
  · simpa using hn''
  · intro Q
    obtain ⟨E,P,hp,hQ⟩ := w.primeLift Q
    change A'' Q ≤ Fraction w.t.B Q
    rw [hAt E P Q hp hQ,Fraction,Finsupp.filter_apply,w.transform.1 E P Q hp hQ]
    simpa only [Fraction,Finsupp.filter_apply] using hA' P

end BCHM.BPF.Face
end
