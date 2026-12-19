module

public import BCHM.Session2.ResolutionPencilWeights
import BCHM.Session2.ResolutionPencilTransfer
import BCHM.Session2.ChartOpen
import BCHM.Session2.Subboundary
import BCHM.Session4.ExDltComparison
import BCHM.Session4.DirRestart
import BCHM.Session4.Lines
import BCHM.Session5.Relative
import BCHM.Session5.Twists
import BCHM.Session5.Principal
import BCHM.Session5.MovContractions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The pencil weight is relatively proportional to the plt adjoint.
On the small ample model the traces of both axes are relatively trivial.
The discrepancy comparison therefore preserves the dlt condition along
the remaining floor. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn
open Session4 Session1
variable {k : Type u} [Field k] {X Y Z W : Variety k}

private theorem relPull (a : Modification X W) (hx : IsNormal X.S) (hw : IsNormal W.S)
    {A : Divisor W} {M : Divisor X} (hA : Cartier A) (hM : PushesTo a M A)
    (ha : Small a) : RelLinEq a.f M 0 := by
  obtain ⟨L,f,hf,hu⟩ := BPF.lineOfCartier hw hA
  have ht : BaseTwist (𝟙 W.S) A := by
    refine ⟨hA,L.I,L.V,f,L.cover,?_,L.u,L.cocycle,?_⟩
    · intro i
      simpa using hf i
    · intro i j h
      have : Nonempty (L.V i ⊓ L.V j : W.S.Opens) := by simpa using h
      exact hu i j
  obtain ⟨H,hH,hp⟩ := Session5.upTwist a hw hx ht
  rw [Category.comp_id] at hH
  have he : H = M := by
    ext P
    let Q : Prime W := ⟨_,ha P⟩
    exact (hp.pushesTo hw hx Q P rfl).trans (hM Q P rfl).symm
  exact he ▸ RelLinEq.ofTwist hH

theorem dlt_of_plt [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {K G : Divisor Y} (h : Plt K G) : Dlt K G := by
  choose V hV hsnc using fun P => Refinement.snc_at_prime hp h.1.2.1.1 P G
  refine ⟨h.1,⨆ P, V P,fun x hx => ?_,fun Z hz a E he => ?_⟩
  · obtain ⟨P,hP⟩ := Opens.mem_iSup.mp hx
    exact hsnc P x hP
  · by_cases hc : Order.coheight (a.f E.val) = 1
    · exact Opens.mem_iSup.mpr ⟨⟨_,hc⟩,hV _⟩
    exact (lt_irrefl _ (h.2 Z hz a E hc 0 he)).elim

theorem dltOfSmall [IsAlgClosed k] (a : Modification X W) (b : Modification Y W)
    (hw : IsNormal W.S) (hx : IsNormal X.S) (hy : IsNormal Y.S) (ha : Small a)
    (hb : Small b) (hf : QFactorial X)
    {K Θ : Divisor X} {L G : Divisor Y} (h : Dlt K Θ) (hL : IsCanonical L)
    (hK : ∀ P Q, a.f P.val = b.f Q.val → K P = L Q)
    (hG : ∀ P Q, a.f P.val = b.f Q.val → Θ P = G Q)
    (hneg : Ample a.f (-(K+Θ))) (hpos : Ample b.f (L+G)) : Dlt L G := by
  obtain ⟨U,r,s,hu,he⟩ := commonModel hw a b
  have hpt (E : Prime U) : a.f (r.f E.val) = b.f (s.f E.val) :=
    congrArg (fun u : U.S ⟶ W.S => u E.val) he
  let φ : BirationalContraction a.f :=
    ⟨Y,hy,b.f,b.projective,U,hu,r,s,he,fun E hE =>
      Resolution.coheight_one a hw _ (by rw [hpt]; exact hb ⟨_,hE⟩)⟩
  let ψ : BirationalContraction b.f :=
    ⟨X,hx,a.f,a.projective,U,hu,s,r,he.symm,fun E hE =>
      Resolution.coheight_one b hw _ (by rw [← hpt]; exact ha ⟨_,hE⟩)⟩
  have ht {A : Divisor X} {H : Divisor Y} (ha : ∀ P Q, a.f P.val = b.f Q.val → A P = H Q) :
      TransformsTo φ A H := by
    intro E P Q hP hQ
    apply (ha P Q _).symm
    change a.f P.val = b.f Q.val
    rw [← hP,← hQ]
    exact hpt E
  have ht' : TransformsTo ψ (L+G) (K+Θ) := by
    intro E P Q hP hQ
    exact congrArg₂ (·+·) (ht hK E Q P hQ hP).symm (ht hG E Q P hQ hP).symm
  obtain ⟨M,hM,_,_⟩ := pullbackExists hx hu r _ h.1.2.1.2.2
  obtain ⟨N,hN,_,_⟩ := pullbackExists hy hu s _ (ampleReal hpos)
  have hle := Directed.compare_ample ψ b.projective hy hf ht' hpos hN hM
  exact dltFromAmpleComparison a φ b rfl (NV.contractionOfModification a hw)
    (NV.contractionOfModification b hw) h hL (ampleReal hpos)
    (ht hK) (ht hG) hneg hpos hM hN hle

variable {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C} {B : Pencil J}
namespace Data
variable (R : Data B)

def Match (M : Divisor B.Y) (H : Divisor R.Z) : Prop :=
  ∀ (P : Prime B.Y) (Q : Prime R.Z), B.f.f P.val = R.a.f Q.val → M P = H Q

theorem matched (M : Divisor B.Y) : ∃ H, R.Match M H := by
  obtain ⟨G,hG,_⟩ := pushforwardUnique B.f B.gw.1 B.gx.1 M
  let c (Q : Prime R.Z) : Prime B.V := ⟨_,R.small Q⟩
  have hi : Function.Injective c := fun Q Q' he =>
    (R.a.primeOver B.gw.1 (c Q')).unique (congrArg Subtype.val he) rfl
  exact ⟨G.comapDomain c hi.injOn,fun P Q e => hG (c Q) P e⟩

theorem matchedCanonical [IsAlgClosed k] (hb : B.Properties)
    {K : Divisor B.Y} (h : IsCanonical K) :
    ∃ L, IsCanonical L ∧ R.Match K L := by
  obtain ⟨G,hG,_⟩ := pushforwardUnique B.f B.gw.1 B.gx.1 K
  obtain ⟨L,⟨hL,hL'⟩,_⟩ := canonicalLift R.a B.gw.1 R.normal G
    (canonicalPush B.f B.gx.1 B.gw.1 h hG)
  exact ⟨L,hL,fun P Q e => (hG ⟨_,hb.2.1 P⟩ P rfl).trans
    (hL' ⟨_,hb.2.1 P⟩ Q e.symm).symm⟩

theorem relOfMatch {M : Divisor B.Y} {H : Divisor R.Z} (h : R.Match M H)
    (hp : QPrincipal M) : RelLinEq R.a.f H 0 := by
  obtain ⟨n,f,hn,hf⟩ := hp
  refine relDiv hn (RelLinEq.ofTwist (Session5.principalTwist (f := R.field f)
    ⟨(map_ne_zero _).mpr hf.1,fun Q => ?_⟩ R.a.f))
  obtain ⟨P,hP⟩ := (B.f.primeOver B.gw.1 ⟨_,R.small Q⟩).exists
  rw [R.ord_eq P Q hP,← hf.2,Finsupp.nsmul_apply,Finsupp.nsmul_apply,h P Q hP]

theorem poleOfMatch (hb : B.Properties) {M : Divisor B.Y} {H : Divisor R.Z}
    (h : R.Match M H) {n : ℕ} (hn : 0 < n) {z : B.V.F}
    (hz : z ≠ 0) (hreg : ∀ y : B.V.S, Reg y z ∨ Reg y z⁻¹)
    (hp : Pole (B.f.pull z) (n • M)) : RelLinEq R.a.f H 0 := by
  obtain ⟨A,hA⟩ := poleExists hz
  refine relDiv hn (relPull R.a R.normal B.gw.1 (hA.generated B.gw.1 hz hreg B.s.f).1
    (fun V Q he => ?_) R.small)
  obtain ⟨P,hP⟩ := (B.f.primeOver B.gw.1 V).exists
  rw [Finsupp.nsmul_apply,← h P Q (hP.trans he.symm),← Finsupp.nsmul_apply,hp,
    B.f.ord_pull B.gw.1 B.gx.1 P V hP,hA]

theorem axes (hb : B.Properties) (S T : Prime B.Y) (hst : S ≠ T)
    (hμ : Principal (J.l • T.divisor - J.m • S.divisor) (B.r.pull J.μ))
    {U V : Divisor R.Z} (hS : R.Match S.divisor U) (hT : R.Match T.divisor V) :
    RelLinEq R.a.f U 0 ∧ RelLinEq R.a.f V 0 := by
  let z := B.s.pull (D.f.pull.symm J.μ)
  have hz : B.f.pull z = B.r.pull J.μ := by
    unfold z
    rw [Modification.pull_comp B.s B.f
      (composeModification B.r D.f) B.comm,← Modification.pull_comp D.f B.r _ rfl,
      D.f.pull.apply_symm_apply]
  have hz0 : z ≠ 0 := (map_ne_zero _).mp (by rw [hz]; exact hμ.1 : B.f.pull z ≠ 0)
  have hu : RelLinEq R.a.f U 0 := by
    refine R.poleOfMatch hb hS J.pos.1 hz0 B.gw.2.1 ?_
    intro P
    rw [hz,← hμ.2 P,Finsupp.sub_apply]
    by_cases h : S = P
    · subst P
      simp [Prime.divisor,hst.symm,nsmul_eq_mul]
    have hn : 0 ≤ J.l • T.divisor := smul_nonneg (Nat.zero_le _) (primeEffective _)
    have he : (J.m • S.divisor) P = 0 := by simp [Prime.divisor,h]
    rw [he,sub_zero,max_eq_right (neg_nonpos.mpr (hn P))]
  have he := R.relOfMatch (H := J.l • V - J.m • U) (M := J.l • T.divisor - J.m • S.divisor)
    (fun P Q eq => by simp [hS P Q eq,hT P Q eq]) ⟨1,B.r.pull J.μ,one_pos,by simpa using hμ⟩
  refine ⟨hu,relDiv J.pos.2 ?_⟩
  exact (he.add (hu.smul (J.m : ℝ))).congrDiff (by
    rw [Nat.cast_smul_eq_nsmul,smul_zero,sub_add_cancel,add_zero])

theorem transformedAmple [IsAlgClosed k] (hb : B.Properties)
    (S T : Prime B.Y) (hst : S ≠ T)
    (hS : PullsTo B.r D.S.divisor (S.divisor + J.a • B.E.divisor))
    (hμ : Principal (J.l • T.divisor - J.m • S.divisor) (B.r.pull J.μ))
    (K Δ : Divisor B.Y)
    (hp : PullsTo B.r (D.K + D.S.divisor + D.A.divisor + D.B)
      (K + S.divisor + T.divisor + B.E.divisor + Δ))
    (δ : ℝ) (L G : Divisor R.Z) (hK : R.Match K L)
    (hG : R.Match ((1-δ) • (S.divisor + T.divisor) + B.E.divisor + Δ) G) :
    Ample R.a.f (L+G) := by
  obtain ⟨U,hU⟩ := R.matched S.divisor
  obtain ⟨V,hV⟩ := R.matched T.divisor
  obtain ⟨hu,hv⟩ := R.axes hb S T hst hμ hU hV
  obtain ⟨E,hE⟩ := R.matched (S.divisor + J.a • B.E.divisor)
  have hp' := pullsSub B.r hp (pullsSmul B.r hS (D.κ : ℝ))
  have ht' := pullsSub B.r hS B.pull
  have ht := pullRelation B.r D.dlt.1.2.1.1
    (show QPrincipal (D.S.divisor - C.P) from ⟨1,C.t,one_pos,by simpa using C.divt⟩) ht'
  have he : RelLinEq R.a.f (E-R.M) 0 :=
    R.relOfMatch (fun P Q eq => by simp only [Finsupp.sub_apply,hE P Q eq,R.coeff P Q eq]) ht
  let c := (D.κ : ℝ)
  have hrel : RelLinEq R.a.f (L+G+δ • (U+V)-c • E) 0 := by
    apply R.relOfMatch _ (pullRelation B.r D.dlt.1.2.1.1 D.adjoint hp')
    intro P Q eq
    rw [Finsupp.sub_apply,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,hE P Q eq]
    simp only [Finsupp.add_apply,Finsupp.smul_apply,hK P Q eq,← hG P Q eq,← hU P Q eq,
      ← hV P Q eq,c,smul_eq_mul]
    ring
  refine ampleOfRelation R.a R.normal R.ample (c := c) (by unfold c; exact_mod_cast D.pos) ?_
  apply ((hrel.add (he.smul c)).sub ((hu.add hv).smul δ)).congrDiff
  simp only [smul_zero,add_zero,sub_zero,smul_sub]
  abel

theorem dltOfStep [IsAlgClosed k] (hb : B.Properties)
    {K Θ : Divisor B.Y} {L G : Divisor R.Z}
    (h : Dlt K Θ) (hL : IsCanonical L) (hK : R.Match K L) (hG : R.Match Θ G)
    (hneg : Ample B.f.f (-(K+Θ))) (hpos : Ample R.a.f (L+G)) : Dlt L G := by
  exact dltOfSmall B.f R.a B.gw.1 B.gx.1 R.normal hb.2.1 R.small hb.1 h hL hK hG hneg hpos

theorem boundary [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hb : B.Properties) :
    ∃ L G, Dlt L G ∧ G R.F = 1 := by
  have hB := hb
  obtain ⟨_,_,_,_,_,_,_,S,T,hS,hT,hS',_,hμ,K,Δ,hK,_,_,hz,hpull,h⟩ := hB
  have hst : S ≠ T := fun he => D.distinct (Subtype.ext
    (hS.symm.trans ((congrArg (fun P : Prime B.Y => B.r.f P.val) he).trans hT)))
  have hse : S ≠ B.E := by
    intro he
    have hc := D.S.property
    rw [← hS,he,B.exceptional,C.codim] at hc
    exact (by decide : (2 : WithTop ℕ) ≠ 1) hc
  have hte : T ≠ B.E := by
    intro he
    have hc := D.A.property
    rw [← hT,he,B.exceptional,C.codim] at hc
    exact (by decide : (2 : WithTop ℕ) ≠ 1) hc
  let δ := (1/2 : ℚ)
  let Θ := (1 - (δ : ℝ)) • (S.divisor + T.divisor) + B.E.divisor + Δ
  have hh : Plt K Θ ∧ Ample B.f.f (-(K+Θ)) := h δ (by unfold δ; norm_num) (by unfold δ; norm_num)
  obtain ⟨L,hL,hL'⟩ := R.matchedCanonical hb hK
  obtain ⟨G,hG⟩ := R.matched Θ
  have hpos := R.transformedAmple hb S T hst hS' hμ K Δ hpull δ L G hL' hG
  exact ⟨L,G,R.dltOfStep hb (dlt_of_plt hp hh.1) hL hL' hG hh.2 hpos,by
    rw [← hG _ _ R.floor]
    simp [Θ,Prime.divisor,hse,hte,hz]⟩

end Data
end BCHM.Comparison.PencilReturn
end
end
