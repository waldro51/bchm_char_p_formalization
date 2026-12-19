module

public import BCHM.Session4.StageThresholdProgram
public import BCHM.Numerical
import BCHM.Session4.ExMarkedModification
import BCHM.Session4.ExFullFloorTransform
import BCHM.Session4.ExDimension
import BCHM.Session4.ExPullback
import BCHM.Session4.Mobile
import BCHM.Session4.DirRepresentative
import BCHM.Session4.DirRestart
import BCHM.Session5.Ample
import BCHM.Session1.ProjectiveAmple
import BCHM.Session1.FrameRelations
import BCHM.Session2.ResolutionStalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
A full floor of minimal support among those with nonpositive error has
movable relative adjoint. The shifted programs yield small maps, since
a contraction can only lose exceptional primes and those are marked
with coefficient one. Lowering the shifted boundary on its nef model
recovers a full floor for the same original pair.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4.FullProgram
open ExceptionalSteps Session1 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k} {K B : Divisor X}
    {a : Modification Y X} {p n : ℕ} [CharP k p]

def Minimal (R : FullFloor a K B) : Prop :=
  ∀ {Z : Variety k} {b : Modification Z X} (Q : FullFloor b K B), Q.error ≤ 0 →
    R.G.support.card ≤ Q.G.support.card

omit [IsAlgClosed k] in
theorem minimal (R : FullFloor a K B) (he : R.error ≤ 0) :
    ∃ (Z : Variety k) (b : Modification Z X) (Q : FullFloor b K B), Q.error ≤ 0 ∧ Minimal Q := by
  let P := fun t : ℕ => ∃ (Z : Variety k) (b : Modification Z X) (Q : FullFloor b K B),
    Q.error ≤ 0 ∧ Q.G.support.card = t
  have hx : ∃ t, P t := ⟨_,Y,a,R,he,rfl⟩
  obtain ⟨Z,b,Q,he',hq⟩ := Nat.find_spec hx
  refine ⟨Z,b,Q,he',fun {T c} D hD => ?_⟩
  rw [hq]
  exact Nat.find_min' hx ⟨T,c,D,hD,rfl⟩

omit [IsAlgClosed k] in
theorem smallOfMinimal (hx : IsNormal X.S) (R : FullFloor a K B) (hm : Minimal R)
    (φ : BirationalContraction a.f) (b : Modification φ.Y X) (hb : b.f = φ.ρ)
    {Q : FullFloor b K B} (he : Q.error ≤ 0) (ht : TransformsTo φ R.G Q.G) :
    SmallMap φ := by
  have hy := R.dlt.1.2.1.1
  have h (i : Q.G.support) : ∃ (j : R.G.support) (E : Prime φ.W),
      φ.a.f E.val = j.val.val ∧ φ.b.f E.val = i.val.val := by
    obtain ⟨E,hE⟩ := (φ.b.primeOver φ.normal i.val).exists
    let P : Prime Y := ⟨_,φ.noExtraction E (by rw [hE]; exact i.val.property)⟩
    have heq := ht E P i.val rfl hE
    have hp : P ∈ R.G.support := Finsupp.mem_support_iff.mpr
      (heq ▸ Finsupp.mem_support_iff.mp i.property)
    exact ⟨⟨P,hp⟩,E,rfl,hE⟩
  choose F w hA hB using h
  have hinj : Function.Injective F := by
    intro i j hij
    have heq := (φ.a.primeOver hy (F j).val).unique (hij ▸ hA i) (hA j)
    exact Subtype.ext (Subtype.ext ((hB i).symm.trans (heq.symm ▸ hB j)))
  have hsurj := ((Fintype.bijective_iff_injective_and_card F).mpr
    ⟨hinj,le_antisymm (Fintype.card_le_of_injective F hinj) (by simpa using hm Q he)⟩).2
  intro E hE
  let P : Prime Y := ⟨_,hE⟩
  by_cases hex : Exceptional a P
  · have hp : P ∈ R.G.support :=
      Finsupp.mem_support_iff.mpr (by rw [R.floor P hex]; exact one_ne_zero)
    obtain ⟨i,hi⟩ := hsurj ⟨P,hp⟩
    have hP : φ.a.f (w i).val = P.val := by rw [hA,hi]
    have heq := (φ.a.primeOver hy P).unique (show φ.a.f E.val = P.val from rfl) hP
    rw [heq,hB]
    exact i.val.property
  apply Resolution.coheight_one b hx
  rw [hb,← Scheme.Hom.comp_apply,← φ.overBase,Scheme.Hom.comp_apply]
  exact not_not.mp hex

private theorem movableOfNef {π : Y.S ⟶ X.S} {D : Divisor Y} (hy : IsNormal Y.S)
    (hn : Nef π D) : Movable π D := by
  refine ⟨hn.1,fun A ha => ?_⟩
  have h : Ample π (D+A) := by simpa using hn.2 A ha 1 one_pos
  obtain ⟨r,c,F,hF,he⟩ := h
  refine ⟨r+1,c,F,fun i => ⟨(hF i).1.le,mobileAmple hy (hF i).2⟩,?_⟩
  rw [← he,NumEq,sub_self]
  exact ⟨realZero,fun C _ => degreeZero hy C⟩

private theorem movableShift (next : MarkedWallInput (p := p) X) (stop : FloorStopInput p X)
    (hr : InRange p X) (h : SubPair K B) (hf : QFactorial X)
    (R : FullFloor a K B) (he : R.error ≤ 0) (hm : Minimal R)
    {C : Divisor Y} (hC : 0 ≤ C) (ha : Ample a.f C)
    (hB : Dlt R.L (R.G+C)) (hex : ∀ P, Exceptional a P → (R.G+C) P = 1)
    (v : ℝ) (hv : 0 < v) (hu : Nef a.f (R.L+(R.G+C)+v • C))
    (hlimit : ∀ t ∈ Set.Icc 0 v, Dlt R.L (R.G+C+t • C) ∧ C ≤ Fraction (R.G+C+t • C)) :
    Movable a.f (R.L+(R.G+C)) := by
  have hy := R.dlt.1.2.1.1
  have hr' : InRange p Y := ⟨hr.1,by rw [dimensionOfModification a]; exact hr.2⟩
  obtain ⟨φ,L,G,hfac,hdlt,hn,htL,htG,_⟩ :=
    BPF.dltNefOverBirationalWith next stop a hr' h.1 hf R.fac hB hex v hv hC hu ha hlimit
  let b := factorModification (composeModification φ.a a) φ.b φ.ρ φ.projective φ.overBase.symm
  obtain ⟨H,htH,_⟩ := transformUnique hy φ R.G
  have hHG : H ≤ G := by
    intro Q
    obtain ⟨E,hE⟩ := (φ.b.primeOver φ.normal Q).exists
    let P : Prime Y := ⟨_,φ.noExtraction E (by rw [hE]; exact Q.property)⟩
    rw [htH E P Q rfl hE,htG E P Q rfl hE,Finsupp.add_apply]
    exact le_add_of_nonneg_right (hC P)
  have hdlt' := Directed.dlt_lower hdlt (realCartierOfFactorial hfac _)
    (Directed.transform_nonneg φ htH R.dlt.1.1) hHG
  obtain ⟨D,hD,_,_⟩ := pullbackExists h.1 φ.normal b (K+B) h.2.2
  have htD := transformsOriginalPullback a φ b rfl h.1 hy h.2.2 R.pull hD
  obtain ⟨Q,_,hG,_,htE⟩ := fullFloorTransform a R φ b rfl L H D hdlt' hfac htL htH htD hD
  have he' : Q.error ≤ 0 := by
    apply neg_nonneg.mp
    apply Directed.transform_nonneg φ _ (neg_nonneg.mpr he)
    intro E P T hp hq
    rw [Finsupp.neg_apply,Finsupp.neg_apply,htE E P T hp hq]
  have hs := smallOfMinimal h.1 R hm φ b rfl he' (by rwa [hG])
  have ht : TransformsTo φ (R.L+(R.G+C)) (L+G) := by
    intro E P T hp hq
    rw [Finsupp.add_apply,Finsupp.add_apply,htL E P T hp hq,htG E P T hp hq]
  exact (smallNumerical a.f a.projective hy φ hs R.fac hfac _ _ _ _ ht ht).2.mpr
    (movableOfNef φ.normal hn)

/-- At a minimal full floor the unshifted adjoint is movable. For a given
ample test divisor choose the shift so small that the difference is
still ample, then use the shifted nef model. -/
theorem movableOfMinimal (hp : p.Prime) (next : MarkedWallInput (p := p) X)
    (stop : FloorStopInput p X) (hr : InRange p X) (h : SubPair K B) (hf : QFactorial X)
    (R : FullFloor a K B) (he : R.error ≤ 0) (hm : Minimal R) :
    Movable a.f (R.L+R.G) := by
  have hy := R.dlt.1.2.1.1
  obtain ⟨H,hH,_⟩ := effectiveAmple hy a.projective
  obtain ⟨C,_,v,_,hv,hC,ha,_,hu,hlim⟩ :=
    dltFloorScaling (a := a) hp R.L R.G R.dlt R.fac (-H) (cartier_neg hH.1)
      (by rw [neg_neg]; exact ampleOfCartier hH)
  refine ⟨R.dlt.1.2.1.2.2,fun A hA => ?_⟩
  obtain ⟨ε,hε,ho⟩ := ampleOpen a.f a.projective hy A C hA (realCartierOfFactorial R.fac _)
  have hv' : 0 < (v:ℝ) := Rat.cast_pos.mpr hv
  obtain ⟨δ,hδ,hle⟩ := exists_between (lt_min hε hv')
  have hA' := ho (-δ) (by rw [abs_neg,abs_of_pos hδ]; exact hle.trans_le (min_le_left _ _))
  have hδv := hle.trans_le (min_le_right _ _)
  let w := ((v:ℝ)-δ)/δ
  have hw : 0 < w := div_pos (sub_pos.mpr hδv) hδ
  have hwδ : δ+w*δ = (v:ℝ) := by rw [show w * δ = (v:ℝ)-δ from div_mul_cancel₀ _ hδ.ne']; ring
  have hd := hlim δ hδ.le hδv.le
  have hu' : Nef a.f (R.L+(R.G+δ • C)+w • (δ • C)) := by
    rw [smul_smul,add_assoc,add_assoc,←add_smul,hwδ,←add_assoc]
    exact nefOfAmple hu
  have hm' := movableShift next stop hr h hf R he hm (smul_nonneg hδ.le hC)
    (ampleScale ha hδ) hd.1 (fun P e => (hd.2 P).mpr (R.floor P e)) w hw hu' (by
      intro t ht
      have hlow : δ ≤ δ+t*δ := le_add_of_nonneg_right (mul_nonneg ht.1 hδ.le)
      have hhigh : δ+t*δ ≤ v := (add_le_add_right (mul_le_mul_of_nonneg_right ht.2 hδ.le) δ).trans_eq hwδ
      obtain ⟨hd',hF⟩ := hlim _ (hδ.le.trans hlow) hhigh
      rw [smul_smul,add_assoc,←add_smul]
      exact ⟨hd',shiftedFraction R.G C R.dlt.1.1 hC hδ hlow hF⟩)
  rw [show R.L+R.G+A = R.L+(R.G+δ • C)+(A+(-δ) • C) by rw [neg_smul]; abel]
  exact hm'.2 _ hA'

theorem movableFullFloorOfThrough (hp : p.Prime) (hr : InRange p X)
    (hd : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1)) (flip : PrimeFloorAt k p n)
    (h : SubPair K B) (hb : IsBoundary B) (hrat : RationalDiv B) (hf : QFactorial X) :
    ∃ (Y : Variety k) (a : Modification Y X) (R : FullFloor a K B),
      R.error ≤ 0 ∧ Movable a.f (R.L+R.G) := by
  obtain ⟨Y,a,L,G,F,hfac,hdlt,hK,hB,hfloor,hD,hF,_,_⟩ :=
    dltModificationOfThrough hp hr hd ih flip h hb hrat (.inl hf)
  let R : FullFloor a K B := ⟨L,G,hdlt,hfac,hK,hB,hfloor,L+G+F,hD⟩
  have he : R.error ≤ 0 := by
    change L+G-(L+G+F) ≤ 0
    rw [sub_add_eq_sub_sub,sub_self,zero_sub]
    exact neg_nonpos.mpr hF
  obtain ⟨Z,b,Q,he',hm⟩ := minimal R he
  exact ⟨Z,b,Q,he',movableOfMinimal hp (markedWallOfThrough hp hd ih flip)
    (floorStopOfThrough hp hd ih) hr h hf Q he' hm⟩

end BCHM.Session4.FullProgram
end
