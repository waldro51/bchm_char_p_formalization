module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.FirstModel
public import BCHM.Session4.ExRationalLC
public import BCHM.Session4.Mobile
public import BCHM.Session4.Lengths
import BCHM.Session5.NoHorizontal
import BCHM.Session5.JointStein
import BCHM.Session5.BigEffective
import BCHM.Session5.Vertices
import BCHM.Session5.MovContractions
import BCHM.Session2.ResolutionStalk
import Mathlib.Tactic.Module

/-! The second effective program, over the first Stein target.
We keep the marked graph through the final Stein contraction and
correct its polarizing divisor by the rational trivialization. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Second
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X U Y : Variety k} {π : X.S ⟶ U.S}
    {K B H D : Divisor X} {p : ℕ} [InductionBound.{u} p] [CharP k p]

theorem rationalTransform {φ : BirationalContraction π} {G : Divisor φ.Y}
    (hr : RationalDiv D) (ht : TransformsTo φ D G) : RationalDiv G := by
  intro Q
  obtain ⟨E,hE⟩ := (φ.b.primeOver φ.normal Q).exists
  let P : Prime X := ⟨_,φ.noExtraction E (by rw [hE]; exact Q.property)⟩
  rw [ht E P Q rfl hE]
  exact hr P

theorem nonPositiveTransform (hx : IsNormal X.S) (hd : RCartier D)
    {φ : BirationalContraction π} {G : Divisor φ.Y}
    (hn : NonPositive φ D G) : TransformsTo φ D G := by
  obtain ⟨M,hM,_,hp⟩ := pullbackExists hx φ.normalW φ.a D hd
  obtain ⟨N,hN,_,hq⟩ := pullbackExists φ.normal φ.normalW φ.b G hn.1
  intro E P Q ha hb
  obtain ⟨d,e,hd',he,_,heq⟩ := hn.2 E
  rw [← hq Q E hb,← hp P E ha,(hM E).unique hd' hx,(hN E).unique he φ.normal]
  exact heq (by rw [hb]; exact Q.property)

private theorem composeStein (hx : IsNormal X.S) (hc : Contraction π)
    (φ : BirationalContraction π) {G : Divisor φ.Y}
    (hn : NonPositive φ D G) (hg : Big φ.ρ G) (hs : SemiampleQ φ.ρ G) :
    ∃ (ψ : BirationalContraction π) (J : Divisor ψ.Y),
      Contraction ψ.ρ ∧ NonPositive ψ D J ∧ Ample ψ.ρ J := by
  obtain ⟨Z,g,q,L,hg',hq,he,hr,ha⟩ :=
    semiampleStein φ.projective φ.normal (fun _ : Fin 1 => G) (fun _ => hs)
  have ha' : Ample q (L 0) := by simpa using ha (fun _ => 1) (fun _ => zero_lt_one)
  have hb := bigRestrictionBirational φ.normal hg' q (hr 0).2 (he.symm ▸ hg)
  obtain ⟨a,rfl⟩ := Resolution.modification_of_birational g hg'.1 hb
  obtain ⟨J,hJ,hp⟩ := amplePull a hq hg'.2.1 ha' (hr 0).2
  let b := Resolution.compose a φ.b
  have hprime (E : Prime φ.W) (h : Order.coheight (b.f E.val) = 1) :
      Order.coheight (φ.b.f E.val) = 1 :=
    Resolution.coheight_one a hg'.2.1 _ h
  let ψ : BirationalContraction π :=
    ⟨Z,hg'.2.1,q,hq,φ.W,φ.normalW,φ.a,b,
      φ.overBase.trans (by rw [← he,← Category.assoc]; rfl),
      fun E hE => φ.noExtraction E (hprime E hE)⟩
  refine ⟨ψ,J,First.targetContraction hx hc ψ,⟨ampleReal hJ,fun E => ?_⟩,hJ⟩
  obtain ⟨d,e,hd,he',hle,heq⟩ := hn.2 E
  exact ⟨d,e,hd,(pullThrough hg'.2.1 φ.normal φ.normalW φ.b (ampleReal hJ) hn.1 hp E e).mp he',
    hle,fun hE => heq (hprime E hE)⟩

/-- A big rational adjoint with big boundary has a marked ample model.
Only the positive-dimensional base case of freeness enters. -/
theorem ampleModel (hp : p.Prime) (hd : InScope p X)
    (free : ∀ {T V : Variety k} {f : T.S ⟶ V.S} {K B : Divisor T},
      topologicalKrullDim T.S ≤ topologicalKrullDim X.S →
      InScope p T → Contraction f → 0 < topologicalKrullDim V.S → KltPair K B →
      QCartier (K+B) → Big f B → Nef f (K+B) → SemiampleQ f (K+B))
    (hf : QFactorial X) (hc : Contraction π) (hu : 0 < topologicalKrullDim U.S)
    (h : KltPair K B) (hr : RationalDiv (K+B)) (hb : Big π B) (hk : Big π (K+B)) :
    ∃ (ψ : BirationalContraction π) (J : Divisor ψ.Y),
      Contraction ψ.ρ ∧ NonPositive ψ (K+B) J ∧ Ample ψ.ρ J := by
  have hx := h.1.1
  obtain ⟨E,hE,he⟩ := bigEffective hx hk
  have heff : EffectiveClass π (K+B) :=
    ⟨E,hE,realCartierOfFactorial hf _,numericalOfLinear π hc.1 hx _ _ he⟩
  obtain ⟨φ,hfac,L,G,hL,htL,htG,hG,hklt,hneg,hn⟩ :=
    effectiveModel hc.1 hp hd hf K B h hb heff
  have ht := nonPositiveTransform hx h.1.2.2 hneg.1
  have hq := qcOfRat hfac (rationalTransform hr ht)
  have hdim : InScope p φ.Y :=
    ⟨hd.1,by rw [← dimensionOfModification φ.b,dimensionOfModification φ.a]; exact hd.2⟩
  have hpair : KltPair L G := ⟨⟨φ.normal,hL,hn.1⟩,hG,hklt⟩
  have hle : topologicalKrullDim φ.Y.S ≤ topologicalKrullDim X.S := by
    rw [← dimensionOfModification φ.b,dimensionOfModification φ.a]
  have hs := free hle hdim (First.targetContraction hx hc φ) hu hpair hq
    (bigTransform hc.1 hx φ B G hb htG) hn
  exact composeStein hx hc φ hneg.1 (bigTransform hc.1 hx φ _ _ hk ht) hs

/-- Perturb a relatively numerically trivial adjoint by a small rational
multiple of the effective big polarization. -/
theorem perturb (hp : p.Prime) (hc : Contraction π)
    (h : KltPair K B) (hr : RationalDiv (K+B)) (hn : NumEq π (K+B) 0)
    (hH : QCartier H) (he : 0 ≤ H) (hb : Big π H) :
    ∃ t : ℝ, 0 < t ∧ KltPair K (B + t • H) ∧ RationalDiv (K + (B + t • H)) ∧
      Big π (B + t • H) ∧ Big π (K + (B + t • H)) := by
  obtain ⟨ε,hε,hs⟩ := kltSmallAddition hp K B H h (realOfQ hH) he
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hε
  obtain ⟨A,ha,hle⟩ := hb
  have ht : Big π ((q : ℝ) • H) :=
    ⟨_,ampleScale ha hq,smul_le_smul_of_nonneg_left hle hq.le⟩
  refine ⟨q,hq,hs q hq.le hq'.le,?_,?_,?_⟩
  · rw [← add_assoc]
    refine ratAdd hr (fun P => ?_)
    obtain ⟨r,hr⟩ := ratOfQC hH P
    exact ⟨q*r,by rw [Finsupp.smul_apply,hr,smul_eq_mul,Rat.cast_mul]⟩
  · obtain ⟨M,hm,hM⟩ := ht
    exact ⟨M,hm,hM.trans (le_add_of_nonneg_left h.2.1)⟩
  · refine bigOfNumerical π hc.1 h.1.1 _ _ ?_ ht
    rw [NumEq,show (q : ℝ) • H - (K + (B + (q : ℝ) • H)) = -(K+B) by module]
    rw [NumEq,sub_zero] at hn
    exact ⟨by simpa using realSub realZero hn.1,
      fun C hv => by rw [degreeNeg h.1.1 C hn.1,hn.2 C hv,neg_zero]⟩

end BCHM.BPF.Second
end
