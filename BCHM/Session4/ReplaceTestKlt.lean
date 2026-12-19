module

public import BCHM.Session4.ReplaceLocal
public import BCHM.Session4.ExRestoreExtraction
public import BCHM.Session4.OpenMargin
public import BCHM.Session4.PatchOrder
import BCHM.Session3.OpenModel
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Patch
open Session3.Open Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U W Z O : Variety k}
    {K B : Divisor X}

/-- A sole lc place disappears on any open missing its centre. -/
theorem away (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = Y.toSpec)
    (hy : IsNormal Y.S) {v : Place X} (h : OnlyPlace K B v)
    (hout : v.center ∉ Set.range i) : KltPair (divisor i K) (divisor i B) := by
  have hk := canonical i hi h.1.2.1.2.1
  have hr := onOpenReal i h.1.2.1.2.2
  rw [show divisor i (K+B) = divisor i K + divisor i B by ext; rfl] at hr
  refine ⟨⟨hy,hk,hr⟩,fun P => h.1.1 (prime i P),fun T ht a => ?_⟩
  obtain ⟨W,b,j,hw,hj,he⟩ := Session3.Open.extend i hi a ht
  obtain ⟨M,hm,hu⟩ := canonicalLift a hy ht _ hk
  refine ⟨M,hm.1,hm.2,fun E => ?_⟩
  obtain ⟨d,hd,hd'⟩ := h.1.2.2 W hw b (prime j E)
  have hpos : 0 < d := by
    apply lt_of_le_of_ne hd'
    intro hzero
    subst d
    have ho := h.2.2 ⟨W,hw,b,prime j E⟩ hd
    have hx := (compareMarkedPlace b hw (prime j E) v (fun t => (ho t).symm)
      h.1.2.1 hd h.2.1).1
    apply hout
    exact ⟨a.f E.val,(congrArg (fun f : T.S ⟶ X.S => f E.val) he.symm).trans hx⟩
  obtain ⟨N,hN,hp,hc⟩ := discrepancy a b i j hi he hd
  rw [hu N ⟨hN,hp⟩] at hc
  exact ⟨_,hc,by linarith⟩

/-- Restrict a test modification to an arbitrary open immersion at
the centre of the prime being tested. -/
theorem testChart (a : Modification W X) (hw : IsNormal W.S) (E : Prime W)
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = Y.toSpec)
    (hE : a.f E.val ∈ Set.range i) :
    ∃ (Z : Variety k) (b : Modification Z Y) (j : Z.S ⟶ W.S)
      (_ : IsNormal Z.S) (_ : IsOpenImmersion j) (Q : Prime Z),
      j ≫ a.f = b.f ≫ i ∧ j Q.val = E.val := by
  let V := i.opensRange
  have hv : (V : Set X.S).Nonempty := ⟨a.f E.val,hE⟩
  have ht : ((a.f ⁻¹ᵁ V) : Set W.S).Nonempty := ⟨E.val,hE⟩
  let Z := openPart W (a.f ⁻¹ᵁ V) ht
  let j : Z.S ⟶ W.S := (a.f ⁻¹ᵁ V).ι
  let e := i.isoOpensRange
  let f : Z.S ⟶ Y.S := (a.f ∣_ V) ≫ e.inv
  obtain ⟨c,hc⟩ := openModel a V hv ht
  have he' : e.inv ≫ i = V.ι := by
    calc
      e.inv ≫ i = e.inv ≫ e.hom ≫ V.ι := congrArg (fun g => e.inv ≫ g) i.isoOpensRange_hom_ι.symm
      _ = V.ι := by simp
  have he : j ≫ a.f = f ≫ i := by
    change (a.f ⁻¹ᵁ V).ι ≫ a.f = ((a.f ∣_ V) ≫ e.inv) ≫ i
    rw [Category.assoc,he',morphismRestrict_ι]
  have hp : ProjectiveOver f := by
    refine ⟨?_,?_⟩
    · change IsProjectiveMorphism ((a.f ∣_ V) ≫ e.inv)
      exact IsProjectiveMorphism.of_iso (Iso.refl _) e.symm (by simp [hc]) c.projective.1
    · rw [← hi,← Category.assoc,← he,Category.assoc,a.projective.2]
  obtain ⟨b,hb⟩ := Resolution.modification_of_birational f hp (by
    change IsBirational ((a.f ∣_ V) ≫ e.inv)
    exact (a.birational.morphismRestrict V).comp
      (birational (Y := openPart X V hv) (X := Y) e.inv))
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (a.f ⁻¹ᵁ V).ι)
  obtain ⟨Q,hQ⟩ := primePreimage j E ⟨⟨E.val,hE⟩,rfl⟩
  exact ⟨Z,b,j,normalOpenPart W hw _,this,Q,hb.symm ▸ he,hQ⟩

theorem checkPrime (a : Modification W X) (hw : IsNormal W.S)
    (E : Prime W) {M D : Divisor W}
    (hm : IsCanonical M) (hM : PushesTo a M K) (hD : PullsTo a (K+B) D)
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = Y.toSpec)
    (hE : a.f E.val ∈ Set.range i) (h : KltPair (divisor i K) (divisor i B)) :
    D E < 1 + M E := by
  obtain ⟨Z,b,j,hz,hj,Q,he,hQ⟩ := testChart a hw E i hi hE
  have hj' : j ≫ W.toSpec = Z.toSpec := by
    rw [← a.projective.2,← Category.assoc,he,Category.assoc,hi,b.projective.2]
  have hu := canonical j hj' hm
  have hp := pushOpen b a i j he hM
  obtain ⟨N,hN,hp',ht⟩ := h.2.2 Z hz b
  obtain rfl := (canonicalLift b h.1.1 hz _ h.1.2.1).unique ⟨hu,hp⟩ ⟨hN,hp'⟩
  obtain ⟨d,hd,hlt⟩ := ht Q
  have hc := coeffOnOpen b a i j he (hD (prime j Q))
  rw [show divisor i (K+B) = divisor i K + divisor i B by ext; rfl] at hc
  rw [← (show prime j Q = E from Subtype.ext hQ),hc.unique hd h.1.1]
  exact hlt

theorem kltCharts (hx : IsNormal X.S) (hk : IsCanonical K) (hr : RCartier (K+B))
    (i : Y.S ⟶ X.S) (j : O.S ⟶ X.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (hi : i ≫ X.toSpec = Y.toSpec) (hj : j ≫ X.toSpec = O.toSpec)
    (he : Set.range i ∪ Set.range j = Set.univ)
    (h : KltPair (divisor i K) (divisor i B)) (g : KltPair (divisor j K) (divisor j B)) :
    KltPair K B := by
  refine ⟨⟨hx,hk,hr⟩,?_,fun W hw a => ?_⟩
  · intro P
    rcases he.symm.subset (Set.mem_univ P.val) with hp|hp
    · obtain ⟨Q,hQ⟩ := primePreimage i P hp
      rw [← (show prime i Q = P from Subtype.ext hQ)]
      exact h.2.1 Q
    · obtain ⟨Q,hQ⟩ := primePreimage j P hp
      rw [← (show prime j Q = P from Subtype.ext hQ)]
      exact g.2.1 Q
  obtain ⟨M,⟨hm,hM⟩,_⟩ := canonicalLift a hx hw K hk
  obtain ⟨D,hD,_⟩ := pullbackExists hx hw a (K+B) hr
  refine ⟨M,hm,hM,fun E => ⟨_,hD E,?_⟩⟩
  rcases he.symm.subset (Set.mem_univ (a.f E.val)) with hp|hp
  · exact checkPrime a hw E hm hM hD i hi hp h
  · exact checkPrime a hw E hm hM hD j hj hp g

end BCHM.BPF.Patch
end
