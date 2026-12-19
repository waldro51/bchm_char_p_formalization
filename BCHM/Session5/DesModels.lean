module

public import BCHM.Session5.DesPullback
public import BCHM.Session5.DesRestriction
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap

/-! Comparison of traces using pullbacks to common models. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Y W V U Z : Variety k}

/-- Composition, with the induced marking on the function fields. -/
def chainMod (b : Modification W Y) (a : Modification Y X) : Modification W X where
  f := b.f ≫ a.f
  projective := ⟨IsProjectiveMorphism.comp b.projective.1 a.projective.1,
    by rw [Category.assoc, a.projective.2, b.projective.2]⟩
  pull := a.pull.trans b.pull
  generic := by
    rw [← Category.assoc, b.generic, Category.assoc, a.generic, ← Category.assoc,
      ← Spec.map_comp]
    rfl

lemma cancelMod (a : Modification Y X) (b c : Modification W Y)
    (h : b.f ≫ a.f = c.f ≫ a.f) : b.f = c.f := by
  have := a.projective.1.isSeparated
  have := isDominant_fromSpecStalk_genericPoint W.S
  apply ext_of_isDominant_of_isSeparated a.f h (W.S.fromSpecStalk (genericPoint W.S))
  have hp : b.pull = c.pull := by
    ext y
    obtain ⟨x, rfl⟩ := a.pull.surjective y
    exact Resolution.pull_comp a b (chainMod c a) h x
  rw [b.generic, c.generic, hp]

lemma liftPrime (a : Modification Y X) (hx : IsNormal X.S) (Q : Prime X) :
    ∃ F : Prime Y, a.f F.val = Q.val := by
  obtain ⟨x, h⟩ := Resolution.surjective a Q.val
  exact ⟨⟨x, Resolution.coheight_one a hx x (by rw [h, Q.property])⟩, h⟩

lemma pullPush (a : Modification Y X) (hx : IsNormal X.S)
    {D : Divisor X} {G : Divisor Y} (h : PullsTo a D G) : PushesTo a G D := by
  intro P F hf
  obtain ⟨O, n, c, f, ho, _, hd, he⟩ := h F
  have hp : Order.coheight (a.f F.val) = 1 := by rw [hf, P.property]
  rw [he, hd P (hf ▸ ho)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ord, Resolution.ord_pull a hx _ hp, hf]; rfl

lemma equalImages {a : Modification W X} {b : Modification Y W} {c : Modification Y X}
    (hx : IsNormal X.S) (hw : IsNormal W.S) (hy : IsNormal Y.S)
    (h : b.f ≫ a.f = c.f) {D : Divisor X} {G : Divisor W} {H : Divisor Y}
    (hd : RCartier D) (hg : PullsTo a D G) (hh : PullsTo c D H) : PushesTo b H G := by
  obtain ⟨L, hl, hc, _⟩ := pullbackExists hx hw a D hd
  obtain rfl := equalPulls hx hw hd hg hl
  obtain ⟨J, hj, _, hp⟩ := pullbackExists hw hy b G hc
  rwa [equalPulls hx hy hd hh (pullbackComposite a b c h hx hw hy D G J hd hg hj)]

private lemma genericId (X : Variety k) (t : X.F) :
    X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S)) t = t := by
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

lemma restrictFunctionMod (a : Modification Y X) (t : X.F) (s : Y.F) :
    RestrictsFunction a.f t s ↔ a.pull t = s := by
  let η := genericPoint Y.S
  have h (z : X.S.presheaf.stalk (a.f η)) :
      a.pull (algebraMap (X.S.presheaf.stalk (a.f η)) X.S.functionField z) =
        a.f.stalkMap η z := (Resolution.stalk_comm a _ z).trans (genericId Y _)
  constructor
  · rintro ⟨z, rfl, rfl⟩
    exact h z
  · rintro rfl
    have he : a.f η = genericPoint X.S := by
      obtain ⟨x, hx⟩ := Resolution.surjective a (genericPoint X.S)
      exact ((show a.f η ⤳ genericPoint X.S from hx ▸ (genericPoint_specializes x).map
        a.f.continuous).antisymm (genericPoint_specializes _)).eq
    have ha : ∃ z : X.S.presheaf.stalk (a.f η),
        algebraMap (X.S.presheaf.stalk (a.f η)) X.S.functionField z = t := by
      rw [he]
      exact ⟨t, genericId X t⟩
    obtain ⟨z, hz⟩ := ha
    exact ⟨z, hz, (h z).symm.trans (congrArg a.pull hz)⟩

lemma properPull (a : Modification Y X) {D : Divisor X} {G : Divisor Y}
    (h : ProperRestriction a.f D G) : PullsTo a D G := by
  obtain ⟨n, c, A, _, rfl, h⟩ := h
  intro F
  obtain ⟨f, g, hfg, he⟩ := h F
  choose O hO ho using fun i => (hfg i).1
  let U : X.S.Opens := ⟨⋂ i, (O i : Set X.S), isOpen_iInter_of_finite fun i => (O i).isOpen⟩
  refine ⟨U, n, c, f, Set.mem_iInter.mpr hO, fun i => (ho i).1, ?_, ?_⟩
  · intro P hp
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finsupp.smul_apply, smul_eq_mul, (ho i).2 P (Set.mem_iInter.mp hp i)]
  · rw [he]
    exact Finset.sum_congr rfl fun i _ => by rw [(restrictFunctionMod a _ _).mp (hfg i).2.1]

lemma pullProper (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} {G : Divisor Y} (hd : RCartier D) (h : PullsTo a D G) :
    ProperRestriction a.f D G := by
  obtain ⟨n, c, A, hc, rfl⟩ := hd
  choose B hb _ _ using fun i => pullbackExists hx hy a (A i) (realOfCartier (hc i))
  rw [equalPulls hx hy ⟨n, c, A, hc, rfl⟩ h (pullsSum a hb c Finset.univ)]
  apply properSum _ c Finset.univ
  intro i
  refine ⟨1, fun _ => 1, fun _ => A i, fun _ => hc i, by simp, ?_⟩
  intro F
  obtain ⟨O, t, ho, ht, he⟩ := hc i (a.f F.val)
  have h' : LocalEquation (A i) (a.f F.val) t := ⟨O, ho, ht, he⟩
  obtain ⟨V, hv, _, hV⟩ := pullEquation hx hy (hc i) (hb i) h'
  exact ⟨fun _ => t, fun _ => a.pull t, fun _ =>
    ⟨h', (restrictFunctionMod a _ _).mpr rfl, (map_ne_zero a.pull).mpr ht⟩, by simpa using hV F hv⟩

variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

/-- Compute both traces on a common model over the graph of the chosen
positive part. The two composite maps to the lower marked variety agree,
and the coefficients above its codimension-one points agree by pushforward. -/
lemma movingTracePush {P : LimitProblem π ζ} {S : MovingSequence P} {i : ℕ}
    (a : Modification W X) (b : Modification Y W) (c : Modification Y X)
    (hw : IsNormal W.S) (hy : IsNormal Y.S) (h : b.f ≫ a.f = c.f)
    {A : Divisor W} {B : Divisor Y} (hA : MovingTrace S i a A) (hB : MovingTrace S i c B) :
    PushesTo b B A := by
  obtain ⟨R, d, u, L, hr, hd, hl, hL⟩ := hA
  obtain ⟨R', d', u', L', hr', hd', hl', hL'⟩ := hB
  obtain ⟨T, v, v', ht, hv⟩ := commonModel (S.T i).φ.normalW u u'
  have hcomm : (v'.f ≫ d'.f) ≫ b.f = v.f ≫ d.f := by
    apply cancelMod a (chainMod (chainMod v' d') b) (chainMod v d)
    change ((v'.f ≫ d'.f) ≫ b.f) ≫ a.f = (v.f ≫ d.f) ≫ a.f
    rw [Category.assoc, h, Category.assoc, hd', Category.assoc, hd,
      ← Category.assoc, ← hv, Category.assoc]
  let q := chainMod (chainMod v u) (S.T i).φ.b
  let D := (S.T i).D + S.t i • (S.T i).H
  have hD : RCartier D := (S.T i).neg.1.1
  obtain ⟨H, hh, _, _⟩ := pullbackExists (S.T i).φ.normal ht q D hD
  have hp : PushesTo v H L :=
    equalImages (a := chainMod u (S.T i).φ.b) (S.T i).φ.normal hr ht
      (Category.assoc _ _ _).symm hD (properPull _ hl) hh
  have hp' : PushesTo v' H L' := by
    refine equalImages (a := chainMod u' (S.T i).φ.b) (S.T i).φ.normal hr' ht
      ?_ hD (properPull _ hl') hh
    change v'.f ≫ u'.f ≫ (S.T i).φ.b.f = (v.f ≫ u.f) ≫ (S.T i).φ.b.f
    rw [← Category.assoc, hv]
  intro Q E he
  obtain ⟨F, hf⟩ := liftPrime (chainMod v' d') hy E
  change d'.f (v'.f F.val) = E.val at hf
  have hq : d.f (v.f F.val) = Q.val := by
    change (v.f ≫ d.f) F.val = Q.val
    rw [← hcomm, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hf, he]
  let N : Prime R := ⟨_, Resolution.coheight_one d hw (v.f F.val) (by rw [hq, Q.property])⟩
  let N' : Prime R' := ⟨_, Resolution.coheight_one d' hy (v'.f F.val) (by rw [hf, E.property])⟩
  exact (hL' E N' hf).symm.trans ((hp' N' F rfl).symm.trans ((hp N F rfl).trans (hL Q N hq)))

end BCHM.NV
end
end
