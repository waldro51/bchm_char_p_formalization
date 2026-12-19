module

public import BCHM.Session5.LateEstimate
public import BCHM.Session5.LateFibre
public import BCHM.LimitSteps
import BCHM.Session5.DesRank
import BCHM.Session5.DesMixed
import BCHM.Session5.MovNef
import BCHM.Session5.MovCovers
import BCHM.Session1.Linear

/-! Once the exceptional primes stabilize, the strict transform on any
late model can be compared directly to the later mixed degrees. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.GeneralFibre
open Session1 Increment
variable {k : Type u} [Field k] {X U Y W F G T Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}

lemma stablePush (S : MovingSequence P) {i j : ℕ}
    (hs : Lost (S.T j).φ = Lost (S.T i).φ)
    (v : Modification Y (S.T i).φ.W) (c : Modification Y (S.T j).φ.W)
    (b : Modification Y (S.T i).φ.Y)
    (ha : v.f ≫ (S.T i).φ.a.f = c.f ≫ (S.T j).φ.a.f)
    (hb : v.f ≫ (S.T i).φ.b.f = b.f)
    {L : Divisor Y} (h : PullsTo (chainMod c (S.T j).φ.b) ((S.T j).D + S.t j • (S.T j).H) L) :
    PushesTo b L ((S.T i).D + S.t j • (S.T i).H) := by
  let φ := (S.T i).φ
  let ψ := (S.T j).φ
  intro E A hA
  have hq : φ.b.f (v.f A.val) = E.val :=
    (congrArg (fun m : Y.S ⟶ φ.Y.S => m A.val) hb).trans hA
  have h1 : Order.coheight (φ.b.f (v.f A.val)) = 1 := by rw [hq,E.property]
  let M : Prime φ.W := ⟨v.f A.val,Resolution.coheight_one φ.b φ.normal _ h1⟩
  let R : Prime X := ⟨_,φ.noExtraction M h1⟩
  have hn : R ∉ Lost ψ := by
    rw [show Lost ψ = Lost φ from hs]
    exact fun h => ((strictPrime (φ:=φ) P.normal M R rfl).mp h) h1
  have hc : ψ.a.f (c.f A.val) = R.val := congrArg (fun m : Y.S ⟶ X.S => m A.val) ha.symm
  have h2 : Order.coheight (ψ.a.f (c.f A.val)) = 1 := by rw [hc,R.property]
  let N : Prime ψ.W := ⟨c.f A.val,Resolution.coheight_one ψ.a P.normal _ h2⟩
  let B : Prime ψ.Y := ⟨ψ.b.f N.val,by_contra fun h => hn ⟨N,hc,h⟩⟩
  rw [pullPush _ ψ.normal h B A rfl,Finsupp.add_apply,Finsupp.add_apply,
    Finsupp.smul_apply,Finsupp.smul_apply,(S.T i).td M R E rfl hq,(S.T i).th M R E rfl hq,
    (S.T j).td N R B hc rfl,(S.T j).th N R B hc rfl]

variable [IsAlgClosed k]

lemma nefFibreRestriction (G : Polarized π) (ht : IsNormal T.S)
    {f : T.S ⟶ G.Y.S} (hf : f ≫ G.Y.toSpec = T.toSpec)
    (hv : ∀ x y, G.ρ (f x) = G.ρ (f y))
    {N : Divisor T} (hN : Restricts f G.L N) : AbsNef N := by
  refine ⟨tgt hN,fun C => ?_⟩
  rcases restrictDegree G.normalY ht _ hf hN C with h|⟨D,he,hD⟩
  · exact h.ge
  rw [hD]
  refine (amplePositiveDegree G.normalY D G.ample ?_).le
  intro x y
  obtain ⟨a,ha⟩ := he.le (Set.mem_range_self x)
  obtain ⟨b,hb⟩ := he.le (Set.mem_range_self y)
  rw [← ha,← hb]
  exact hv _ _

lemma mixedBelow (M : Polarized π) (hπ : ProjectiveOver π)
    {f : F.S ⟶ X.S} (hf : f ≫ X.toSpec = F.toSpec)
    (hv : ∀ x y, π (f x) = π (f y)) (hn : IsNormal F.S) (hp : IsHProjective F.toSpec)
    (m : Modification F G) (hg : IsNormal G.S) {H : Divisor G} {A B : Divisor F}
    (hh : AbsAmple H) (ha : PullsTo m H A) (hb : AbsAmple B) (hs : AbsAmple (A+B))
    {d : ℝ} (hd : MixedDegree M f (A+B) d) :
    ∃ d' ≤ d, MixedDegree M f A d' := by
  obtain ⟨T,u,v,N,L,n,I,ht,hv',hη,hN,hL,rfl⟩ := hd
  have pt : IsHProjective T.toSpec := by
    rw [← u.projective.2]
    exact IsProjectiveMorphism.comp u.projective.1 hp
  have he : (v ≫ M.b) ≫ M.ρ = u.f ≫ f ≫ π := by
    rw [Category.assoc,M.compatible,← Category.assoc,hv',Category.assoc]
  have hfk : (v ≫ M.b) ≫ M.Y.toSpec = T.toSpec := by
    rw [← M.projective.2,← Category.assoc,he,Category.assoc,Category.assoc,hπ.2,hf,u.projective.2]
  have hnef := nefFibreRestriction M ht hfk (fun x y => by
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,he]
    exact hv _ _) hN
  obtain ⟨U,hU,_,_⟩ := pullbackExists hn ht u _ (nefPull hg hn m hh ha).1
  obtain ⟨V,hV,_,_⟩ := pullbackExists hn ht u _ (absReal hb)
  have hUV : PullsTo u (A+B) (U+V) := by
    simpa using pullbackLinear u _ _ _ _ hU hV 1
  obtain rfl := equalPulls hn ht (absReal hs) hL hUV
  have hu := pullbackComposite m u (chainMod u m) rfl hg hn ht _ _ _ (absReal hh) ha hU
  exact ⟨q I N U,monoNef ht pt I (nefPull hg ht _ hh hu) (nefPull hn ht u hb hV)
    (nefPull hn ht u hs hUV) hnef, T,u,v,N,U,n,I,ht,hv',hη,hN,hU,rfl⟩

set_option maxHeartbeats 1200000 in
lemma stableBound (S : MovingSequence P) {j i : ℕ}
    (hs : Lost (S.T i).φ = Lost (S.T j).φ)
    (v₀ : Modification W (S.T j).φ.W) (B : Modification W (S.T j).φ.Y)
    (hB : v₀.f ≫ (S.T j).φ.b.f = B.f)
    (b : Modification Y W) (c : Modification Y (S.T i).φ.W)
    (hy : IsNormal Y.S) (h : b.f ≫ (v₀.f ≫ (S.T j).φ.a.f) = c.f ≫ (S.T i).φ.a.f)
    {e : F.S ⟶ W.S} (he : ProjectiveOver e) (hf : IsNormal F.S)
    (pf : IsHProjective F.toSpec) (hiso : ∀ x : F.S, Order.coheight x ≤ 1 → IsoAt b.f (e x))
    (hv : ∀ x y : F.S, π ((v₀.f ≫ (S.T j).φ.a.f) (e x)) = π ((v₀.f ≫ (S.T j).φ.a.f) (e y)))
    (m₀ : Modification F G) (hg : IsNormal G.S) (pg : IsHProjective G.toSpec)
    (g : G.S ⟶ (S.T j).φ.Y.S) (hmg : e ≫ B.f = m₀.f ≫ g)
    (hiso' : ∀ x : G.S, Order.coheight x ≤ 1 → IsoAt (chainMod b B).f (g x))
    {n : ℕ} (J : IntersectionForm G (n+1)) {H : Divisor G} (hh : AbsAmple H) (ch : Cartier H)
    {H' : Divisor F} (hh' : PullsTo m₀ H H')
    {d : ℝ} (hd : MixedDegree (S.total i) (e ≫ v₀.f ≫ (S.T j).φ.a.f) H' d) :
    ∃ E, Restricts g ((S.T j).D + S.t i • (S.T j).H) E ∧ 0 ≤ E ∧ q J E H ≤ d := by
  let a := chainMod v₀ (S.T j).φ.a
  obtain ⟨T,u,v,N,A,m,I,ht,hv',hη,hN,hA,rfl⟩ := hd
  have htn : topologicalKrullDim T.S = (n+1 : ℕ) :=
    (modelDimension (chainMod u m₀)).trans J.dimension
  have hm : m+1 = n+1 := by exact_mod_cast I.dimension.symm.trans htn
  obtain rfl := Nat.succ.inj hm
  have pt : IsHProjective T.toSpec := by
    rw [← u.projective.2]
    exact IsProjectiveMorphism.comp u.projective.1 pf
  change T.S ⟶ (S.T i).φ.W.S at v
  let φ := (S.T i).φ
  let k' := chainMod c φ.b
  let r := v ≫ φ.b.f
  change v ≫ φ.a.f = u.f ≫ e ≫ a.f at hv'
  have hsq : Square (chainMod b B) k' (chainMod u m₀) g r := by
    obtain ⟨_,R,z,p,h₁,h₂⟩ := buildSquare φ a b c h e he hiso u v hv' hη
    refine ⟨hiso',R,z,p,?_,h₂⟩
    change p ≫ b.f ≫ B.f = z.f ≫ (u.f ≫ m₀.f) ≫ g
    rw [← Category.assoc,h₁,Category.assoc,Category.assoc,hmg,Category.assoc]
  have hover : r ≫ φ.ρ = u.f ≫ e ≫ a.f ≫ π := by
    unfold r
    rw [Category.assoc,← φ.overBase,← Category.assoc v,hv',Category.assoc,Category.assoc]
  have hrv (x y : T.S) : φ.ρ (r x) = φ.ρ (r y) := by
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,hover]
    exact hv _ _
  have hr : r ≫ φ.Y.toSpec = T.toSpec := by
    rw [← φ.projective.2,← Category.assoc,hover,Category.assoc,Category.assoc,
      Category.assoc,P.projective.2,a.projective.2,he.2,u.projective.2]
  have hAc := pullbackComposite m₀ u (chainMod u m₀) rfl hg hf ht _ _ _ (realCartier ch) hh' hA
  have hna := nefPull hg ht (chainMod u m₀) hh hAc
  let ψ := (S.T j).φ
  have h0 := Estimate.semiampleQ (I:=I) (J:=J) hsq ψ.normal (S.T j).model.1 hy φ.normal hg ht
    pg pt hh ch hAc hna hrv (S.T i).free
  obtain ⟨L',B',E,N',hl',hb',he',hg',hE,hq⟩ := h0
  have hp := stablePush S hs (chainMod b v₀) c (chainMod b B)
    ((Category.assoc _ _ _).trans h) ((Category.assoc _ _ _).trans
      (congrArg (fun f => b.f ≫ f) hB)) hl'
  obtain rfl := (pushforwardUnique _ ψ.normal hy L').unique hb' hp
  refine ⟨E,he',hE,hq.trans_eq ?_⟩
  have hk : (S.T i).g ≫ (S.T i).C.toSpec = φ.Y.toSpec := (S.T i).stein.1.2
  have hC := (S.T i).stein.2.1
  change Restricts (v ≫ φ.b.f ≫ (S.T i).g) (S.T i).L N at hN
  rw [← Category.assoc] at hN
  change Restricts (r ≫ (S.T i).g) _ _ at hN
  refine qCongr ht pt I hna (tgt hg') (tgt hN) (fun C => ?_)
  have hr' : (C.f ≫ r) ≫ φ.Y.toSpec = C.T.toSpec := by rw [Category.assoc,hr,C.overK]
  have hk' : (r ≫ (S.T i).g) ≫ (S.T i).C.toSpec = T.toSpec := by rw [Category.assoc,hk,hr]
  have h₁ := mapDegRestriction ht ht φ.normal C C.overK hr hg'
  have h₂ := mapDegRestriction ht φ.normal hC C hr' hk (S.T i).pull
  have h₃ := mapDegRestriction ht ht hC C C.overK hk' hN
  rw [Category.assoc] at h₂
  exact (h₁.trans h₂).trans h₃.symm

end BCHM.NV.GeneralFibre
end
