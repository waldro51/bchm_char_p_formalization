module

public import BCHM.Session5.LateLimit
import BCHM.Session5.FiniteNull
import BCHM.Session5.TrivialImage
import BCHM.Session5.MovConcavity
import BCHM.Session5.MovDegrees
import BCHM.Session5.MovGeneral
import BCHM.Session5.DesRestriction
import BCHM.Session5.DesNef

/-! The later moving classes can be tested on the general fibre of a
fixed late model by comparing the two normalized fibres. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV
open GeneralFibre
variable {k : Type u} [Field k] {X U W V Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}

section
variable [IsAlgClosed k]

omit [IsAlgClosed k] in
lemma NullOnFibre.iso {M : ℕ → Polarized π} {Q : MapGraph π} {a : Modification W X}
    {g : W.S ⟶ V.S} (u : V.S ≅ Q.Y.S) (hk : u.hom ≫ Q.Y.toSpec = V.toSpec)
    (h : NullOnFibre M a (g ≫ u.hom)) : NullOnFibre M a g := by
  unfold NullOnFibre at h ⊢
  apply VeryGeneral.imp (h.pull u.hom hk u.hom.homeomorph.surjective.denseRange)
  rintro y ⟨F,hF⟩
  have him : Set.range F.i = g ⁻¹' {y} := by
    rw [F.image]
    ext t
    exact u.hom.homeomorph.injective.eq_iff
  exact ⟨⟨F.R,F.i,F.closed,him,F.overK,F.F,F.normal,F.proper,F.a,F.finite⟩,hF⟩

omit [IsAlgClosed k] in
lemma LateIso (S : MovingSequence P) (j : ℕ) (R : MapGraph (S.T j).φ.ρ)
    (hr : ProjectiveOver R.b) (ho : ProperOverOpen R)
    (v : Modification W (S.T j).φ.W) (d : Modification W R.W)
    (hw : IsNormal W.S) :
    VeryGeneral R.Y fun y => ∀ i, ∀ (F : NormalizedFibre (d.f ≫ R.b) y)
      (G : NormalizedFibre R.b y),
      ∃ (Y : Variety k) (b : Modification Y W) (c : Modification Y (S.T i).φ.W),
      IsNormal Y.S ∧ b.f ≫ (v.f ≫ (S.T j).φ.a.f) = c.f ≫ (S.T i).φ.a.f ∧
      (∀ x : F.F.S, Order.coheight x ≤ 1 → IsoAt b.f ((F.a.f ≫ F.i) x)) ∧
      (∀ x : G.F.S, Order.coheight x ≤ 1 →
        IsoAt (chainMod b (chainMod d R.a)).f (((G.a.f ≫ G.i) ≫ R.a.f) x)) := by
  let a := chainMod v (S.T j).φ.a
  have hg : ProjectiveOver (d.f ≫ R.b) :=
    ⟨IsProjectiveMorphism.comp d.projective.1 hr.1,by rw [Category.assoc,hr.2,d.projective.2]⟩
  obtain ⟨O,ho,V,he,hi⟩ := ho
  have hu : VeryGeneral R.Y fun y => y ∈ O := by
    obtain ⟨x,hx⟩ := Set.ne_empty_iff_nonempty.mp
      (show (O : Set R.Y.S) ≠ ∅ from fun h => ho (Opens.ext h))
    exact ⟨fun _ => (O : Set R.Y.S)ᶜ,fun _ => ⟨O.isOpen.isClosed_compl,
      fun e => e.ge (Set.mem_univ _) hx⟩,fun _ _ hy => not_not.mp (hy 0)⟩
  refine VeryGeneral.forallNat _ (fun i => ?_)
  obtain ⟨Y,b,c,hy,h⟩ := commonModel P.normal a (S.T i).φ.a
  refine (hu.inter ((fibreIso _ hg b hw).inter (fibreIso _ hr (chainMod b d) R.normal))).imp ?_
  rintro y ⟨ho',hF,hG⟩ F G
  refine ⟨Y,b,c,hy,h,hF F,fun x hx => ?_⟩
  let z := (G.a.f ≫ G.i) x
  have hz : IsoAt R.a.f (R.a.f z) := by
    refine ⟨V,?_,hi⟩
    change z ∈ R.a.f ⁻¹ᵁ V
    rw [← he]
    change R.b z ∈ O
    rw [show R.b z = y from normPoint R.b y G x]
    exact ho'
  have hi' := isoComposite R.a (chainMod b d) (S.T j).φ.normal z hz (hG G x hx)
  change IsoAt ((b.f ≫ d.f) ≫ R.a.f) _ at hi'
  rw [Category.assoc] at hi'
  exact hi'

set_option maxHeartbeats 1200000 in
lemma lateOnModel [Uncountable k] (S : MovingSequence P) (j : ℕ)
    (hs : ∀ i ≥ j, Lost (S.T i).φ = Lost (S.T j).φ)
    (R : MapGraph (S.T j).φ.ρ) (hr : Contraction R.b) (ho : ProperOverOpen R)
    (v : Modification W (S.T j).φ.W) (d : Modification W R.W)
    (hw : IsNormal W.S) (hb : v.f ≫ (S.T j).φ.b.f = d.f ≫ R.a.f)
    (h : NullOnFibre S.total (chainMod v (S.T j).φ.a) (d.f ≫ R.b))
    (D : Divisor R.W) (hD : PullsTo R.a (S.T j).D D) : TrivialOnOpen R.b D := by
  let φ := (S.T j).φ
  let a := chainMod v φ.a
  have hd := realCartierOfFactorial (S.T j).model.1 (S.T j).D
  obtain ⟨N,hN,hn,_⟩ := pullbackExists φ.normal R.normal R.a _ hd
  have hn' : RCartier D := (equalPulls φ.normal R.normal hd hN hD) ▸ hn
  apply spreadNumerical hr.1 hr.2.2.1 R.normal D hn'
  unfold NullOnFibre at h
  refine (h.inter ((fibreModel d R.b hr.1).inter (LateIso S j R hr.1 ho v d hw))).imp ?_
  rintro y ⟨⟨F,hF⟩,hm,hu⟩
  obtain ⟨G,m,hm⟩ := hm F
  let e := F.a.f ≫ F.i
  let g := (G.a.f ≫ G.i) ≫ R.a.f
  have hk : g ≫ φ.Y.toSpec = G.F.toSpec := by
    unfold g
    rw [Category.assoc,R.a.projective.2,(projectiveFibre G).2]
  have hmg : e ≫ (d.f ≫ R.a.f) = m.f ≫ g := by
    unfold g e
    rw [← Category.assoc,hm]
    simp only [Category.assoc]
  have he : a.f ≫ π = (d.f ≫ R.b) ≫ R.ρ := by
    change (v.f ≫ (S.T j).φ.a.f) ≫ π = _
    rw [Category.assoc,(S.T j).φ.overBase,← Category.assoc,hb,
      Category.assoc,Category.assoc,R.compatible]
  have hv (x z : F.F.S) : π (a.f (e x)) = π (a.f (e z)) := by
    change (a.f ≫ π) (e x) = (a.f ≫ π) (e z)
    rw [he]
    exact congrArg R.ρ ((normPoint _ y F x).trans (normPoint _ y F z).symm)
  obtain ⟨L,hL,ht⟩ := lateLimit S j hs v (chainMod d R.a) hb (projectiveFibre F) F.normal
    F.proper hv m G.normal G.proper g hk hmg (fun i => hu i F G) (fun A hA => by
      rw [Category.assoc]
      exact hF A hA)
  have hp := pullRestricts φ.normal R.normal hD (G.a.f ≫ G.i) hL
  intro C hv' hc
  refine zeroOnOfDegree R.normal C hn'
    (NR.trivialOnImage R.normal G.normal G.proper (projectiveFibre G).2 hn' hp ht C ?_)
  rw [NR.normalizedFibreRange G]
  rintro _ ⟨x,rfl⟩
  exact (hv' x (genericPoint C.T.S)).trans hc

end

-- @supports nv:drop
-- @proof drop:zero | 12070 | research
/-- After the last divisorial change, ample cuts of the general quotient
fibre compute the limiting trace. Numerical triviality spreads over an open. -/
theorem lateTriviality [IsAlgClosed k] [Uncountable k]
    (hπ : Function.Surjective π) (P : LimitProblem π ζ) (S : MovingSequence P)
    (Q : MapGraph π) (hq : NullQuotient S.total Q) :
    ∀ᶠ i in atTop, ∀ R : MapGraph (S.T i).φ.ρ, Transports Q (S.T i).φ R →
      Contraction R.b → ProperOverOpen R →
      ∀ D, PullsTo R.a (S.T i).D D → TrivialOnOpen R.b D := by
  obtain ⟨m,_,_,hm⟩ := maximalLost P S
  filter_upwards [eventually_ge_atTop m] with i hi
  rintro R ⟨Y,l,v,d,u,hl,hv,hd,hρ⟩ hr ho N hN
  obtain ⟨T,e,ht,_⟩ := Resolution.normalization Y
  let v' := chainMod e v
  let d' := chainMod e d
  let a := chainMod v' (S.T i).φ.a
  let g := d'.f ≫ R.b
  have hc : Resolves Q a (g ≫ u.hom) := by
    refine ⟨T,.identity T,chainMod e l,?_,?_⟩
    · change 𝟙 _ ≫ (e.f ≫ v.f) ≫ (S.T i).φ.a.f = (e.f ≫ l.f) ≫ Q.a.f
      simp only [Category.id_comp,Category.assoc,hl]
    · change 𝟙 _ ≫ ((e.f ≫ d.f) ≫ R.b) ≫ u.hom = (e.f ≫ l.f) ≫ Q.b
      simp only [Category.id_comp,Category.assoc,hd]
  have hu : u.hom ≫ Q.Y.toSpec = R.Y.toSpec := by
    rw [← Q.projective.2,← Category.assoc,hρ,R.projective.2]
  have h := NullOnFibre.iso (Q:=Q) (g:=g) u hu (hq.2.2.1 T a _ ht hc)
  refine lateOnModel S i (fun j hij => (hm j (hi.trans hij)).trans (hm i hi).symm)
    R hr ho v' d' ht ?_ h N hN
  change (e.f ≫ v.f) ≫ (S.T i).φ.b.f = (e.f ≫ d.f) ≫ R.a.f
  simp only [Category.assoc,hv]

end BCHM.NV
end
