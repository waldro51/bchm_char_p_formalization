module

public import BCHM.Session5.WitnessCover
import BCHM.Session5.Raise
import BCHM.Session5.DesModels
import BCHM.Session5.DesRestriction
import BCHM.Session4.ExPullback
import BCHM.Session3.Crossings
import BCHM.Session2.ResolutionLocus
import BCHM.Session1.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Refine the model carrying the two fibre equations until the
boundary is resolved. The upper estimate confines the non-klt set
to the two fibres. The lower estimate need only hold above the
chosen open, where it gives coverage of both fibre images. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.WitnessFinish
open MovingJet MovingPlace Session1
variable {k : Type u} [Field k] {X Y T V U : Variety k} {π : X.S ⟶ U.S}

lemma refineGraph (R : MapGraph π) (a : Modification Y X) (hy : IsNormal Y.S)
    (g : Y.S ⟶ R.Y.S) (hr : Resolves R a g)
    (b : Modification T Y) (q : Modification T X) (he : b.f ≫ a.f = q.f) :
    Resolves R q (b.f ≫ g) := by
  obtain ⟨W,c,d,hc,hd⟩ := hr
  obtain ⟨S,r,s,_,hs⟩ := commonModel hy b c
  refine ⟨S,r,chainMod s d,?_,?_⟩
  · change r.f ≫ q.f = (s.f ≫ d.f) ≫ R.a.f
    rw [← he,← Category.assoc,hs,Category.assoc,hc,Category.assoc]
  change r.f ≫ b.f ≫ g = (s.f ≫ d.f) ≫ R.b
  rw [← Category.assoc,hs,Category.assoc,hd,Category.assoc]

lemma pullFibre (b : Modification T Y) (hy : IsNormal Y.S) (ht : IsNormal T.S)
    (g : Y.S ⟶ V.S) {v : V.S} {F : Divisor Y} (hf : FibreEquations g v F) :
    ∃ D : Divisor T, PullsTo b F D ∧ FibreEquations (b.f ≫ g) v D := by
  have hc : Cartier F := by
    intro y
    obtain ⟨t,_,O,hyO,h⟩ := (show ∃ t : Y.S.presheaf.stalk y, t ≠ 0 ∧
      LocalEquation F y (algebraMap _ Y.S.functionField t) from
        (hf y).imp fun _ h => ⟨h.1,h.2.1⟩)
    exact ⟨O,_,hyO,h⟩
  obtain ⟨D,hD,_⟩ := hc.pull hy b
  refine ⟨D,hD,fun x => ?_⟩
  obtain ⟨t,ht',he,hi,hu⟩ := hf (b.f x)
  let u := b.f.stalkMap x t
  have eq : algebraMap _ T.S.functionField u = b.pull (algebraMap _ Y.S.functionField t) :=
    b.pull_stalk x t
  have hne : u ≠ 0 := by
    intro h
    apply (map_ne_zero_iff _ b.pull.injective).mpr (Scheme.algebraMap_functionField_ne_zero ht')
    rw [← eq,h,map_zero]
  refine ⟨u,hne,eq.symm ▸ pullEquation hy ht hc hD he,fun h => ?_,
    fun h => (hu h).map (b.f.stalkMap x).hom⟩
  rw [pointIdealComp,hi h,Ideal.map_span,Set.image_singleton]

lemma pullSum {b : Modification T Y} {A B : Divisor Y} {D E : Divisor T}
    (hd : PullsTo b A D) (he : PullsTo b B E) : PullsTo b (A+B) (D+E) := by
  simpa only [one_smul] using pullbackLinear b _ _ _ _ hd he 1

lemma lower (a : Modification Y X) (b : Modification T Y) (q : Modification T X)
    (he : b.f ≫ a.f = q.f) (hy : IsNormal Y.S) (O : X.S.Opens)
    {M F : Divisor Y} {D G : Divisor T} {c : ℝ}
    (hm : PullsTo b M D) (hf : PullsTo b F G)
    (hle : ∀ E : Prime Y, a.f E.val ∈ O → c * F E ≤ M E) :
    ∀ E : Prime T, q.f E.val ∈ O → c * G E ≤ D E := by
  intro E hE
  rw [← he,Scheme.Hom.comp_apply] at hE
  exact WitnessCover.pullBound b hy (hm E) (hf E) (a.f ⁻¹ᵁ O) hE hle

variable [IsAlgClosed k]

lemma resolve {p : ℕ} [CharP k p] (hp : p.Prime) (hx : IsNormal X.S)
    (a : Modification Y X) (hy : IsNormal Y.S) (B : Divisor X) :
    ∃ (T : Variety k) (q : Modification T X) (b : Modification T Y),
      b.f ≫ a.f = q.f ∧ BPF.Resolves q B := by
  have : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let Z : Closeds X.S := ⟨support B,Session3.supportClosed B⟩
  have hz : Z ≠ ⊤ := by
    intro he
    exact Session3.genericOutside B (show genericPoint X.S ∈ Z by rw [he];trivial)
  let d : Σ W : Variety k, Modification W X := ⟨Y,a⟩
  let M : Markings X :=
    ⟨{Z},fun z h => (Finset.mem_singleton.mp h).symm ▸ hz,∅,by simp,{d},∅,by simp⟩
  have hM : M.closedUnion = Z := by simp [M,Markings.closedUnion]
  have hg : M.GoodOn ⊥ :=
    ⟨by simp,by simp [M],fun J _ => Resolution.iso_of_local J.2.f ⊥ (by simp),by simp [M]⟩
  obtain ⟨T,q,_,ht,hm,_,_,⟨S,hS,hbad,hstrict⟩,_⟩ := simultaneousResolution hfrob hx M ⊥ hg
  obtain ⟨u,hu⟩ := hm d (Finset.mem_singleton_self _)
  rw [hM] at hS
  let Q : MapGraph (𝟙 X.S) :=
    ⟨Y,hy,a,Y,hy,a.f,a.projective,𝟙 _,by rw [Category.id_comp,Category.comp_id]⟩
  obtain ⟨b,hb⟩ := graphModification Q q u hu
  refine ⟨T,q,b,by rw [hb];exact hu,ht,S,hS,?_,hbad,hstrict⟩
  intro E hE
  exact closure_minimal (Set.singleton_subset_iff.mpr
    (hbad _ fun hi => hE (overIsoPrime q E hi))) S.isClosed

lemma confine (b : Modification T Y) (ht : IsNormal T.S)
    (g : T.S ⟶ V.S) {v w : V.S}
    (hv : IsClosed ({v} : Set V.S)) (hw : IsClosed ({w} : Set V.S))
    {Lv Γ Ψ Fv Fw : Divisor Y} (hΨ : SubPair Lv Ψ) (hk : Klt Lv Ψ)
    {c : ℝ} (hΓ : Γ ≤ Ψ + c • (Fv + Fw))
    {L D G H : Divisor T} (hl : IsCanonical L) (hp : PushesTo b L Lv)
    (hd : PullsTo b (Lv+Γ) (L+D)) (hg : PullsTo b Fv G) (hh : PullsTo b Fw H)
    (hgv : FibreEquations g v G) (hhw : FibreEquations g w H) :
    BPF.NonKltSet D ⊆ g ⁻¹' {v,w} := by
  obtain ⟨A,hA,_,_⟩ := pullbackExists hΨ.1 ht b _ hΨ.2.2
  have hk' := Klt.bound hΨ hk b ht L (A-L) hl hp (by simpa using hA)
  have hle : Lv+Γ ≤ (Lv+Ψ) + c • (Fv+Fw) := by
    rw [add_assoc]
    exact add_le_add_right hΓ _
  have hb := pullbackLinear b _ _ _ _ hA (pullSum hg hh) c
  simp only [BPF.NonKltSet,Set.iUnion_subset_iff]
  intro E hE
  apply closure_minimal _ ((hv.union hw).preimage g.continuous)
  rw [Set.singleton_subset_iff]
  by_cases he : G E = 0
  · by_cases he' : H E = 0
    · have h := ((hb E).add_smul (hd E) (-1)).nonneg hΨ.1
        (by rw [neg_one_smul,← sub_eq_add_neg]; exact sub_nonneg.mpr hle)
      have hlt := hk' E
      simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,he,he',add_zero,mul_zero,
        Finsupp.sub_apply] at h hlt
      linarith
    exact Or.inr ((fibreSupport hhw).2 E he')
  exact Or.inl ((fibreSupport hgv).2 E he)

set_option maxHeartbeats 1600000 in
theorem finish {p : ℕ} [CharP k p] (hp : p.Prime)
    (R : MapGraph π) (O : X.S.Opens) [IsIso (R.a.f ∣_ O)]
    (ho : ∀ x ∈ O, IsRegularLocalRing (X.S.presheaf.stalk x))
    {n : ℕ} (hn : 0 < n) (hd : topologicalKrullDim X.S = n)
    {v w : R.Y.S} (hv : IsClosed ({v} : Set R.Y.S)) (hw : IsClosed ({w} : Set R.Y.S))
    (hV : WitnessCover.Good R O v) (hW : WitnessCover.Good R O w)
    (a : Modification Y X) (hy : IsNormal Y.S) (g : Y.S ⟶ R.Y.S) (hr : Resolves R a g)
    {Fv Fw : Divisor Y} (hfv : FibreEquations g v Fv) (hfw : FibreEquations g w Fw)
    {K B : Divisor X} (hk : KltPair K 0) (he : 0 ≤ B) (hb : RCartier B)
    {L Γ Ψ : Divisor Y} (hl : IsCanonical L) (hp' : PushesTo a L K)
    (hd' : PullsTo a (K+B) (L+Γ)) (hΨ : SubPair L Ψ) (hkΨ : Klt L Ψ)
    (hΓ : Γ ≤ Ψ + ((n:ℝ)+1) • (Fv+Fw)) {M : Divisor Y} (hm : PullsTo a B M)
    (hle : ∀ E : Prime Y, a.f E.val ∈ O → ((n:ℝ)+1) * (Fv+Fw) E ≤ M E) :
    Nonempty (FibreWitness R v w) := by
  have hx := hk.1.1
  obtain ⟨W,q,b,hq,hs⟩ := resolve hp hx a hy B
  have ht := hs.1
  obtain ⟨G,hG,hgv⟩ := pullFibre b hy ht g hfv
  obtain ⟨H,hH,hhw⟩ := pullFibre b hy ht g hfw
  obtain ⟨N,hN,_,_⟩ := pullbackExists hy ht b _ (Session4.pullRCartier a hx hy hb hm)
  have hN' := PullsTo.compose hq hx hy hm hN hb
  have hb' : RCartier (K+B) := realAdd (by simpa using hk.1.2.2) hb
  obtain ⟨J,⟨hJ,hJ'⟩,_⟩ := canonicalLift b hy ht L hl
  obtain ⟨A,hA,_,_⟩ := pullbackExists hy ht b _ (Session4.pullRCartier a hx hy hb' hd')
  let D := A-J
  have hD : PullsTo b (L+Γ) (J+D) := by simpa [D] using hA
  have hD' := PullsTo.compose hq hx hy hd' hD hb'
  have hpJ := PushesTo.compose hq hx hy hp' hJ'
  have hr' := refineGraph R a hy g hr b q hq
  have hc := confine b ht _ hv hw hΨ hkΨ hΓ hJ hJ' hD hG hH hgv hhw
  have hle' := lower a b q hq hy O hN (pullSum hG hH) hle
  have hpos : (0:ℝ) ≤ (n:ℝ)+1 := by positivity
  refine ⟨W,q,b.f ≫ g,hr',K,hk,B,he,hs,J,D,hJ,hpJ,hD',hc,?_⟩
  rintro z (rfl | hz)
  · refine WitnessCover.covers R O ho hn hd hv hV q _ hr' hk hb hs hJ hpJ hD' hgv hN'
      (fun E hE => le_trans ?_ (hle' E hE))
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ((fibreSupport hhw).1 E)) hpos
  obtain rfl := Set.mem_singleton_iff.mp hz
  refine WitnessCover.covers R O ho hn hd hw hW q _ hr' hk hb hs hJ hpJ hD' hhw hN'
    (fun E hE => le_trans ?_ (hle' E hE))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ((fibreSupport hgv).1 E)) hpos

end BCHM.NV.WitnessFinish
end
