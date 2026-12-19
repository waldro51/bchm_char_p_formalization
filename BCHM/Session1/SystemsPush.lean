module

public import BCHM.Session1.SystemsMeeting
public import BCHM.Session1.SystemsResolution
public import BCHM.Types.Directed
import BCHM.Session2.ResolutionProduct
import BCHM.Session2.ResolutionStalk
import BCHM.Session5.MovContractions
import BCHM.Divisors
import BCHM.Resolution
import BCHM.Numerical

/-! Relative principal relations and marked completions on a birational model. -/


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Marked
variable {k : Type u} [Field k] {U : Variety k} {s t : Stage U} {v : ℝ}
    {m : ℕ} {ls : ℕ → ℚ} {e : ℕ → ℕ → ℚ}
    (w : Wall s t v)


section Transport
variable {X : Variety k} {π : X.S ⟶ U.S} (φ : BirationalContraction π)

/-- The structure sheaf condition descends along the common graph. -/
theorem transportedContraction (hx : IsNormal X.S) (hπ : Contraction π) : Contraction φ.ρ := by
  have h := NV.contractionComp (NV.contractionOfModification φ.a hx) hπ
  rw [φ.overBase] at h
  refine ⟨φ.projective,h.2.1,fun z => ?_,fun V => ?_⟩
  · obtain ⟨x,hx⟩ := h.2.2.1 z
    exact ⟨φ.b.f x,hx⟩
  have hb := NV.contractionOfModification φ.b φ.normal
  have hi := h.2.2.2 V
  rw [Scheme.Hom.comp_app] at hi
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ (φ.b.f.app (φ.ρ ⁻¹ᵁ V)) (hb.2.2.2 _) hi

theorem lifted (Q : Prime φ.Y) :
    ∃ (E : Prime φ.W) (P : Prime X), φ.a.f E.val = P.val ∧ φ.b.f E.val = Q.val := by
  obtain ⟨E,hE⟩ := (φ.b.primeOver φ.normal Q).exists
  exact ⟨E,⟨_,φ.noExtraction E (by rw [hE]; exact Q.property)⟩,rfl,hE⟩

variable {D F K B : Divisor X} {D' F' J G : Divisor φ.Y}

theorem transportedRational (h : RationalDiv D) (hd : TransformsTo φ D D') :
    RationalDiv D' := by
  intro Q
  obtain ⟨E,P,hp,hq⟩ := lifted φ Q
  rw [hd E P Q hp hq]
  exact h P

theorem transportedNonneg (h : 0 ≤ D) (hd : TransformsTo φ D D') :
    0 ≤ D' := by
  intro Q
  obtain ⟨E,P,hp,hq⟩ := lifted φ Q
  rw [Finsupp.zero_apply,hd E P Q hp hq]
  exact h P

private theorem localRelation (hx : IsNormal X.S) (hd : TransformsTo φ D D')
    {V : U.S.Opens} {t : X.F} (h : EquationOn D (π ⁻¹ᵁ V) t) :
    EquationOn D' (φ.ρ ⁻¹ᵁ V) (φ.b.pull.symm (φ.a.pull t)) := by
  refine ⟨(map_ne_zero_iff _ φ.b.pull.symm.injective).mpr
    ((map_ne_zero_iff _ φ.a.pull.injective).mpr h.1),fun Q hQ => ?_⟩
  obtain ⟨E,P,hp,hq⟩ := lifted φ Q
  have he : π P.val = φ.ρ Q.val := by
    rw [← hp,← hq,← Scheme.Hom.comp_apply,φ.overBase,Scheme.Hom.comp_apply]
  have hP : P.val ∈ π ⁻¹ᵁ V := by change π P.val ∈ V; rw [he]; exact hQ
  rw [hd E P Q hp hq,h.2 P hP,← φ.b.ord_pull φ.normal φ.normalW E Q hq,
    φ.b.pull.apply_symm_apply,φ.a.ord_pull hx φ.normalW E P hp]

set_option maxHeartbeats 600000 in
theorem transportedTwist (hx : IsNormal X.S) (hπ : Contraction π)
    (hd : TransformsTo φ D D') (h : D ∈ rationalTwists π) :
    D' ∈ rationalTwists φ.ρ ∧
      ∃ A, RCartier A ∧ PullsTo φ.a D A ∧ PullsTo φ.b D' A := by
  obtain ⟨n,hn,hc,ι,V,t,hV,ht,_⟩ := h
  have ha (i : ι) := localRelation φ hx (D := n • D) (D' := n • D')
    (fun E P Q hp hq => by rw [Finsupp.smul_apply,Finsupp.smul_apply,hd E P Q hp hq]) (ht i)
  have hcov (z : U.S) : ∃ i, z ∈ V i :=
    Opens.mem_iSup.mp (show z ∈ iSup V by rw [hV]; trivial)
  have hb : BaseTwist φ.ρ (n • D') := by
    apply Meeting.twistOfLocal (transportedContraction φ hx hπ) φ.normal
    intro z
    obtain ⟨i,hi⟩ := hcov z
    exact ⟨V i,_,hi,ha i⟩
  obtain ⟨A,hA,hA',_⟩ := pullbackExists hx φ.normalW φ.a D (qCartierReal ⟨n,hn,hc⟩)
  obtain ⟨L,hL,_,_⟩ := pullbackExists φ.normal φ.normalW φ.b D' (qCartierReal ⟨n,hn,hb.1⟩)
  suffices he : A = L from ⟨⟨n,hn,hb⟩,A,hA',hA,he.symm ▸ hL⟩
  ext E
  obtain ⟨i,hi⟩ := hcov (π (φ.a.f E.val))
  have hj : φ.b.f E.val ∈ φ.ρ ⁻¹ᵁ V i := by
    change (φ.b.f ≫ φ.ρ) E.val ∈ V i
    rw [← φ.overBase]
    exact hi
  have h := (ha i).pullCoeff φ.b E hj
  rw [φ.b.pull.apply_symm_apply] at h
  have h₁ := coeffSmul (hA E) (n : ℝ)
  have h₂ := coeffSmul (hL E) (n : ℝ)
  rw [Nat.cast_smul_eq_nsmul] at h₁ h₂
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
    ((h₁.unique ((ht i).pullCoeff φ.a E hi) hx).trans (h₂.unique h φ.normal).symm)

theorem transportedRelation (hx : IsNormal X.S) (hπ : Contraction π)
    (hd : TransformsTo φ D D') (hf : TransformsTo φ F F') (h : QRel π D F) :
    QRel φ.ρ D' F' := by
  exact (transportedTwist φ hx hπ (D := D-F) (D' := D'-F') (fun E P Q hp hq => by
    rw [Finsupp.sub_apply,Finsupp.sub_apply,hd E P Q hp hq,hf E P Q hp hq]) h).1


set_option maxHeartbeats 600000 in
/-- Transport a crepant completion. Its adjoint is a rational twist, so
both pullbacks agree even at the exceptional primes of the graph. -/
theorem transportedCompletion [IsAlgClosed k] (hπ : Contraction π)
    (hy : QFactorial φ.Y) (hj : IsCanonical J)
    (hk : ∃ L, IsCanonical L ∧ PushesTo φ.a L K ∧ PushesTo φ.b L J)
    (hb : TransformsTo φ B G) (hc : Completion π K B) :
    Completion φ.ρ J G := by
  obtain ⟨L,hl,ha,hb'⟩ := hk
  have hx := hc.2.1.2.1.1
  have he : TransformsTo φ (K+B-0) (J+G-0) := by
    intro E P Q hp hq
    rw [sub_zero,sub_zero,Finsupp.add_apply,Finsupp.add_apply,hb E P Q hp hq,
      ← ha P E hp,← hb' Q E hq]
  obtain ⟨h,G',hg,h₁,h₂⟩ := transportedTwist φ hx hπ he hc.2.2
  have ht : SubPair J G := ⟨φ.normal,hj,realCartierOfFactorial hy _⟩
  refine ⟨transportedRational φ hc.1 hb,⟨transportedNonneg φ hc.2.1.1 hb,
    ht,?_⟩,h⟩
  rw [sub_zero] at h₁ h₂
  let A := G' - L
  have hA : L + A = G' := add_sub_cancel _ _
  have hW : SubPair L A := ⟨φ.normalW,hl,hA.symm ▸ hg⟩
  intro T hT b E
  obtain ⟨S,r,q,hS,hcomm⟩ := commonModel φ.normal φ.b b
  obtain ⟨F,hF⟩ := (q.primeOver hT E).exists
  obtain ⟨d,hd,hn⟩ := hc.2.1.2.2 S hS (Resolution.compose φ.a r) F
  refine ⟨d,discrepancyBelow ht hT hS (a := b) (b := q)
    (c := Resolution.compose b q) rfl hF ?_,hn⟩
  exact (crepantDiscrepancy φ.b r (Resolution.compose b q) hcomm hS J G L A ht hW hb'
    (by rwa [hA]) F d).mp
    ((crepantDiscrepancy φ.a r (Resolution.compose φ.a r) rfl hS K B L A hc.2.1.2.1 hW ha
      (by rwa [hA]) F d).mpr hd)

end Transport

abbrev wallMap : BirationalContraction s.π where
  Y := t.X
  normal := t.pair.1.2.1.1
  ρ := t.π
  projective := t.proj
  W := w.W
  normalW := w.normal
  a := w.a
  b := w.b
  overBase := by rw [← w.left,← w.right,← Category.assoc,w.comm,Category.assoc]
  noExtraction := by
    intro E he
    apply Resolution.coheight_one w.f w.cf.2.1
    rw [← Scheme.Hom.comp_apply,w.comm,Scheme.Hom.comp_apply]
    exact w.small ⟨_,he⟩

theorem twistOverFactor {X T : Variety k} {π : X.S ⟶ U.S} {g : X.S ⟶ T.S} {q : T.S ⟶ U.S}
    (hx : IsNormal X.S) (hg : Contraction g) (he : g ≫ q = π)
    {A D : Divisor X} (h : QRel π A D) : QRel g A D := by
  obtain ⟨n,hn,_,ι,V,s,hV,hs,_⟩ := h
  refine ⟨n,hn,Meeting.twistOfLocal hg hx ?_⟩
  intro z
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show q z ∈ iSup V by rw [hV];trivial)
  refine ⟨q ⁻¹ᵁ V i,s i,hi,?_⟩
  rw [← Scheme.Hom.comp_preimage,he]
  exact hs i

section
variable {X W : Variety k} {f : X.S ⟶ U.S} {a : Modification W X}
    {D F : Divisor X} {H A : Divisor W}

theorem pullClass (hx : IsNormal X.S) (hw : IsNormal W.S) (hf : Contraction f)
    (h : QRel f D F) (hd : PullsTo a D A) (he : PullsTo a F H) :
    QRel (a.f ≫ f) A H := by
  obtain ⟨m,hm,_,ι,V,t,hcov,ht,_⟩ := h
  refine ⟨m,hm,?_⟩
  apply Meeting.twistOfLocal (NV.contractionComp (NV.contractionOfModification a hx) hf) hw
  intro u
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show u ∈ iSup V by rw [hcov]; trivial)
  refine ⟨V i,a.pull (t i),hi,(map_ne_zero_iff _ a.pull.injective).mpr (ht i).1,fun E hE => ?_⟩
  have hp := coeffSmul (coeffLinear (hd E) (he E) (-1)) (m : ℝ)
  rw [neg_one_smul,← sub_eq_add_neg,Nat.cast_smul_eq_nsmul,neg_one_mul,
    ← sub_eq_add_neg,← Finsupp.sub_apply] at hp
  rw [Finsupp.smul_apply,nsmul_eq_mul]
  exact hp.unique (EquationOn.pullCoeff (ht i) a E hE) hx

end

end BCHM.Bounded.Marked
end
