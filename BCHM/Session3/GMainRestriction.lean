module
public import BCHM.Session3.GStepsModification
public import BCHM.Session3.GMainShrinking
public import BCHM.Session3.GMainEndpoint
public import BCHM.Session3.OpenDiscrepancy
import BCHM.Session3.ZeroNeighbourhood
import BCHM.Session3.GMainDiscard
import BCHM.Session3.ExtraBase
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! Restricting an entire comparison diagram to a nonempty open of the
base. All comparisons are checked on the primes of the restricted
common model, so a discarded centre cannot contribute new places. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.Discard
open Session3 Session1
variable {k : Type u} [Field k] {X Y W V Z L M : Variety k}

private theorem modification_open (a : Modification Y X) (U : X.S.Opens)
    (V : Y.S.Opens) (hu : (U : Set X.S).Nonempty) (hv : (V : Set Y.S).Nonempty)
    (he : V = a.f ⁻¹ᵁ U) :
    ∃ b : Modification (Open.openPart Y V hv) (Open.openPart X U hu),
      V.ι ≫ a.f = b.f ≫ U.ι := by
  subst V
  obtain ⟨b,hb⟩ := Open.openModel a U hu hv
  exact ⟨b,by rw [hb,morphismRestrict_ι]⟩

private theorem preimage_nonempty (a : Modification Y X) (U : X.S.Opens)
    (hu : (U : Set X.S).Nonempty) : ((a.f ⁻¹ᵁ U) : Set Y.S).Nonempty := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,rfl⟩ := Resolution.surjective a x
  exact ⟨y,hx⟩

private theorem codim_one (a : Modification Y X) (b : Modification V W)
    (i : W.S ⟶ X.S) (j : V.S ⟶ Y.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (he : j ≫ a.f = b.f ≫ i) (P : Prime V) :
    Order.coheight (a.f (Open.prime j P).val) = Order.coheight (b.f P.val) := by
  change Order.coheight ((j ≫ a.f) P.val) = _
  rw [he,Scheme.Hom.comp_apply,coheight_eq_of_isOpenImmersion]

private theorem compare_negative {π : X.S ⟶ Z.S} (φ : BirationalContraction π)
    (a : Modification V W) (b : Modification V M)
    (i : W.S ⟶ X.S) (j : V.S ⟶ φ.W.S) (l : M.S ⟶ φ.Y.S)
    [IsOpenImmersion i] [IsOpenImmersion j] [IsOpenImmersion l]
    (ha : j ≫ φ.a.f = a.f ≫ i) (hb : j ≫ φ.b.f = b.f ≫ l)
    {ρ : W.S ⟶ L.S} (hy : IsNormal M.S) (τ : M.S ⟶ L.S) (hp : ProjectiveOver τ)
    (hv : IsNormal V.S) (he : a.f ≫ ρ = b.f ≫ τ)
    (hh : ∀ P : Prime V, Order.coheight (b.f P.val) = 1 → Order.coheight (a.f P.val) = 1)
    {D : Divisor X} {G : Divisor φ.Y} (h : Negative φ D G)
    (hf : QFactorial M) :
    Negative (π := ρ) ⟨M,hy,τ,hp,V,hv,a,b,he,hh⟩ (Open.divisor i D) (Open.divisor l G) := by
  refine ⟨⟨realCartierOfFactorial hf _,fun P => ?_⟩,?_⟩
  · obtain ⟨d,e,hd,he,hle,heq⟩ := h.1.2 (Open.prime j P)
    exact ⟨d,e,pull_open φ.a a i j ha (P := P) hd,pull_open φ.b b l j hb (P := P) he,hle,
      fun hP => heq ((codim_one φ.b b l j hb P).trans hP)⟩
  · intro P hP hQ
    obtain ⟨d,e,hd,he,hle⟩ := h.2 (Open.prime j P)
      ((codim_one φ.a a i j ha P).trans hP)
      (fun hP' => hQ ((codim_one φ.b b l j hb P).symm.trans hP'))
    exact ⟨d,e,pull_open φ.a a i j ha (P := P) hd,pull_open φ.b b l j hb (P := P) he,hle⟩


variable [alg : IsAlgClosed k]

include alg in
theorem nef_open {π : X.S ⟶ W.S} {ρ : Y.S ⟶ V.S}
    (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hπ : ProjectiveOver π) (hρ : ProjectiveOver ρ) (hf : QFactorial Y)
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = Y.toSpec)
    (j : V.S ⟶ W.S) (he : i ≫ π = ρ ≫ j)
    {D : Divisor X} (h : Nef π D) : Nef ρ (Open.divisor i D) := by
  apply (nefCurveCriterion _ hρ hy _ (realCartierOfFactorial hf _)).mpr
  intro C hv
  rw [degree_open hx hy i hi C D h.1]
  exact (nefCurveCriterion _ hπ hx _ h.1).mp h _ (vertical i hi j he hv)

/-- The initial stage on the whole base. -/
abbrev whole (s : Stage W) : Spread W :=
  ⟨W,𝟙 _,inferInstance,by simp,s⟩

abbrev restricted (s : Stage W) (V : W.S.Opens) (hv : (V : Set W.S).Nonempty)
    (t : Stage (Open.openPart W V hv)) : Spread W :=
  ⟨_,V.ι,inferInstance,rfl,t⟩

include alg in
theorem restrict_state (s : Stage W) (S : ExceptionalState s)
    (b : Modification s.X W) (hb : b.f = s.π)
    (U : W.S.Opens) (hu : (U : Set W.S).Nonempty) :
    ∃ (t : Stage (Open.openPart W U hu)) (T : ExceptionalState t)
      (d : Modification t.X (Open.openPart W U hu)), d.f = t.π ∧
      Shrink (S := whole s) s (restricted s U hu t) ∧
      Shrink (S := whole S.stage) S.stage (restricted S.stage U hu T.stage) ∧
      T.upper = S.upper ∧ topologicalKrullDim T.stage.X.S = topologicalKrullDim S.stage.X.S := by
  obtain ⟨c,hc⟩ := S.modification b hb
  let A := s.π ⁻¹ᵁ U
  let B := S.φ.ρ ⁻¹ᵁ U
  let C := S.φ.a.f ⁻¹ᵁ A
  have hA : (A : Set s.X.S).Nonempty := by
    unfold A
    rw [← hb]
    exact preimage_nonempty b U hu
  have hB : (B : Set S.φ.Y.S).Nonempty := by
    unfold B
    rw [← hc]
    exact preimage_nonempty c U hu
  have hC := preimage_nonempty S.φ.a A hA
  let X := Open.openPart s.X A hA
  let Y := Open.openPart S.φ.Y B hB
  let Z := Open.openPart S.φ.W C hC
  let V := Open.openPart W U hu
  let i : X.S ⟶ s.X.S := A.ι
  let j : Y.S ⟶ S.φ.Y.S := B.ι
  let l : Z.S ⟶ S.φ.W.S := C.ι
  let u : V.S ⟶ W.S := U.ι
  have hii : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion A.ι)
  have hjj : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion B.ι)
  have : IsOpenImmersion l := inferInstanceAs (IsOpenImmersion C.ι)
  have hx : IsNormal X.S := Open.normalOpenPart s.X s.pair.1.2.1.1 A
  have hy : IsNormal Y.S := Open.normalOpenPart S.φ.Y S.φ.normal B
  have hz : IsNormal Z.S := Open.normalOpenPart S.φ.W S.φ.normalW C
  obtain ⟨d,hd⟩ := modification_open b U A hu hA (by rw [hb])
  obtain ⟨e,he⟩ := modification_open c U B hu hB (by rw [hc])
  have h₁ : i ≫ s.π = d.f ≫ u := by rw [← hb];exact hd
  have h₂ : j ≫ S.φ.ρ = e.f ≫ u := by
    rw [← hc]
    exact he
  have hfac := Open.factorial i s.fac
  have hfac' := Open.factorial j S.fac
  let t : Stage V := ⟨X,d.f,d.projective,hfac,Open.divisor i s.K,
    Open.divisor i s.B,Open.divisor i s.C,Open.dlt i rfl hx s.fac hfac
      s.pair s.pair.1.1 le_rfl⟩
  have hpair := Open.dlt j rfl hy S.fac hfac' S.pair S.pair.1.1 le_rfl
  obtain ⟨a',ha⟩ := modification_open S.φ.a A C hA hC rfl
  have hC' : C = S.φ.b.f ⁻¹ᵁ B := by
    ext x
    change (S.φ.a.f ≫ s.π) x ∈ U ↔ (S.φ.b.f ≫ S.φ.ρ) x ∈ U
    rw [S.φ.overBase]
  obtain ⟨b',hb'⟩ := modification_open S.φ.b B C hB hC hC'
  change l ≫ S.φ.a.f = a'.f ≫ i at ha
  change l ≫ S.φ.b.f = b'.f ≫ j at hb'
  have hc' : a'.f ≫ d.f = b'.f ≫ e.f := by
    have : IsOpenImmersion u := inferInstanceAs (IsOpenImmersion U.ι)
    apply (cancel_mono u).mp
    rw [Category.assoc,Category.assoc,← h₁,← h₂,
      ← Category.assoc,← Category.assoc b'.f,← ha,← hb',Category.assoc,
      S.φ.overBase,Category.assoc]
  have hno (P : Prime Z) (h : Order.coheight (b'.f P.val) = 1) :
      Order.coheight (a'.f P.val) = 1 :=
    (codim_one S.φ.a a' i l ha P).symm.trans (S.φ.noExtraction (Open.prime l P)
      ((codim_one S.φ.b b' j l hb' P).trans h))
  let ψ : BirationalContraction d.f := ⟨Y,hy,e.f,e.projective,Z,hz,a',b',hc',hno⟩


  have ht {D : Divisor s.X} {G : Divisor S.φ.Y} (h : TransformsTo S.φ D G) :
      TransformsTo ψ (Open.divisor i D) (Open.divisor j G) := by
    intro E P Q hp hq
    have hP : S.φ.a.f (l E.val) = i (a'.f E.val) :=
      congrArg (fun r : Z.S ⟶ s.X.S => r E.val) ha
    have hQ : S.φ.b.f (l E.val) = j (b'.f E.val) :=
      congrArg (fun r : Z.S ⟶ S.φ.Y.S => r E.val) hb'
    exact h (Open.prime l E) (Open.prime i P) (Open.prime j Q)
      (hP.trans (congrArg i hp)) (hQ.trans (congrArg j hq))
  have hneg : Negative ψ t.D (Open.divisor j S.K + Open.divisor j S.B) := by
    have hD : t.D = Open.divisor i s.D := by ext; rfl
    have hD' : Open.divisor j S.K + Open.divisor j S.B = Open.divisor j (S.K + S.B) :=
      by ext; rfl
    rw [hD,hD']
    exact compare_negative S.φ a' b' i l j ha hb' hy e.f e.projective hz hc' hno S.comparison hfac'
  have hnef : Nef ψ.ρ (Open.divisor j S.K + Open.divisor j S.B +
      S.upper • Open.divisor j S.C) := by
    have heq : Open.divisor j S.K + Open.divisor j S.B + S.upper • Open.divisor j S.C =
        Open.divisor j (S.K+S.B+S.upper • S.C) := by ext; rfl
    rw [heq]
    exact nef_open S.φ.normal hy S.φ.projective e.projective hfac' j rfl u h₂ S.nef
  let T : ExceptionalState t :=
    ⟨ψ,hfac',Open.divisor j S.K,Open.divisor j S.B,Open.divisor j S.C,hpair,
      ht S.canonical,ht S.boundary,ht S.scaling,hneg,S.upper,S.positive,hnef⟩
  have hri : Set.range i = s.π ⁻¹' Set.range u := by
    change Set.range A.ι = s.π ⁻¹' Set.range U.ι
    rw [Scheme.Opens.range_ι,Scheme.Opens.range_ι]
    rfl
  have hrj : Set.range j = S.stage.π ⁻¹' Set.range u := by
    change Set.range B.ι = S.stage.π ⁻¹' Set.range U.ι
    rw [Scheme.Opens.range_ι,Scheme.Opens.range_ι]
    rfl
  have pr (D : Divisor s.X) : ProperRestriction i D (Open.divisor i D) :=
    (Open.proper i).mpr ⟨realCartierOfFactorial s.fac _,fun _ => rfl⟩
  have pr' (D : Divisor S.φ.Y) : ProperRestriction j D (Open.divisor j D) :=
    (Open.proper j).mpr ⟨realCartierOfFactorial S.fac _,fun _ => rfl⟩
  have : IsOpenImmersion u := inferInstanceAs (IsOpenImmersion U.ι)
  exact ⟨t,T,d,rfl,⟨u,i,this,Category.comp_id _,hii,h₁,hri,pr _,pr _,pr _⟩,
    ⟨u,j,this,Category.comp_id _,hjj,h₂,hrj,pr' _,pr' _,pr' _⟩,
    rfl,ExtraBase.dimension S.φ.Y B hB⟩

end BCHM.Graphs.Discard
end
