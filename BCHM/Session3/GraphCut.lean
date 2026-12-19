module
public import BCHM.Session3.GraphLocalization
public import BCHM.Session3.NegativeOpen
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! Principal restrictions of failed affine charts. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs
open Session3.Open
variable {k : Type u} [Field k] [IsAlgClosed k] {X W T V : Variety k}

theorem Slope.open_prime {K : Divisor X} {S : Prime X} {q : ℚ}
    (h : Slope K S 0 q) (i : T.S ⟶ X.S) [IsOpenImmersion i]
    (P : Prime T) (he : prime i P = S) : Slope (divisor i K) P 0 q := by
  subst S
  have := dominant i
  obtain ⟨hq,m,hm,t,ht,hord⟩ := h
  refine ⟨hq,m,hm,dominantFunctionFieldMap i t,(map_ne_zero _).mpr ht,fun R => ?_⟩
  rw [ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
  simpa [Prime.divisor,Finsupp.single_apply,(prime i).injective.eq_iff,
    Finsupp.nsmul_apply,ord] using! hord (prime i R)

theorem Chart.failed_at (Z : Chart X) (x : Z.W.S) (h : FailsAt Z.a Z.K Z.S.divisor x) :
    Z.Failed := by
  intro hf
  have idres (D : Divisor Z.Y) : ProperRestriction (𝟙 Z.Y.S) D D := by
    refine (proper _).mpr ⟨realCartierOfFactorial Z.data.1 D,fun P => ?_⟩
    exact congrArg D (Subtype.ext rfl)
  refine h ⊤ trivial ⟨Z.Y,Z.W,𝟙 _,𝟙 _,Z.a,Z.K,Z.S.divisor,inferInstance,inferInstance,
    Category.id_comp _,Category.id_comp _,by simp,?_,?_,idres _,idres _,hf⟩
  · exact Set.range_eq_univ.mpr Function.surjective_id
  · exact Set.range_eq_univ.mpr Function.surjective_id

def Chart.Restricted (Z Y : Chart X) : Prop :=
  ∃ (i : Y.Y.S ⟶ Z.Y.S) (_ : IsOpenImmersion i), i ≫ Z.Y.toSpec = Y.Y.toSpec ∧
    prime i Y.S = Z.S ∧ Y.K = divisor i Z.K ∧
    (letI := dominant i
     ∀ t, Y.ι t = dominantFunctionFieldMap i (Z.ι t))

/-- The same point of failure and the field map on the target survive
restriction to an open neighbourhood. -/
def Chart.Retains (Z Y : Chart X) (x : Z.W.S) : Prop :=
  ∃ (j : Y.W.S ⟶ Z.W.S) (_ : IsOpenImmersion j) (y : Y.W.S),
    j ≫ Z.W.toSpec = Y.W.toSpec ∧ j y = x ∧ FailsAt Y.a Y.K Y.S.divisor y ∧
    (letI := dominant j
     ∀ f, Y.a.pull.symm (Y.ι f) = dominantFunctionFieldMap j (Z.a.pull.symm (Z.ι f)))

/-- The two function field identifications on this open agree on the base.
This also records the actual image of the new pole divisor. -/
theorem Chart.restrict_at (Z : Chart X) (U : Z.W.S.Opens) (hU : IsAffineOpen U)
    (x : Z.W.S) (hx : x ∈ U) (hfail : FailsAt Z.a Z.K Z.S.divisor x) :
    ∃ (Y : Chart X) (j : Y.W.S ⟶ Z.W.S) (_ : IsOpenImmersion j),
      Set.range j = (U : Set Z.W.S) ∧ Y.Failed ∧ Z.Restricted Y ∧ j Y.D.val = Z.D.val ∧ Z.Retains Y x ∧
      ∀ (Q : Prime Y.W) (R : Prime Z.W), j Q.val = R.val →
        ∀ t, ord Q (Y.a.pull.symm (Y.ι t)) = ord R (Z.a.pull.symm (Z.ι t)) := by
  obtain ⟨z,hz⟩ := Resolution.surjective Z.a x
  have hu : (U : Set Z.W.S).Nonempty := ⟨x,hx⟩
  have hv : ((Z.a.f ⁻¹ᵁ U) : Set Z.Y.S).Nonempty :=
    ⟨z,show Z.a.f z ∈ U by rw [hz];exact hx⟩
  let T := openPart Z.Y _ hv
  let V := openPart Z.W U hu
  have hVT : AlgebraicGeometry.IsIntegral V.S := V.integral
  have hTT : AlgebraicGeometry.IsIntegral T.S := T.integral
  let i : T.S ⟶ Z.Y.S := (Z.a.f ⁻¹ᵁ U).ι
  let j : V.S ⟶ Z.W.S := U.ι
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (Z.a.f ⁻¹ᵁ U).ι)
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion U.ι)
  obtain ⟨b,hb⟩ := openModel Z.a U hu hv
  have hc := Z.data.2.2.2.2.2.2.1
  have hc' : Contraction b.f := hb.symm ▸ contractionOpen hc U hu hv
  have he : i ≫ Z.a.f = b.f ≫ j := by unfold i j;rw [hb,morphismRestrict_ι]
  have hr : Set.range i = Z.a.f ⁻¹' Set.range j := by
    unfold i j
    rw [Scheme.Opens.range_ι,Scheme.Opens.range_ι]
    rfl
  let t : V.S := ⟨x,hx⟩
  obtain ⟨P,hP,hneg,hf⟩ := negative_with_prime Z.a b i j rfl rfl he hr
    (normalOpenPart Z.Y Z.data.2.1.1.2.1.1 _) hc' Z.K Z.S 0 Z.data t (by
      rw [add_zero];exact hfail)
  have hz' : divisor i 0 = 0 := by ext; rfl
  rw [hz'] at hneg hf
  rw [add_zero] at hf
  let D : Prime V := ⟨_,hneg.2.2.2.2.2.1 P⟩
  have hD : j D.val = Z.D.val := by
    change (b.f ≫ j) P.val = _
    rw [← he]
    exact (congrArg (fun R : Prime Z.Y => Z.a.f R.val) hP).trans Z.image
  have := V.locallyFiniteType
  have := LocallyOfFiniteType.jacobsonSpace V.toSpec
  obtain ⟨w,hw,hcl⟩ := nonempty_inter_closedPoints
    (show D.locus.Nonempty from ⟨D.val,subset_closure rfl⟩) isClosed_closure.isLocallyClosed
  have := dominant i
  have := dominant j
  let e := RingEquiv.ofBijective _ (open_bijective i)
  let Y : Chart X := ⟨T,V,b,hU,divisor i Z.K,P,hneg,Z.q,Z.slope.open_prime i P hP,
    D,rfl,Z.ι.trans e,fun c => (congrArg e (Z.const c)).trans (constants i rfl c),w,hcl,hw⟩
  refine ⟨Y,j,inferInstance,Scheme.Opens.range_ι U,Y.failed_at t hf,⟨i,inferInstance,rfl,hP,rfl,fun _ => rfl⟩,hD,?_⟩
  have hfield (f : X.F) : b.pull.symm (e (Z.ι f)) = dominantFunctionFieldMap j (Z.a.pull.symm (Z.ι f)) := by
    apply b.pull.injective
    rw [RingEquiv.apply_symm_apply,pull_square b Z.a j i he,RingEquiv.apply_symm_apply]
    rfl
  refine ⟨⟨j,inferInstance,t,rfl,rfl,hf,hfield⟩,?_⟩
  intro Q R hR f
  change ord Q (b.pull.symm (e (Z.ι f))) = _
  rw [hfield f,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion,hR]
  rfl

theorem Chart.restrict_keeps (Z : Chart X) (U : Z.W.S.Opens) (hU : IsAffineOpen U)
    (x : Z.W.S) (hx : x ∈ U) (hfail : FailsAt Z.a Z.K Z.S.divisor x) :
    ∃ (Y : Chart X) (j : Y.W.S ⟶ Z.W.S) (_ : IsOpenImmersion j),
      Set.range j = (U : Set Z.W.S) ∧ Y.Failed ∧ Z.Restricted Y ∧ j Y.D.val = Z.D.val ∧
      ∀ (Q : Prime Y.W) (R : Prime Z.W), j Q.val = R.val →
        ∀ t, ord Q (Y.a.pull.symm (Y.ι t)) = ord R (Z.a.pull.symm (Z.ι t)) := by
  obtain ⟨Y,j,hj,hr,hf,hkeep,hD,_,ho⟩ := Z.restrict_at U hU x hx hfail
  exact ⟨Y,j,hj,hr,hf,hkeep,hD,ho⟩

theorem Chart.restrict_open (Z : Chart X) (U : Z.W.S.Opens) (hU : IsAffineOpen U)
    (x : Z.W.S) (hx : x ∈ U) (hfail : FailsAt Z.a Z.K Z.S.divisor x) :
    ∃ (Y : Chart X) (j : Y.W.S ⟶ Z.W.S) (_ : IsOpenImmersion j),
      Set.range j = (U : Set Z.W.S) ∧ Y.Failed ∧ j Y.D.val = Z.D.val ∧
      ∀ (Q : Prime Y.W) (R : Prime Z.W), j Q.val = R.val →
        ∀ t, ord Q (Y.a.pull.symm (Y.ι t)) = ord R (Z.a.pull.symm (Z.ι t)) := by
  obtain ⟨Y,j,hj,hr,hf,_,hD,ho⟩ := Z.restrict_keeps U hU x hx hfail
  exact ⟨Y,j,hj,hr,hf,hD,ho⟩

theorem Chart.cut_at (Z : Chart X) (x : Z.W.S) (hf : FailsAt Z.a Z.K Z.S.divisor x)
    (e : X.F) (b : Γ(Z.W.S,⊤)) (hb : x ∈ Z.W.S.basicOpen b)
    (he : Z.a.pull.symm (Z.ι e) = Z.W.S.germToFunctionField ⊤ b) :
    ∃ Y : Chart X, Y.Failed ∧ Z.Restricted Y ∧ Z.Retains Y x ∧ Z.A ⊆ Y.A ∧ Z.cutOrders Y e := by
  have := Z.affine
  obtain ⟨Y,j,hj,hr,hY,hkeep,hD,hat,hord⟩ := Z.restrict_at _ ((isAffineOpen_top Z.W.S).basicOpen b) x hb hf
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have hD' : prime j Y.D = Z.D := Subtype.ext hD
  have ho (Q : Prime Y.W) (t : X.F) := hord Q (prime j Q) rfl t
  refine ⟨Y,hY,hkeep,hat,?_,?_,?_⟩
  · intro t ht
    rcases ht with h|h
    · have ht0 : t = 0 := Z.ι.injective (Z.a.pull.symm.injective (by rwa [map_zero,map_zero]))
      exact .inl (by simp [ht0])
    right
    intro Q hQ
    rw [ho Q]
    exact h (prime j Q) trivial
  · intro Q hQ
    refine ⟨prime j Q,fun h => hQ ((prime j).injective (h.trans hD'.symm)),?_,ho Q⟩
    have hm : (prime j Q).val ∈ Z.W.S.basicOpen b :=
      hr.subset ⟨Q.val,rfl⟩
    rw [he]
    exact Scheme.ord_eq_zero_of_mem_basicOpen (U := ⊤) ⟨_,trivial⟩ hm
  · intro t ht
    by_cases ht0 : t = 0
    · exact ⟨0,.inl (by simp [ht0])⟩
    let u := Z.a.pull.symm (Z.ι t)
    have hu : u ≠ 0 := (map_ne_zero _).mpr ((map_ne_zero _).mpr ht0)
    have hn (P : Prime Z.W) (hp : P ≠ Z.D) (hm : P.val ∈ Z.W.S.basicOpen b) : 0 ≤ ord P u := by
      obtain ⟨Q,hQ⟩ := prime_of_image j P (hr.symm.subset hm)
      have hne : Q ≠ Y.D := fun e => hp (hQ.symm.trans ((congrArg (prime j) e).trans hD'))
      have hz := ht.resolve_left ((map_ne_zero _).mpr ht0) Q hne
      rwa [hord Q P (congrArg Subtype.val hQ)] at hz
    obtain ⟨_,⟨n,rfl⟩,_,hn',_⟩ := clear_off_prime Z.data.2.2.2.2.2.2.1.2.1 Z.D b hb0 u hu hn
    refine ⟨n,.inr fun P hp => ?_⟩
    rw [map_mul,map_pow,map_mul,map_pow,he]
    exact hn' P hp

theorem Chart.cut_keeps (Z : Chart X) (x : Z.W.S) (hf : FailsAt Z.a Z.K Z.S.divisor x)
    (e : X.F) (b : Γ(Z.W.S,⊤)) (hb : x ∈ Z.W.S.basicOpen b)
    (he : Z.a.pull.symm (Z.ι e) = Z.W.S.germToFunctionField ⊤ b) :
    ∃ Y : Chart X, Y.Failed ∧ Z.Restricted Y ∧ Z.A ⊆ Y.A ∧ Z.cutOrders Y e := by
  obtain ⟨Y,hY,hkeep,_,ha,hc⟩ := Z.cut_at x hf e b hb he
  exact ⟨Y,hY,hkeep,ha,hc⟩

theorem Chart.cut (Z : Chart X) (x : Z.W.S) (hf : FailsAt Z.a Z.K Z.S.divisor x)
    (e : X.F) (b : Γ(Z.W.S,⊤)) (hb : x ∈ Z.W.S.basicOpen b)
    (he : Z.a.pull.symm (Z.ι e) = Z.W.S.germToFunctionField ⊤ b) :
    ∃ Y : Chart X, Y.Failed ∧ Z.A ⊆ Y.A ∧ Z.cutOrders Y e := by
  obtain ⟨Y,hY,_,ha,hc⟩ := Z.cut_keeps x hf e b hb he
  exact ⟨Y,hY,ha,hc⟩

/-- Once the failure on a single floor has been found, only orders of
ordinary primes and the map to the old base are needed. -/
theorem OrdinaryOrders.transition_at {a : Modification X W} {S : Prime X} {D : Prime W}
    {K B : Divisor X} {Z : Chart X} (ho : OrdinaryOrders a D Z)
    (hw : IsAffine W.S) (ha : NegativeFloor a K S B)
    (he : a.f S.val = D.val) (hdesc : ∀ P, QCartier P → NumEq a.f P 0 → Descends a.f P)
    (x : Z.W.S) (hf : FailsAt Z.a Z.K Z.S.divisor x)
    (r : Z.W.S ⟶ W.S) [IsDominant r]
    (hr : ∀ t, Z.a.pull.symm (Z.ι (a.pull t)) = dominantFunctionFieldMap r t) :
    ∃ Y : Chart X, Y.Failed ∧ Z.Restricted Y ∧ Z.Retains Y x ∧ Z.A ⊆ Y.A ∧
      ∃ s ∈ Complement a D, s ≠ 0 ∧ s ∈ Y.A ∧ s⁻¹ ∈ Y.A ∧ Y.C = Invert (Complement a D) s := by
  obtain ⟨b,hb,hcut⟩ := ho.localized hw ha he hdesc (r x)
  have hpre : Z.W.S.basicOpen (r.appTop b) = r ⁻¹ᵁ W.S.basicOpen b :=
    (r.preimage_basicOpen b).symm
  have hg : Z.a.pull.symm (Z.ι (a.pull (W.S.germToFunctionField ⊤ b))) =
      Z.W.S.germToFunctionField ⊤ (r.appTop b) := by
    rw [hr,← W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top (r x)),
      dominant_stalk,r.germ_stalkMap_apply]
    exact Z.W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _
  obtain ⟨Y,hY,hkeep,hat,hl,h⟩ := Z.cut_at x hf _ _ (by rw [hpre];exact hb) hg
  exact ⟨Y,hY,hkeep,hat,hl,hcut Y h⟩

theorem OrdinaryOrders.transition_keeps {a : Modification X W} {S : Prime X} {D : Prime W}
    {K B : Divisor X} {Z : Chart X} (ho : OrdinaryOrders a D Z)
    (hw : IsAffine W.S) (ha : NegativeFloor a K S B)
    (he : a.f S.val = D.val) (hdesc : ∀ P, QCartier P → NumEq a.f P 0 → Descends a.f P)
    (x : Z.W.S) (hf : FailsAt Z.a Z.K Z.S.divisor x)
    (r : Z.W.S ⟶ W.S) [IsDominant r]
    (hr : ∀ t, Z.a.pull.symm (Z.ι (a.pull t)) = dominantFunctionFieldMap r t) :
    ∃ Y : Chart X, Y.Failed ∧ Z.Restricted Y ∧ Z.A ⊆ Y.A ∧
      ∃ s ∈ Complement a D, s ≠ 0 ∧ s ∈ Y.A ∧ s⁻¹ ∈ Y.A ∧ Y.C = Invert (Complement a D) s := by
  obtain ⟨Y,hY,hkeep,_,ha,hc⟩ := ho.transition_at hw ha he hdesc x hf r hr
  exact ⟨Y,hY,hkeep,ha,hc⟩

theorem OrdinaryOrders.transition {a : Modification X W} {S : Prime X} {D : Prime W}
    {K B : Divisor X} {Z : Chart X} (ho : OrdinaryOrders a D Z)
    (hw : IsAffine W.S) (ha : NegativeFloor a K S B)
    (he : a.f S.val = D.val) (hdesc : ∀ P, QCartier P → NumEq a.f P 0 → Descends a.f P)
    (x : Z.W.S) (hf : FailsAt Z.a Z.K Z.S.divisor x)
    (r : Z.W.S ⟶ W.S) [IsDominant r]
    (hr : ∀ t, Z.a.pull.symm (Z.ι (a.pull t)) = dominantFunctionFieldMap r t) :
    ∃ Y : Chart X, Y.Failed ∧ Z.A ⊆ Y.A ∧
      ∃ s ∈ Complement a D, s ≠ 0 ∧ s ∈ Y.A ∧ s⁻¹ ∈ Y.A ∧ Y.C = Invert (Complement a D) s := by
  obtain ⟨Y,hY,_,ha',hs⟩ := ho.transition_keeps hw ha he hdesc x hf r hr
  exact ⟨Y,hY,ha',hs⟩

end BCHM.Graphs
end
