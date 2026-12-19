module

public import BCHM.Session5.MovStrict
public import BCHM.Session5.DesMargin
import BCHM.Session2.ResolutionLocus
import BCHM.Session2.ResolutionGraph
import BCHM.Session2.ResolutionProduct
import BCHM.Session2.DilutionRegular
import BCHM.Session3.Crossings
import Mathlib.Tactic.Linarith

/-! Resolution of a rational map with a big effective klt boundary. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X T U : Variety k} {π : X.S ⟶ U.S}

theorem graphModification (Q : MapGraph π) (a : Modification T X)
    (u : T.S ⟶ Q.W.S) (hu : u ≫ Q.a.f = a.f) : ∃ c : Modification T Q.W, c.f = u := by
  have := Q.a.projective.1.isSeparated
  have hproj : ProjectiveOver u := ⟨IsProjectiveMorphism.of_comp u Q.a.f
    (by rw [hu]; exact a.projective.1), by rw [← Q.a.projective.2,← Category.assoc,hu,a.projective.2]⟩
  have hgen {W : Variety k} (b : Modification W X) :
      b.f (genericPoint W.S) = genericPoint X.S := by
    have h := b.birational.bijOn.mapsTo
      (show genericPoint W.S ∈ genericPoints W.S from by rw [genericPoints_eq_singleton]; rfl)
    rwa [genericPoints_eq_singleton,Set.mem_singleton_iff] at h
  have hu' : u (genericPoint T.S) = genericPoint Q.W.S := by
    obtain ⟨O,hO,hiso⟩ := Resolution.iso_generic Q.a
    apply graphPointUnique Q O (by rw [hgen]; exact hO)
    rw [← Scheme.Hom.comp_apply,hu,hgen,hgen]
  have hi : IsBirational u := by
    refine Resolution.generic_birational _ hu' ?_
    have hc : IsBirational (u ≫ Q.a.f) := hu.symm ▸ a.birational
    have hc' := hc.isIso_stalkMap (genericPoint T.S) (by rw [genericPoints_eq_singleton]; rfl)
    rw [Scheme.Hom.stalkMap_comp] at hc'
    have hh := Q.a.birational.isIso_stalkMap (u (genericPoint T.S))
      (by rw [genericPoints_eq_singleton,hu']; rfl)
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ (Q.a.f.stalkMap (u (genericPoint T.S)))
      (u.stalkMap (genericPoint T.S)) hh hc'
  exact Resolution.modification_of_birational u hproj hi

theorem resolvesOfLift (Q : MapGraph π) (a : Modification T X)
    (u : T.S ⟶ Q.W.S) (hu : u ≫ Q.a.f = a.f) : Resolves Q a (u ≫ Q.b) := by
  obtain ⟨c,hc⟩ := graphModification Q a u hu
  refine ⟨T,.identity T,c,?_,?_⟩
  · change 𝟙 _ ≫ a.f = _
    rw [Category.id_comp,hc,hu]
  · change 𝟙 _ ≫ u ≫ Q.b = _
    rw [Category.id_comp,hc]

/-- Resolve both graphs and the boundary at once, retaining the maps
to each graph. -/
theorem resolveTwoGraphs [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (B : Divisor X) (Q R : MapGraph π) :
    ∃ (T : Variety k) (a : Modification T X) (b : Modification T Q.W)
      (c : Modification T R.W) (S : Closeds T.S),
      b.f ≫ Q.a.f = a.f ∧ c.f ≫ R.a.f = a.f ∧ IsNormal T.S ∧
      (∀ E : Prime T, a.f E.val ∈ support B → E.val ∈ S) ∧
      (∀ w, ¬IsoAt a.f (a.f w) → w ∈ S) ∧ ∀ w, StrictAt T.S S w := by
  have : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let Z : Closeds X.S := ⟨support B,Session3.supportClosed B⟩
  have hz : Z ≠ ⊤ := by
    intro he
    exact Session3.genericOutside B (show genericPoint X.S ∈ Z by rw [he]; trivial)
  let q : Σ W : Variety k, Modification W X := ⟨Q.W,Q.a⟩
  let r : Σ W : Variety k, Modification W X := ⟨R.W,R.a⟩
  let M : Markings X :=
    ⟨{Z},fun z h => (Finset.mem_singleton.mp h).symm ▸ hz,∅,by simp,{q,r},∅,by simp⟩
  have hM : M.closedUnion = Z := by simp [M,Markings.closedUnion]
  have hg : M.GoodOn ⊥ :=
    ⟨by simp,by simp [M],fun J _ => Resolution.iso_of_local J.2.f ⊥ (by simp),by simp [M]⟩
  obtain ⟨T,a,_,ht,hm,_,_,⟨S,hS,hbad,hstrict⟩,_⟩ := simultaneousResolution hfrob hx M ⊥ hg
  obtain ⟨u,hu⟩ := hm q (Finset.mem_insert_self _ _)
  obtain ⟨v,hv⟩ := hm r (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [hM] at hS
  obtain ⟨b,heq⟩ := graphModification Q a u hu
  obtain ⟨c,heq'⟩ := graphModification R a v hv
  exact ⟨T,a,b,c,S,by rw [heq]; exact hu,by rw [heq']; exact hv,ht,fun E hE => hS hE,hbad,hstrict⟩

private theorem shrinkCoefficients (A : Divisor T) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ E, (s • A) E < 1 := by
  let c := ∑ P ∈ A.support, |A P|
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hp : 0 < c+1 := by linarith
  refine ⟨(c+1)⁻¹,inv_pos.mpr hp,(inv_le_one₀ hp).mpr (by linarith),fun E => ?_⟩
  rw [Finsupp.smul_apply,smul_eq_mul,inv_mul_lt_iff₀ hp,mul_one]
  by_cases h : E ∈ A.support
  · have hle : |A E| ≤ c := Finset.single_le_sum (f := fun P => |A P|)
      (fun _ _ => abs_nonneg _) h
    exact (le_abs_self _).trans_lt (hle.trans_lt (lt_add_one c))
  rw [Finsupp.notMem_support_iff.mp h]
  exact hp

theorem overIsoPrime (a : Modification T X) (Q : Prime T)
    (h : IsoAt a.f (a.f Q.val)) : Order.coheight (a.f Q.val) = 1 := by
  obtain ⟨V,hv,hi⟩ := h
  let y : (a.f ⁻¹ᵁ V).toScheme := ⟨Q.val,hv⟩
  calc
    _ = Order.coheight ((a.f ∣_ V) y) := by
      rw [← morphismRestrict_base_coe a.f V y]
      exact coheight_eq_of_isOpenImmersion V.ι
    _ = Order.coheight y := coheight_eq_of_isOpenImmersion (a.f ∣_ V)
    _ = Order.coheight Q.val := (coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ V).ι).symm
    _ = 1 := Q.property

set_option maxHeartbeats 1500000 in
/-- The lower bound for bigness may come from another model. At a
marked prime one can then cap the raised coefficient by any nonnegative
number dominating both the crepant coefficient and this ample bound. -/
theorem raiseWithBound [IsAlgClosed k] {K B : Divisor X} (hk : KltPair K B)
    (a : Modification T X) (ht : IsNormal T.S) (Z : Closeds T.S)
    (hz : ∀ E : Prime T, a.f E.val ∈ support B → E.val ∈ Z)
    (hexc : ∀ w, ¬IsoAt a.f (a.f w) → w ∈ Z) (hs : ∀ w, StrictAt T.S Z w)
    {L A : Divisor T} (hl : IsCanonical L) (hl' : PushesTo a L K)
    (ha : Ample (a.f ≫ π) A)
    (hle : ∀ P : Prime X, ∀ E : Prime T, a.f E.val = P.val → A E ≤ B P) :
    ∃ Λ D F : Divisor T, KltPair L Λ ∧ Big (a.f ≫ π) Λ ∧ PullsTo a (K+B) D ∧
      L+Λ = D+F ∧ 0 ≤ F ∧ (∀ E ∈ F.support, Exceptional a E) ∧
      (∀ x, SNCAt Λ x) ∧ ∀ (E : Prime T) (r : ℝ), 0 ≤ r → (D-L) E ≤ r → A E ≤ r → Λ E ≤ r := by
  obtain ⟨D,hd,_,hd'⟩ := pullbackExists hk.1.1 ht a (K+B) hk.1.2.2
  obtain ⟨s,hp,h1,hlt⟩ := shrinkCoefficients A
  let Λ := (D-L) ⊔ (0 ⊔ s • A)
  have hge : D-L ≤ Λ := le_sup_left
  have hn : 0 ≤ Λ := le_trans le_sup_left le_sup_right
  have hpush (P : Prime X) (E : Prime T) (hE : a.f E.val = P.val) :
      Λ E = B P ∧ (D-L) E = B P := by
    have hpos : 0 ≤ B P := hk.2.1 P
    have hb' : s * A E ≤ B P := (mul_le_mul_of_nonneg_left
      (hle P E hE) hp.le).trans (mul_le_of_le_one_left hpos h1)
    have h : (D-L) E = B P := by
      rw [Finsupp.sub_apply,hd' P E hE,hl' P E hE,Finsupp.add_apply,add_sub_cancel_left]
    refine ⟨?_,h⟩
    unfold Λ
    rw [Finsupp.sup_apply,Finsupp.sup_apply,Finsupp.zero_apply,h]
    exact sup_eq_left.mpr (sup_le hpos hb')
  have hsnc (x : T.S) : SNCAt Λ x := by
    refine Session3.sncAtOfStrictAt finiteOrderSupport ht Z Λ ?_ x (hs x)
    simp only [support,Set.iUnion_subset_iff]
    intro E hE
    apply closure_minimal _ Z.isClosed
    rw [Set.singleton_subset_iff]
    by_cases hi : IsoAt a.f (a.f E.val)
    · let P : Prime X := ⟨a.f E.val,overIsoPrime a E hi⟩
      apply hz E
      exact Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr
        ((hpush P E rfl).1 ▸ Finsupp.mem_support_iff.mp hE),subset_closure (Set.mem_singleton _)⟩
    exact hexc E.val hi
  have hsub : SubPair L Λ :=
    ⟨ht,hl,Dilution.realCartierOnRegular ht (fun x => (hs x).1) _⟩
  refine ⟨Λ,D,Λ-(D-L),⟨hsub,hn,?_⟩,⟨s • A,scalePositive ha hp,le_trans le_sup_right
    le_sup_right⟩,hd,by abel,sub_nonneg.mpr hge,?_,hsnc,?_⟩
  · obtain ⟨I,hI,_,hpushI⟩ := pullbackExists ht ht (Modification.identity T) _ hsub.2.2
    rw [show I = L+Λ from Finsupp.ext fun P => hpushI P P rfl] at hI
    apply (kltOnResolution _ _ hsub _ ht L Λ hl
      (fun _ _ h => congrArg L (Subtype.ext h)) hI hsnc).mpr
    intro P
    unfold Λ
    rw [Finsupp.sup_apply,Finsupp.sup_apply,Finsupp.zero_apply]
    exact sup_lt_iff.mpr ⟨Klt.bound hk.1 hk.2.2 a ht L (D-L) hl hl' (by simpa using hd) P,
      sup_lt_iff.mpr ⟨zero_lt_one,hlt P⟩⟩
  · intro E hE hno
    obtain ⟨h,h'⟩ := hpush ⟨_,hno⟩ E rfl
    exact Finsupp.mem_support_iff.mp hE (sub_eq_zero.mpr (h.trans h'.symm))

  · intro E r hr hD hA
    unfold Λ
    rw [Finsupp.sup_apply,Finsupp.sup_apply,Finsupp.zero_apply,Finsupp.smul_apply]
    exact sup_le hD (sup_le hr ((mul_le_mul_of_nonneg_left hA hp.le).trans
      (mul_le_of_le_one_left hr h1)))

set_option maxHeartbeats 1500000 in
theorem raiseOnModelTraced [IsAlgClosed k] (hπ : ProjectiveOver π) (hx : QFactorial X)
    {K B : Divisor X} (hk : KltPair K B) (hb : Big π B)
    (a : Modification T X) (ht : IsNormal T.S) (Z : Closeds T.S)
    (hz : ∀ E : Prime T, a.f E.val ∈ support B → E.val ∈ Z)
    (hexc : ∀ w, ¬IsoAt a.f (a.f w) → w ∈ Z) (hs : ∀ w, StrictAt T.S Z w) :
    ∃ L Λ D F : Divisor T, KltPair L Λ ∧ Big (a.f ≫ π) Λ ∧ PullsTo a (K+B) D ∧
      L+Λ = D+F ∧ 0 ≤ F ∧ (∀ E ∈ F.support, Exceptional a E) ∧
      (∀ x, SNCAt Λ x) ∧ PushesTo a L K := by
  obtain ⟨L,⟨hl,hl'⟩,_⟩ := canonicalLift a hk.1.1 ht K hk.1.2.1
  have hc := realCartierOfFactorial hx B
  obtain ⟨R,hr,_,hr'⟩ := pullbackExists hk.1.1 ht a B hc
  obtain ⟨A,ha,hle⟩ := (birationalPositivity π hπ hk.1.1 a ht B R hc hr).1.mp hb
  obtain ⟨Λ,D,F,hk',hb',hd,he,hF,hexc',hsnc,_⟩ := raiseWithBound hk a ht Z hz hexc hs hl hl' ha
    (fun P E hE => (hle E).trans_eq (hr' P E hE))
  exact ⟨L,Λ,D,F,hk',hb',hd,he,hF,hexc',hsnc,hl'⟩

theorem raiseOnModel [IsAlgClosed k] (hπ : ProjectiveOver π) (hx : QFactorial X)
    {K B : Divisor X} (hk : KltPair K B) (hb : Big π B)
    (a : Modification T X) (ht : IsNormal T.S) (Z : Closeds T.S)
    (hz : ∀ E : Prime T, a.f E.val ∈ support B → E.val ∈ Z)
    (hexc : ∀ w, ¬IsoAt a.f (a.f w) → w ∈ Z) (hs : ∀ w, StrictAt T.S Z w) :
    ∃ L Λ D F : Divisor T, KltPair L Λ ∧ Big (a.f ≫ π) Λ ∧ PullsTo a (K+B) D ∧
      L+Λ = D+F ∧ 0 ≤ F ∧ (∀ E ∈ F.support, Exceptional a E) ∧ ∀ x, SNCAt Λ x := by
  obtain ⟨L,G,D,F,h,h',hd,e,hF,hF',hs',_⟩ := raiseOnModelTraced hπ hx hk hb a ht Z hz hexc hs
  exact ⟨L,G,D,F,h,h',hd,e,hF,hF',hs'⟩

end BCHM.NV
end
