module

public import BCHM.Session5.MovSingle
public import BCHM.Session5.OpenPair
import BCHM.Session5.Raise
import BCHM.Session3.Crossings
import BCHM.Session2.DilutionRegular
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Dilution on a fixed high model. The small exceptional correction
makes the perturbed class ample without reaching coefficient one on
the crossing boundary. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.WitnessDilute
open Session1 MovingPlace
variable {k : Type u} [Field k] {X Y U : Variety k} {π : X.S ⟶ U.S}

lemma crossing (b : Modification Y X) (hn : IsNormal Y.S)
    (S : Closeds Y.S) {B : Divisor X}
    (hS : ∀ E : Prime Y, b.f E.val ∈ support B → E.val ∈ S)
    (hE : ∀ y, ¬IsoAt b.f (b.f y) → y ∈ S) (hstrict : ∀ y, StrictAt Y.S S y)
    {Γ C : Divisor Y} (hΓ : PushesTo b Γ B) (hc : ∀ E ∈ C.support, Exceptional b E) :
    ∀ x, SNCAt (Γ+C) x := by
  intro x
  apply Session3.sncAtOfStrictAt finiteOrderSupport hn S _ _ x (hstrict x)
  simp only [support,Set.iUnion_subset_iff]
  intro Q hQ
  apply closure_minimal _ S.isClosed
  rw [Set.singleton_subset_iff]
  by_cases hi : IsoAt b.f (b.f Q.val)
  · have he := overIsoPrime b Q hi
    let A : Prime X := ⟨b.f Q.val,he⟩
    have h0 : C Q = 0 := Finsupp.notMem_support_iff.mp (fun h => hc Q h he)
    have hB : B A ≠ 0 := by
      intro ht
      apply Finsupp.mem_support_iff.mp hQ
      rw [Finsupp.add_apply,hΓ A Q rfl,ht,h0,add_zero]
    exact hS Q (Set.mem_iUnion₂.mpr ⟨A,Finsupp.mem_support_iff.mpr hB,
      subset_closure (Set.mem_singleton _)⟩)
  exact hE Q.val hi

variable [IsAlgClosed k]

lemma noNew {K B J : Divisor X} (h : SubPair K B) (hk : Klt K B)
    (hl : SubLC K (B+J)) (hn : Dilution.NoNewPlaces K B J) : Klt K (B+J) := by
  intro T ht a
  obtain ⟨L,hL,hp,he⟩ := hk T ht a
  refine ⟨L,hL,hp,fun E => ?_⟩
  obtain ⟨d,⟨M,hM,hm,hc⟩,hd⟩ := hl.2 T ht a E
  have hML : M = L := (canonicalLift a h.1 ht K h.2.1).unique ⟨hM,hm⟩ ⟨hL,hp⟩
  subst M
  have hpos : 0 < d := by
    by_contra! h0
    obtain rfl : 0 = d := le_antisymm hd h0
    obtain ⟨R,hR,hr,hb⟩ := hn T ht a E ⟨L,hL,hp,hc⟩
    have heq : R = L := (canonicalLift a h.1 ht K h.2.1).unique ⟨hR,hr⟩ ⟨hL,hp⟩
    subst R
    obtain ⟨v,hv,hlt⟩ := he E
    rw [hv.unique hb h.1,sub_zero] at hlt
    exact lt_irrefl _ hlt
  exact ⟨_,hc,sub_lt_self _ hpos⟩

theorem high {p : ℕ} [CharP k p] (hp : p.Prime) (hπ : ProjectiveOver π)
    (hx : Regular X) {K B : Divisor X} (h : SubPair K B) (hk : Klt K B)
    (b : Modification Y X) (hn : IsNormal Y.S) (S : Closeds Y.S)
    (hS : ∀ E : Prime Y, b.f E.val ∈ support B → E.val ∈ S)
    (hE : ∀ y, ¬IsoAt b.f (b.f y) → y ∈ S) (hstrict : ∀ y, StrictAt Y.S S y)
    {L Γ : Divisor Y} (hl : IsCanonical L) (hp' : PushesTo b L K)
    (hΓ : PullsTo b (K+B) (L+Γ)) {A : Divisor X} {G N : Divisor Y}
    (ha : Ample π A) (hg : PullsTo b A G) (hnf : Nef (b.f ≫ π) N) :
    ∃ J, 0 ≤ J ∧ RelLinEq (b.f ≫ π) J (G+N) ∧ Klt L (Γ+J) := by
  have hlt := Klt.bound h hk b hn L Γ hl hp' hΓ
  obtain ⟨C,hc,ham,hlt',he⟩ := exceptionalCorrection hπ b h.1
    (hx.factorial h.1) hn ha hg hlt
  have hs := crossing b hn S hS hE hstrict (crepantPush b h.1 hn hp' hΓ) he
  have hsub : SubPair L (Γ+C) :=
    ⟨hn,hl,Dilution.realCartierOnRegular hn (fun x => (hs x).1) _⟩
  have hk' : Klt L (Γ+C) := (kltOnResolution _ _ hsub (Modification.identity Y) hn L _
    hl (fun _ _ h => congrArg L (Subtype.ext h)) (pullsIdentity hn hsub.2.2) hs).mpr hlt'
  have hlc : SubLC L (Γ+C) := (sncSubLC L _ hsub hs).mpr fun P => (hlt' P).le
  have hπ' := MovingPlace.overBase b hπ
  obtain ⟨J,hJ,hlin,hsub',hn'⟩ := diluteSub hp hπ' hlc hs (ampleAddNef _ hπ' hn _ _ ham hnf)
  refine ⟨C+J,add_nonneg hc hJ,?_,?_⟩
  · convert (RelLinEq.refl (b.f ≫ π) C).add hlin using 1
    abel
  · rw [← add_assoc]
    exact noNew hsub hk' hsub' hn'

end BCHM.NV.WitnessDilute
end
