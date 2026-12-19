module

public import BCHM.Session4.ExRationalLC
public import BCHM.Session4.Strict
public import BCHM.Session4.Margin
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {K B : Divisor X}

theorem genericOutside (D : Divisor X) : genericPoint X.S ∉ support D := by
  intro h
  obtain ⟨Q, _, hQ⟩ := Set.mem_iUnion₂.mp h
  have he : Q.val = genericPoint X.S :=
    ((specializes_iff_mem_closure.mpr hQ).antisymm (genericPoint_specializes _)).eq
  have hq := Q.property
  rw [he, show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at hq
  exact zero_ne_one hq

/-- Resolve the two supports together. The same model tests crepant
coefficients at every parameter, including when a component cancels. -/
theorem resolveMarked [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (h : SubPair K B) (A : Divisor X) (ha : RCartier A)
    (I : Finset X.S.IdealSheafData) (hI : ∀ J ∈ I, J.support ≠ ⊤) :
    ∃ (W : Variety k) (a : Modification W X) (L G H : Divisor W),
      IsNormal W.S ∧ IsCanonical L ∧ PushesTo a L K ∧
      PullsTo a (K+B) (L+G) ∧ PullsTo a A H ∧
      (∀ J ∈ I, ∀ y, InvertibleAt (J.comap a.f) y) ∧
      {E : Prime W | Exceptional a E}.Finite ∧
      ∀ t : ℝ, ∀ x, SNCAt (G + t • H) x := by
  letI : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let Z : Closeds X.S := ⟨support B ∪ support A, (supportClosed B).union (supportClosed A)⟩
  have hnot : Z ≠ ⊤ := by
    intro he
    have hmem : genericPoint X.S ∈ Z := by rw [he]; trivial
    exact hmem.elim (genericOutside B) (genericOutside A)
  let M : Markings X :=
    ⟨{Z}, fun z hz => (Finset.mem_singleton.mp hz).symm ▸ hnot, I, hI, ∅, ∅, by simp⟩
  have hM : Z ≤ M.closedUnion := by simp [M, Markings.closedUnion]
  have hgood : M.GoodOn ⊥ := by simp [Markings.GoodOn, M]
  obtain ⟨W, a, _, hw, _, _, hinv, ⟨T, hT, hlocus, hstrict⟩, F, _, _, _, hF⟩ :=
    simultaneousResolution hfrob h.1 M ⊥ hgood
  obtain ⟨L, ⟨hL, hl⟩, _⟩ := canonicalLift a h.1 hw K h.2.1
  obtain ⟨J, hJ, _, hj⟩ := pullbackExists h.1 hw a (K+B) h.2.2
  obtain ⟨H, hH, _, hh⟩ := pullbackExists h.1 hw a A ha
  refine ⟨W, a, L, J-L, H, hw, hL, hl, by simpa using hJ, hH, hinv,
    F.support.finite_toSet.subset (fun E hE => Finsupp.mem_support_iff.mpr ((hF E).mpr hE)),
    fun t x =>
    sncAtOfStrictAt hw T _ ?_ x (hstrict x)⟩
  simp only [support, Set.iUnion_subset_iff]
  intro Q hQ
  apply closure_minimal _ T.isClosed
  rw [Set.singleton_subset_iff]
  by_contra hQT
  obtain ⟨V, hV, hiso⟩ : IsoAt a.f (a.f Q.val) :=
    Classical.not_not.mp (fun hh => hQT (hlocus Q.val hh))
  let Q₀ : (a.f ⁻¹ᵁ V).toScheme := ⟨Q.val, hV⟩
  have hcoheight : Order.coheight (a.f Q.val) = 1 := by
    calc
      _ = Order.coheight ((a.f ∣_ V) Q₀) := by
        rw [← morphismRestrict_base_coe a.f V Q₀]
        exact coheight_eq_of_isOpenImmersion V.ι
      _ = Order.coheight Q₀ := coheight_eq_of_isOpenImmersion (a.f ∣_ V)
      _ = Order.coheight Q.val := (coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ V).ι).symm
      _ = 1 := Q.property
  let P : Prime X := ⟨a.f Q.val, hcoheight⟩
  have hz : P.val ∉ support B ∪ support A := by
    intro hp'
    apply hQT
    apply hT
    exact hM hp'
  have hzero (D : Divisor X) (hD : P.val ∉ support D) : D P = 0 := by
    by_contra hP
    exact hD (Set.mem_iUnion₂.mpr ⟨P, Finsupp.mem_support_iff.mpr hP,
      subset_closure (Set.mem_singleton _)⟩)
  exact Finsupp.mem_support_iff.mp hQ (by
    simp [hj P Q rfl, hl P Q rfl, hh P Q rfl, hzero A fun h => hz (.inr h),
      hzero B fun h => hz (.inl h)])

/-- Resolve the two supports together. The same model tests crepant
coefficients at every parameter, including when a component cancels. -/
theorem resolvePencil [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (h : SubPair K B) (A : Divisor X) (ha : RCartier A) :
    ∃ (W : Variety k) (a : Modification W X) (L G H : Divisor W),
      IsNormal W.S ∧ IsCanonical L ∧ PushesTo a L K ∧
      PullsTo a (K+B) (L+G) ∧ PullsTo a A H ∧
      ∀ t : ℝ, ∀ x, SNCAt (G + t • H) x  := by
  obtain ⟨W,a,L,G,H,hw,hl,hk,hg,hh,_,_,hs⟩ :=
    resolveMarked hp h A ha ∅ (by simp)
  exact ⟨W,a,L,G,H,hw,hl,hk,hg,hh,hs⟩

theorem bigKltMargin [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hπ : ProjectiveOver π) (h : KltPair K B) (hq : QCartier (K+B))
    (hb : Big π B) (hn : Nef π (K+B)) : ∃ D, BPF.Margin π K D (K+B) := by
  obtain ⟨A, ha, hle⟩ := hb
  obtain ⟨W, a, L, G, H, hw, hl, hpush, hg, hh, hs⟩ :=
    resolvePencil hp h.1 (-A) (by simpa using realSmul (ampleReal ha) (-1))
  obtain ⟨t, ht, hupper⟩ := upperPerturbation G H
  let s := min t 1
  have hpos : 0 < s := lt_min ht one_pos
  have hbound (P) : (G + s • H) P < 1 := by
    have hp' := Klt.bound h.1 h.2.2 a hw L G hl hpush hg P
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    rcases le_total 0 (H P) with hp | hp
    · exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_right (min_le_left t 1) hp) _)
        (hupper P hp')
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hpos.le hp)).trans_lt hp'
  let D := B + s • (-A)
  have hd : SubPair K D := by
    refine ⟨h.1.1, h.1.2.1, ?_⟩
    rw [show K + D = (K+B) - s • A by simp [D, sub_eq_add_neg, add_assoc]]
    exact realSub h.1.2.2 (realSmul (ampleReal ha) _)
  have he : 0 ≤ D := by
    intro P
    simp only [D, Finsupp.zero_apply, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.neg_apply, smul_eq_mul, mul_neg, ← sub_eq_add_neg, sub_nonneg]
    exact (mul_le_mul_of_nonneg_left (hle P) hpos.le).trans
      (mul_le_of_le_one_left (h.2.1 P) (min_le_right t 1))
  have hpull : PullsTo a (K+D) (L+(G+s • H)) := by
    simpa [D, add_assoc] using pullbackLinear a _ _ _ _ hg hh s
  refine ⟨D, ⟨hd, he, (kltOnResolution K D hd a hw _ _ hl hpush hpull (hs s)).mpr hbound⟩,
    hq, hn, 1, one_pos, ?_⟩
  rw [one_smul, show K+B - (K+D) = s • A by simp [D, ← add_assoc]]
  have hamp := Session5.scaleAmple ha hpos
  refine ⟨(nefCurveCriterion π hπ h.1.1 _ (ampleReal hamp)).mpr (fun C hv => ?_),
    _, hamp, le_rfl⟩
  have hh' := (ampleConeCriterion π hπ h.1.1 _ (ampleReal hamp)).mp hamp
  have hne : 0 ≤ C.cls (s • A) := by
    by_cases hz : C.cls = 0
    · simp [hz]
    exact (hh' _ (curve_mem hv) hz).le
  simpa [Curve.cls, ampleReal hamp] using hne

end BCHM.Session4
end
end
