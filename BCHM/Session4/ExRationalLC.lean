module

public import BCHM.Session4.ExDimension
public import BCHM.Session4.ExPullback
public import BCHM.Session4.ExSNC
public import BCHM.Session5.Rational
public import BCHM.Session2.Sections

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] {X W : Variety k}

theorem subLCDescends [IsAlgClosed k] (a : Modification W X) (hw : IsNormal W.S)
    (K B : Divisor X) (L G : Divisor W) (h : SubPair K B) (hL : PushesTo a L K)
    (hM : PullsTo a (K+B) (L+G)) (hlc : SubLC L G) : SubLC K B := by
  refine ⟨h, ?_⟩
  intro T hT b E
  obtain ⟨R, r, s, hR, hcomm⟩ := commonModel h.1 a b
  let a' := composeModification r a
  let b' := composeModification s b
  have heq : a' = b' := modificationEqOfMap a' b' hcomm
  obtain ⟨F, hF⟩ := (s.primeOver hT E).exists
  obtain ⟨d, hd, hd0⟩ := hlc.2 R hR r F
  have hd' := (crepantDiscrepancy a r a' rfl hR K B L G h hlc.1 hL hM F d).mp hd
  rw [heq] at hd'
  obtain ⟨Q, hQ, hpQ, hcoef⟩ := hd'
  obtain ⟨K_T, ⟨hKT, hpush⟩, _⟩ := canonicalLift b h.1 hT K h.2.1
  obtain ⟨K_R, ⟨hKR, hpushR⟩, _⟩ := canonicalLift s hT hR K_T hKT
  have hsame := (canonicalLift b' h.1 hR K h.2.1).unique
    ⟨hQ, hpQ⟩ ⟨hKR, pushesComposite s b h.1 hpushR hpush⟩
  obtain ⟨P, hP, hPR, _⟩ := pullbackExists h.1 hT b (K+B) h.2.2
  obtain ⟨P', hP', _, hpP⟩ := pullbackExists hT hR s P hPR
  have hp' := pullbackComposite b s b' rfl h.1 hT hR _ _ _ h.2.2 hP hP'
  have he := (pullbackCoeffUnique h.1 hR b' F _ h.2.2).unique hcoef (hp' F)
  rw [hsame, hpushR E F hF, hpP E F hF] at he
  exact ⟨d, ⟨K_T, hKT, hpush, he.symm ▸ hP E⟩, hd0⟩

private theorem cartierCoefficient (D : Divisor X) (h : Cartier D) (P : Prime X) :
    ∃ m : ℤ, D P = m := by
  obtain ⟨V, t, hV, _, hc⟩ := h P.val
  exact ⟨ord P t, hc P hV⟩

private theorem canonicalCoefficient (D : Divisor X) (h : IsCanonical D) (P : Prime X) :
    ∃ m : ℤ, D P = m := by
  obtain ⟨n, _, ω, _, hω⟩ := h
  obtain ⟨m, hm, _⟩ := hω P
  exact ⟨m, hm⟩

theorem snc_of_subset (D B : Divisor X) (hs : ∀ P, D P ≠ 0 → B P ≠ 0)
    (x : X.S) (h : SNCAt B x) : SNCAt D x := by
  obtain ⟨hreg, n, t, hdim, ht, j, hj, hj'⟩ := h
  let f : {P : Prime X // D P ≠ 0 ∧ x ∈ P.locus} →
      {P : Prime X // B P ≠ 0 ∧ x ∈ P.locus} :=
    fun P => ⟨P.val, hs P.val P.property.1, P.property.2⟩
  have hf : Function.Injective f := fun _ _ hh => Subtype.ext (congrArg (fun R => R.val) hh)
  exact ⟨hreg, n, t, hdim, ht, j ∘ f, hj.comp hf, fun P => hj' (f P)⟩

private theorem mapCartierSum {r : ℕ} (f : ℝ →ₗ[ℚ] ℝ)
    (c : Fin r → ℝ) (A : Fin r → Divisor X) (hA : ∀ i, Cartier (A i)) (P : Prime X) :
    (∑ i, f (c i) • A i) P = f ((∑ i, c i • A i) P) := by
  simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨m, hm⟩ := cartierCoefficient (A i) (hA i) P
  rw [hm, mul_comm (f (c i)), mul_comm (c i)]
  simpa only [Rat.cast_intCast, Rat.smul_def] using (f.map_smul (m : ℚ) (c i)).symm

private theorem mapCanonicalCoeff (f : ℝ →ₗ[ℚ] ℝ) (hf : f 1 = 1)
    (D : Divisor X) (hd : IsCanonical D) (P : Prime X) : f (D P) = D P := by
  obtain ⟨m, hm⟩ := canonicalCoefficient D hd P
  rw [hm]
  have he := f.map_smul (m : ℚ) (1 : ℝ)
  simpa only [Rat.smul_def, Rat.cast_intCast, mul_one, hf] using he

theorem rationalCartierSum {r : ℕ} (q : Fin r → ℚ)
    (A : Fin r → Divisor X) (hA : ∀ i, Cartier (A i)) :
    QCartier (∑ i, (q i : ℝ) • A i) := by
  let N := ∏ i, (q i).den
  have hN : 0 < N := Finset.prod_pos fun i _ => (q i).den_pos
  have hdiv (i : Fin r) : (q i).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hM (i : Fin r) : ∃ m : ℤ, (N : ℝ) * q i = m := by
    obtain ⟨n, hn⟩ := hdiv i
    have hnz : (((q i).den : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_pos.ne'
    refine ⟨(n : ℤ) * (q i).num, ?_⟩
    rw [hn, Rat.cast_def]
    push_cast
    field_simp
  choose m hm using hM
  refine ⟨N, hN, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ, Finset.smul_sum]
  simp only [smul_smul, hm, Int.cast_smul_eq_zsmul]
  exact Comparison.cartierSum _ _ fun i => Comparison.cartierInt (hA i) (m i)

theorem rationalCartierOfReal {D : Divisor X} (hd : RCartier D) (h : RationalDiv D) :
    QCartier D := by
  obtain ⟨r, c, A, hA, heq⟩ := hd
  let P := {x : Fin r → ℝ | (∑ i, x i • A i) = D ∧ ∀ i, ∃ q : ℚ, x i = q}
  have hc : c ∈ convexHull ℝ P := by
    apply Session5.rationalHull c ∅ P
    intro f hf _ hrat
    refine ⟨?_, hrat⟩
    ext Q
    rw [mapCartierSum f c A hA Q, ← heq]
    obtain ⟨q, hq⟩ := h Q
    rw [hq]
    have he := f.map_smul q (1 : ℝ)
    simpa only [Rat.smul_def, mul_one, hf] using he
  obtain ⟨x, hx, hrat⟩ := convexHull_nonempty_iff.mp ⟨c, hc⟩
  choose q hq using hrat
  have hx' : D = ∑ i, (q i : ℝ) • A i := by simpa only [hq] using hx.symm
  rw [hx']
  exact rationalCartierSum q A hA

/-- A rational Cartier frame on a fixed SNC resolution gives a finite test
for rational approximation inside the log canonical locus. -/
theorem rationalLcHullOfFrame [IsAlgClosed k] (a : Modification W X) (hw : IsNormal W.S)
    (K B : Divisor X) (h : LC K B) (L R : Divisor W) (hL : IsCanonical L)
    (hpush : PushesTo a L K) (hsnc : ∀ x, SNCAt R x)
    {r : ℕ} (c : Fin r → ℝ) (A : Fin r → Divisor X) (J : Fin r → Divisor W)
    (hA : ∀ i, Cartier (A i)) (hJ : ∀ i, Cartier (J i)) (hAJ : ∀ i, PullsTo a (A i) (J i))
    (hD : K+B = ∑ i, c i • A i)
    (hG : ∀ P, (∑ i, c i • J i - L) P ≠ 0 → R P ≠ 0) :
    K+B ∈ convexHull ℝ
      {D : Divisor X | ∃ B' : Divisor X, D = K+B' ∧ LC K B' ∧ RationalDiv B' ∧ QCartier D} := by
  let D (x : Fin r → ℝ) := ∑ i, x i • A i
  let G (x : Fin r → ℝ) := ∑ i, x i • J i - L
  let target := {D : Divisor X | ∃ B' : Divisor X, D = K+B' ∧ LC K B' ∧ RationalDiv B' ∧ QCartier D}
  let T := B.support.image B ∪ (G c).support.image (fun P => 1-G c P)
  have hpull : PullsTo a (K+B) (∑ i, c i • J i) := by
    rw [hD]
    exact pullsSum a Finset.univ c A J fun i _ => hAJ i
  have hGc (P : Prime W) : G c P ≤ 1 := by
    obtain ⟨d, ⟨L', hL', hpush', hcoef⟩, hd⟩ := h.2.2 W hw a P
    have he := (canonicalLift a h.2.1.1 hw K h.2.1.2.1).unique ⟨hL', hpush'⟩ ⟨hL, hpush⟩
    have heq := (pullbackCoeffUnique h.2.1.1 hw a P (K+B) h.2.1.2.2).unique hcoef (hpull P)
    rw [he] at heq
    simp only [G, Finsupp.sub_apply]
    linarith
  have hc : c ∈ convexHull ℝ {x : Fin r → ℝ | D x ∈ target} := by
    apply Session5.rationalHull c T _
    intro f hf hpos hrat
    let x : Fin r → ℝ := fun i => f (c i)
    let B' := D x - K
    have hB' : ∀ P, B' P = f (B P) := by
      intro P
      simp only [B', D, x, Finsupp.sub_apply, mapCartierSum f c A hA P, ← hD,
        Finsupp.add_apply, map_add, mapCanonicalCoeff f hf K h.2.1.2.1, add_sub_cancel_left]
    have hG' : ∀ P, G x P = f (G c P) := by
      intro P
      simp only [G, x, Finsupp.sub_apply, mapCartierSum f c J hJ P, map_sub,
        mapCanonicalCoeff f hf L hL]
    have hB0 : 0 ≤ B' := by
      intro P
      change 0 ≤ B' P
      rw [hB']
      by_cases hP : B P = 0
      · simp [hP]
      · exact (hpos _ (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨P, Finsupp.mem_support_iff.mpr hP, rfl⟩)) (lt_of_le_of_ne (h.1 P) (Ne.symm hP))).le
    have hG1 : ∀ P, G x P ≤ 1 := by
      intro P
      by_cases hP : G c P = 1
      · rw [hG', hP, hf]
      · have he : 0 < 1-G c P := sub_pos.mpr (lt_of_le_of_ne (hGc P) hP)
        by_cases hP0 : G c P = 0
        · simp [hG', hP0]
        · have he' := hpos _ (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨P, Finsupp.mem_support_iff.mpr hP0, rfl⟩)) he
          rw [map_sub, hf, ← hG'] at he'
          linarith
    have hsnc' (x₀ : W.S) : SNCAt (G x) x₀ :=
      snc_of_subset _ R (fun P hP => hG P (fun hq => hP (by rw [hG', show G c P = 0 from hq, map_zero]))) x₀ (hsnc x₀)
    have hDx : K+B' = D x := by dsimp [B']; abel
    have hGx : L + G x = ∑ i, x i • J i := by dsimp [G]; abel
    have hsub : SubPair K B' := ⟨h.2.1.1, h.2.1.2.1, hDx.symm ▸ ⟨r, x, A, hA, rfl⟩⟩
    have hsub' : SubPair L (G x) := ⟨hw, hL, hGx.symm ▸ ⟨r, x, J, hJ, rfl⟩⟩
    have hpull' : PullsTo a (K+B') (L+G x) := by
      rw [hDx, hGx]
      exact pullsSum a Finset.univ x A J fun i _ => hAJ i
    have hLC : LC K B' :=
      ⟨hB0, subLCDescends a hw K B' L (G x) hsub hpush hpull'
        ((sncSubLC L (G x) hsub' hsnc').mpr hG1)⟩
    choose q hq using hrat
    have hqD : D x = ∑ i, (q i : ℝ) • A i := by
      simp only [D, x, hq]
    have hrat' : RationalDiv B' := by
      intro P
      obtain ⟨m, hm⟩ := canonicalCoefficient K h.2.1.2.1 P
      choose z hz using fun i => cartierCoefficient (A i) (hA i) P
      refine ⟨(∑ i, q i * z i) - m, ?_⟩
      simp only [Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, B', Finsupp.sub_apply,
        hqD, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, hz, hm]
    exact ⟨B', hDx.symm, hLC, hrat', hqD.symm ▸ rationalCartierSum q A hA⟩
  let dm : (Fin r → ℝ) →ₗ[ℝ] Divisor X :=
    { toFun := D
      map_add' := fun x y => by simp [D, add_smul, Finset.sum_add_distrib]
      map_smul' := fun t x => by simp [D, Finset.smul_sum, mul_smul] }
  have hp : {x : Fin r → ℝ | D x ∈ target} ⊆ dm ⁻¹' convexHull ℝ target :=
    fun _ h => subset_convexHull ℝ target h
  have hm := convexHull_min hp ((convex_convexHull ℝ target).linear_preimage dm) hc
  simpa only [dm, Set.mem_preimage, LinearMap.coe_mk, AddHom.coe_mk, ← hD, D] using hm


/-- On a fixed strict log resolution the lc inequalities involve finitely
many rational coefficients in any given real Cartier frame. -/
theorem rationalLcHull [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (K B : Divisor X) (h : LC K B) :
    K+B ∈ convexHull ℝ
      {D : Divisor X | ∃ B' : Divisor X, D = K+B' ∧ LC K B' ∧ RationalDiv B' ∧ QCartier D} := by
  letI : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let Z : Closeds X.S := ⟨support B, supportClosed B⟩
  have hnot : Z ≠ ⊤ := by
    intro he
    have hmem : genericPoint X.S ∈ support B := show genericPoint X.S ∈ Z from by rw [he]; trivial
    simp only [support, Set.mem_iUnion] at hmem
    obtain ⟨Q, _, hQ⟩ := hmem
    have heq : Q.val = genericPoint X.S :=
      ((specializes_iff_mem_closure.mpr hQ).antisymm ((genericPoint_spec X.S).specializes trivial)).eq
    have hzero : Order.coheight (genericPoint X.S) = 0 := Order.coheight_top _
    have hQ' := Q.property
    rw [heq, hzero] at hQ'
    exact zero_ne_one hQ'
  let M : Markings X :=
    ⟨{Z}, fun z hz => (Finset.mem_singleton.mp hz).symm ▸ hnot, ∅, by simp, ∅, ∅, by simp⟩
  have hM : M.closedUnion = Z := by simp [M, Markings.closedUnion]
  have hgood : M.GoodOn ⊥ := by simp [Markings.GoodOn, M]
  obtain ⟨W, a, _, hw, _, _, _, ⟨T, hT, hlocus, hstrict⟩, _⟩ :=
    simultaneousResolution hfrob h.2.1.1 M ⊥ hgood
  obtain ⟨L, ⟨hL, hl⟩, _⟩ := canonicalLift a h.2.1.1 hw K h.2.1.2.1
  obtain ⟨r, c, A, hA, hD⟩ := h.2.1.2.2
  choose J hJ _ _ using fun i =>
    pullbackExists h.2.1.1 hw a (A i) (Session1.realCartier (hA i))
  have hJcar (i : Fin r) : Cartier (J i) := cartierPull a h.2.1.1 hw (hA i) (hJ i)
  let G := ∑ i, c i • J i - L
  have hGsub : support G ⊆ T := by
    have hJ' : PullsTo a (K+B) (∑ i, c i • J i) := by
      rw [hD]
      exact pullsSum a Finset.univ c A J fun i _ => hJ i
    have hpush := pullPush a h.2.1.1 hw ⟨r,c,A,hA,hD⟩ hJ'
    simp only [support, Set.iUnion_subset_iff]
    intro Q hQ y hy
    suffices hQT : Q.val ∈ T by
      exact (closure_minimal (Set.singleton_subset_iff.mpr hQT) T.isClosed) hy
    by_contra hQT
    have hist : IsoAt a.f (a.f Q.val) := Classical.not_not.mp (fun hh => hQT (hlocus Q.val hh))
    obtain ⟨V, hV, hiso⟩ := hist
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
    have hP : B P = 0 := by
      by_contra hh
      have hmem : (a.f Q.val) ∈ support B := Set.mem_iUnion.mpr
        ⟨P, Set.mem_iUnion.mpr ⟨Finsupp.mem_support_iff.mpr hh,
          subset_closure (Set.mem_singleton _)⟩⟩
      apply hQT
      apply hT
      rw [hM]
      change a.f Q.val ∈ Z
      exact hmem
    exact Finsupp.mem_support_iff.mp hQ (by
      simp only [G, Finsupp.sub_apply, hpush P Q rfl, hl P Q rfl, Finsupp.add_apply, hP,
        add_zero, sub_self])
  exact rationalLcHullOfFrame a hw K B h L G hL hl
    (fun x => sncAtOfStrictAt hw T G hGsub x (hstrict x)) c A J hA hJcar hJ hD (fun _ hP => hP)

end BCHM.Session4
end
end
