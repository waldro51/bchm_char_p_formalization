module

public import StacksFrontier.RingTheory.Regular.ProdPowColon
public import StacksFrontier.RingTheory.RegularLocalRing.AssociatedGradedPolynomial

/-!
# Orders and products in a regular local ring

Multiplication by the boundary monomial cancels the powers of the boundary
parameters in the test ideal. On the resulting regular quotient, the order
of a power is computed in the polynomial associated graded ring.
-/

@[expose] public section
open scoped DirectSum
open IsLocalRing AssociatedGraded RingTheory.Sequence

namespace BCHM.Dilution

variable {A : Type*} [CommRing A]

private theorem classOfPow_vanishes (I : Ideal A) (n : ℕ) (x : A) (hx : x ∈ I ^ n) :
    classOfPow I n ⟨x, hx⟩ = 0 ↔ x ∈ I ^ (n + 1) := by
  let y : power (M := A) I n := ⟨x, by rwa [ring_power_eq]⟩
  change DirectSum.of (fun j => piece (M := A) I j) n (mk I n y) = 0 ↔ _
  rw [map_eq_zero_iff _ (DirectSum.of_injective n)]
  unfold mk
  rw [Submodule.Quotient.mk_eq_zero]
  change x ∈ power (M := A) I (n + 1) ↔ _
  rw [ring_power_eq]

private theorem maximalGradedDomain (A : Type*) [CommRing A] [IsRegularLocalRing A] :
    IsDomain (gradedRing (maximalIdeal A)) := by
  classical
  obtain ⟨s, hcard, hspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal A)).exists_span_finset_card_eq_spanFinrank
  have hgen : Ideal.ofList s.toList = maximalIdeal A := by
    rw [Ideal.ofList, ← hspan]
    congr 1
    ext x
    simp
  let e := IsRegularLocalRing.gradedRingEquivMvPolynomial s.toList hgen
    (by simpa using hcard) (by
      intro i
      exact hgen.le (Ideal.subset_span (List.getElem_mem _)))
  exact e.symm.injective.isDomain e.symm

private theorem initialPower [IsRegularLocalRing A] (x : A) {n : ℕ}
    (hx : x ∈ maximalIdeal A ^ n) (hx' : x ∉ maximalIdeal A ^ (n+1)) (a : ℕ) :
    x^a ∈ maximalIdeal A ^ (n*a) ∧ x^a ∉ maximalIdeal A ^ (n*a+1) := by
  have hd := maximalGradedDomain A
  have := @IsDomain.to_noZeroDivisors _ _ hd
  induction a with
  | zero => simp [IsLocalRing.mem_maximalIdeal]
  | succ a ih =>
    rw [Nat.mul_succ, pow_succ]
    have hm : x^a*x ∈ maximalIdeal A ^ (n*a+n) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul ih.1 hx
    refine ⟨hm, ?_⟩
    rw [← classOfPow_vanishes _ _ _ hm, classOfPow_mul _ _ _ ⟨_, ih.1⟩ ⟨_, hx⟩]
    exact mul_ne_zero (mt (classOfPow_vanishes _ _ _ ih.1).mp ih.2)
      (mt (classOfPow_vanishes _ _ _ hx).mp hx')

private theorem orderPower [IsRegularLocalRing A] (x : A) (a b e : ℕ) (hle : b*a ≤ e)
    (hx : x ∉ maximalIdeal A ^ (b+1)) : x^a ∉ maximalIdeal A ^ (e+1) := by
  have hex : ∃ n ≤ b, x ∈ maximalIdeal A ^ n ∧ x ∉ maximalIdeal A ^ (n+1) := by
    clear hle
    induction b with
    | zero => exact ⟨0, le_rfl, by simp, hx⟩
    | succ b ih =>
      by_cases hy : x ∈ maximalIdeal A ^ (b+1)
      · exact ⟨_, le_rfl, hy, hx⟩
      obtain ⟨n, hn, hz⟩ := ih hy
      exact ⟨n, Nat.le_succ_of_le hn, hz⟩
  obtain ⟨n, hn, hx₀, hx₁⟩ := hex
  exact fun h => (initialPower x hx₀ hx₁ a).2
    (Ideal.pow_le_pow_right (Nat.succ_le_succ ((Nat.mul_le_mul_right a hn).trans hle)) h)

private theorem zipPower (xs : List A) (e : ℕ) :
    xs.zipWith (· ^ ·) (List.replicate xs.length e) = xs.map (· ^ e) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ, ih]

private theorem cancelParameterPowers [IsRegularLocalRing A]
    (xs ys : List A) (hregular : RingTheory.Sequence.IsRegular A (ys ++ xs))
    (hx : ∀ r ∈ xs, r ∈ maximalIdeal A) (e : ℕ) (z : A)
    (hz : xs.prod^e * z ∈ Ideal.ofList (xs.map (· ^ (e+1))) ⊔
      Ideal.ofList (ys.map (· ^ (e+1)))) :
    z ∈ Ideal.ofList xs ⊔ Ideal.ofList (ys.map (· ^ (e+1))) := by
  have hreg : RingTheory.Sequence.IsRegular A
      ((ys ++ xs).zipWith (· ^ ·)
        (List.replicate ys.length (e + 1) ++ List.replicate xs.length 1)) :=
    (isRegular_zipWith_pow_iff A (by simp) (by
      intro i hi
      simp only [List.mem_append, List.mem_replicate] at hi
      omega)).mpr hregular
  rw [List.zipWith_append (by simp), zipPower, zipPower] at hreg
  simp only [pow_one, List.map_id_fun', id_eq] at hreg
  let J := Ideal.ofList (ys.map (· ^ (e+1)))
  have hw : IsWeaklyRegular (A ⧸ J) xs := by
    have h := ((isWeaklyRegular_append_iff A _ _).mp hreg.toIsWeaklyRegular).2
    change IsWeaklyRegular (A ⧸ (J * ⊤)) xs at h
    rwa [Ideal.mul_top] at h
  let π := J.mkQ
  have hmem (I : Ideal A) (w : A) :
      π w ∈ (I • ⊤ : Submodule A (A ⧸ J)) ↔ w ∈ I ⊔ J := by
    have hm : Submodule.map π I = (I • ⊤ : Submodule A (A ⧸ J)) := by
      conv_lhs => rw [← Ideal.mul_top I]
      rw [show I * ⊤ = (I • ⊤ : Submodule A A) from rfl, Submodule.map_smul'',
        Submodule.map_top, Submodule.range_mkQ]
    rw [← hm, ← Submodule.mem_comap, Submodule.comap_map_eq, Submodule.ker_mkQ]
  apply (hmem _ _).mp
  apply hw.mem_ofList_smul_top_of_prod_pow_smul_mem hx e
  rw [← map_smul, smul_eq_mul]
  exact (hmem _ _).mpr hz

private theorem orderInQuotient [IsRegularLocalRing A] (I : Ideal A)
    [IsRegularLocalRing (A ⧸ I)] (h : A) (a b e : ℕ) (hle : b*a ≤ e)
    (hh : h ∉ I ⊔ maximalIdeal A ^ (b+1)) :
    h^a ∉ I ⊔ maximalIdeal A ^ (e+1) := by
  let π := Ideal.Quotient.mk I
  have hI : I ≠ ⊤ := Submodule.Quotient.nontrivial_iff.mp inferInstance
  have hloc : IsLocalHom π :=
    IsLocalHom.of_surjective π Ideal.Quotient.mk_surjective
  have hm : (maximalIdeal A).map π = maximalIdeal (A ⧸ I) := by
    ext y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp [π, sup_eq_left.mpr (le_maximalIdeal hI)]
  have hmem (n : ℕ) (x : A) :
      π x ∈ maximalIdeal (A ⧸ I) ^ n ↔ x ∈ I ⊔ maximalIdeal A ^ n := by
    rw [← hm, ← Ideal.map_pow]
    simp [π, sup_comm]
  intro hp
  apply orderPower (π h) a b e hle (mt (hmem _ _).mp hh)
  rw [← map_pow]
  exact (hmem _ _).mpr hp

private theorem powersList (xs : List A) (e : ℕ) :
    Ideal.ofList (xs.map (· ^ e)) ≤ Ideal.ofList xs ^ e := by
  apply Ideal.span_le.mpr
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  exact Ideal.pow_mem_pow (Ideal.subset_span hx) _

/-- The test works for every positive exponent, independently of the characteristic. -/
theorem parameterSurvivalAux [IsRegularLocalRing A] {d : ℕ} (hd : ringKrullDim A = d)
    (u : Fin d → A) (hu : Ideal.span (Set.range u) = maximalIdeal A)
    (S : Finset (Fin d)) (b e : ℕ) (h : A)
    (hh : h ∉ Ideal.span (u '' (S : Set (Fin d))) + maximalIdeal A ^ (b+1)) :
    (∏ i ∈ S, u i)^e * h^(e/b) ∉ Ideal.span (Set.range fun i => u i ^ (e+1)) := by
  let xs := S.toList.map u
  let ys := Sᶜ.toList.map u
  have hxs : Ideal.ofList xs = Ideal.span (u '' (S : Set (Fin d))) := by
    unfold Ideal.ofList
    congr 1
    ext
    simp [xs]
  have hgen (f : A → A) : Ideal.ofList (xs.map f) ⊔ Ideal.ofList (ys.map f) =
      Ideal.span (Set.range fun i => f (u i)) := by
    rw [Ideal.ofList, Ideal.ofList, ← Ideal.span_union]
    congr 1
    ext a
    simp only [Set.mem_union, Set.mem_ofPred_eq, xs, ys, List.map_map, List.mem_map,
      Finset.mem_toList, Finset.mem_compl, Function.comp_apply, Set.mem_range]
    constructor
    · rintro (⟨i, _, h⟩ | ⟨i, _, h⟩) <;> exact ⟨i, h⟩
    · rintro ⟨i, hi⟩
      by_cases h : i ∈ S
      · exact Or.inl ⟨i, h, hi⟩
      · exact Or.inr ⟨i, h, hi⟩
  have hlist : Ideal.ofList xs ⊔ Ideal.ofList ys = maximalIdeal A := by
    simpa [hu] using hgen id
  have hlen : (xs ++ ys).length = (maximalIdeal A).spanFinrank := by
    have hdim : (maximalIdeal A).spanFinrank = d := by
      exact_mod_cast (IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).trans hd
    simp [xs, ys, hdim, Finset.card_add_card_compl]
  have hbasic := (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay A).1
  have hregular := (hbasic (xs ++ ys) (by rw [Ideal.ofList_append, hlist]) hlen)
  have hquot := (hregular.2 xs.length (by simp)).1
  rw [List.take_left] at hquot
  have hx : ∀ r ∈ xs, r ∈ maximalIdeal A :=
    fun _ hr => hlist.le (le_sup_left (a := Ideal.ofList xs) (Ideal.subset_span hr))
  rw [← hxs] at hh
  intro hmem
  rw [← hgen (· ^ (e+1)), ← Finset.prod_map_toList] at hmem
  have hcancel := cancelParameterPowers xs ys
    (IsLocalRing.isRegular_of_perm hregular.1 List.perm_append_comm) hx e _ hmem
  have hys : Ideal.ofList ys ≤ maximalIdeal A := le_sup_right.trans hlist.le
  exact orderInQuotient (Ideal.ofList xs) h _ b e (Nat.mul_div_le _ _) hh
    ((sup_le_sup_left ((powersList ys _).trans (Ideal.pow_right_mono hys _)) _) hcancel)

end BCHM.Dilution
end
