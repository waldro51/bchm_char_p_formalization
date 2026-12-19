module

public import BCHM.Types.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! Elementary operations in the rational frames used for restricted sections. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison

variable {k : Type u} [Field k] {X Y : Variety k} {L : Prime X}
  {D G : Divisor X} {x : X.S} {f g : X.F} {s t : Y.F} {ι : Y.S ⟶ X.S}

theorem integralOfCartier (h : Cartier D) : IntegralDiv D := by
  intro E
  obtain ⟨_, f, hx, _, he⟩ := h E.val
  exact ⟨ord E f, he E hx⟩

theorem cartierZero : Cartier (0 : Divisor X) := by
  exact fun _ => ⟨⊤, 1, trivial, one_ne_zero, fun _ _ => by simp [ord]⟩

theorem cartierAdd (h : Cartier D) (h' : Cartier G) : Cartier (D + G) := by
  intro y
  obtain ⟨V, a, hy, ha, he⟩ := h y
  obtain ⟨W, b, hz, hb, hf⟩ := h' y
  refine ⟨V ⊓ W, a*b, ⟨hy, hz⟩, mul_ne_zero ha hb, fun E hE => ?_⟩
  rw [Finsupp.add_apply, he E hE.1, hf E hE.2]
  simp [ord, ha, hb]

theorem cartierInt (h : Cartier D) (a : ℤ) : Cartier (a • D) := by
  intro y
  obtain ⟨V, f, hy, hf, he⟩ := h y
  refine ⟨V, f^a, hy, zpow_ne_zero _ hf, fun E hE => ?_⟩
  rw [Finsupp.smul_apply, he E hE]
  simp [ord, zsmul_eq_mul]

theorem cartierNat (h : Cartier D) (a : ℕ) : Cartier (a • D) := by
  simpa using cartierInt h a

theorem cartierSum {I : Type*} (s : Finset I) (A : I → Divisor X) (h : ∀ i, Cartier (A i)) :
    Cartier (∑ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (cartierZero (X := X))
  | @insert a s ha ih => rw [Finset.sum_insert ha]; exact cartierAdd (h a) ih

theorem primeIntegral (E : Prime X) : IntegralDiv E.divisor := by
  intro P
  by_cases h : E = P
  · exact ⟨1, by simp [Prime.divisor, h]⟩
  · exact ⟨0, by simp [Prime.divisor, h]⟩

theorem primeEffective (E : Prime X) : 0 ≤ E.divisor := by
  intro P
  simp only [Finsupp.zero_apply, Prime.divisor, Finsupp.single_apply]
  split <;> simp

theorem localMono (h : D ≤ G) (hf : Local D x f) : Local G x f := by
  exact hf.imp_right fun h' P hP => (h' P hP).trans (add_le_add le_rfl (h P))

theorem localMul (hf : Local D x f) (hg : Local G x g) : Local (D + G) x (f*g) := by
  by_cases h : f = 0
  · exact .inl (by rw [h, zero_mul])
  by_cases h' : g = 0
  · exact .inl (by rw [h', mul_zero])
  refine .inr fun E hE => ?_
  have ha := hf.resolve_left h E hE
  have hb := hg.resolve_left h' E hE
  simp only [ord, Scheme.ord_mul h h', Int.cast_add, Finsupp.add_apply] at ha hb ⊢
  linarith

theorem localPow (hf : Local D x f) (n : ℕ) : Local (n • D) x (f^n) := by
  induction n with
  | zero => exact .inr fun _ _ => by simp [ord]
  | succ n ih => rw [pow_succ, succ_nsmul]; exact localMul ih hf

theorem sectionOn {U : X.S.Opens} {m : ℕ} :
    IsSection D U m f ↔ ∀ x ∈ U, Local (m • D) x f := by
  by_cases h : f = 0
  · simp [h, IsSection, Local]
  simp only [IsSection, Local, h, false_or, Finsupp.smul_apply, nsmul_eq_mul,
    ← neg_le_iff_add_nonneg', Int.le_floor, Int.cast_neg]
  exact ⟨fun h' _ hx E he => h' E (he.mem_open U.isOpen hx),
    fun h' E he => h' E.val he E (specializes_refl _)⟩

theorem sectionAtPrime (hf : f ∈ Sections D) (hne : f ≠ 0) (E : Prime X) :
    0 ≤ (ord E f : ℝ) + D E :=
  (hf E.val).resolve_left hne E (specializes_refl _)

theorem restrictMul (hf : RestrictsFunction ι f s) (hg : RestrictsFunction ι g t) :
    RestrictsFunction ι (f*g) (s*t) := by
  obtain ⟨a, rfl, rfl⟩ := hf
  obtain ⟨b, rfl, rfl⟩ := hg
  exact ⟨a*b, map_mul _ _ _, map_mul (ι.stalkMap _).hom _ _⟩

theorem restrictPow (hf : RestrictsFunction ι f s) (n : ℕ) :
    RestrictsFunction ι (f^n) (s^n) := by
  obtain ⟨a, rfl, rfl⟩ := hf
  exact ⟨a^n, map_pow _ _ _, map_pow (ι.stalkMap _).hom _ _⟩

theorem restrictUnique (hf : RestrictsFunction ι f s) (hg : RestrictsFunction ι f t) : s = t := by
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨b, hb, rfl⟩ := hg
  rw [FaithfulSMul.algebraMap_injective _ _ (ha.trans hb.symm)]

theorem imageMul {ν : Normalization L Y} (hs : s ∈ Image ν D) (ht : t ∈ Image ν G) :
    s*t ∈ Image ν (D+G) := by
  obtain ⟨f, hf, hr⟩ := hs
  obtain ⟨g, hg, hr'⟩ := ht
  exact ⟨f*g, fun y => localMul (hf y) (hg y), restrictMul hr hr'⟩

theorem imagePow {ν : Normalization L Y} (hs : s ∈ Image ν D) (n : ℕ) :
    s^n ∈ Image ν (n • D) := by
  obtain ⟨f, hf, hr⟩ := hs
  exact ⟨f^n, fun y => localPow (hf y) n, restrictPow hr n⟩

theorem primeDVR (hx : IsNormal X.S) (P : Prime X) :
    IsDiscreteValuationRing (X.S.presheaf.stalk P.val) := by
  have hd : ringKrullDim (X.S.presheaf.stalk P.val) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, P.property]
    rfl
  let R := X.S.presheaf.stalk P.val
  have hn : ¬IsField R := fun hf =>
    zero_ne_one ((ringKrullDim_eq_zero_of_isField hf).symm.trans hd)
  have hk : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by simp [R, hd])
  have h : IsIntegrallyClosed R ∧ ∃! I : Ideal R, I ≠ ⊥ ∧ I.IsPrime :=
    ⟨hx.stalk_normal P.val, IsLocalRing.maximalIdeal R,
      ⟨IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hn, inferInstance⟩, fun I hI =>
      IsLocalRing.eq_maximalIdeal
        (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hk I hI.1 hI.2)⟩
  exact ((IsDiscreteValuationRing.TFAE R hn).out 1 4).mpr h

theorem localSub (hx : IsNormal X.S) (hf : Local D x f) (hg : Local D x g) :
    Local D x (f-g) := by
  rcases eq_or_ne (f-g) 0 with h | h
  · exact .inl h
  rcases hf with rfl | hf
  · simpa [Local, ord] using hg
  rcases hg with rfl | hg
  · simpa using (show Local D x f from .inr hf)
  refine .inr fun E hE => ?_
  have := primeDVR hx E
  rw [sub_eq_add_neg] at h ⊢
  have hm := Scheme.ord_add (x := E.val) h
  rw [Scheme.ord_neg] at hm
  have ha := hf E hE
  have hb := hg E hE
  unfold ord at ha hb ⊢
  rcases min_le_iff.mp hm with hm | hm
  · exact ha.trans (add_le_add (Int.cast_le.mpr hm) le_rfl)
  · exact hb.trans (add_le_add (Int.cast_le.mpr hm) le_rfl)

-- @proof jet:transfer | 5329 | standard
/-- The normality hypothesis supplies the valuation inequality away from E. -/
theorem transferToJet {r : ℕ} (hx : IsNormal X.S)
    (U : BigOpen X r) (P : Divisor X) (E : Prime X) (m L : ℕ)
    (f : Fin r → X.F) (hf : ∀ i, IsSection P (U.V i).1 m (f i))
    (h : ∀ i j, E.val ∈ (U.V i).1 → E.val ∈ (U.V j).1 →
      Local (m • P - L • E.divisor) E.val (f i - f j)) :
    Jet U P E m L f := by
  refine ⟨hf, fun i j x hi hj => ?_⟩
  have hl := localSub hx (sectionOn.mp (hf i) x hi) (sectionOn.mp (hf j) x hj)
  by_cases h0 : f i - f j = 0
  · exact .inl h0
  refine .inr fun Q hQ => ?_
  by_cases he : E = Q
  · subst Q
    exact (h i j (hQ.mem_open (U.V i).1.isOpen hi)
      (hQ.mem_open (U.V j).1.isOpen hj)).resolve_left h0 E (specializes_refl _)
  · simpa [Prime.divisor, he] using hl.resolve_left h0 Q hQ

alias transferToJetNormal := transferToJet

end BCHM.Comparison
end
end
