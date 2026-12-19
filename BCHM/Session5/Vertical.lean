module

public import BCHM.Divisors
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Ratio
import StacksFrontier.AlgebraicGeometry.SectionExtension.Ample
import StacksFrontier.AlgebraicGeometry.Blowup.BlowUpIsProjective

/-! Effective base twists supported off a given open. No dominance of the
map to the base is required. The open must contain the generic image. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.ProjectiveFromSections
open scoped Classical
universe u
namespace BCHM.Session5
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

section
variable {L : U.S.Modules} [Stacks.Ample.IsInvertibleModule U.S L]
  {ι : Type u} (s : ι → Γ(L, ⊤))

private theorem resGerm {V W : U.S.Opens} (h : W ≤ V) {x : U.S} (hx : x ∈ W)
    (t : Γ(U.S,V)) : U.S.presheaf.germ W x hx (resO h t) =
    U.S.presheaf.germ V x (h hx) t :=
  TopCat.Presheaf.germ_res_apply _ (homOfLE h) x hx t

private theorem ratioGerm {i j : ι} {x : U.S} (hi : x ∈ nvCover s i) (hj : x ∈ nvCover s j)
    (b : ι) :
    U.S.presheaf.germ _ x hi (ratio s i b) =
      U.S.presheaf.germ _ x hi (ratio s i j) * U.S.presheaf.germ _ x hj (ratio s j b) := by
  have eq := congrArg (U.S.presheaf.germ (nvCover s i ⊓ nvCover s j) x ⟨hi, hj⟩)
    (ratio_cocycle s inf_le_left inf_le_right b)
  rw [map_mul] at eq
  have h : x ∈ (nvCover s i ⊓ nvCover s j) := ⟨hi, hj⟩
  exact (resGerm (U := U) inf_le_left h (ratio s i b)).symm.trans (eq.trans
    (congrArg₂ (· * ·) (resGerm (U := U) inf_le_left h (ratio s i j))
      (resGerm (U := U) inf_le_right h (ratio s j b))))

private def chartFun (π : X.S ⟶ U.S) (i j : ι) : X.F :=
  if h : π (genericPoint X.S) ∈ nvCover s i then
    π.stalkMap (genericPoint X.S) (U.S.presheaf.germ _ _ h (ratio s i j))
  else 1

private theorem genericMem {V : U.S.Opens} {x : X.S} (hx : π x ∈ V) :
    π (genericPoint X.S) ∈ V :=
  ((genericPoint_spec X.S).mem_open_set_iff (π ⁻¹ᵁ V).isOpen).mpr ⟨x, trivial, hx⟩

private theorem chartApp (i j : ι) [Nonempty (π ⁻¹ᵁ nvCover s i)] :
    chartFun s π i j =
      X.S.germToFunctionField _ (π.app _ (ratio s i j)) := by
  obtain ⟨x, hx⟩ := Classical.arbitrary (π ⁻¹ᵁ nvCover s i)
  rw [chartFun, dite_eq_left (genericMem (π := π) (V := nvCover s i) (x := x) hx)]
  exact Scheme.Hom.germ_stalkMap_apply π _ _ _ _

private theorem chartOpen (i j : ι) :
    X.S.basicOpen (π.app _ (ratio s i j)) = π ⁻¹ᵁ (nvCover s j ⊓ nvCover s i) := by
  rw [← Scheme.Hom.preimage_basicOpen]
  exact congrArg (fun V => π ⁻¹ᵁ V) (Stacks.SectionExtension.nonvanishingOpen_inf_eq_basicOpen
    (s i) (s j) (U := nvCover s i) le_rfl (ratio s i j) (ratio_smul s i j).symm).symm

private theorem chartNe (i j : ι) (hj : π (genericPoint X.S) ∈ nvCover s j) :
    chartFun s π i j ≠ 0 := by
  by_cases hi : π (genericPoint X.S) ∈ nvCover s i
  · have h : IsUnit (U.S.presheaf.germ _ _ hi (ratio s i j)) :=
      (Stacks.SectionExtension.mem_nonvanishingLocus_iff_isUnit_of_res_eq (s i) (s j)
        (U := nvCover s i) le_rfl (ratio_smul s i j).symm hi).mp hj
    rw [chartFun, dite_eq_left hi]
    exact (h.map (π.stalkMap (genericPoint X.S)).hom).ne_zero
  simp [chartFun, hi]

private theorem chartMul {i j : ι} (hi : π (genericPoint X.S) ∈ nvCover s i)
    (hj : π (genericPoint X.S) ∈ nvCover s j) (b : ι) :
    chartFun s π i j * chartFun s π j b = chartFun s π i b := by
  simp only [chartFun, dite_eq_left hi, dite_eq_left hj]
  rw [ratioGerm s hi hj b, map_mul]

private theorem chartOrders (hx : IsNormal X.S) {i b : ι}
    (hb : π (genericPoint X.S) ∈ nvCover s b)
    (P : Prime X) (hp : π P.val ∈ nvCover s i) :
    0 ≤ ord P (chartFun s π i b) ∧
      (π P.val ∈ nvCover s b → ord P (chartFun s π i b) = 0) ∧
      (π P.val ∉ nvCover s b → 1 ≤ ord P (chartFun s π i b)) := by
  have : Nonempty (π ⁻¹ᵁ nvCover s i) := ⟨⟨P.val, hp⟩⟩
  have := primeStalkDVR hx P
  let u := π.app _ (ratio s i b)
  have hu : u ≠ 0 := by
    intro he
    apply chartNe s i b hb
    rw [chartApp]
    change X.S.germToFunctionField _ u = 0
    rw [he, map_zero]
  rw [chartApp]
  have hh : P.val ∈ X.S.basicOpen u ↔ π P.val ∈ nvCover s b := by
    unfold u
    rw [chartOpen]
    exact and_iff_left hp
  have h0 : π P.val ∈ nvCover s b → ord P (X.S.germToFunctionField _ u) = 0 :=
    fun h => Scheme.ord_eq_zero_of_mem_basicOpen ⟨P.val, hp⟩ (hh.mpr h)
  have h1 : π P.val ∉ nvCover s b → 1 ≤ ord P (X.S.germToFunctionField _ u) :=
    fun h => (Scheme.one_le_ord_iff_notMem_basicOpen (U := π ⁻¹ᵁ nvCover s i)
      ⟨P.val, hp⟩ hu).mpr (mt hh.mp h)
  refine ⟨?_, h0, h1⟩
  by_cases h : π P.val ∈ nvCover s b
  · exact (h0 h).ge
  exact zero_le_one.trans (h1 h)

theorem chartTwistData [Finite ι] (hx : IsNormal X.S)
    (h : ∀ u : U.S, ∃ i, u ∈ nvCover s i) (b : ι)
    (hb : π (genericPoint X.S) ∈ nvCover s b) :
    ∃ D, BaseTwist π D ∧ 0 ≤ D ∧ (∀ P : Prime X, π P.val ∉ nvCover s b → 1 ≤ D P) ∧
      ∀ i, π (genericPoint X.S) ∈ nvCover s i → ∃ t : X.F, t ≠ 0 ∧
        (∀ P : Prime X, π P.val ∈ nvCover s i → (ord P t : ℝ) + D P = 0) ∧
        ∀ P : Prime X, π P.val ∉ nvCover s i → 1 ≤ (ord P t : ℝ) + D P := by
  choose a ha using fun P : Prime X => h (π P.val)
  let t (i : ι) := chartFun s π i b
  let d (P : Prime X) : ℝ := ord P (t (a P))
  have hfin : (Function.support d).Finite := by
    refine (Set.finite_iUnion fun i : ι => finiteOrderSupport (t i)).subset ?_
    exact fun P hp => Set.mem_iUnion.mpr ⟨a P, fun he => hp (by simp [d, he])⟩
  let D : Divisor X := Finsupp.ofSupportFinite d hfin
  have ht (i : ι) : EquationOn D (π ⁻¹ᵁ nvCover s i) (t i) := by
    refine ⟨chartNe s i b hb, fun P hi => ?_⟩
    have h₁ := genericMem (π := π) (V := nvCover s (a P)) (ha P)
    have h₂ := genericMem (π := π) (V := nvCover s i) hi
    have hu := (chartOrders s hx h₂ P (ha P)).2.1 hi
    change (ord P (chartFun s π (a P) b) : ℝ) = _
    rw [← chartMul s h₁ h₂ b]
    unfold ord at hu ⊢
    rw [Scheme.ord_mul (chartNe s _ _ h₂) (chartNe s _ _ hb), hu, zero_add]
  have hc : Cartier D := by
    intro x
    obtain ⟨i, hi⟩ := h (π x)
    exact ⟨π ⁻¹ᵁ nvCover s i, t i, hi, ht i⟩
  refine ⟨D, ⟨hc, ι, nvCover s, t, ?_, ht, fun i j =>
    transUnit s (i := i) (j := j) inf_le_left inf_le_right, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact top_unique fun u _ => Opens.mem_iSup.mpr (h u)
  · intro i j x hx l hl
    simp only [transUnit_val]
    have h₁ : x ∈ (nvCover s j ⊓ nvCover s l) := ⟨hx.2, hl⟩
    have h₂ : x ∈ (nvCover s i ⊓ nvCover s l) := ⟨hx.1, hl⟩
    exact (congrArg₂ (· * ·) (resGerm (U := U) inf_le_left hx (ratio s i j))
      (resGerm (U := U) inf_le_left h₁ (ratio s j l))).trans
      ((ratioGerm s hx.1 hx.2 l).symm.trans
        (resGerm (U := U) inf_le_left h₂ (ratio s i l)).symm)
  · intro i j h'
    obtain ⟨x, hx⟩ := Classical.arbitrary (π ⁻¹ᵁ (nvCover s i ⊓ nvCover s j))
    have hg := genericMem (π := π) (V := nvCover s i ⊓ nvCover s j) hx
    have hi : π (genericPoint X.S) ∈ nvCover s i := hg.1
    have hj : π (genericPoint X.S) ∈ nvCover s j := hg.2
    rw [eq_div_iff (chartNe s j b hb)]
    change X.S.presheaf.germ _ (genericPoint X.S)
      (show genericPoint X.S ∈ π ⁻¹ᵁ (nvCover s i ⊓ nvCover s j) from hg)
      (π.app _ _) * _ = _
    rw [← Scheme.Hom.germ_stalkMap_apply, transUnit_val]
    unfold resO
    rw [TopCat.Presheaf.germ_res_apply]
    have he := chartMul s hi hj b
    rw [chartFun, dite_eq_left hi] at he
    exact he
  · intro P
    change (0 : ℝ) ≤ (ord P (chartFun s π (a P) b) : ℝ)
    exact_mod_cast (chartOrders s hx hb P (ha P)).1
  · intro P hP
    change (1 : ℝ) ≤ (ord P (chartFun s π (a P) b) : ℝ)
    exact_mod_cast (chartOrders s hx hb P (ha P)).2.2 hP
  · intro i hi
    refine ⟨chartFun s π b i, chartNe s _ _ hi, ?_⟩
    have he (P : Prime X) : (ord P (chartFun s π b i) : ℝ) + D P =
        ord P (chartFun s π (a P) i) := by
      have h₁ := genericMem (π := π) (V := nvCover s (a P)) (ha P)
      rw [← chartMul s h₁ hb i, ord, ord, Scheme.ord_mul (chartNe s _ _ hb) (chartNe s _ _ hi),
        Int.cast_add,add_comm]
      rfl
    constructor
    · intro P hp
      rw [he, (chartOrders s hx hi P (ha P)).2.1 hp,Int.cast_zero]
    · intro P hp
      rw [he]
      exact_mod_cast (chartOrders s hx hi P (ha P)).2.2 hp

end

open Stacks.Ample Stacks.SectionExtension

/-- One base twist supplies frames on a cover by inverse images of affine
opens. Each frame has strictly positive order along the missing primes. -/
theorem affineBaseTwist (hx : IsNormal X.S) (π : X.S ⟶ U.S) :
    ∃ D, BaseTwist π D ∧ ∀ x : X.S, ∃ (V : U.S.affineOpens) (t : X.F),
      π x ∈ V.val ∧ t ≠ 0 ∧
      (∀ P : Prime X, π P.val ∈ V.val → (ord P t : ℝ) + D P = 0) ∧
      ∀ P : Prime X, π P.val ∉ V.val → 1 ≤ (ord P t : ℝ) + D P := by
  obtain ⟨_,L,hL,hA⟩ :=
    Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective U.toSpec U.quasiProjective
  have ha := Stacks.HProjective.isAmple_of_isRelativelyAmple_of_isAffine U.toSpec L hA
  obtain ⟨n,a,hn,_⟩ := exists_pos_affine_nvOpen L ha (genericPoint U.S)
  obtain ⟨N,_,F,c,_,_,_,haff,hcov⟩ := exists_common_degree_affine_cover L ha hn a
  choose z hz using fun i => exists_tensorPow_section_nonvanishingLocus_eq L N (c i)
  have hc (x : U.S) : ∃ i, x ∈ nvCover z i := by
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hcov (show x ∈ (⊤ : U.S.Opens) from trivial))
    have hi' : x ∈ Stacks.AmpleFiniteAvoidance.nvLocus L (c i) := hi
    rw [← hz i] at hi'
    exact ⟨i,hi'⟩
  obtain ⟨b,hb⟩ := hc (π (genericPoint X.S))
  obtain ⟨D,hd,_,_,he⟩ := chartTwistData z (π := π) hx hc b hb
  refine ⟨D,hd,fun x => ?_⟩
  obtain ⟨i,hi⟩ := hc (π x)
  have haff' : IsAffineOpen (nvCover z i) := by
    have eq : nvCover z i = Stacks.AmpleFiniteAvoidance.nvOpen L (c i) := Opens.ext (hz i)
    rw [eq]
    exact haff i
  obtain ⟨t,ht,hg⟩ := he i (genericMem (π := π) (V := nvCover z i) hi)
  exact ⟨⟨_,haff'⟩,t,hi,ht,hg⟩

/-- A section vanishing on the closed complement of the given open
gives a twist that is effective everywhere and positive above the complement. -/
theorem verticalTwist (hx : IsNormal X.S) (O : U.S.Opens)
    (ho : π (genericPoint X.S) ∈ O) :
    ∃ D, BaseTwist π D ∧ 0 ≤ D ∧ ∀ P : Prime X, π P.val ∉ O → 1 ≤ D P := by
  obtain ⟨_, L, hL, hA⟩ :=
    Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective U.toSpec U.quasiProjective
  have ha := Stacks.HProjective.isAmple_of_isRelativelyAmple_of_isAffine U.toSpec L hA
  obtain ⟨n, hn, s, hs, hs'⟩ := isBasisNonvanishing_of_isSectionRatio U.S L
    (isSectionRatio_of_isAmple L ha) ha _ O ho
  obtain ⟨a, he⟩ := Stacks.AmpleFiniteAvoidance.exists_powSections_nvLocus_eq L n s
  obtain ⟨N, b, F, c, _, _, hb, _, hcov⟩ := exists_common_degree_affine_cover L ha hn a
  obtain ⟨t, ht⟩ := exists_tensorPow_section_nonvanishingLocus_eq L N b
  choose z hz using fun i => exists_tensorPow_section_nonvanishingLocus_eq L N (c i)
  let M := tensorPowModule U.S L (N : ℤ)
  let w : Option F → Γ(M, ⊤) := fun i => Option.elim i t z
  have hc (x : U.S) : ∃ i, x ∈ nvCover w i := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov (show x ∈ (⊤ : U.S.Opens) from trivial))
    refine ⟨some i, ?_⟩
    have hi' : x ∈ Stacks.AmpleFiniteAvoidance.nvLocus L (c i) := hi
    rw [← hz i] at hi'
    exact hi'
  have ht' : nvCover w none =
      Stacks.NonvanishingOpen.nonvanishingOpen U.S (tensorPowModule U.S L (n : ℤ)) s := by
    apply Opens.ext
    exact ht.trans (hb.trans he)
  obtain ⟨D, hd, heff, hpos,_⟩ := chartTwistData w (π := π) hx hc none (by rw [ht']; exact hs)
  exact ⟨D, hd, heff, fun P hP => hpos P (fun h => hP (hs' (by rw [ht'] at h; exact h)))⟩

end BCHM.Session5
