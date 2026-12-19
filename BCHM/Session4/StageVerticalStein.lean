module

public import BCHM.BasePointFreeStages
import BCHM.Session5.JointStein
import BCHM.Session5.DesDominant
import BCHM.Session2.ChartOpen
import BCHM.Session4.Mobile
import BCHM.Session4.StageNefPull
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Tactic.Linarith
import BCHM.Session4.Perturb
import BCHM.Session4.StageRestrict
import BCHM.Session1.Linear

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5
variable {k : Type u} [Field k] {X Y T U : Variety k}

private theorem globalFrameOverAffine {f : Y.S ⟶ U.S} (ha : IsAffine U.S)
    {D : Divisor Y} (h : Generated f D) : Spanned D := by
  intro y
  obtain ⟨s,hs,hs0,O,hy,hO⟩ := h.2 ⟨⊤,isAffineOpen_top U.S⟩ y trivial
  exact GlobalFrame.ofMem (fun P => by
    simpa only [Nat.cast_one,one_mul] using
      (unroundedSectionTest _ _ _ _ hs0).mp hs P trivial) ⟨hs0,O,hy,hO⟩

private theorem finiteFrames {D : Divisor Y} (h : Spanned D) :
    ∃ (n : ℕ) (s : Fin (n+1) → GlobalFrame D), ∀ y, ∃ i, y ∈ (s i).nv := by
  choose s hs using h
  let := Y.compact
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover (fun y => ((s y).nv : Set Y.S))
    (fun y => (s y).nv.isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y,hs y⟩)
  have hJn : J.Nonempty := by
    obtain ⟨x,hx,_⟩ := Set.mem_iUnion₂.mp (hJ (Set.mem_univ (genericPoint Y.S)))
    exact ⟨x,hx⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hJn.card_ne_zero
  let e : Fin (n+1) ≃ J := (finCongr hn.symm).trans (Finset.equivFin J).symm
  refine ⟨n,fun i => s (e i).val,fun y => ?_⟩
  obtain ⟨x,hx,hy⟩ := Set.mem_iUnion₂.mp (hJ (Set.mem_univ y))
  exact ⟨e.symm ⟨x,hx⟩,by simpa using hy⟩

private theorem globalFrameSection (hy : IsNormal Y.S) (r : Y.S ⟶ T.S) (hr : Contraction r)
    {D : Divisor Y} (he : 0 ≤ D) (s : GlobalFrame (-D)) :
    letI : Nonempty (r ⁻¹ᵁ ⊤) := ⟨⟨genericPoint Y.S,trivial⟩⟩
    ∃ t : Γ(T.S,⊤), Y.S.germToFunctionField _ (r.app ⊤ t) = s.f := by
  have : Nonempty ((r ⁻¹ᵁ ⊤) : Y.S.Opens) := ⟨⟨genericPoint Y.S,trivial⟩⟩
  obtain ⟨u,hu,_⟩ := regularInCodimensionOne hy (r ⁻¹ᵁ ⊤) s.f (fun P _ => by
    have h := s.nn P
    have hD : 0 ≤ D P := he P
    rw [Finsupp.neg_apply] at h
    exact_mod_cast (show (0 : ℝ) ≤ (ord P s.f : ℝ) by linarith only [hD,h]))
  let := hr.2.2.2 ⊤
  obtain ⟨t,ht⟩ := (ConcreteCategory.bijective_of_isIso (r.app ⊤)).2 u
  exact ⟨t,ht.symm ▸ hu⟩

private theorem frameOnEffective {D : Divisor Y} (s : GlobalFrame (-D)) :
    EquationOn D s.nv s.f :=
  ⟨s.ne,fun P hP => by
    have h := s.eq P hP
    rw [Finsupp.neg_apply] at h
    linarith⟩

/-- A generated negative Cartier divisor gives an actual effective Cartier
divisor on its Stein target, with ample negative. -/
theorem descendEffectiveFramesExact (hy : IsNormal Y.S) {r : Y.S ⟶ T.S} (hr : Contraction r)
    {q : T.S ⟶ U.S} {D : Divisor Y} (he : 0 ≤ D) (hd : Cartier D)
    {n : ℕ} (s : Fin (n+1) → GlobalFrame (-D)) (hc : ∀ x, ∃ i, x ∈ (s i).nv)
    (V : Fin (n+1) → T.S.Opens) (hV : ∀ i, r ⁻¹ᵁ V i = (s i).nv)
    (ha : ∀ i, ∀ O : U.S.affineOpens, IsAffineOpen (V i ⊓ q ⁻¹ᵁ O.val)) :
    ∃ E : Divisor T, 0 ≤ E ∧ AmpleCartier q (-E) ∧ RestrictsCartier r E D ∧
      ProperRestriction r E D ∧ r ⁻¹' support E = support D := by
  have : ∀ O : T.S.Opens, IsIso (r.app O) := hr.2.2.2
  choose t ht using fun i => globalFrameSection hy r hr he (s i)
  let f (i : Fin (n+1)) := T.S.germToFunctionField ⊤ (t i)
  have : Nonempty ((⊤ : T.S.Opens) : Set T.S) := ⟨⟨genericPoint T.S,trivial⟩⟩
  have : Nonempty ((r ⁻¹ᵁ ⊤) : Y.S.Opens) := ⟨⟨genericPoint Y.S,trivial⟩⟩
  obtain ⟨φ,hφ,hφst⟩ := NV.surjectiveFieldMap hr.2.2.1
  have hf (i) : φ (f i) = (s i).f :=
    (hφ _ _).mp (ht i ▸ Session5.restrictGenericSection r ⊤ (t i))
  have hf0 (i) : f i ≠ 0 := (map_ne_zero φ).mp ((hf i).symm ▸ (s i).ne)
  have hcov (x : T.S) : ∃ i, x ∈ V i := by
    obtain ⟨y,rfl⟩ := hr.2.2.1 x
    obtain ⟨i,hy⟩ := hc y
    exact ⟨i, show y ∈ r ⁻¹ᵁ V i from (hV i).symm ▸ hy⟩
  have hη (i) : r (genericPoint Y.S) ∈ V i :=
    show genericPoint Y.S ∈ r ⁻¹ᵁ V i from (hV i).symm ▸ (s i).live
  have hVi (i) : Nonempty (V i) := ⟨⟨r (genericPoint Y.S),hη i⟩⟩
  have hWi (i) : Nonempty ((r ⁻¹ᵁ V i) : Y.S.Opens) := ⟨⟨genericPoint Y.S,hη i⟩⟩
  have hra (i j) : ∃ u : Γ(T.S,V i), T.S.germToFunctionField _ u = f j / f i := by
    obtain ⟨u,hu⟩ := (s i).ratioSection hy (s j)
    have hW : r ⁻¹ᵁ V i ≤ (s i).nv := (hV i).le
    let := hr.2.2.2 (V i)
    obtain ⟨v,hv⟩ := (ConcreteCategory.bijective_of_isIso (r.app (V i))).2
      (Y.S.presheaf.map (homOfLE hW).op u)
    refine ⟨v,φ.injective ?_⟩
    rw [map_div₀,hf,hf,← hu]
    apply ((hφ _ _).mp (Session5.restrictGenericSection r (V i) v)).trans
    rw [hv]
    exact GlobalFrame.resGerm hW u
  choose u hu using hra
  have hpos (i j) (P : Prime T) (hP : P.val ∈ V i) : 0 ≤ ord P (f j/f i) := by
    rw [← hu]
    apply Scheme.ord_algebraMap_section_nonneg ⟨P.val,hP⟩
    exact fun hz => div_ne_zero (hf0 j) (hf0 i) (by rw [← hu,hz,map_zero])
  have hzero (P : Prime T) (i j) (hi : P.val ∈ V i) (hj : P.val ∈ V j) :
      ord P (f i/f j) = 0 := by
    have h := hpos i j P hi
    rw [← inv_div,ord,Scheme.ord_inv,neg_nonneg] at h
    exact le_antisymm h (hpos j i P hj)
  obtain ⟨E,hEc,hE⟩ := Session5.divisorOfEquations V f hcov hf0 hzero
  have hEpos : 0 ≤ E := by
    intro P
    obtain ⟨i,hP⟩ := hcov P.val
    change 0 ≤ E P
    rw [(hE i).2 P hP]
    have ht0 : t i ≠ 0 := fun hz => hf0 i (by simp only [f,hz,map_zero])
    exact_mod_cast (Scheme.ord_algebraMap_section_nonneg ⟨P.val,Opens.mem_top _⟩ ht0)
  let w (i : Fin (n+1)) : GlobalFrame (-E) :=
    ⟨f i,hf0 i,fun P => by
      obtain ⟨j,hP⟩ := hcov P.val
      have h := hpos j i P hP
      rw [ord,Scheme.ord_div _ (hf0 _) (hf0 _)] at h
      rw [Finsupp.neg_apply,(hE j).2 P hP,← sub_eq_add_neg]
      exact_mod_cast h,
      hf0 i,V i,(genericPoint_specializes _).mem_open (V i).isOpen (hη i),
      fun P hP => by simp [(hE i).2 P hP]⟩
  have hW (i) : V i ≤ (w i).nv := fun y hy =>
    ⟨hf0 i,V i,hy,fun P hP => by
      simp only [Nat.cast_one,one_mul]
      change (ord P (f i) : ℝ) + (-E) P = 0
      simp [(hE i).2 P hP,Finsupp.neg_apply]⟩
  have hwEq (j) : (w j).nv = V j := by
    have hpre (i) : (r ⁻¹ᵁ V i) ⊓ r ⁻¹ᵁ (w j).nv = (r ⁻¹ᵁ V i) ⊓ (s j).nv := by
      rw [← Scheme.Hom.preimage_inf,← GlobalFrame.basicRatioOn hr.2.1 _ _ (hW i) (hu i j),
        Scheme.Hom.preimage_basicOpen]
      apply GlobalFrame.basicRatioOn hy _ _ (hV i).le
      rw [← (hφ _ _).mp (Session5.restrictGenericSection r (V i) (u i j)),hu, map_div₀,hf,hf]
    ext x
    obtain ⟨y,rfl⟩ := hr.2.2.1 x
    obtain ⟨i,hi⟩ := hcov (r y)
    have he := hpre i
    rw [← hV j] at he
    exact ⟨fun h => (show y ∈ (r ⁻¹ᵁ V i) ⊓ r ⁻¹ᵁ V j from he ▸ ⟨hi,h⟩).2,
      fun h => (show y ∈ (r ⁻¹ᵁ V i) ⊓ r ⁻¹ᵁ (w j).nv from he.symm ▸ ⟨hi,h⟩).2⟩
  have hA := Session5.frameAmple (q := q) w
    (fun x => by obtain ⟨i,hi⟩ := hcov x; exact ⟨i,(hwEq i).symm ▸ hi⟩)
    (fun i O => (hwEq i).symm ▸ ha i O)
  have hrE : RestrictsCartier r E D := by
    refine ⟨hEc,hd,f 0,(s 0).f,⟨V 0,hη 0,hE 0⟩,(s 0).ne,fun P => ?_⟩
    obtain ⟨i,hP⟩ := hcov (r P.val)
    refine ⟨f i,(s i).f / (s 0).f,⟨V i,hP,hE i⟩,(hφ _ _).mpr (by rw [map_div₀,hf,hf]),
      div_ne_zero (s i).ne (s 0).ne,?_⟩
    rw [show (s 0).f * ((s i).f / (s 0).f) = (s i).f by field_simp [(s 0).ne]]
    exact (frameOnEffective (s i)).2 P (hV i ▸ hP)
  have hsup : r ⁻¹' support E = support D := by
    ext y
    obtain ⟨i,hi⟩ := hcov (r y)
    let u := T.S.presheaf.germ ⊤ (r y) trivial (t i)
    have he₁ : algebraMap (T.S.presheaf.stalk (r y)) T.F u = f i :=
      T.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _
    have he₂ : algebraMap (Y.S.presheaf.stalk y) Y.F (r.stalkMap y u) = (s i).f := by
      rw [← hφst,he₁,hf]
    have h₁ := unitOfFrame hr.2.1 he₁ ⟨V i,hi,hE i⟩
    have h₂ := unitOfFrame hy he₂ ⟨(s i).nv,hV i ▸ hi,frameOnEffective (s i)⟩
    have hu : IsUnit (r.stalkMap y u) ↔ IsUnit u := isUnit_map_iff (r.stalkMap y).hom u
    exact not_iff_not.mp (h₁.symm.trans (hu.symm.trans h₂))
  have hactual : ProperRestriction r E D := by
    refine ⟨1,fun _ => 1,fun _ => E,fun _ => hEc,by simp,fun P => ?_⟩
    obtain ⟨i,hP⟩ := hcov (r P.val)
    refine ⟨fun _ => f i,fun _ => (s i).f,fun _ =>
      ⟨⟨V i,hP,hE i⟩,(hφ _ _).mpr (hf i),(s i).ne⟩,?_⟩
    simpa using (frameOnEffective (s i)).2 P (hV i ▸ hP)
  exact ⟨E,hEpos,hA,hrE,hactual,hsup⟩

theorem descendEffectiveFrames (hy : IsNormal Y.S) {r : Y.S ⟶ T.S} (hr : Contraction r)
    {q : T.S ⟶ U.S} {D : Divisor Y} (he : 0 ≤ D) (hd : Cartier D)
    {n : ℕ} (s : Fin (n+1) → GlobalFrame (-D)) (hc : ∀ x, ∃ i, x ∈ (s i).nv)
    (V : Fin (n+1) → T.S.Opens) (hV : ∀ i, r ⁻¹ᵁ V i = (s i).nv)
    (ha : ∀ i, ∀ O : U.S.affineOpens, IsAffineOpen (V i ⊓ q ⁻¹ᵁ O.val)) :
    ∃ E : Divisor T, 0 ≤ E ∧ AmpleCartier q (-E) ∧ RestrictsCartier r E D ∧
      r ⁻¹' support E = support D := by
  obtain ⟨E,hE,hA,hR,_,hs⟩ := descendEffectiveFramesExact hy hr he hd s hc V hV ha
  exact ⟨E,hE,hA,hR,hs⟩

/-- Rescale the same local equations of the actual pullback. -/
theorem properRestrictionScale {r : Y.S ⟶ T.S} {E : Divisor T} {D : Divisor Y}
    (h : ProperRestriction r E D) (t : ℝ) : ProperRestriction r (t • E) (t • D) := by
  obtain ⟨n,c,B,hB,rfl,hD⟩ := h
  refine ⟨n,fun i => t*c i,B,hB,by simp only [Finset.smul_sum,mul_smul],fun P => ?_⟩
  obtain ⟨a,b,h,he⟩ := hD P
  exact ⟨a,b,h,by simp only [Finsupp.smul_apply,he,smul_eq_mul,Finset.mul_sum,mul_assoc]⟩

variable {W V : Variety k} {π : X.S ⟶ U.S} {L : Divisor X}
  {R : Quotient π L} {A : LocalStart R}

set_option backward.isDefEq.respectTransparency false in
theorem verticalSteinExact (A : LocalStart R) (f : Y.S ⟶ A.U.S) (hf : Contraction f)
    (hy : IsNormal Y.S) (S : Prime Y) (hs : S.locus = f ⁻¹' {A.z})
    (hm : SemiampleQ f (-S.divisor)) :
    ∃ (T : Variety k) (r : Y.S ⟶ T.S) (g : Modification T A.U) (D : Divisor T),
      Contraction r ∧ r ≫ g.f = f ∧ (∀ y, y ≠ A.z → IsoAt g.f y) ∧
      0 ≤ D ∧ QCartier D ∧ Ample g.f (-D) ∧ Restricts r D S.divisor ∧
      ProperRestriction r D S.divisor ∧ support D = g.f ⁻¹' {A.z} := by
  obtain ⟨m,hm,hgen⟩ := hm
  let F := m • S.divisor
  have hgen' : Generated f (-F) := by simpa only [F,smul_neg] using hgen
  have hFc : Cartier F := by simpa only [neg_neg] using cartier_neg hgen'.1
  have heS : 0 ≤ S.divisor := fun P => by
    by_cases h : S = P <;> simp [Prime.divisor,h]
  have heF : 0 ≤ F := nsmul_nonneg heS _
  have hF : support F = S.locus := by
    have h : F.support = S.divisor.support := by
      ext Q
      simp [F,← Nat.cast_smul_eq_nsmul ℝ,show (m : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hm.ne']
    have hS' : S.divisor.support = {S} := by simp [Prime.divisor]
    rw [support,h,hS']
    simp
  obtain ⟨n,s,hcov⟩ := finiteFrames (globalFrameOverAffine A.openBase.2.2 hgen')
  obtain ⟨T,r,q,V,hr,hq,hcomp,hV,hAff⟩ := Session5.frameStein hf.1 hy s hcov
  obtain ⟨E,hE0,hEA,hEr,hactual,hE⟩ := descendEffectiveFramesExact hy hr heF hFc s hcov V hV hAff
  have hZ : IsClosed ({A.z} : Set A.U.S) := by
    have := isProper_of_isProjectiveMorphism _ hf.1.1
    have he : f '' S.locus = {A.z} := by rw [hs,Set.image_preimage_eq_inter_range,Set.range_eq_univ.mpr hf.2.2.1,Set.inter_univ]
    rw [← he]
    exact f.isClosedMap _ isClosed_closure
  let O : A.U.S.Opens := ⟨({A.z} : Set A.U.S)ᶜ,hZ.isOpen_compl⟩
  have hl (y : A.U.S) (hy0 : y ≠ A.z) : IsoAt q y := by
    obtain ⟨x,hxy⟩ := hf.2.2.1 y
    obtain ⟨i,hi⟩ := hcov x
    obtain ⟨t,ht⟩ := globalFrameSection hy f hf heF (s i)
    let v := f.app ⊤ t
    letI : Nonempty (f ⁻¹ᵁ ⊤ : Y.S.Opens) := ⟨⟨genericPoint Y.S,trivial⟩⟩
    have hvp (w : Y.S) : algebraMap (Y.S.presheaf.stalk w) Y.F
        (Y.S.presheaf.germ (f ⁻¹ᵁ ⊤) w trivial v) = (s i).f :=
      (Y.S.algebraMap_germ_eq_germToFunctionField (U := f ⁻¹ᵁ ⊤) (Opens.mem_top (f w)) v).trans ht
    have hunit (w : Y.S) (hw : w ∉ support F) (hi : w ∈ (s i).nv) :
        IsUnit (Y.S.presheaf.germ (f ⁻¹ᵁ ⊤) w trivial v) :=
      (unitOfFrame hy (hvp w) ⟨(s i).nv,hi,frameOnEffective (s i)⟩).mpr hw
    have hxf : x ∉ support F := by rw [hF,hs]; exact fun hx => hy0 (hxy.symm.trans hx)
    have hxt : IsUnit (A.U.S.presheaf.germ ⊤ (f x) trivial t) := by
      apply (isUnit_map_iff (f.stalkMap x).hom _).mp
      rw [Scheme.Hom.germ_stalkMap_apply]
      exact hunit x hxf hi
    have hyO : y ∈ O ⊓ A.U.S.basicOpen t :=
      ⟨hy0,hxy ▸ (A.U.S.mem_basicOpen_top t (f x)).mpr hxt⟩
    obtain ⟨N,hN,hyN,hNO⟩ := exists_isAffineOpen_mem_and_subset hyO
    have hxV (w : Y.S) (hw : f w ∈ N) : w ∈ (s i).nv := by
      have hON := hNO hw
      have hF0 : ∀ P : Prime Y, f P.val ∈ O → F P = 0 := by
        intro P hP
        apply Finsupp.notMem_support_iff.mp
        intro hm
        have hh : P.val ∈ support F :=
          Set.mem_iUnion₂.mpr ⟨P,hm,subset_closure (Set.mem_singleton _)⟩
        rw [hF,hs] at hh
        exact hP hh
      have hwv : w ∈ Y.S.basicOpen v := by
        change w ∈ Y.S.basicOpen (f.app ⊤ t)
        rw [← Scheme.preimage_basicOpen]
        exact hON.2
      refine ⟨(s i).ne, (f ⁻¹ᵁ O) ⊓ Y.S.basicOpen v,⟨hON.1,hwv⟩,fun P hp => ?_⟩
      obtain ⟨hP,hPunit⟩ := (Y.S.mem_basicOpen'' v P.val).mp hp.2
      have ho := Scheme.ord_algebraMap_eq_zero_of_isUnit hPunit
      rw [hvp P.val] at ho
      simp [Finsupp.neg_apply,hF0 P hp.1,ord,ho]
    have hinc : q ⁻¹ᵁ N ≤ V i := by
      intro z hz
      obtain ⟨w,rfl⟩ := hr.2.2.1 z
      change (r ≫ q) w ∈ N at hz
      rw [hcomp] at hz
      change w ∈ r ⁻¹ᵁ V i
      rw [hV i]
      exact hxV w hz
    have hAffN : IsAffine (q ⁻¹ᵁ N).toScheme := by
      have h := hAff i ⟨N,hN⟩
      rwa [inf_eq_right.mpr hinc] at h
    have : IsAffine N.toScheme := hN
    let := hr.2.2.2 (q ⁻¹ᵁ N)
    have hApp : IsIso (q.app N) := by
      have h := hf.2.2.2 N
      rw [← hcomp,Scheme.Hom.comp_app] at h
      exact IsIso.of_isIso_comp_right (q.app N) (r.app _)
    have hIso : IsIso (q ∣_ N) := by
      have hiff : IsIso (q ∣_ N) ↔ IsIso (q.app N) := by
        refine (HasAffineProperty.iff_of_isAffine (P := .isomorphisms _)).trans <|
          (and_iff_right hAffN).trans ?_
        rw [Scheme.Hom.app_eq_appLE]
        simp only [morphismRestrict_app',TopologicalSpace.Opens.map_top]
        congr! <;> simp [Scheme.Opens.toScheme_presheaf_obj]
      exact hiff.mpr hApp
    exact ⟨N,hyN,hIso⟩
  have hyη : f (genericPoint Y.S) ≠ A.z := fun h =>
    genericOutside F (hF.symm ▸ hs.symm ▸ (show genericPoint Y.S ∈ f ⁻¹' {A.z} from h))
  obtain ⟨N,hN,hiso⟩ := hl _ hyη
  have hbir : IsBirational q := isBirational_of_isIso_morphismRestrict q N hiso
    (by
      rw [genericPoints_eq_singleton]
      rintro _ (rfl : _ = genericPoint T.S)
      rw [← hcomp] at hN
      exact (genericPoint_specializes (r (genericPoint Y.S))).mem_open (q ⁻¹ᵁ N).isOpen hN)
    (by
      rw [genericPoints_eq_singleton]
      rintro _ (rfl : _ = genericPoint A.U.S)
      exact (genericPoint_specializes _).mem_open N.isOpen hN)
  obtain ⟨g,rfl⟩ := Resolution.modification_of_birational q hq hbir
  let D := (m : ℝ)⁻¹ • E
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hD : m • D = E := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; exact smul_inv_smul₀ hm'.ne' _
  have hSup : support D = support E := by
    have h : D.support = E.support := by
      ext Q
      simp [D,hm'.ne']
    simp only [support,h]
  refine ⟨T,r,g,D,hr,hcomp,hl,smul_nonneg (inv_nonneg.mpr hm'.le) hE0,
    ⟨m,hm,hD.symm ▸ (by simpa using cartier_neg hEA.1)⟩,?_,?_,?_,?_⟩
  · simp only [D,← smul_neg]
    exact ampleScale (ampleOfCartier hEA) (inv_pos.mpr hm')
  · refine ⟨1,fun _ => (m : ℝ)⁻¹,fun _ => E,fun _ => F,fun _ => hEr,by simp [D],?_⟩
    simp only [Fin.sum_univ_one,F,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hm'.ne']
  · simpa only [D,F,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hm'.ne'] using
      properRestrictionScale hactual (m : ℝ)⁻¹
  · rw [hSup]
    ext z
    obtain ⟨x,rfl⟩ := hr.2.2.1 z
    have h := Set.ext_iff.mp hE x
    change r x ∈ support E ↔ x ∈ support F at h
    rw [hF,hs] at h
    change r x ∈ support E ↔ (r ≫ g.f) x ∈ ({A.z} : Set A.U.S)
    simpa only [hcomp,Set.mem_preimage] using h

theorem verticalSteinProof (A : LocalStart R) (f : Y.S ⟶ A.U.S) (hf : Contraction f)
    (hy : IsNormal Y.S) (S : Prime Y) (hs : S.locus = f ⁻¹' {A.z})
    (hm : SemiampleQ f (-S.divisor)) :
    ∃ (T : Variety k) (r : Y.S ⟶ T.S) (g : Modification T A.U) (D : Divisor T),
      Contraction r ∧ r ≫ g.f = f ∧ (∀ y, y ≠ A.z → IsoAt g.f y) ∧
      0 ≤ D ∧ QCartier D ∧ Ample g.f (-D) ∧ Restricts r D S.divisor ∧
      support D = g.f ⁻¹' {A.z} := by
  obtain ⟨T,r,g,D,hr,hg,hi,he,hq,ha,hD,_,hs⟩ := verticalSteinExact A f hf hy S hs hm
  exact ⟨T,r,g,D,hr,hg,hi,he,hq,ha,hD,hs⟩

-- @supports bpf:replace
-- @proof bpf:verticalStein | 10128 | hard
/-- The Stein target of the negative fibre divisor is a modification
which is unchanged away from the selected point. The effective fibre
divisor is pulled back in its actual frame. -/
theorem verticalStein (A : LocalStart R) (f : Y.S ⟶ A.U.S) (hc : Contraction f)
    (hn : IsNormal Y.S) (S : Prime Y) (hs : S.locus = f ⁻¹' {A.z})
    (hm : SemiampleQ f (-S.divisor)) :
    ∃ (T : Variety k) (r : Y.S ⟶ T.S) (g : Modification T A.U) (D : Divisor T),
      Contraction r ∧ r ≫ g.f = f ∧ (∀ y, y ≠ A.z → IsoAt g.f y) ∧
      0 ≤ D ∧ QCartier D ∧ Ample g.f (-D) ∧ Restricts r D S.divisor ∧
      support D = g.f ⁻¹' {A.z} := by
  exact verticalSteinProof A f hc hn S hs hm

end BCHM.BPF
end
