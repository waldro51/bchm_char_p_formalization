module

public import BCHM.Session5.MovImage
public import BCHM.Session5.BigEffective
public import BCHM.Types.Quotient
public import BCHM.Session5.Rational
public import BCHM.Session5.Raise
public import BCHM.Session5.DescendTwists
import BCHM.Session1.ChartClearing
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import BCHM.Session5.MovVolume
import BCHM.Session2.Sections
import BCHM.Session5.DesGraph
import BCHM.Session5.DesNef

/-! Relative effectivity only tests orders on the generic fibre over
the reduced image, even if the original base map is not dominant. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
open Session5
variable {k : Type u} [Field k] {X V U : Variety k}
variable {π : X.S ⟶ U.S} {q : X.S ⟶ V.S} {D : Divisor X}

def GenericEffective (π : X.S ⟶ U.S) (D : Divisor X) : Prop :=
  ∃ (r : ℕ) (c : Fin r → ℝ) (f : Fin r → X.F), (∀ i, f i ≠ 0) ∧
    ∀ P : Prime X, π P.val = π (genericPoint X.S) →
      (∑ i, c i * (ord P (f i) : ℝ)) ≤ D P

theorem EffectiveOver.generic (h : EffectiveOver π D) : GenericEffective π D := by
  obtain ⟨G,hG,r,c,A,ha,he⟩ := h
  have hf (i : Fin r) : ∃ f : X.F, f ≠ 0 ∧
      ∀ P : Prime X, π P.val = π (genericPoint X.S) → A i P = (ord P f : ℝ) := by
    obtain ⟨_,I,O,t,hO,ht,_⟩ := ha i
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp
      (show π (genericPoint X.S) ∈ iSup O from hO.symm ▸ Opens.mem_top _)
    exact ⟨t j,(ht j).1,fun P hP => (ht j).2 P (show π P.val ∈ O j by rwa [hP])⟩
  choose f hf hf' using hf
  refine ⟨r,c,f,hf,fun P hP => ?_⟩
  have h := DFunLike.congr_fun he P
  simp only [Finsupp.sub_apply,Finset.sum_apply',Finsupp.smul_apply,smul_eq_mul,
    fun i => hf' i P hP] at h
  exact h.ge.trans (sub_le_self _ (hG P))

private theorem genericOpen (π : X.S ⟶ U.S) (M : Divisor X) :
    ∃ O : U.S.Opens, π (genericPoint X.S) ∈ O ∧
      ∀ P ∈ M.support, π P.val ∈ O → π P.val = π (genericPoint X.S) := by
  let y := π (genericPoint X.S)
  let T := M.support.filter fun P => π P.val ≠ y
  let Z : Set U.S := ⋃ P ∈ T, closure {π P.val}
  have hc : IsClosed Z := isClosed_biUnion_finset fun _ _ => isClosed_closure
  have hy : y ∈ Zᶜ := by
    intro hy
    obtain ⟨P,hP,hm⟩ := Set.mem_iUnion₂.mp hy
    exact (Finset.mem_filter.mp hP).2 ((specializes_iff_mem_closure.mpr hm).antisymm
      ((genericPoint_specializes P.val).map π.continuous)).eq
  refine ⟨⟨Zᶜ,hc.isOpen_compl⟩,hy,fun P ht hP => ?_⟩
  by_contra hh
  exact hP (Set.mem_iUnion₂.mpr ⟨P,Finset.mem_filter.mpr ⟨ht,hh⟩,subset_closure rfl⟩)

theorem GenericEffective.effective (h : GenericEffective π D) (hx : IsNormal X.S) :
    EffectiveOver π D := by
  obtain ⟨r,c,f,hf,h⟩ := h
  choose A hA _ using fun i => principalExists (f i) (hf i)
  let M := D - ∑ i, c i • A i
  have hl : RelLinEq π D M := ⟨r,c,A,fun i => principalTwist (hA i) π,sub_sub_cancel _ _⟩
  obtain ⟨O,hy,hu⟩ := genericOpen π M
  have hm (P : Prime X) (hP : π P.val ∈ O) : 0 ≤ M P := by
    by_cases ht : P ∈ M.support
    · have he := hu P ht hP
      simp only [M,Finsupp.sub_apply,Finset.sum_apply',Finsupp.smul_apply,smul_eq_mul,
        fun i => (hA i).2 P]
      exact sub_nonneg.mpr (h P he)
    exact (Finsupp.notMem_support_iff.mp ht).ge
  obtain ⟨G,hG,he⟩ := clearVertical (π:=π) (D:=M) hx O hy hm
  exact ⟨G,hG,hl.trans he⟩

theorem sectionOnChart (hx : IsNormal X.S) {W : U.S.Opens} (hw : IsAffineOpen W)
    (hW : π (genericPoint X.S) ∈ W) (s : X.F) (hs : s ≠ 0)
    (he : ∀ P : Prime X, π P.val = π (genericPoint X.S) → (ord P s : ℝ) ≤ D P) :
    ∃ t : X.F, t ≠ 0 ∧ ∀ P : Prime X, π P.val ∈ W → 0 ≤ (ord P t : ℝ) + D P := by
  obtain ⟨L,hL,_⟩ := principalExists s hs
  obtain ⟨O,hy,hu⟩ := genericOpen π (D-L)
  obtain ⟨a,ha,hb⟩ := hw.exists_basicOpen_le (V:=O) ⟨_,hy⟩ hW
  let b := π.app W a
  have hpre : X.S.basicOpen b = π ⁻¹ᵁ U.S.basicOpen a := (π.preimage_basicOpen a).symm
  obtain ⟨g,hg,hz,hpos⟩ := Session1.basic_boundary hx b (genericPoint X.S)
    (hpre.symm ▸ (show genericPoint X.S ∈ π ⁻¹ᵁ U.S.basicOpen a from hb))
  have hm (P : Prime X) (hP : P.val ∈ X.S.basicOpen b) : 0 ≤ (ord P s⁻¹ : ℝ) + D P := by
    have hl : 0 ≤ (D-L) P := by
      by_cases ht : P ∈ (D-L).support
      · rw [hpre] at hP
        have he' := hu P ht (ha hP)
        rw [Finsupp.sub_apply,hL.2]
        exact sub_nonneg.mpr (he P he')
      exact (Finsupp.notMem_support_iff.mp ht).ge
    rw [Finsupp.sub_apply,hL.2] at hl
    simpa only [ord,Scheme.ord_inv,Int.cast_neg,sub_eq_add_neg,add_comm] using hl
  obtain ⟨n,hn⟩ := Session1.clear_poles (V:=X.S.basicOpen b) (W:=π ⁻¹ᵁ W) D 0 s⁻¹ g
    (inv_ne_zero hs) hg hm (fun P h => by simp [hz P h]) (fun P h h' => by
      rw [Finsupp.zero_apply,add_zero]
      exact_mod_cast hpos P h h')
  exact ⟨s⁻¹ * g ^ n,mul_ne_zero (inv_ne_zero hs) (pow_ne_zero n hg),by simpa using hn⟩

theorem effectiveOfSection (hx : IsNormal X.S) (s : X.F) (hs : s ≠ 0)
    (h : ∀ P : Prime X, π P.val = π (genericPoint X.S) → 0 ≤ (ord P s : ℝ) + D P) :
    EffectiveOver π D := by
  refine GenericEffective.effective ⟨1,fun _ => -1,fun _ => s,fun _ => hs,fun P hP => ?_⟩ hx
  simpa only [Fin.sum_univ_one,neg_one_mul] using (neg_le_iff_add_nonneg.mpr (show 0 ≤ D P + (ord P s : ℝ) by rw [add_comm]; exact h P hP))

theorem effectiveOnImage {j : V.S ⟶ U.S} [IsClosedImmersion j] (hq : q ≫ j = π)
    (hx : IsNormal X.S) (hd : EffectiveOver q D) : EffectiveOver π D := by
  obtain ⟨r,c,f,hf,h⟩ := hd.generic
  exact GenericEffective.effective ⟨r,c,f,hf,fun P hP =>
    h P (j.isClosedEmbedding.injective (by rwa [← hq] at hP))⟩ hx

theorem pseudoOnImage [IsAlgClosed k] {j : V.S ⟶ U.S} [IsClosedImmersion j]
    (hj : ProjectiveOver j) (hq : q ≫ j = π) (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) (hd : PseudoEffective π D) : PseudoEffective q D :=
  ⟨hd.1,fun A ha ε hε => (bigOnImage hj hq hπ hx).mp
    (hd.2 A ((ampleOnImage hj hq hπ hx).mpr ha) ε hε)⟩

theorem reduceSurjective [IsAlgClosed k] (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    {B : Divisor X} (hb : Big π B) (hd : PseudoEffective π D)
    (ih : ∀ (V : Variety k) (q : X.S ⟶ V.S), ProjectiveOver q →
      Function.Surjective q → Big q B → PseudoEffective q D → EffectiveOver q D) :
    EffectiveOver π D := by
  obtain ⟨V,j,q,hj,hc,hq,hs⟩ := closedImage hπ
  exact effectiveOnImage hq hx (ih V q (projectiveOnImage hj hq hπ) hs
    ((bigOnImage hj hq hπ hx).mp hb) (pseudoOnImage hj hq hπ hx hd))

end BCHM.NV
end

/-! Descent of a real relative linear system reduces to a single section
of an integral Cartier divisor. All the nonnegativity conditions on the
generic fibre are retained during rational approximation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k L : Type u} [Field k] [Field L] {X U : Variety k} {Y V : Variety L}
variable {π : X.S ⟶ U.S} {q : Y.S ⟶ V.S}

def DescendsSections (π : X.S ⟶ U.S) (q : Y.S ⟶ V.S)
    (T : Divisor X →ₗ[ℝ] Divisor Y) : Prop :=
  ∀ D : Divisor X, Cartier D → ∀ f : Y.F, f ≠ 0 →
    (∀ Q : Prime Y, q Q.val = q (genericPoint Y.S) → (ord Q f : ℝ) ≤ T D Q) →
      EffectiveOver π D

namespace DescendsSections
open Session5
variable {T : Divisor X →ₗ[ℝ] Divisor Y}

private lemma combine {D E : Divisor X} {t s : ℝ} (hd : EffectiveOver π D)
    (he : EffectiveOver π E) (ht : 0 ≤ t) (hs : 0 ≤ s) : EffectiveOver π (t • D + s • E) := by
  obtain ⟨D',hd',h⟩ := hd
  obtain ⟨E',he',g⟩ := he
  exact ⟨_,add_nonneg (smul_nonneg ht hd') (smul_nonneg hs he'),(h.smul t).add (g.smul s)⟩

lemma coordinates (h : DescendsSections π q T) (hc : ∀ D, Cartier D → Cartier (T D))
    {n : ℕ} (A : Fin n → Divisor X) (ha : ∀ i, Cartier (A i)) (c : Fin n → ℝ)
    (s : Fin n → Y.F) (hs : ∀ i, s i ≠ 0) (B : Fin n → Divisor Y)
    (hb : ∀ i, Principal (B i) (s i))
    (he : ∀ Q : Prime Y, q Q.val = q (genericPoint Y.S) →
      0 ≤ (∑ i, c i • (T (A i) - B i)) Q) : EffectiveOver π (∑ i, c i • A i) := by
  let P : Set (Fin n → ℝ) := {x | EffectiveOver π (∑ i, x i • A i)}
  have hp : Convex ℝ P := by
    intro x hx y hy a b ha hb _
    change EffectiveOver π (∑ i, (a * x i + b * y i) • A i)
    simp only [add_smul,Finset.sum_add_distrib,← smul_smul,← Finset.smul_sum]
    exact combine hx hy ha hb
  let E := ∑ i, c i • (T (A i) - B i)
  change c ∈ P
  rw [← hp.convexHull_eq]
  apply rationalHull c (E.support.image E)
  intro φ _ hφ hr
  obtain ⟨N,m,hN,hm⟩ := rationalRealMultiple _ hr
  let F := ∑ i, φ (c i) • A i
  let t := ∏ i, s i ^ m i
  have ht : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hs i)
  have hF : Cartier ((N:ℝ) • F) := by
    unfold F
    rw [Finset.smul_sum]
    apply Comparison.cartierSum
    intro i
    rw [smul_smul,hm,Int.cast_smul_eq_zsmul]
    exact Comparison.cartierInt (ha i) _
  have heq (Q : Prime Y) :
      T ((N:ℝ) • F) Q - (ord Q t : ℝ) = N * φ (E Q) := by
    unfold E F t ord
    rw [map_smul,map_sum,Finsupp.smul_apply,smul_eq_mul,Finsupp.finsetSum_apply,
      Finsupp.finsetSum_apply,map_sum,Finset.mul_sum,Scheme.ord_prod _ _ _
      (fun i _ => zpow_ne_zero _ (hs i)),Int.cast_sum,← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨a,hQ⟩ := Comparison.integralOfCartier (hc _ (ha i)) Q
    rw [map_smul,Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,
      Finsupp.sub_apply,hQ,(hb i).2,← Int.cast_sub,mul_comm (c i),← zsmul_eq_mul,
      map_zsmul,zsmul_eq_mul,Int.cast_sub,mul_comm _ (φ _),← mul_assoc,hm,
      ← mul_assoc,hm,Scheme.ord_zpow,Int.cast_mul,mul_sub]
    rfl
  have ht' (Q : Prime Y) (hQ : q Q.val = q (genericPoint Y.S)) :
      (ord Q t : ℝ) ≤ T ((N:ℝ) • F) Q := by
    rw [← sub_nonneg,heq]
    apply mul_nonneg (Nat.cast_nonneg _)
    by_cases hz : E Q = 0
    · rw [hz,map_zero]
    exact (hφ _ (Finset.mem_image_of_mem E (Finsupp.mem_support_iff.mpr hz))
      (lt_of_le_of_ne (he Q hQ) (Ne.symm hz))).le
  obtain ⟨G,hG,hl⟩ := h _ hF t ht ht'
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hl' := hl.smul (N:ℝ)⁻¹
  rw [inv_smul_smul₀ hn.ne'] at hl'
  exact ⟨_,smul_nonneg (inv_nonneg.mpr hn.le) hG,hl'⟩

lemma real (h : DescendsSections π q T) (hc : ∀ D, Cartier D → Cartier (T D))
    {D : Divisor X} (hd : RCartier D) (he : EffectiveOver q (T D)) :
    EffectiveOver π D := by
  obtain ⟨n,a,A,ha,rfl⟩ := hd
  obtain ⟨r,c,f,hf,hq⟩ := he.generic
  choose B hB _ using fun i => principalExists _ (hf i)
  let M : Fin (n+r) → Divisor X := Fin.append A 0
  let b := Fin.append a c
  let g : Fin (n+r) → Y.F := Fin.append 1 f
  let R : Fin (n+r) → Divisor Y := Fin.append 0 B
  have hm (i) : Cartier (M i) := by
    cases i using Fin.addCases with
    | left j => simpa only [M,Fin.append_left] using ha j
    | right j => simpa only [M,Fin.append_right,Pi.zero_apply] using Comparison.cartierZero (X:=X)
  have hr (i) : Principal (R i) (g i) := by
    cases i using Fin.addCases with
    | left j => simp [R,g,Principal,ord]
    | right j => simpa only [R,g,Fin.append_right] using hB j
  have eq : ∑ i, b i • M i = ∑ i, a i • A i := by
    simp [M,b,Fin.sum_univ_add]
  rw [← eq]
  refine h.coordinates hc M hm b g (fun i => (hr i).1) R hr (fun Q hQ => ?_)
  simp only [Fin.sum_univ_add,M,b,R,Fin.append_left,Fin.append_right,Pi.zero_apply,
    sub_zero,map_zero,zero_sub,smul_neg,Finset.sum_neg_distrib,← sub_eq_add_neg,
    Finsupp.sub_apply,sub_nonneg]
  have hq' := hq Q hQ
  simp only [map_sum,map_smul] at hq'
  simpa only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,fun i => (hB i).2 Q]
    using hq'

end DescendsSections
end BCHM.NV
end

/-! Factor through the image and pass to a regular log smooth pair
before extending the ground field. In particular no geometric
ℚ-factoriality of the original singular variety is required. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
open Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U : Variety k} {π : X.S ⟶ U.S}

theorem reduceStrict {p : ℕ} [CharP k p] (hp : p.Prime) (hr : InRange p X)
    (hπ : ProjectiveOver π) (hx : QFactorial X) {K B : Divisor X}
    (hk : KltPair K B) (hb : Big π B) (hd : PseudoEffective π (K+B))
    (ih : ∀ (W V : Variety k) (f : W.S ⟶ V.S), InRange p W →
      topologicalKrullDim W.S = topologicalKrullDim X.S → ProjectiveOver f →
      Function.Surjective f → ∀ Z : Closeds W.S, (∀ x, StrictAt W.S Z x) →
      ∀ A G : Divisor W, support G ⊆ Z → (∀ x, SNCAt G x) →
      KltPair A G → Big f G → PseudoEffective f (A+G) → EffectiveOver f (A+G)) :
    EffectiveOver π (K+B) := by
  refine reduceSurjective hπ hk.1.1 hb hd (fun V q hq hs hb hd => ?_)
  let Q : MapGraph q :=
    ⟨X,hk.1.1,.identity X,X,hk.1.1,q,hq,𝟙 _,rfl⟩
  obtain ⟨T,a,_,_,Z,_,_,ht,hZ,he,hstrict⟩ := resolveTwoGraphs hp hk.1.1 B Q Q
  obtain ⟨A,G,D,F,hk',hb',hpull,hadd,hF,hF',hsnc,hA⟩ :=
    raiseOnModelTraced hq hx hk hb a ht Z hZ he hstrict
  have hsupport : support G ⊆ Z := by
    simp only [support,Set.iUnion_subset_iff]
    intro E hE
    refine closure_minimal (Set.singleton_subset_iff.mpr ?_) Z.isClosed
    by_cases hi : IsoAt a.f (a.f E.val)
    · let P : Prime X := ⟨a.f E.val,overIsoPrime a E hi⟩
      have hf0 : F E = 0 := Finsupp.notMem_support_iff.mp (fun h => hF' E h P.property)
      have eq := DFunLike.congr_fun hadd E
      rw [Finsupp.add_apply,Finsupp.add_apply,hf0,add_zero,hA P E rfl,
        pullPush a hk.1.1 hpull P E rfl,Finsupp.add_apply] at eq
      have hne : B P ≠ 0 := (add_left_cancel eq : G E = B P) ▸ Finsupp.mem_support_iff.mp hE
      exact hZ E (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hne,subset_closure rfl⟩)
    · exact he E.val hi
  have hr' : InRange p T := ⟨hr.1,(modelDimension a).trans_lt hr.2⟩
  have hq' : ProjectiveOver (a.f ≫ q) :=
    ⟨IsProjectiveMorphism.comp a.projective.1 hq.1,by rw [Category.assoc,hq.2,a.projective.2]⟩
  have hd' := (birationalPositivity q hq hk.1.1 a ht _ _ hd.1 hpull).2.mp hd
  have hps : PseudoEffective (a.f ≫ q) (A+G) := by
    refine ⟨hk'.1.2.2,fun H hH ε hε => ?_⟩
    obtain ⟨M,hM,hle⟩ := hd'.2 H hH ε hε
    rw [hadd]
    exact ⟨M,hM,hle.trans (add_le_add (le_add_of_nonneg_right hF) le_rfl)⟩
  obtain ⟨E,hE,hl⟩ := ih T V (a.f ≫ q) hr' (modelDimension a) hq' (hs.comp (Resolution.surjective a))
    Z hstrict A G hsupport hsnc hk' hb' hps
  rw [hadd] at hl
  obtain ⟨N,hN,hpush⟩ := downDifference a hk.1.1 ht (π:=q) hl
  refine ⟨K+B-N,?_,hN.congrDiff (by rw [sub_sub_cancel,sub_zero])⟩
  intro P
  obtain ⟨R,hR,_⟩ := a.primeOver hk.1.1 P
  have hz : F R = 0 := Finsupp.notMem_support_iff.mp fun h =>
    hF' R h (by rw [hR,P.property])
  rw [Finsupp.zero_apply,Finsupp.sub_apply,← hpush P R hR,← pullPush a hk.1.1 hpull P R hR,
    Finsupp.sub_apply,Finsupp.add_apply,hz,add_zero,sub_sub_cancel]
  exact hE R

theorem reduceRegular {p : ℕ} [CharP k p] (hp : p.Prime) (hr : InRange p X)
    (hπ : ProjectiveOver π) (hx : QFactorial X) {K B : Divisor X}
    (hk : KltPair K B) (hb : Big π B) (hd : PseudoEffective π (K+B))
    (ih : ∀ (W V : Variety k) (f : W.S ⟶ V.S), InRange p W →
      topologicalKrullDim W.S = topologicalKrullDim X.S → ProjectiveOver f →
      Function.Surjective f → Regular W → ∀ A G : Divisor W, (∀ x, SNCAt G x) →
      KltPair A G → Big f G → PseudoEffective f (A+G) → EffectiveOver f (A+G)) :
    EffectiveOver π (K+B) :=
  reduceStrict hp hr hπ hx hk hb hd fun W V f hw hdim hf hs _ hz A G _ =>
    ih W V f hw hdim hf hs (fun x => (hz x).1) A G

end BCHM.NV
end
