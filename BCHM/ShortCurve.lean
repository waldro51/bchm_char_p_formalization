module

public import BCHM.BendBreak
public import BCHM.NefReduction
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel
import BCHM.Session2.Sections
import BCHM.Session1.BBApproximate
import BCHM.Session1.BBJetBig
import BCHM.Session1.BBTraceLocal
import BCHM.Session1.BBSlope
import BCHM.Session1.BBMetric
import BCHM.Session1.BBCanonical
public import BCHM.Session1.BBBaseGrowth
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero
import BCHM.Session5.Avoid
import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwoStandardClasses
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Ring
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

namespace ShortCurve
open scoped Pointwise
open Filter

def SeparatesJets (D : Divisor X) (x : X.S) (r : ℕ) : Prop :=
  ∃ f, LocalEquation D x f ∧ ∀ t : X.S.presheaf.stalk x,
    ∃ (s : X.F) (a : X.S.presheaf.stalk x), IsSection D ⊤ 1 s ∧
      algebraMap (X.S.presheaf.stalk x) X.S.functionField a = f*s ∧
      a-t ∈ IsLocalRing.maximalIdeal _ ^ r

def SlopeAt (D : Divisor X) (x : X.S) (c : ℝ) : Prop :=
  ∀ (C : Curve X) (m : ℕ), NV.Meets C x → NV.pointOrder C x m → c*m ≤ degree C D

def RoundedUp (D : Divisor X) : Divisor X :=
  D.mapRange (fun a => (⌈a⌉ : ℝ)) (by simp)

def TraceSource (K B C : Divisor X) (q : ℕ) :=
  q • C - (q-1) • K - RoundedUp ((q-1) • B)

-- @proof ctx:recurrence | 3549 | hard
/-- For arbitrarily large multipliers the error of a lattice approximation
can be made arbitrarily small with nonpositive value under a given linear form. -/
theorem signedRecurrence (r : ℕ) (v : Fin r → ℝ) (l : (Fin r → ℝ) →ₗ[ℝ] ℝ)
    (ε : ℝ) (he : 0 < ε) (N : ℕ) :
    ∃ (m : ℕ) (a : Fin r → ℤ), N < m ∧
      (∀ i, |(a i : ℝ) - m * v i| < ε) ∧ l (fun i => (a i : ℝ) - m * v i) ≤ 0 := by
  let x : ℕ → Fin r → ℝ := fun m i => Int.fract (m * v i)
  have hx (m : ℕ) : ∀ i, x m i ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨y, _, φ, hφ, hlim⟩ := (isCompact_pi_infinite
    (fun _ : Fin r => isCompact_Icc (a := (0 : ℝ)) (b := 1))).tendsto_subseq (x := x) hx
  let m := fun j => φ (j+j) - φ j
  let a := fun j i => ⌊φ (j+j) * v i⌋ - ⌊φ j * v i⌋
  let w := fun j i => (a j i : ℝ) - m j * v i
  have hm (j : ℕ) : j ≤ m j := by
    have h : ∀ b : ℕ, φ j + b ≤ φ (j+b) := by
      intro b
      induction b with
      | zero => simp
      | succ b ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hφ (Nat.lt_succ_self _)))
    exact Nat.le_sub_of_add_le' (h j)
  have hd : Tendsto (fun j : ℕ => j+j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right j j) tendsto_id
  have hw : Tendsto w atTop (nhds 0) := by
    have eq : w = fun j => (x ∘ φ) j - (x ∘ φ) (j+j) := by
      ext j i
      simp only [w, m, a, Pi.sub_apply, Function.comp_apply, x, Int.fract,
        Nat.cast_sub (hφ.monotone (Nat.le_add_right j j)), Int.cast_sub]
      ring
    rw [eq]
    simpa [Function.comp_def] using hlim.sub (hlim.comp hd)
  have hsmall : ∀ᶠ j in atTop, ∀ i, |w j i| < ε/2 := by
    apply eventually_all.mpr
    intro i
    exact ((tendsto_pi_nhds.mp hw i).abs).eventually
      (gt_mem_nhds (by simpa using half_pos he))
  obtain ⟨j, hj, hj'⟩ := ((eventually_gt_atTop N).and hsmall).exists
  by_cases hsign : l (w j) ≤ 0
  · exact ⟨m j, a j, hj.trans_le (hm j), fun i => (hj' i).trans (half_lt_self he), hsign⟩
  have hl : Tendsto (fun i => l (w i)) atTop (nhds 0) := by
    simpa [Function.comp_def] using (l.continuous_of_finiteDimensional.tendsto _).comp hw
  obtain ⟨k, hk, hk', hk''⟩ := ((eventually_gt_atTop (N+m j)).and
    (hsmall.and (hl.eventually (gt_mem_nhds (lt_of_not_ge hsign))))).exists
  have hklarge := hk.trans_le (hm k)
  refine ⟨m k - m j, a k - a j, by omega, ?_⟩
  have eq : (fun i => ((a k - a j) i : ℝ) - (m k - m j : ℕ) * v i) = w k - w j := by
    ext i
    simp only [w, Pi.sub_apply, Int.cast_sub, Nat.cast_sub (show m j ≤ m k by omega)]
    ring
  rw [eq, map_sub]
  refine ⟨fun i => ?_, sub_nonpos.mpr hk''.le⟩
  have heq := congrFun eq i
  dsimp only [Pi.sub_apply] at heq
  rw [Pi.sub_apply, heq]
  exact (abs_sub _ _).trans_lt (by linarith [hk' i, hj' i])

private theorem ampleScale {L : Divisor X} (ha : AbsAmple L) {t : ℝ} (ht : 0 < t) :
    AbsAmple (t • L) := by
  obtain ⟨T, π, hT, hπ, r, c, M, hm, he⟩ := ha
  refine ⟨T, π, hT, hπ, r, fun i => t * c i, M,
    fun i => ⟨mul_pos ht (hm i).1, (hm i).2⟩, ?_⟩
  rw [he, Finset.smul_sum]
  simp only [mul_smul]

variable [alg : IsAlgClosed k] (hx : IsNormal X.S) (hpj : IsHProjective X.toSpec)
include alg hx hpj

private theorem absNefOfAmple {D : Divisor X} (ha : AbsAmple D) : AbsNef D := by
  obtain ⟨T, π, hT, hπ, ha⟩ := ha
  exact ⟨Session1.ampleReal ha, fun C => (BB.positiveAmple hx ⟨T,π,hT,hπ,ha⟩ C).le⟩

private theorem absAdd {A D : Divisor X} (ha : AbsAmple A) (hd : AbsNef D) :
    AbsAmple (A+D) := by
  obtain ⟨T, π, hT, hπ, ha⟩ := ha
  exact ⟨T, π, hT, hπ, ampleAddNef π hπ hx _ _ ha
    ((nefCurveCriterion π hπ hx D hd.1).mpr (fun C _ => hd.2 C))⟩

private theorem perturbFamily {r : ℕ} (M : Fin r → Divisor X) (hc : ∀ i, Cartier (M i))
    (s : Finset (Fin r)) (A : Divisor X) (ha : AbsAmple A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : Fin r → ℝ, (∀ i, |t i| < ε) →
      AbsAmple (A + ∑ i ∈ s, t i • M i) := by
  induction s using Finset.induction_on generalizing A with
  | empty => exact ⟨1, one_pos, fun _ _ => by simpa⟩
  | @insert i s hi ih =>
    let H := (1/2 : ℝ) • A
    have hH : AbsAmple H := ampleScale ha (by norm_num)
    obtain ⟨ε, hε, he⟩ := ih H hH
    obtain ⟨T, π, hT, hπ, hA⟩ := hH
    obtain ⟨δ, hδ, hd⟩ := ampleOpen π hπ hx H _ hA (Session1.realCartier (hc i))
    refine ⟨min ε δ, lt_min hε hδ, fun t ht => ?_⟩
    have ha' : AbsAmple (H + t i • M i) := ⟨T, π, hT, hπ,
      hd _ ((ht i).trans_le (min_le_right _ _))⟩
    have hsum := absAdd hx hpj ha'
      (absNefOfAmple hx hpj (he t fun j => (ht j).trans_le (min_le_left _ _)))
    have heq : H + H = A := by
      rw [show H = (1/2 : ℝ) • A from rfl, ← add_smul]
      norm_num
    rw [Finset.sum_insert hi, ← heq]
    convert hsum using 1
    abel

private theorem slopeApprox (L A : Divisor X) (hl : AbsNef L) (ha : AbsAmple A)
    (hA : Cartier A) (N : ℕ) :
    let H := (1/2 : ℝ) • A
    ∃ (m : ℕ) (D : Divisor X), N < m ∧ AbsAmple D ∧ AbsNef D ∧
      Cartier D ∧ AbsNef (D - m • L) ∧ AbsNef (D-H) ∧
      ∀ C : Curve X, degree C D ≤ m*degree C L + 4*degree C H := by
  let H := (1/2 : ℝ) • A
  have hH : AbsAmple H := ampleScale ha (by norm_num)
  have hsum : H + H = A := by unfold H; rw [← add_smul]; norm_num
  obtain ⟨r,v,M,hc,hv⟩ := hl.1
  let F : (Fin r → ℝ) →ₗ[ℝ] Divisor X :=
    { toFun := fun t => ∑ i, t i • M i
      map_add' := by intro a b; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro a b; simp [Finset.smul_sum, mul_smul] }
  have hv' : L = F v := hv
  obtain ⟨ε,he,hopen⟩ := perturbFamily hx hpj M hc Finset.univ H hH
  obtain ⟨m,a,hm,happ,_⟩ := signedRecurrence r v 0 ε he N
  let b := fun i => (a i : ℝ)
  have hcar : Cartier (F b) := Comparison.cartierSum _ _ fun i => by
    simpa [b, Int.cast_smul_eq_zsmul] using Comparison.cartierInt (hc i) (a i)
  let w := fun i => (a i : ℝ) - m * v i
  have herr : F w = F b - m • L := by
    rw [hv', ← map_nsmul, ← map_sub]
    congr 1
    ext i
    simp [b,w,nsmul_eq_mul]
  let E := H + F w
  let E' := H + F (-w)
  let D := A + F b
  have hE : AbsAmple E := hopen w happ
  have hE' : AbsAmple E' := hopen (-w) fun i => by simpa only [Pi.neg_apply,abs_neg] using happ i
  have hL : AbsNef (m • L) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    refine ⟨Session1.realSmul hl.1 _,fun C => ?_⟩
    rw [Session1.degree_smul hx C hl.1]
    exact mul_nonneg (Nat.cast_nonneg _) (hl.2 C)
  have heq : D = H + E + m • L := by unfold D E; rw [herr,← hsum]; abel
  have h₁ := absAdd hx hpj hH (absNefOfAmple hx hpj hE)
  have h₂ : AbsAmple D := heq.symm ▸ absAdd hx hpj h₁ hL
  have h₃ := absNefOfAmple hx hpj h₂
  refine ⟨m,D,hm,h₂,h₃,Comparison.cartierAdd hA hcar,?_,?_,fun C => ?_⟩
  · rw [heq, add_sub_cancel_right]
    exact absNefOfAmple hx hpj h₁
  · rw [heq, add_assoc, add_sub_cancel_left]
    exact absNefOfAmple hx hpj (absAdd hx hpj hE hL)
  have heq' : D + E' = (3:ℝ) • H + (m:ℝ) • L := by
    unfold E'
    rw [heq,map_neg,Nat.cast_smul_eq_nsmul,show (3:ℝ) • H = H + H + H from by rw [show (3:ℝ) = 1+1+1 by norm_num,add_smul,add_smul,one_smul]]
    unfold E
    abel
  have hdeg := linearDegree hx C D E' 1 h₃.1 (absNefOfAmple hx hpj hE').1
  have hhr := (absNefOfAmple hx hpj hH).1
  rw [one_smul,one_mul,heq',linearDegree hx C _ _ _ (Session1.realSmul hhr _) hl.1,
      Session1.degree_smul hx C hhr] at hdeg
  linarith [BB.positiveAmple hx hE' C, BB.positiveAmple hx hH C]

-- @supports ctx:point
-- @proof ctx:outsideSection | 10004 | research
/-- On any positive dimensional irreducible subvariety through the chosen
point, a high order section gives the required slope away from a proper
closed subset. The same exceptional subset works for all larger multiples. -/
theorem slopeOffClosed (x : X.S) (hc : IsClosed ({x} : Set X.S))
    (hs : IsRegularLocalRing (X.S.presheaf.stalk x))
    (L H : Divisor X) (hl : AbsNef L) (ha : AbsAmple H)
    (hn : ∀ C : Curve X, NV.Meets C x → 0 < degree C L) (c : ℝ)
    (V : Set X.S) (hv : IsClosed V) (hi : IsIrreducible V) (hm : x ∈ V)
    (hd : 0 < topologicalKrullDim V) :
    ∃ Z : Set X.S, IsClosed Z ∧ Z ⊂ V ∧ ∀ᶠ m : ℕ in atTop,
      ∀ (C : Curve X) (r : ℕ), NV.Meets C x → Set.range C.f ⊆ V →
        ¬ Set.range C.f ⊆ Z → NV.pointOrder C x r → c*r ≤ degree C (m • L+H) := by
  obtain ⟨Y,f,hfin,hf,n,hy,hpY,hdim,hV,hlift⟩ := BB.finiteModel hpj V hv hi hd
  obtain ⟨r,b,M,hM,hL⟩ := hl.1
  choose E hE using fun i => Session1.restrictCartier_exists hx f (hM i)
  let G := ∑ i, b i • E i
  have hg : Restricts f L G := ⟨r,b,M,E,hE,hL,rfl⟩
  have hdeg := BB.forwardDegree f hf hx hy hg
  have hne : AbsNef G := ⟨⟨r,b,E,fun i => (hE i).2.1,rfl⟩,fun C => by
    rw [← hdeg C]; exact hl.2 _⟩
  by_cases ht : AbsTrivial G
  · obtain ⟨Z,hz,hzV,hZ⟩ := hlift ⊤ trivial
    refine ⟨Z,hz,hzV,Eventually.of_forall fun m C i hC hc hz _ => ?_⟩
    obtain ⟨T,rfl,_⟩ := hZ C hc hz
    have h := hn _ hC
    rw [hdeg,ht.2] at h
    exact (lt_irrefl _ h).elim
  have hh := (absNefOfAmple hx hpj ha).1
  obtain ⟨T,π,hT,hπ,s,a,B,hB,he⟩ := ha
  obtain ⟨A,hr⟩ := Session1.restrictCartier_exists hx f (hB 0).2.1
  have hA : AbsAmple A := ⟨T,f ≫ π,hT,
    ⟨IsProjectiveMorphism.comp (Resolution.finiteProjective f) hπ.1,
      by rw [Category.assoc,hπ.2,hf]⟩,
    Session1.ampleOfCartier (BB.affineAmple hx hy (hB 0).2 hr)⟩
  let J := (1/2 : ℝ) • A
  have hJ : AbsAmple J := ampleScale hA (by norm_num)
  let δ := min 1 (a 0/2)
  have hd' : 0 < δ := lt_min one_pos (half_pos (hB 0).1)
  let F := fun C : Curve Y => degree (BB.forwardCurve f hf C) H
  have hF (C : Curve Y) : δ*(4*degree C J) ≤ F C := by
    have h₁ : Restricts f (B 0) A :=
      ⟨1,fun _ => 1,fun _ => B 0,fun _ => A,fun _ => hr,by simp,by simp⟩
    let C' := BB.forwardCurve f hf C
    have hpos := BB.positiveCartier hx hT (hB 0).2 C'
    have hδ : 2*δ ≤ a 0 := by unfold δ; linarith [min_le_right (1:ℝ) (a 0/2)]
    have hrealB (i) := Session1.realCartier (hB i).2.1
    have h₀ (i) (_ : i ∈ (Finset.univ : Finset (Fin (s+1)))) :
        0 ≤ degree C' (a i • B i) := by
      rw [Session1.degree_smul hx C' (hrealB i)]
      exact mul_nonneg (hB i).1.le (BB.positiveCartier hx hT (hB i).2 C').le
    change _ ≤ degree C' H
    rw [he, Session1.degree_sum hx C' _ _ (fun i => Session1.realSmul (hrealB i) _)]
    refine le_trans ?_ (Finset.single_le_sum h₀ (Finset.mem_univ 0))
    unfold J
    rw [Session1.degree_smul hy C (Session1.realCartier hr.2.1),
      ← BB.forwardDegree f hf hx hy h₁ C,Session1.degree_smul hx C' (hrealB 0)]
    change δ*(4*((1/2:ℝ)*degree C' (B 0))) ≤ _
    linarith [mul_le_mul_of_nonneg_right hδ hpos.le]
  obtain ⟨I⟩ := intersectionExists hy hpY _ hdim
  obtain ⟨U,hU,h⟩ := BB.allBranches f hf hy hpY I G J hne hJ
    (absNefOfAmple hy hpY hJ) ht x hc (hV.ge hm) c F δ hd' (min_le_left _ _) hF
    (slopeApprox hy hpY G A hne hA hr.2.1)
  obtain ⟨Z,hZ,hZV,hz⟩ := hlift U hU
  refine ⟨Z,hZ,hZV,?_⟩
  filter_upwards [h] with m h
  intro C i _ hC hc' hi'
  obtain ⟨R,rfl,hR⟩ := hz C hC hc'
  rw [add_comm,← Nat.cast_smul_eq_nsmul ℝ,linearDegree hx _ _ _ _ hh hl.1,hdeg,add_comm]
  exact h R hR i hi'

-- @supports ctx:point
-- @proof ctx:pointInduction | 10015 | hard
/-- If each positive dimensional irreducible closed subset through the point
admits an eventual slope bound off a proper closed subset, Noetherian
induction gives the bound simultaneously on every curve through the point. -/
theorem slopeByInduction (x : X.S) (hc : IsClosed ({x} : Set X.S))
    (D : ℕ → Divisor X) (c : ℝ)
    (h : ∀ V : Set X.S, IsClosed V → IsIrreducible V → x ∈ V →
      0 < topologicalKrullDim V → ∃ Z : Set X.S, IsClosed Z ∧ Z ⊂ V ∧
        ∀ᶠ m : ℕ in atTop, ∀ (C : Curve X) (r : ℕ), NV.Meets C x →
          Set.range C.f ⊆ V → ¬ Set.range C.f ⊆ Z →
          NV.pointOrder C x r → c*r ≤ degree C (D m)) :
    ∀ᶠ m : ℕ in atTop, SlopeAt (D m) x c := by
  have hproper := isProper_of_isProjectiveMorphism X.toSpec hpj
  have : CompactSpace X.S := (quasiCompact_iff_compactSpace X.toSpec).mp inferInstance
  have : IsNoetherian X.S := ⟨⟩
  have claim (V : Closeds X.S) : ∀ᶠ m : ℕ in atTop, ∀ (C : Curve X) (r : ℕ),
      NV.Meets C x → Set.range C.f ⊆ V → NV.pointOrder C x r → c*r ≤ degree C (D m) := by
    induction V using WellFoundedLT.induction with
    | ind V ih =>
      by_cases hm : x ∈ V
      · by_cases hi : IsPreirreducible (V : Set X.S)
        · have hir : IsIrreducible (V : Set X.S) := ⟨⟨x, hm⟩, hi⟩
          by_cases hd : 0 < topologicalKrullDim V
          · obtain ⟨Z, hz, hzv, hgood⟩ := h V V.isClosed hir hm hd
            filter_upwards [ih ⟨Z, hz⟩ hzv, hgood] with m hZ hout
            intro C r hC hCV hr
            by_cases hs : Set.range C.f ⊆ Z
            · exact hZ C r hC hs hr
            · exact hout C r hC hCV hs hr
          · let : IrreducibleSpace V := isIrreducible_iff_irreducibleSpace.mp hir
            let x' : V := ⟨x, hm⟩
            have hcl : IsClosed ({x'} : Set V) := by
              convert hc.preimage (continuous_subtypeVal (p := fun z => z ∈ V)) using 1
              ext y
              exact Subtype.val_injective.eq_iff.symm
            let W : IrreducibleCloseds V := ⟨{x'}, isIrreducible_singleton, hcl⟩
            let T : IrreducibleCloseds V := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _,
              isClosed_univ⟩
            have ht : T ≤ W := Order.krullDim_nonpos_iff_forall_isMax.mp
              (le_of_not_gt hd) W (show W ≤ T from Set.subset_univ _)
            refine Eventually.of_forall fun m C r _ hs _ => ?_
            have he (y : C.T.S) : C.f y = x :=
              congrArg Subtype.val (show (⟨C.f y, hs (Set.mem_range_self y)⟩ : V) = x' from
                ht (Set.mem_univ _))
            obtain ⟨a, b, hab⟩ := C.nonconstant
            exact (hab ((he a).trans (he b).symm)).elim
        · rw [isPreirreducible_iff_isClosed_union_isClosed] at hi
          push Not at hi
          obtain ⟨A, B, ha, hb, hab, hna, hnb⟩ := hi
          let Va : Closeds X.S := ⟨V ∩ A, V.isClosed.inter ha⟩
          let Vb : Closeds X.S := ⟨V ∩ B, V.isClosed.inter hb⟩
          have hva : Va < V := ⟨Set.inter_subset_left, fun h => hna
            (Set.Subset.trans h Set.inter_subset_right)⟩
          have hvb : Vb < V := ⟨Set.inter_subset_left, fun h => hnb
            (Set.Subset.trans h Set.inter_subset_right)⟩
          filter_upwards [ih Va hva, ih Vb hvb] with m hA hB
          intro C r hC hs hr
          have hir : IsPreirreducible (Set.range C.f) := by
            simpa using PreirreducibleSpace.isPreirreducible_univ.image C.f
              C.f.continuous.continuousOn
          rcases isPreirreducible_iff_isClosed_union_isClosed.mp hir A B ha hb
            (hs.trans hab) with h | h
          · exact hA C r hC (Set.subset_inter hs h) hr
          · exact hB C r hC (Set.subset_inter hs h) hr
      · exact Eventually.of_forall fun _ _ _ hC hCV _ => (hm (hCV hC)).elim
  filter_upwards [claim ⊤] with m hm
  exact fun C r hC hr => hm C r hC (Set.subset_univ _) hr

-- @proof ctx:point | 9999 | research
/-- At a smooth closed point on no null curve, high multiples of a nef class
plus any fixed ample error dominate every prescribed point multiplicity slope. -/
theorem pointSlope (x : X.S) (hc : IsClosed ({x} : Set X.S))
    (hs : IsRegularLocalRing (X.S.presheaf.stalk x))
    (L H : Divisor X) (hl : AbsNef L) (ha : AbsAmple H)
    (hn : ∀ C : Curve X, NV.Meets C x → 0 < degree C L) (c : ℝ) :
    ∀ᶠ m : ℕ in atTop, SlopeAt (m • L+H) x c := by
  apply slopeByInduction hx hpj x hc (fun m => m • L + H) c
  exact slopeOffClosed hx hpj x hc hs L H hl ha hn c

-- @proof ctx:support | 8833 | hard
/-- A nonbig nef class has a supporting linear form vanishing on it and
strictly positive on every big real Cartier class. -/
theorem supportingForm (L : Divisor X) (hn : AbsNef L) (hb : ¬ AbsBig L) :
    ∃ l : Divisor X →ₗ[ℝ] ℝ, l L = 0 ∧ ∀ D, RCartier D → AbsBig D → 0 < l D := by
  by_cases hex : ∃ A : Divisor X, AbsAmple A
  case neg => exact ⟨0, rfl, fun D _ ⟨A, hA, _⟩ => (hex ⟨A, hA⟩).elim⟩
  obtain ⟨A, hA⟩ := hex
  obtain ⟨U, π, hU, hπ, hample⟩ := hA
  obtain ⟨c⟩ := numericalLattice π hπ hx
  let S := c.coord '' {D | RCartier D ∧ AbsBig D}
  have hscale (D : Divisor X) (h : AbsBig D) {t : ℝ} (ht : 0 < t) : AbsBig (t • D) := by
    obtain ⟨H, hh, hle⟩ := h
    refine ⟨_, ampleScale hh ht, fun P => ?_⟩
    simp only [Finsupp.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hle P) ht.le
  have hadd (D E : Divisor X) (hd : AbsBig D) (he : AbsBig E) : AbsBig (D+E) := by
    obtain ⟨H, hh, hd⟩ := hd
    obtain ⟨G, hg, he⟩ := he
    exact ⟨_, absAdd hx hpj hh (absNefOfAmple hx hpj hg), add_le_add hd he⟩
  have hconv : Convex ℝ S := by
    rintro x ⟨D, ⟨hd, hd'⟩, rfl⟩ y ⟨E, ⟨he, he'⟩, rfl⟩ a b ha hb hab
    rcases ha.eq_or_lt with h | ha
    · subst a
      simp only [zero_add] at hab
      simpa [hab] using (show c.coord E ∈ S from ⟨E, ⟨he, he'⟩, rfl⟩)
    rcases hb.eq_or_lt with h | hb'
    · subst b
      simp only [add_zero] at hab
      simpa [hab] using (show c.coord D ∈ S from ⟨D, ⟨hd, hd'⟩, rfl⟩)
    exact ⟨_, ⟨Session1.realAdd (Session1.realSmul hd a) (Session1.realSmul he b),
      hadd _ _ (hscale _ hd' ha) (hscale _ he' hb')⟩, by simp⟩
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨D, ⟨hd, H, hH, hle⟩, rfl⟩
    obtain ⟨ε, hε, hpert⟩ := perturbFamily hx hpj c.basis c.cartier Finset.univ H hH
    have hball : ∀ᶠ y in nhds (c.coord D), ∀ i, |y i - c.coord D i| < ε := by
      refine eventually_all.2 fun i => ?_
      exact ((continuous_apply i).sub continuous_const).abs.continuousAt.eventually
        (gt_mem_nhds (by simpa))
    filter_upwards [hball] with y hy
    let E := fun i => (y i - c.coord D i) • c.basis i
    have he : RCartier (∑ i, E i) := Session1.realSum _ _ fun i =>
      Session1.realSmul (Session1.realCartier (c.cartier i)) _
    refine ⟨_, ⟨Session1.realAdd hd he, _, hpert _ hy, add_le_add_left hle _⟩, ?_⟩
    ext j
    simp [E, map_sum, Finset.sum_apply, c.independent]
  have hout : c.coord L ∉ S := by
    rintro ⟨D, ⟨hd, H, ⟨T, ρ, hT, hρ, hH⟩, hle⟩, he⟩
    have heq := (c.detects D L hd hn.1).mpr he
    have hnum : NumEq ρ D L := ⟨heq.1, fun C _ =>
      heq.2 C (fun _ _ => U.toSpec.homeomorph.injective (Subsingleton.elim _ _))⟩
    obtain ⟨E, ha, hle⟩ := bigOfNumerical ρ hρ hx D L hnum ⟨H, hH, hle⟩
    exact hb ⟨E, ⟨T, ρ, hT, hρ, ha⟩, hle⟩
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hconv hopen hout
  let l := f.toLinearMap.comp c.coord
  have hsep (D : Divisor X) (hd : RCartier D) (hb : AbsBig D) : l L < l D :=
    hf _ ⟨D, ⟨hd, hb⟩, rfl⟩
  have hpos (D : Divisor X) (ha : AbsAmple D) : l L < l D :=
    hsep _ (absNefOfAmple hx hpj ha).1 ⟨D, ha, le_rfl⟩
  have ha' : AbsAmple A := ⟨U, π, hU, hπ, by assumption⟩
  have hpositive : 0 < l A := by
    have h := hpos _ (absAdd hx hpj ha' hn)
    rw [map_add] at h
    linarith
  have hz : l L = 0 := by
    rcases lt_trichotomy (l L) 0 with h | h | h
    · have hdouble : AbsNef (L+L) := by
        refine ⟨Session1.realAdd hn.1 hn.1, fun C => ?_⟩
        simpa using (show 0 ≤ degree C (L + (1 : ℝ) • L) by
          rw [linearDegree hx C L L 1 hn.1 hn.1, one_mul]
          exact add_nonneg (hn.2 C) (hn.2 C))
      have ht := div_pos (neg_pos.mpr h) hpositive
      have hh := hpos _ (absAdd hx hpj (ampleScale ha' ht) hdouble)
      rw [map_add, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hpositive.ne'] at hh
      linarith
    · exact h
    · have hh := hpos _ (ampleScale ha' (div_pos h hpositive))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpositive.ne'] at hh
      exact (lt_irrefl _ hh).elim
  exact ⟨l, hz, fun D hd hD => hz.symm.trans_lt (hsep D hd hD)⟩

-- @proof ctx:jetsBig | 8833 | hard
/-- A Cartier system separating all first jets at one smooth closed point
defines a generically finite rational map and is big. -/
theorem bigFromJets (C : Divisor X) (hc : Cartier C) (x : X.S)
    (hs : IsRegularLocalRing (X.S.presheaf.stalk x)) (hcl : IsClosed ({x} : Set X.S))
    (hj : SeparatesJets C x 2) : AbsBig C := by
  obtain ⟨f,_,h⟩ := hj
  exact BB.bigOfJets hx hpj C x f h

variable {p n : ℕ} [ch : CharP k p] (hp : p.Prime) (hd : topologicalKrullDim X.S = n)
    (hpos : 0 < n)
include ch hp hd hpos

omit alg hx hpj ch hp hd hpos in
-- @supports ctx:highJets
-- @proof ctx:residueTwist | 8833 | standard
/-- In each positive residue class modulo a denominator of the boundary,
the rounded trace source differs from its first term by the corresponding
multiple of the ample difference. -/
theorem traceResidue (K B C : Divisor X) (h u m : ℕ) (hu : 0 < u)
    (hb : IntegralDiv (h • B)) :
    TraceSource K B C (u+m*h) = TraceSource K B C u + (m*h) • (C-(K+B)) := by
  have he : (u + m*h - 1) = (u - 1) + m*h := by omega
  have hround : RoundedUp ((u+m*h-1) • B) =
      RoundedUp ((u-1) • B) + (m*h) • B := by
    rw [he, add_smul, mul_smul]
    ext P
    obtain ⟨z, hz⟩ := hb P
    simp only [RoundedUp, Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.smul_apply,
      hz, nsmul_eq_mul]
    have hcast : (m : ℝ) * (z : ℝ) = ((m * z : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast, Int.ceil_add_intCast, Int.cast_add]
  unfold TraceSource
  rw [hround, he, add_smul, add_smul, smul_sub, smul_add]
  abel

-- @supports ctx:highJets
-- @proof ctx:fixedTwist | 8833 | research
/-- For a fixed integral Weil twist and an ample Cartier direction of
point slope above a prescribed positive rational number, high twists
separate all jets below that rational slope, with any fixed offset. -/
theorem fixedTwistJets (D H : Divisor X) (hd' : IntegralDiv D)
    (ha : AbsAmple H) (hh : Cartier H)
    (x : X.S) (hs : IsRegularLocalRing (X.S.presheaf.stalk x))
    (hc : IsClosed ({x} : Set X.S)) (r : ℚ) (hr : 0 < r)
    (c : ℝ) (hlt : (r : ℝ) < c) (hb : SlopeAt H x c) (a : ℕ) :
    ∀ᶠ m : ℕ in atTop, SeparatesJets (D + m • H) x (⌊(m : ℚ)*r⌋₊ + a) := by
  have hη : genericPoint X.S ≠ x := by
    intro he
    have h (y : X.S) : y = x := (genericPoint_specializes y).mem_closed hc he
    have : Subsingleton X.S := ⟨fun y z => (h y).trans (h z).symm⟩
    rw [topologicalKrullDim,Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints,
      Order.krullDim_eq_zero] at hd
    exact (Nat.cast_ne_zero.mpr hpos.ne') hd.symm
  obtain ⟨f,hf⟩ := BB.equationAtRegular hx hs D hd'
  obtain ⟨Y,u,E,hy,hE,hE0,hrel,hframe⟩ := BB.pointModel x hc hη
  obtain ⟨F,hF,hpull⟩ := Resolution.pull_cartier u hx H hh
  obtain ⟨N,d,hN,hNd,hfree⟩ := BB.freeBySlope u hx hy ha hh hF hpull hc hE hframe hrel
    r hr c hlt hb
  exact BB.jetsOfFree hx hpj ha hh hf hc r hr u hy hpull hE0 hframe N d hN hNd hfree a

-- @proof ctx:highJets | 8833 | research
/-- If the ample difference has point slope greater than n plus one, the
rounded Frobenius trace source eventually separates jets through order
n times q minus n plus q. Clear denominators by splitting q into residue classes. -/
theorem highTraceJets (K B C : Divisor X) (hk : IsCanonical K) (hb : 0 ≤ B)
    (hr : RationalDiv B) (hq : QCartier (K+B)) (hc : Cartier C)
    (x : X.S) (hs : IsRegularLocalRing (X.S.presheaf.stalk x))
    (hcl : IsClosed ({x} : Set X.S)) (hxB : x ∉ support B)
    (ha : AbsAmple (C-(K+B))) (c : ℝ) (hgt : n+1 < c)
    (hslope : SlopeAt (C-(K+B)) x c) :
    ∀ᶠ e : ℕ in atTop, SeparatesJets (TraceSource K B C (p^e)) x (n*(p^e-1)+p^e+1) := by
  obtain ⟨h, hh, hKB⟩ := hq
  have hK : IntegralDiv K := by
    obtain ⟨_, _, _, _, hp⟩ := hk
    exact fun E => (hp E).imp fun _ h => h.1
  have hB : IntegralDiv (h • B) := by
    intro E
    obtain ⟨a, ha⟩ := Comparison.integralOfCartier hKB E
    obtain ⟨b, hb⟩ := hK E
    refine ⟨a - h*b, ?_⟩
    rw [smul_add, Finsupp.add_apply, Finsupp.smul_apply, hb, nsmul_eq_mul] at ha
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    linarith
  have hint (u : ℕ) : IntegralDiv (TraceSource K B C u) := by
    intro E
    obtain ⟨a, ha⟩ := Comparison.integralOfCartier hc E
    obtain ⟨b, hb⟩ := hK E
    refine ⟨u * a - ((u-1 : ℕ) : ℤ)*b - ⌈((u-1) • B) E⌉, ?_⟩
    simp only [TraceSource, RoundedUp, Finsupp.sub_apply, Finsupp.mapRange_apply,
      Finsupp.smul_apply, ha, hb, nsmul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  have hcar : Cartier (h • (C-(K+B))) := by
    rw [smul_sub]
    simpa only [sub_eq_add_neg, neg_smul, one_smul] using Comparison.cartierAdd (Comparison.cartierNat hc h)
      (Comparison.cartierInt hKB (-1))
  have hR : RCartier (C-(K+B)) := by
    obtain ⟨_, _, _, _, hA⟩ := ha
    exact Session1.ampleReal hA
  have hpos' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hamp : AbsAmple (h • (C-(K+B))) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact ampleScale ha hpos'
  have hs' : SlopeAt (h • (C-(K+B))) x (h*c) := by
    intro D m hD hm
    rw [← Nat.cast_smul_eq_nsmul ℝ, Session1.degree_smul hx D hR, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hslope D m hD hm) hpos'.le
  have hj (j : Fin h) : ∀ᶠ m : ℕ in atTop, SeparatesJets
      (TraceSource K B C (j.val+1+m*h)) x (n*(j.val+m*h)+(j.val+1+m*h)+1) := by
    have hlt : (((h*(n+1) : ℕ) : ℚ) : ℝ) < (h : ℝ)*c := by
      push_cast
      exact mul_lt_mul_of_pos_left hgt hpos'
    filter_upwards [fixedTwistJets hx hpj hp hd hpos _ _ (hint (j.val+1)) hamp hcar x hs hcl
      _ (by exact_mod_cast Nat.mul_pos hh (Nat.succ_pos n)) _ hlt hs' (n*j.val+j.val+2)]
      with m hm
    rw [traceResidue _ _ _ _ _ _ (Nat.succ_pos _) hB, mul_smul]
    rw [← Nat.cast_mul, Nat.floor_natCast] at hm
    convert hm using 1
    ring
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_all.2 hj)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).eventually
    (eventually_ge_atTop (h*M+1))] with e he
  let m := (p^e-1)/h
  let j : Fin h := ⟨(p^e-1)%h, Nat.mod_lt _ hh⟩
  have hm : M ≤ m := (Nat.le_div_iff_mul_le hh).2 (by rw [mul_comm]; omega)
  have heq : j.val+m*h = p^e-1 := by
    rw [mul_comm]
    exact Nat.mod_add_div _ _
  have hpow := pow_pos hp.pos e
  have heq' : j.val+1+m*h = p^e := by omega
  simpa only [heq, heq'] using hM m hm j

omit alg hx hpj ch hp hd hpos in
-- @supports ctx:firstJets
-- @proof ctx:traceOrder | 8833 | hard
/-- In a local ring with n generators of the maximal ideal, a Frobenius
linear map sends every term beyond order n(q−1)+q into the square of
the maximal ideal. -/
theorem traceOrder {R : Type u} [CommRing R] [IsLocalRing R]
    (q : ℕ) (hq : 0 < q) (t : Fin n → R)
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal R)
    (T : R →+ R) (hT : ∀ a z, T (a^q*z) = a*T z)
    (z : R) (hz : z ∈ IsLocalRing.maximalIdeal R ^ (n*(q-1)+q+1)) :
    T z ∈ IsLocalRing.maximalIdeal R ^ 2 := by
  let I := IsLocalRing.maximalIdeal R
  have step (s : ℕ) (hs : n*(q-1) < s) (J : Ideal R)
      (hJ : ∀ w ∈ I ^ (s-q), T w ∈ J) :
      ∀ w ∈ I ^ s, T w ∈ I * J := by
    intro w hw
    have hspan : I ^ s = Ideal.span (∏ _ : Fin s, Set.range t) := by
      rw [← Ideal.prod_span]
      simp [ht, I]
    rw [hspan] at hw
    suffices ∀ a : R, T (a * w) ∈ I * J by simpa using this 1
    induction hw using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy =>
      intro a
      rw [mul_add, map_add]
      exact add_mem (hx a) (hy a)
    | smul r x _ ih =>
      intro a
      simpa only [smul_eq_mul, mul_assoc] using ih (a*r)
    | mem x hx =>
      intro a
      obtain ⟨g, hg, rfl⟩ := (Set.mem_fintype_prod _ _).mp hx
      choose j hj using hg
      obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card j
        (n := q-1) (by simpa using hs)
      obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq
        (show q ≤ _ from Nat.le_of_pred_lt hi)
      have hprod : ∏ l ∈ S, g l = t i ^ q := by
        rw [Finset.prod_congr (s₂ := S) (g := fun _ => t i) rfl
          (fun l hl => by rw [← hj l, (Finset.mem_filter.mp (hS hl)).2])]
        rw [Finset.prod_const, hcard]
      have hmem : ∏ l ∈ Finset.univ \ S, g l ∈ I ^ (s-q) := by
        have h := Ideal.prod_mem_prod (s := Finset.univ \ S) (I := fun _ => I)
          (x := g) (fun l _ => by
            rw [← hj l]
            unfold I
            rw [← ht]
            exact Ideal.subset_span (Set.mem_range_self _))
        simpa [Finset.card_sdiff_of_subset (Finset.subset_univ S), hcard] using h
      rw [← Finset.prod_sdiff (Finset.subset_univ S), hprod, ← mul_assoc, mul_comm _ (t i ^ q), hT]
      refine Ideal.mul_mem_mul ?_ (hJ _ (Ideal.mul_mem_left _ _ hmem))
      unfold I
      rw [← ht]
      exact Ideal.subset_span (Set.mem_range_self _)
  rw [sq]
  refine step _ (by omega) I ?_ z hz
  rw [show n*(q-1)+q+1-q = n*(q-1)+1 by omega]
  have h := step (n*(q-1)+1) (by omega) ⊤ (fun _ _ => Submodule.mem_top)
  simpa using h

-- @supports ctx:firstJets
-- @proof ctx:traceFrames | 8833 | research
/-- At a smooth point off the boundary choose local frames for the trace
source and target. The local Frobenius trace takes some element to one
and sends the germ of each global source section to a global target germ. -/
theorem traceFrames (K B C : Divisor X) (hk : IsCanonical K)
    (hb : 0 ≤ B) (hc : Cartier C) (x : X.S)
    (hs : IsRegularLocalRing (X.S.presheaf.stalk x))
    (hcl : IsClosed ({x} : Set X.S)) (hxB : x ∉ support B) (e : ℕ) :
    let R := X.S.presheaf.stalk x
    let ι := algebraMap R X.S.functionField
    ∀ f, LocalEquation (TraceSource K B C (p^e)) x f →
      ∃ (g : X.F) (T : R →+ R), LocalEquation C x g ∧
        (∀ a z, T (a^(p^e)*z) = a*T z) ∧ (∃ v, T v = 1) ∧
        ∀ s, IsSection (TraceSource K B C (p^e)) ⊤ 1 s → ∀ a, ι a = f*s →
          ∃ u, IsSection C ⊤ 1 u ∧ ι (T a) = g*u := by
  have := isProper_of_isProjectiveMorphism X.toSpec hpj
  rcases Nat.eq_zero_or_pos e with rfl | he
  · have h : TraceSource K B C (p^0) = C := by
      ext P
      simp [TraceSource,RoundedUp]
    rw [h,pow_zero]
    dsimp only
    intro f hf
    exact ⟨f,AddMonoidHom.id _,hf,by simp,⟨1,rfl⟩,fun s h a ha => ⟨s,h,ha⟩⟩
  obtain ⟨m,hdim,ω,hω,hK⟩ := hk
  let F : Comparison.Frame X m := ⟨hdim,ω,hω,K,hK⟩
  apply BB.traceLocal hx hp F C _ hc x hs hcl e he
  · intro P
    simp only [TraceSource,F,Finsupp.sub_apply,RoundedUp,Finsupp.mapRange_apply,
      Finsupp.smul_apply,nsmul_eq_mul]
    exact sub_le_self _ (by exact_mod_cast Int.ceil_nonneg (mul_nonneg
      (Nat.cast_nonneg (p^e-1)) (hb P)))
  intro P hP
  have h : B P = 0 := by
    by_contra hn
    exact hxB (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hn,
      specializes_iff_mem_closure.mp hP⟩)
  simp [TraceSource,F,RoundedUp,Finsupp.smul_apply,h,nsmul_eq_mul]

-- @proof ctx:firstJets | 8833 | research
/-- At a smooth point off the boundary, Frobenius trace sends the stated
order of jets of the rounded source onto the first jets of the Cartier system. -/
theorem lowerTraceJets (K B C : Divisor X) (hk : IsCanonical K)
    (hb : 0 ≤ B) (hc : Cartier C) (x : X.S)
    (hs : IsRegularLocalRing (X.S.presheaf.stalk x))
    (hcl : IsClosed ({x} : Set X.S)) (hxB : x ∉ support B) (e : ℕ)
    (hj : SeparatesJets (TraceSource K B C (p^e)) x (n*(p^e-1)+p^e+1)) :
    SeparatesJets C x 2 := by
  let R := X.S.presheaf.stalk x
  let I := IsLocalRing.maximalIdeal R
  obtain ⟨S, hcard, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank I.fg_of_isNoetherianRing
  have hdim : (S.card : WithBot ℕ∞) ≤ n := by
    rw [hcard, IsRegularLocalRing.spanFinrank_maximalIdeal, ringKrullDim_stalk_eq_coheight,
      ← hd, topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
    exact Order.coheight_le_krullDim x
  have hle : S.card ≤ n := by exact_mod_cast hdim
  let t : Fin S.card → R := fun i => (S.equivFin.symm i).val
  have ht : Ideal.span (Set.range t) = I := by
    have he : Set.range t = (S : Set R) := by
      ext a
      constructor
      · rintro ⟨i, rfl⟩
        exact (S.equivFin.symm i).property
      · intro ha
        exact ⟨S.equivFin ⟨a, ha⟩, by simp [t]⟩
    rw [he]
    exact hspan
  obtain ⟨f, hf, hjet⟩ := hj
  obtain ⟨g, T, hg, hT, ⟨v, hv⟩, hmap⟩ :=
    traceFrames hx hpj hp hd hpos K B C hk hb hc x hs hcl hxB e f hf
  refine ⟨g, hg, fun z => ?_⟩
  obtain ⟨s, a, hs', ha, hz⟩ := hjet (z^(p^e)*v)
  obtain ⟨u, hu, hw⟩ := hmap s hs' a ha
  refine ⟨u, T a, hu, hw, ?_⟩
  have hpow := Nat.mul_le_mul_right (p^e-1) hle
  have hm := traceOrder (p^e) (pow_pos hp.pos e) t ht T hT (a-z^(p^e)*v)
    (Ideal.pow_le_pow_right (by omega) hz)
  rwa [map_sub, hT, hv, mul_one] at hm

variable (K B A : Divisor X) (hk : IsCanonical K) (hb : 0 ≤ B) (hr : RationalDiv B)
  (hq : QCartier (K+B)) (ha : AbsAmple A) (hn : AbsNef (K+B+A)) (hnb : ¬ AbsBig (K+B+A))
include hk hb hr hq ha hn hnb

-- @supports CTX5.3:big
-- @proof ctx:signedCartier | 8833 | hard
/-- For every lower bound on the multiplier, signed recurrence provides a
Cartier approximation outside the big cone. Adding half the ample summand
to its approximation error gives an ample divisor. -/
theorem signedCartier (N : ℕ) :
    ∃ (m : ℕ) (C : Divisor X), N < m ∧ Cartier C ∧ ¬ AbsBig C ∧
      AbsAmple (C - m • (K+B+A) + (1/2 : ℝ) • A) := by
  obtain ⟨l, hl, hbig⟩ := supportingForm hx hpj _ hn hnb
  obtain ⟨r, v, M, hc, hv⟩ := hn.1
  let F : (Fin r → ℝ) →ₗ[ℝ] Divisor X :=
    { toFun := fun t => ∑ i, t i • M i
      map_add' := by intro a b; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro a b; simp [Finset.smul_sum, mul_smul] }
  have hv' : K+B+A = F v := hv
  obtain ⟨ε, he, hopen⟩ := perturbFamily hx hpj M hc Finset.univ _
    (ampleScale ha (show (0 : ℝ) < 1/2 by norm_num))
  obtain ⟨m, a, hm, happ, hsign⟩ := signedRecurrence r v (l.comp F) ε he N
  let b := fun i => (a i : ℝ)
  have hcar : Cartier (F b) := Comparison.cartierSum _ _ fun i => by
    simpa [b, Int.cast_smul_eq_zsmul] using Comparison.cartierInt (hc i) (a i)
  have herr : F (fun i => (a i : ℝ) - m * v i) = F b - m • (K+B+A) := by
    rw [hv', ← map_nsmul, ← map_sub]
    congr 1
    ext i
    simp [b, nsmul_eq_mul]
  refine ⟨m, F b, hm, hcar, ?_, ?_⟩
  · rw [LinearMap.comp_apply, herr, map_sub, map_nsmul, hl, smul_zero, sub_zero] at hsign
    exact fun h => not_lt_of_ge hsign (hbig _ (Session1.realCartier hcar) h)
  · rw [← herr, add_comm]
    exact hopen _ happ

-- @supports CTX5.3:big
-- @proof ctx:transferSlope | 8833 | hard
/-- If no null curve passes through the point, a sufficiently late signed
Cartier approximation remains nonbig but has ample adjoint difference
with point slope above n+1. -/
theorem transferSlope (x : X.S) (hs : IsRegularLocalRing (X.S.presheaf.stalk x))
    (hc : IsClosed ({x} : Set X.S))
    (hnn : ∀ C : Curve X, NV.Meets C x → 0 < degree C (K+B+A)) :
    ∃ C : Divisor X, Cartier C ∧ ¬ AbsBig C ∧ AbsAmple (C-(K+B)) ∧
      SlopeAt (C-(K+B)) x ((n : ℝ)+2) := by
  let L := K+B+A
  let H := (1/2 : ℝ) • A
  have hH : AbsAmple H := ampleScale ha (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (pointSlope hx hpj x hc hs L H hn hH hnn ((n : ℝ)+2))
  obtain ⟨m, C, hm, hC, hnbig, hE⟩ :=
    signedCartier hx hpj hp hd hpos K B A hk hb hr hq ha hn hnb N
  let E := C - m • L + H
  have hEn := absNefOfAmple hx hpj (show AbsAmple E from hE)
  have hL : AbsNef ((m-1) • L) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    refine ⟨Session1.realSmul hn.1 _, fun D => ?_⟩
    rw [Session1.degree_smul hx D hn.1]
    exact mul_nonneg (Nat.cast_nonneg _) (hn.2 D)
  have hA : AbsAmple ((m-1) • L + H) := by rw [add_comm]; exact absAdd hx hpj hH hL
  have heq : C-(K+B) = (m-1) • L + H + E := by
    have hsum : H + H = A := by unfold H; rw [← add_smul]; norm_num
    have hm' : m • L = (m-1) • L + L := by
      rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
    unfold E
    rw [hm']
    nth_rw 1 [show K+B = L-A by simp [L]]
    rw [← hsum]
    abel
  refine ⟨C, hC, hnbig, ?_⟩
  rw [heq]
  refine ⟨absAdd hx hpj hA hEn, fun D r hD hr' => ?_⟩
  have ha' := (absNefOfAmple hx hpj hA).1
  have he := linearDegree hx D _ _ 1 ha' hEn.1
  rw [one_smul, one_mul] at he
  rw [he]
  exact (hN _ (show N ≤ m-1 by omega) D r hD hr').trans (le_add_of_nonneg_right (hEn.2 D))

-- @proof CTX5.3:big | 8833 | research
/-- Through any smooth closed point off the support of a rational effective
divisor there is a null curve for the nef nonbig sum of the rational Cartier
adjoint and an ample real divisor. -/
theorem nullThroughPoint (x : X.S) (hs : IsRegularLocalRing (X.S.presheaf.stalk x))
    (hc : IsClosed ({x} : Set X.S)) (hoff : x ∉ support B) :
    ∃ C : Curve X, NV.Meets C x ∧ degree C (K+B+A) = 0 := by
  by_contra h
  have hnn (C : Curve X) (hC : NV.Meets C x) : 0 < degree C (K+B+A) :=
    lt_of_le_of_ne (hn.2 C) fun he => h ⟨C, hC, he.symm⟩
  obtain ⟨C, hC, hnon, ham, hslope⟩ :=
    transferSlope hx hpj hp hd hpos K B A hk hb hr hq ha hn hnb x hs hc hnn
  obtain ⟨e, he⟩ := (highTraceJets hx hpj hp hd hpos K B C hk hb hr hq hC x hs hc hoff
    ham _ (by linarith : (n : ℝ) + 1 < n + 2) hslope).exists
  exact hnon (bigFromJets hx hpj C hC x hs hc
    (lowerTraceJets hx hpj hp hd hpos K B C hk hb hC x hs hc hoff e he))

-- @proof ctx:choose | 8833 | hard
/-- Over an uncountable field choose a complete null curve in the smooth locus
whose anticanonical degree is at least its positive ample degree. -/
theorem chooseCurve [Uncountable k] :
    ∃ (C : Curve X) (d : ℝ), BB.CanonicalDegree C K (-d) ∧
      degree C (K+B+A) = 0 ∧ 0 < degree C A ∧ degree C A ≤ d := by
  have := isProper_of_isProjectiveMorphism X.toSpec hpj
  have hreg := (Scheme.isJ2_of_locallyOfFiniteType_over_field k X.toSpec).isOpen_regularLocus (𝟙 X.S)
  have generic (D : Divisor X) : genericPoint X.S ∉ support D := by
    intro h
    obtain ⟨Q,_,hQ⟩ := Set.mem_iUnion₂.mp h
    have he : Q.val = genericPoint X.S :=
      ((specializes_iff_mem_closure.mpr hQ).antisymm (genericPoint_specializes _)).eq
    have hq := Q.property
    rw [he,show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at hq
    exact zero_ne_one hq
  have closed (D : Divisor X) : IsClosed (support D) :=
    isClosed_biUnion_finset fun _ _ => isClosed_closure
  have hdom : NR.DominatedByNull (K+B+A) := by
    intro Z hZ
    let O : X.S.Opens := ⟨AlgebraicGeometry.regularLocus X.S ∩ (support B)ᶜ,
      hreg.inter (closed B).isOpen_compl⟩
    have hη : genericPoint X.S ∈ O := ⟨show IsRegularLocalRing X.S.functionField from
      inferInstance,generic B⟩
    obtain ⟨x,hxO,hcl,havoid⟩ := NR.avoidClosed Z hZ O ⟨_,hη⟩
    obtain ⟨C,hm,hz⟩ := nullThroughPoint hx hpj hp hd hpos K B A hk hb hr hq ha hn hnb
      x hxO.1 hcl hxO.2
    exact ⟨x,C,hcl,havoid,hm,hz⟩
  let W := support K ∪ support B
  have hw : IsClosed W := (closed K).union (closed B)
  have hne : W ≠ Set.univ := by
    intro he
    have h : genericPoint X.S ∈ W := he.ge trivial
    exact h.elim (generic K) (generic B)
  obtain ⟨C,hz,havoid,hs⟩ := NR.smoothNullCurve hx hpj (K+B+A) hn hdom W hw hne
  have hη : C.f (genericPoint C.T.S) ∉ W := by
    intro h
    exact havoid (Set.range_subset_iff.mpr fun y =>
      ((genericPoint_specializes y).map C.f.continuous).mem_closed hw h)
  have hA := (absNefOfAmple hx hpj ha).1
  have hkb : RCartier (K+B) := by simpa using Session1.realSub hn.1 hA
  obtain ⟨d,hkd,hle⟩ := BB.canonicalEstimate hx C hk hb hq hkb hs
    (fun h => hη (Or.inl h)) (fun h => hη (Or.inr h))
  have hdeg := linearDegree hx C (K+B) A 1 hkb hA
  rw [one_smul,one_mul,hz] at hdeg
  exact ⟨C,d,hkd,hz,BB.positiveAmple hx ha C,by linarith⟩

-- @supports CTX5.3
-- @proof ctx:uncountable | 8833 | hard
/-- Over an uncountable field the smooth-locus null curve and quantitative
bend and break give the required rational curve in the original variety. -/
theorem uncountableShortCurve [Uncountable k] :
    ∃ R : Curve X, R.Rational ∧ degree R (K+B+A) = 0 ∧
      0 < degree R A ∧ degree R A ≤ 2*n := by
  obtain ⟨C, d, hkd, hzero, _, hle⟩ :=
    chooseCurve hx hpj hp hd hpos K B A hk hb hr hq ha hn hnb
  exact BB.rationalNull hx hpj hp n hd C K (K+B+A) A d hkd ha hn hzero hle

/-- Pullback by a dominant extension of constants using the local equations
of the real Cartier summands. -/
def ExtendedClass {Ω : Type u} [Field Ω] {Y : Variety Ω} (f : Y.S ⟶ X.S)
    (i : X.F →+* Y.F) (D : Divisor X) (G : Divisor Y) : Prop :=
  ∃ (r : ℕ) (M : Fin r → Divisor X) (a : Fin r → ℝ), (∀ j, Cartier (M j)) ∧
    D = ∑ j, a j • M j ∧ ∀ Q : Prime Y, ∃ z : Fin r → X.F,
      (∀ j, LocalEquation (M j) (f Q.val) (z j)) ∧
      G Q = ∑ j, a j * (ord Q (i (z j)) : ℝ)

section
open BB.Line Session1
variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {Y : Variety Ω} {T : Variety k}

omit alg hx hpj ch hp hd hpos hk hb hr hq ha hn hnb in
private theorem matchSum (hy : IsNormal Y.S) {f : Y.S ⟶ X.S} {i : X.F →+* Y.F}
    (R : Curve Y) (q : T.S ⟶ X.S) {L : Divisor X} {D : Divisor Y}
    {r : ℕ} {M : Fin r → Divisor X} (a : Fin r → ℝ)
    (he : L = ∑ j, a j • M j)
    (hd : ∀ Q : Prime Y, ∃ z : Fin r → X.F,
      (∀ j, LocalEquation (M j) (f Q.val) (z j)) ∧
      D Q = ∑ j, a j * (ord Q (i (z j)) : ℝ))
    (hm : ∀ j, MatchesDegree f i R q (M j)) :
    ∃ F : Divisor T, Restricts q L F ∧ degree R D = total T F ∧
      ((∀ x y, q x = q y) → F = 0) := by
  choose B E F hB hE hF heq hc using hm
  have hd' : D = ∑ j, a j • B j := by
    ext Q
    obtain ⟨z,hz,hz'⟩ := hd Q
    rw [hz',Finset.sum_apply']
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨V,hv,_,h⟩ := hB j Q.val _ (hz j)
    rw [Finsupp.smul_apply,smul_eq_mul,h Q hv]
  have hD : RCartier D := ⟨r,a,B,fun j => (hE j).1,hd'⟩
  have hdeg : degree R D = total R.T (∑ j, a j • E j) :=
    (degreeRestriction R _ hD hy).2 _ ⟨r,a,B,E,hE,hd',rfl⟩
  refine ⟨_,⟨r,a,M,F,hF,he,rfl⟩,?_,fun h => ?_⟩
  · rw [hdeg,map_sum,map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,map_smul,heq j]
  exact Finset.sum_eq_zero fun j _ => by rw [hc j h,smul_zero]

omit hpj ch hp hd hpos hk hb hr hq ha hn hnb in
/-- Specialization with a common ground-field point on the base, preserving
the degrees of two real Cartier classes. -/
theorem specializeRational [Algebra k Ω] {U : Variety k}
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π)
    (Y : Variety Ω) (hy : IsNormal Y.S) (f : Y.S ⟶ X.S)
    (hf : f ≫ X.toSpec = Y.toSpec ≫ Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
    (i : X.F →+* Y.F) (hi : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
      Spec.map (CommRingCat.ofHom i) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (L H : Divisor X) (D G : Divisor Y)
    (hl : ExtendedClass f i L D) (hh : ExtendedClass f i H G)
    (R : Curve Y) (hrat : R.Rational) (hv : ∀ x y, π (f (R.f x)) = π (f (R.f y)))
    (hpos' : 0 < degree R G) :
    ∃ C : Curve X, C.Rational ∧ C.Vertical π ∧
      degree C L = degree R D ∧ degree C H = degree R G := by
  obtain ⟨n,M,a,hM,hL,hD⟩ := hl
  obtain ⟨m,N,b,hN,hH,hG⟩ := hh
  obtain ⟨T,t,ht,hp,hd,ht'⟩ := rationalModel k
  let A : Fin n ⊕ Fin m → Divisor X := Sum.elim M N
  have hA : ∀ j, Cartier (A j) := by rintro (j|j);exact hM j;exact hN j
  obtain ⟨q,hq,hv',hmatch⟩ := specializeFamily hx hy hi hf R hrat π hπ hv ht hp hd ht' hA
  obtain ⟨F,hF,hg,hc⟩ := matchSum hy (M := N) R q b hH hG (fun j => hmatch (.inr j))
  obtain ⟨E,hE,hd',_⟩ := matchSum hy (M := M) R q a hL hD (fun j => hmatch (.inl j))
  have hnc : ∃ x y, q x ≠ q y := by
    by_contra! hc'
    rw [hg,hc hc',map_zero] at hpos'
    exact lt_irrefl _ hpos'
  let C : Curve X := ⟨T,ht,hd,hp,q,hq,hnc⟩
  refine ⟨C,⟨t,ht'⟩,hv',?_,?_⟩
  · exact ((degreeRestriction C L ⟨n,a,M,hM,hL⟩ hx).2 E hE).trans hd'.symm
  exact ((degreeRestriction C H ⟨m,b,N,hN,hH⟩ hx).2 F hF).trans hg.symm
end


omit ch hp hd hpos hk hb hr hq ha hn hnb in
-- @supports CTX5.3
-- @proof ctx:descendLine | 8833 | hard
/-- A rational curve over an algebraically closed extension specializes
to a rational curve over the original field preserving both prescribed
degrees. Positive polarization degree keeps the specialized map nonconstant. -/
theorem descendLine {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (Y : Variety Ω) (f : Y.S ⟶ X.S)
    (hf : IsPullback f Y.toSpec X.toSpec
      (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
    (i : X.F →+* Y.F) (hi : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
      Spec.map (CommRingCat.ofHom i) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (L H : Divisor X) (D G : Divisor Y)
    (hl : ExtendedClass f i L D) (hh : ExtendedClass f i H G)
    (R : Curve Y) (hrat : R.Rational) (hpos' : 0 < degree R G) :
    ∃ C : Curve X, C.Rational ∧ degree C L = degree R D ∧ degree C H = degree R G := by
  let U : Variety k :=
    { S := Spec (.of k)
      toSpec := 𝟙 _
      quasiProjective := IsHProjective.isHQuasiProjective
        ⟨0,(projectiveSpaceOver.zeroIsoBase _).inv,inferInstance,
          projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩ }
  have hπ : ProjectiveOver (X := X) (U := U) X.toSpec := ⟨hpj,Category.comp_id _⟩
  have hy := BB.Line.normalExtension hx f hf
  obtain ⟨C,hC,_,hd,hg⟩ := specializeRational (U := U) hx X.toSpec hπ Y hy f hf.w i hi
    L H D G hl hh R hrat (fun _ _ => Subsingleton.elim _ _) hpos'
  exact ⟨C,hC,hd,hg⟩

omit alg hx hpj ch hp hd hpos hk hb hr hq ha hn hnb in
private theorem pulledClass {Ω : Type u} [Field Ω] [Algebra k Ω] {Y : Variety Ω}
    (C : BB.Line.Extension X Y) {D : Divisor X} (hD : RCartier D) :
    ExtendedClass C.f C.i D (C.pull D) := by
  obtain ⟨r,c,M,hM,rfl⟩ := hD
  refine ⟨r,M,c,hM,rfl,fun Q => ?_⟩
  choose t ht using fun j => Session1.frames_of_cartier (hM j) (C.f Q.val)
  refine ⟨t,ht,?_⟩
  rw [map_sum,Finset.sum_apply']
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨V,hv,_,he⟩ := C.pull_frames (M j) Q.val (t j) (ht j)
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul,he Q hv]


-- @proof CTX5.3 | 8833 | research
/-- The form of the short-curve lemma needed on the normalized geometric
generic fibre. There is one rational curve of adjoint-plus-ample degree zero
and ample degree at most twice the dimension, also over countable fields. -/
theorem shortRationalCurve :
    ∃ R : Curve X, R.Rational ∧ degree R (K+B+A) = 0 ∧
      0 < degree R A ∧ degree R A ≤ 2*n := by
  obtain ⟨Ω,_,_,_,_⟩ := BB.Line.largeField k
  have : CharP Ω p := charP_of_injective_ringHom (algebraMap k Ω).injective p
  obtain ⟨Y,⟨C⟩⟩ := BB.Line.extendGround hx hpj Ω
  have hk' := C.pull_canonical hk
  have hb' := C.pull_effective hb
  have hr' := C.pull_rational hr
  have hq' := C.pull_QCartier hq
  have ha' := C.ample ha
  have hn' := C.pull_nef hn ha
  have hnb' := C.pull_not_big hpj hd hn ha hnb
  rw [map_add] at hq'
  rw [map_add,map_add] at hn' hnb'
  obtain ⟨R,hR,hz,hl,hu⟩ := uncountableShortCurve C.normal C.projective hp
    (C.dimension.trans hd) hpos _ _ _ hk' hb' hr' hq' ha' hn' hnb'
  have hL := pulledClass C hn.1
  have hH := pulledClass C (absNefOfAmple hx hpj ha).1
  rw [map_add,map_add] at hL
  obtain ⟨T,hT,he,he'⟩ := descendLine hx hpj Y C.f C.square C.i C.generic _ _ _ _
    hL hH R hR hl
  exact ⟨T,hT,he.trans hz,he'.symm ▸ hl,he'.symm ▸ hu⟩
end ShortCurve

end BCHM
end
end

