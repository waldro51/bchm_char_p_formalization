module

public import BCHM.Numerical
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero
import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import BCHM.Session1.JetLength
import BCHM.Session1.IntersectionOrder
import BCHM.Session1.DegreeExtension
import BCHM.Session1.TopBig
import BCHM.Session1.BrunnPoint
import BCHM.Session1.BrunnIndex
import BCHM.Session1.LayerStrict
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
open Session1
variable {k : Type u} [Field k] {X Y W U : Variety k}

open Filter
open scoped Topology
attribute [local instance] Variety.scalars

def hZero (D : Divisor X) : ℕ :=
  Module.finrank k (Submodule.span k {t : X.F | IsSection D ⊤ 1 t})

/-- Degree convention on a normal projective variety. Polarization of the top
powers of ample Cartier divisors determines the pairing on real Cartier classes. -/
structure IntersectionForm (X : Variety k) (n : ℕ) where
  dimension : topologicalKrullDim X.S = n
  value : (Fin n → Divisor X) → ℝ
  symmetric : ∀ (A : Fin n → Divisor X) (e : Equiv.Perm (Fin n)),
    value (A ∘ e) = value A
  linear : ∀ (A : Fin n → Divisor X) (i : Fin n) (D G : Divisor X) (c : ℝ),
    (∀ j, RCartier (A j)) → RCartier D → RCartier G →
    value (Function.update A i (D + c • G)) =
      value (Function.update A i D) + c * value (Function.update A i G)
  normalized : ∀ H : Divisor X, Cartier H → AbsAmple H →
    Tendsto (fun m : ℕ => (n.factorial : ℝ) * hZero (m • H) / (m : ℝ)^n)
      atTop (𝓝 (value (fun _ => H)))

def IntersectionForm.pair {n : ℕ} (I : IntersectionForm X (n+2)) (H A B : Divisor X) :=
  I.value (Fin.cons A (Fin.cons B (fun _ => H)))

theorem IntersectionForm.pair_comm {n : ℕ} (I : IntersectionForm X (n+2))
    (H D G : Divisor X) : I.pair H D G = I.pair H G D := by
  let A : Fin (n+2) → Divisor X := Fin.cons D (Fin.cons G (fun _ => H))
  have he : A ∘ Equiv.swap 0 1 = Fin.cons G (Fin.cons D (fun _ => H)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [A]
    refine Fin.cases ?_ (fun a => ?_) j
    · simp [A]
    have h0 : a.succ.succ ≠ 0 := Fin.succ_ne_zero _
    have h1 : a.succ.succ ≠ 1 := fun e => Fin.succ_ne_zero a (Fin.succ_inj.mp e)
    simp [Equiv.swap_apply_of_ne_of_ne h0 h1, A]
  exact (I.symmetric A (Equiv.swap 0 1)).symm.trans (congrArg I.value he)

theorem IntersectionForm.pair_linear {n : ℕ} (I : IntersectionForm X (n+2))
    {H D F G : Divisor X} (hh : RCartier H) (hd : RCartier D) (hf : RCartier F)
    (hg : RCartier G) (t : ℝ) :
    I.pair H (D + t • F) G = I.pair H D G + t * I.pair H F G := by
  let A : Fin (n+2) → Divisor X := Fin.cons D (Fin.cons G (fun _ => H))
  have ha : ∀ i, RCartier (A i) := by
    simp [A, Fin.forall_fin_succ, hd, hg, hh]
  simpa only [A, Fin.update_cons_zero, IntersectionForm.pair] using I.linear A 0 D F t ha hd hf

def AbsTrivial (D : Divisor X) : Prop := RCartier D ∧ ∀ C : Curve X, degree C D = 0

private def indexBase (k : Type u) [Field k] : Variety k where
  S := Spec (.of k)
  toSpec := 𝟙 _
  quasiProjective := IsHProjective.isHQuasiProjective
    ⟨0, (projectiveSpaceOver.zeroIsoBase _).inv, inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩

private lemma hZero_sections (H : Divisor X) (m : ℕ) :
    hZero (m • H) = Module.finrank k (Session1.sections H m) := by
  rw [← section_scale]
  rfl

variable [alg : IsAlgClosed k] (hX : IsNormal X.S) (hp : IsHProjective X.toSpec)
include alg hX hp

-- @proof int:hilbert | 1018 | hard
/-- The dimension of the space of sections of an ample Cartier divisor is
eventually polynomial with strictly positive normalized top coefficient. -/
theorem ampleHilbertGrowth (n : ℕ) (hd : topologicalKrullDim X.S = n)
    (H : Divisor X) (hc : Cartier H) (ha : AbsAmple H) :
    ∃ P : Polynomial ℚ, P.natDegree = n ∧ 0 < P.leadingCoeff ∧
      ∀ᶠ m : ℕ in atTop, P.eval (m : ℚ) = (hZero (m • H) : ℚ) := by
  obtain ⟨T,f,hi,hf,ha⟩ := ha
  obtain ⟨P,hdP,hpP,hP⟩ := Session1.sections_hilbert hX hi hf hc ha hd
  refine ⟨P,hdP,hpP,?_⟩
  simp_rw [hZero_sections]
  exact hP

-- @proof int:extend | 1591 | hard
/-- The integral intersection numbers of line bundles extend to a real
multilinear intersection form in the Hilbert polynomial convention. -/
theorem intersectionExists (n : ℕ) (hd : topologicalKrullDim X.S = n) :
    Nonempty (IntersectionForm X n) := by
  have hπ : ProjectiveOver (X := X) (U := indexBase k) X.toSpec := ⟨hp,Category.comp_id _⟩
  have hu : IsIso (indexBase k).toSpec := inferInstanceAs (IsIso (𝟙 _))
  obtain ⟨f,hs,hl,hg⟩ := intersection_data hX hp hu hπ hd
  refine ⟨⟨hd,f,hs,fun A i D G c _ _ _ => hl i A D G c,?_⟩⟩
  intro H hc ha
  simp_rw [hZero_sections]
  exact hg H ⟨hc,ample_at_point _ hu ha⟩

-- @proof int:nef | 1598 | standard
/-- Mixed top intersections of nef real Cartier divisors are nonnegative. -/
theorem mixedNef {n : ℕ} (I : IntersectionForm X n) (D : Fin n → Divisor X)
    (h : ∀ i, AbsNef (D i)) : 0 ≤ I.value D := by
  have hπ : ProjectiveOver (X := X) (U := indexBase k) X.toSpec := ⟨hp,Category.comp_id _⟩
  have hu : IsIso (indexBase k).toSpec := inferInstanceAs (IsIso (𝟙 _))
  refine nonnegative_on_tuples hX hπ I.value I.linear ?_ D h
  refine intersection_nonnegative hX hp hu hπ I.dimension I.value I.symmetric ?_ ?_
  · intro A ha i B C hb hc
    simpa only [one_smul,one_mul] using I.linear A i B C 1
      (fun j => realCartier (ha j).1) (realCartier hb.1) (realCartier hc.1)
  · intro H hh
    have hg := I.normalized H hh.1 ⟨indexBase k,X.toSpec,hu,hπ,hh.2⟩
    simp_rw [hZero_sections] at hg
    exact hg

omit alg hX hp in
private lemma IntersectionForm.volume_normalized {n : ℕ} (I : IntersectionForm X n)
    (hx : IsNormal X.S) (hu : IsIso U.toSpec) {π : X.S ⟶ U.S} (hπ : ProjectiveOver π) :
    Session1.Degree.Normalized π I.value := by
  refine ⟨I.linear,I.symmetric,fun D hd => ?_⟩
  have ht := I.normalized D hd.1 ⟨U,π,hu,hπ,hd.2⟩
  simp_rw [hZero_sections] at ht
  exact tendsto_nhds_unique ht (by simpa only [mul_div_assoc] using
    ((volume_spec hx hu hπ I.dimension hd).2.const_mul (n.factorial : ℝ)))

-- @proof int:big | 8830 | hard
/-- A nef real Cartier class is big precisely when its top intersection is positive. -/
theorem nefBigTop {n : ℕ} (I : IntersectionForm X n) (D : Divisor X) (h : AbsNef D) :
    AbsBig D ↔ 0 < I.value (fun _ => D) := by
  have hπ : ProjectiveOver (X := X) (U := indexBase k) X.toSpec := ⟨hp,Category.comp_id _⟩
  have hu : IsIso (indexBase k).toSpec := inferInstanceAs (IsIso (𝟙 _))
  have hnef := (nefCurveCriterion _ hπ hX D h.1).mpr (fun C _ => h.2 C)
  have hm (A : Fin n → Divisor X) (ha : ∀ i, Ample (U := indexBase k) X.toSpec (A i)) :
      0 ≤ I.value A := by
    apply mixedNef hX hp I
    intro i
    have hr := ampleReal (ha i)
    have hn : Nef (U := indexBase k) X.toSpec (A i) :=
      ⟨hr,fun _ hb _ ht => add_ample (ha i) (pos_ample hb ht)⟩
    have : Subsingleton (indexBase k).S := (indexBase k).toSpec.homeomorph.injective.subsingleton
    exact ⟨hr,fun C => (nefCurveCriterion _ hπ hX _ hr).mp hn C (fun _ _ => Subsingleton.elim _ _)⟩
  rw [← Session1.Top.criterion hX hu hπ I.dimension (I.volume_normalized hX hu hπ) hm hnef]
  exact ⟨fun ⟨A,ha,he⟩ => ⟨A,ample_at_point _ hu ha,he⟩,
    fun ⟨A,ha,he⟩ => ⟨A,⟨indexBase k,X.toSpec,hu,hπ,ha⟩,he⟩⟩

/-- The non-strict index inequality follows from growth of products of
spaces of sections at a regular closed point. -/
theorem indexNonpositive {n : ℕ} (I : IntersectionForm X (n+2)) (H D : Divisor X)
    (hh : AbsAmple H) (hc : Cartier H) (hd : RCartier D) (ho : I.pair H H D = 0) :
    I.pair H D D ≤ 0 := by
  obtain ⟨T,π,hu,hπ,ha⟩ := hh
  have h := Brunn.product_bound I.dimension
  rw [I.pair_comm] at ho
  have hl : Brunn.diag (Brunn.fix I.value D) H = 0 := by
    rw [← Brunn.diag_fix (Brunn.fix I.value D) H]
    exact ho
  exact h.nonpositive hX hp hu hπ I.dimension (I.volume_normalized hX hu hπ) ⟨hc,ha⟩ hd hl

/-- The only possible obstruction to definiteness is the radical.
Pairing against arbitrary real Cartier classes also vanishes. -/
theorem indexRadical {n : ℕ} (I : IntersectionForm X (n+2)) (H D : Divisor X)
    (hh : AbsAmple H) (hc : Cartier H) (hd : RCartier D) (ho : I.pair H H D = 0)
    (hq : I.pair H D D = 0) (G : Divisor X) (hg : RCartier G) :
    I.pair H D G = 0 := by
  obtain ⟨T,π,hu,hπ,ha⟩ := hh
  have h := Brunn.product_bound I.dimension
  have hi := I.volume_normalized hX hu hπ
  have ha' : IntegralAmple π H := ⟨hc,ha⟩
  have hr := realCartier hc
  have hv : 0 < I.pair H H H := by
    change 0 < Brunn.diag (Brunn.fix (Brunn.fix I.value H) H) H
    rw [Brunn.diag_fix,Brunn.diag_fix,Brunn.diag,hi.diagonal H ha']
    exact mul_pos (by positivity) (volume_spec hX hu hπ I.dimension ha').1
  let b := 2 * I.pair H H H * (((n:ℝ)+2)*(n+1)/2)
  let c := (((n:ℝ)+2) * I.pair H G H)^2
  have hb : 0 < b := by unfold b; positivity
  have hbound (t : ℝ) : b * (I.pair H G G + 2*t*I.pair H D G) ≤ c := by
    have ht := realAdd hg (realSmul hd t)
    have h' := h.index hX hp hu hπ I.dimension hi ha' ht
    rw [← Brunn.diag_fix (Brunn.fix I.value (G+t • D)) H] at h'
    have he : Brunn.diag I.value H = I.pair H H H := by
      rw [← Brunn.diag_fix I.value H,← Brunn.diag_fix (Brunn.fix I.value H) H]
      rfl
    rw [he] at h'
    change 2 * I.pair H H H * (_ * I.pair H (G+t • D) (G+t • D)) ≤
      (_ * I.pair H (G+t • D) H)^2 at h'
    rw [I.pair_linear hr hg hd ht,I.pair_comm H G _,I.pair_comm H D _,
      I.pair_linear hr hg hd hg,I.pair_linear hr hg hd hd,I.pair_comm H G D,hq,
      I.pair_linear hr hg hd hr,I.pair_comm H D H,ho] at h'
    unfold b c
    convert h' using 1 <;> ring
  by_contra hx
  let t := ((c+1)/b-I.pair H G G)/(2*I.pair H D G)
  have ht : 2*t*I.pair H D G = (c+1)/b-I.pair H G G := by
    rw [mul_comm (2:ℝ),mul_assoc]
    exact div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hx)
  have h' := hbound t
  rw [ht,add_sub_cancel,mul_div_cancel₀ _ hb.ne'] at h'
  linarith

theorem indexTrivial {n : ℕ} (I : IntersectionForm X (n+2)) (H D : Divisor X)
    (hh : AbsAmple H) (hc : Cartier H) (hd : AbsTrivial D) : I.pair H D D = 0 := by
  have hn : AbsNef D := ⟨hd.1,fun C => (hd.2 C).ge⟩
  have hm : AbsNef ((-1:ℝ) • D) := by
    refine ⟨realSmul hd.1 _,fun C => ?_⟩
    rw [degree_smul hX C hd.1,hd.2 C,mul_zero]
  have ha : AbsNef H := by
    obtain ⟨T,π,hu,hπ,h⟩ := hh
    have : Subsingleton T.S := T.toSpec.homeomorph.injective.subsingleton
    refine ⟨realCartier hc,fun C => ?_⟩
    have hv : C.Vertical π := fun _ _ => Subsingleton.elim _ _
    by_cases he : C.cls = 0
    · exact (show degree C H = 0 by simpa [Curve.cls,realCartier hc] using congrFun he H).ge
    simpa [Curve.cls,realCartier hc] using
      (Session1.ample_positive π hπ hX h C.cls (curve_mem hv) he).le
  have h₀ : 0 ≤ I.pair H D D := mixedNef hX hp I _
    (by simp [Fin.forall_fin_succ,hn,ha])
  have h₁ : 0 ≤ I.pair H ((-1:ℝ) • D) D := mixedNef hX hp I _
    (by simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]; exact ⟨hm,hn,fun _ => ha⟩)
  have h₃ := I.pair_linear ha.1 realZero hd.1 hd.1 1
  have h₄ := I.pair_linear ha.1 realZero hd.1 hd.1 (-1)
  rw [one_smul,zero_add,one_mul] at h₃
  rw [zero_add] at h₄
  linarith only [h₀,h₁,h₃,h₄]

-- @proof nv:index | 11379 | research
/-- The polarized index form in dimension at least two is negative definite
on the perpendicular of a very ample class, modulo numerical equivalence. -/
theorem numericalIndex {n : ℕ} (I : IntersectionForm X (n+2)) (H D : Divisor X)
    (hh : AbsAmple H) (hc : Cartier H) (hd : RCartier D) (ho : I.pair H H D = 0) :
    I.pair H D D ≤ 0 ∧ (I.pair H D D = 0 ↔ AbsTrivial D) := by
  refine ⟨indexNonpositive hX hp I H D hh hc hd ho,fun hq => ?_,
    fun ht => indexTrivial hX hp I H D hh hc ht⟩
  refine ⟨hd,fun C => ?_⟩
  have hπ : ProjectiveOver (X := X) (U := indexBase k) X.toSpec := ⟨hp,Category.comp_id _⟩
  have hρ : ProjectiveOver (X := C.T) (U := indexBase k) C.T.toSpec := ⟨C.proper,Category.comp_id _⟩
  have hu : IsIso (indexBase k).toSpec := inferInstanceAs (IsIso (𝟙 _))
  have ha : IntegralAmple (X := X) (U := indexBase k) X.toSpec H := ⟨hc,ample_at_point _ hu hh⟩
  have hl : Brunn.diag (Brunn.fix I.value D) H = 0 := by
    rw [← Brunn.diag_fix (Brunn.fix I.value D) H]
    rw [I.pair_comm] at ho
    exact ho
  exact Loss.strict_index hX hp hu hπ C hρ I.dimension (Brunn.product_bound I.dimension)
    (I.volume_normalized hX hu hπ) ha hd hl hq

/- The general polarized result above is used in dimension two. In particular
its proof must not use the arbitrary positive class version below. -/
-- @proof int:surface | 1593 | research
/-- On a regular projective surface the orthogonal complement of a positive
square class is negative definite modulo numerical equivalence. -/
theorem surfaceIndex (I : IntersectionForm X 2) (A D : Divisor X)
    (hs : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x))
    (ha : RCartier A) (hd : RCartier D)
    (ha2 : 0 < I.pair A A A) (ho : I.pair A A D = 0) :
    I.pair A D D ≤ 0 ∧ (I.pair A D D = 0 ↔ AbsTrivial D) := by
  have hπ : ProjectiveOver (X := X) (U := indexBase k) X.toSpec := ⟨hp,Category.comp_id _⟩
  obtain ⟨H,hH,_⟩ := effectiveAmple hX hπ
  have hh : AbsAmple H := ⟨indexBase k,X.toSpec,inferInstanceAs (IsIso (𝟙 _)),hπ,
    ampleOfCartier hH⟩
  have hr := realCartier hH.1
  have hpair (B C : Divisor X) : I.pair A B C = I.pair H B C := by
    unfold IntersectionForm.pair
    rw [show (fun _ : Fin 0 => A) = fun _ => H from Subsingleton.elim _ _]
  rw [hpair] at ha2 ho
  simp only [hpair D D]
  have hne : I.pair H A H ≠ 0 := by
    intro h
    rw [I.pair_comm] at h
    exact ha2.not_ge (numericalIndex hX hp I H A hh hH.1 ha h).1
  let t := -(I.pair H D H / I.pair H A H)
  have hw := realAdd hd (realSmul ha t)
  have he : I.pair H H (D + t • A) = 0 := by
    rw [I.pair_comm, I.pair_linear hr hd ha hr, show t = -(I.pair H D H / I.pair H A H) from rfl, neg_mul, div_mul_cancel₀ _ hne, add_neg_cancel]
  have heq : I.pair H (D + t • A) (D + t • A) =
      I.pair H D D + t^2 * I.pair H A A := by
    rw [I.pair_linear hr hd ha hw,I.pair_comm H D _,I.pair_comm H A _,
      I.pair_linear hr hd ha hd,I.pair_linear hr hd ha ha,I.pair_comm H D A,ho]
    ring
  obtain ⟨hle,hiff⟩ := numericalIndex hX hp I H _ hh hH.1 hw he
  have hnonneg := mul_nonneg (sq_nonneg t) ha2.le
  have hdd : I.pair H D D ≤ 0 := by linarith only [heq, hle, hnonneg]
  refine ⟨hdd, fun h => ?_, fun h => le_antisymm hdd ?_⟩
  · have ht : t = 0 := by
      by_contra hne'
      have hp' := mul_pos (sq_pos_of_ne_zero hne') ha2
      linarith only [hp',heq,hle,h]
    have hz : I.pair H (D + t • A) (D + t • A) = 0 := by rw [heq,h,ht]; ring
    simpa [ht] using hiff.mp hz
  · have hn : AbsNef D := ⟨hd, fun C => (h.2 C).ge⟩
    exact mixedNef hX hp I _ (by simp [Fin.forall_fin_succ,hn])

namespace Session1

omit hp in
private theorem ample_summand {H : Divisor X} (hh : AbsAmple H) :
    AbsNef H ∧ ∃ (A L : Divisor X) (c : ℝ), Cartier A ∧ AbsAmple A ∧
      AbsNef A ∧ AbsNef L ∧ 0 < c ∧ H = L + c • A := by
  obtain ⟨T,f,hi,hp',r,c,A,ha,he⟩ := hh
  have : Subsingleton T.S := T.toSpec.homeomorph.injective.subsingleton
  have hA (i) : AbsNef (A i) := ⟨realCartier (ha i).2.1, fun C =>
    (ample_degree hX (ha i).2 (C := C) (fun _ _ => Subsingleton.elim _ _)).le⟩
  have hsum (s : Finset (Fin (r+1))) : AbsNef (∑ i ∈ s, c i • A i) := by
    have h (i) := realSmul (hA i).1 (c i)
    refine ⟨realSum s _ h,fun C => ?_⟩
    rw [degree_sum hX C _ _ h]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [degree_smul hX C (hA i).1]
    exact mul_nonneg (ha i).1.le ((hA i).2 C)
  rw [he]
  exact ⟨hsum _, A 0, _, c 0, (ha 0).2.1, ⟨T,f,hi,hp',ampleOfCartier (ha 0).2⟩,
    hA 0, hsum (Finset.univ.erase 0), (ha 0).1,
    (Finset.sum_erase_add _ _ (Finset.mem_univ 0)).symm⟩

/-- With nef summands, replacing the entries of a vanishing mixed product
one at a time preserves vanishing. -/
private theorem mixed_zero_summand {n : ℕ} (I : IntersectionForm X (n+1))
    {H D A L : Divisor X} {c : ℝ} (hd : AbsNef D) (hh : AbsNef H)
    (ha : AbsNef A) (hl : AbsNef L) (hc : 0 < c) (he : H = L + c • A)
    (h0 : I.value (Fin.cons D (fun _ => H)) = 0) :
    I.value (Fin.cons D (fun _ => A)) = 0 := by
  let F (s : Finset (Fin (n+1))) (j : Fin (n+1)) :=
    if j = 0 then D else if j ∈ s then A else H
  have hn (s) (j) : AbsNef (F s j) := by
    unfold F
    split_ifs <;> assumption
  have h (s : Finset (Fin (n+1))) (hs : 0 ∉ s) : I.value (F s) = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      have e : F ∅ = Fin.cons D (fun _ => H) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [F]
      rwa [e]
    | @insert i s hi ih =>
      have hi0 : i ≠ 0 := fun e => hs (e ▸ Finset.mem_insert_self i s)
      have h0s := ih (fun e => hs (Finset.mem_insert_of_mem e))
      have e : Function.update (F s) i (L + c • A) = F s := by
        rw [← he, show H = F s i from by simp [F, hi0, hi], Function.update_eq_self]
      have e' : Function.update (F s) i A = F (insert i s) := by
        funext j
        by_cases hji : j = i
        · subst j
          simp [F, hi0]
        simp [F, hji]
      have hlin := I.linear (F s) i L A c (fun j => (hn s j).1) hl.1 ha.1
      rw [e, e', h0s] at hlin
      have hL : 0 ≤ I.value (Function.update (F s) i L) := by
        apply mixedNef hX hp
        intro j
        by_cases hji : j = i
        · simpa [hji] using hl
        simpa only [Function.update_of_ne hji] using hn s j
      have hA := mixedNef hX hp I _ (hn (insert i s))
      exact le_antisymm (le_of_not_gt fun hgt =>
        (add_pos_of_nonneg_of_pos hL (mul_pos hc hgt)).ne hlin) hA
  have he' : F (Finset.univ.erase 0) = Fin.cons D (fun _ => A) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [F]
  rw [← he']
  exact h _ (Finset.notMem_erase _ _)

omit alg hX hp in
private theorem cover_generic (C E : Curve X) (g : C.T.S ⟶ E.T.S)
    (hg : g ≫ E.f = C.f) :
    ∃ e : E.T.F →+* C.T.F, C.T.S.fromSpecStalk (genericPoint C.T.S) ≫ g =
      Spec.map (CommRingCat.ofHom e) ≫ E.T.S.fromSpecStalk (genericPoint E.T.S) := by
  have := isProper_of_isProjectiveMorphism C.T.toSpec C.proper
  have := isProper_of_isProjectiveMorphism E.T.toSpec E.proper
  have : IsCurve k C.T.toSpec := (isCurve_iff _ _).mpr ⟨IsVariety.mk, C.dim⟩
  have : IsCurve k E.T.toSpec := (isCurve_iff _ _).mpr ⟨IsVariety.mk, E.dim⟩
  have hnc : ¬∃ y, ∀ x, g.base x = y := by
    rintro ⟨y,hy⟩
    obtain ⟨x,z,h⟩ := C.nonconstant
    rw [← hg, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
    exact h (congrArg E.f ((hy x).trans (hy z).symm))
  have aux (x : C.T.S) (y : E.T.S) (eq : g x = y) :
      ∃ e : E.T.S.presheaf.stalk y →+* C.T.S.presheaf.stalk x,
      C.T.S.fromSpecStalk x ≫ g =
        Spec.map (CommRingCat.ofHom e) ≫ E.T.S.fromSpecStalk y := by
    subst y
    exact ⟨(g.stalkMap x).hom,(Scheme.SpecMap_stalkMap_fromSpecStalk g).symm⟩
  exact aux _ _ (map_genericPoint_of_not_constant k C.T.toSpec E.T.toSpec g hnc)

private theorem zero_on_curve (I : IntersectionForm X 1)
    (A D : Divisor X) (ha : AbsAmple A) (hc : Cartier A) (hd : AbsNef D)
    (h0 : I.value (fun _ => D) = 0) : AbsTrivial D := by
  obtain ⟨T,f,hi,hf,ha⟩ := ha
  have : Subsingleton T.S := T.toSpec.homeomorph.injective.subsingleton
  refine ⟨hd.1, fun C => ?_⟩
  obtain ⟨x,y,hxy⟩ := C.nonconstant
  let E : Curve X := ⟨X,hX,by simpa using I.dimension,hp,𝟙 X.S,
    Category.id_comp _,C.f x,C.f y,hxy⟩
  have he (R : Curve X) : ∃ d : ℕ, ∀ B : Divisor X, RCartier B →
      degree R B = (d : ℝ) * degree E B := by
    have hg : R.f ≫ E.f = R.f := Category.comp_id _
    obtain ⟨e,h⟩ := cover_generic R E R.f hg
    let := e.toAlgebra
    exact ⟨Module.finrank E.T.F R.T.F, degreeCover hX E R R.f hg _ e h rfl⟩
  suffices hz : degree E D = 0 by
    obtain ⟨d,h⟩ := he C
    rw [h D hd.1, hz, mul_zero]
  by_contra hne
  have hE : 0 < degree E D := lt_of_le_of_ne (hd.2 E) (Ne.symm hne)
  have hEA : 0 < degree E A := by
    obtain ⟨n,c,B,hB,eq⟩ := ha
    rw [eq, degree_sum hX E _ _ (fun i => realSmul (realCartier (hB i).2.1) _)]
    refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
    rw [degree_smul hX E (realCartier (hB i).2.1)]
    exact mul_pos (hB i).1 (ample_degree hX (hB i).2 (fun _ _ => Subsingleton.elim _ _))
  let t := degree E D / degree E A
  have ht := div_pos hE hEA
  have hA := realCartier hc
  have haD : Ample f D := by
    apply (ampleConeCriterion f hf hX _ hd.1).mpr
    intro α hα hn
    have hαA := (ampleConeCriterion f hf hX A hA).mp ha α hα hn
    have heq (R : Curve X) (_ : R.Vertical f) : degree R D = degree R (0 + t • A) := by
      obtain ⟨d,h⟩ := he R
      rw [zero_add,degree_smul hX R hA,h D hd.1,h A hA,mul_left_comm,
        show t * degree E A = degree E D from div_mul_cancel₀ _ hEA.ne']
    have hz : α 0 = 0 := by
      simpa using cone_linear hX realZero realZero 1 hα
    rw [cone_eq hd.1 (realAdd realZero (realSmul hA t)) heq hα,
      cone_linear hX realZero hA t hα, hz, zero_add]
    exact mul_pos ht hαA
  exact ((nefBigTop hX hp I D hd).mp ⟨D,⟨T,f,hi,hf,haD⟩,le_rfl⟩).ne h0.symm

end Session1

-- @proof int:zero | 9904 | hard
/-- A nef divisor of mixed degree zero against an ample class has degree zero
on every curve, including curves in the singular locus. -/
theorem nefMixedZero {n : ℕ} (I : IntersectionForm X (n+1)) (H D : Divisor X)
    (hh : AbsAmple H) (hd : AbsNef D) (h0 : I.value (Fin.cons D (fun _ => H)) = 0) :
    AbsTrivial D := by
  obtain ⟨hh',A,L,c,hc,ha,ha',hl,hc',he⟩ := ample_summand hX hh
  cases n with
  | zero =>
    have e : (Fin.cons D (fun _ : Fin 0 => H) : Fin 1 → Divisor X) = fun _ => D := by
      funext i
      exact Fin.cases (by simp) (fun j => Fin.elim0 j) i
    rw [e] at h0
    exact zero_on_curve hX hp I A D ha hc hd h0
  | succ n =>
    have h := mixed_zero_summand hX hp I hd hh' ha' hl hc' he h0
    have ho : I.pair A A D = 0 := by
      rw [I.pair_comm]
      have e : (Fin.cons A (fun _ : Fin n => A) : Fin (n+1) → Divisor X) = fun _ => A := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      rwa [IntersectionForm.pair, e]
    obtain ⟨hle,hiff⟩ := numericalIndex hX hp I A D ha hc hd.1 ho
    apply hiff.mp
    refine le_antisymm hle (mixedNef hX hp I _ ?_)
    simp [Fin.forall_fin_succ, hd, ha']

-- @proof int:isotropic | 11288 | hard
/-- If a nef class is orthogonal to an isotropic fibre class and vanishes on a
multisection, the two-class index calculation makes it numerically trivial. -/
theorem fibreAndMultisection {n : ℕ} (I : IntersectionForm X (n+2))
    (H D F : Divisor X) (hh : AbsAmple H) (hc : Cartier H) (hd : AbsNef D)
    (hf : RCartier F) (hf0 : 0 < I.pair H F H)
    (hff : I.pair H F F = 0) (hdf : I.pair H D F = 0)
    (C : Curve X) (hs : 0 < degree C F) (hz : degree C D = 0) : AbsTrivial D := by
  have hr := realCartier hc
  have ha : AbsNef H := by
    obtain ⟨U, f, hi, hf', hamp⟩ := hh
    have : Subsingleton U.S := U.toSpec.homeomorph.injective.subsingleton
    refine ⟨hr, fun R => ?_⟩
    have hv : R.Vertical f := fun _ _ => Subsingleton.elim _ _
    have hm := curve_mem hv
    have hnn : 0 ≤ R.cls H := by
      by_cases hz' : R.cls = 0
      · simp [hz']
      exact ((ampleConeCriterion f hf' hX H hr).mp hamp R.cls hm hz').le
    simpa [Curve.cls, hr] using hnn
  have hdd : 0 ≤ I.pair H D D := by
    apply mixedNef hX hp
    simp [Fin.forall_fin_succ, hd, ha]
  let t := -(I.pair H D H / I.pair H F H)
  have hw := realAdd hd.1 (realSmul hf t)
  have ho : I.pair H H (D + t • F) = 0 := by
    rw [I.pair_comm, I.pair_linear hr hd.1 hf hr, show t = -(I.pair H D H / I.pair H F H) from rfl,
      neg_mul, div_mul_cancel₀ _ hf0.ne', add_neg_cancel]
  have hb : I.pair H (D + t • F) (D + t • F) = I.pair H D D := by
    rw [I.pair_linear hr hd.1 hf hw, I.pair_comm H D _, I.pair_comm H F _,
      I.pair_linear hr hd.1 hf hd.1, I.pair_linear hr hd.1 hf hf,
      I.pair_comm H F D, hdf, hff]
    ring
  obtain ⟨hle, htr⟩ := numericalIndex hX hp I H _ hh hc hw ho
  have htriv := htr.mp (le_antisymm hle (by rw [hb]; exact hdd))
  have hzero := htriv.2 C
  rw [linearDegree hX C D F t hd.1 hf, hz, zero_add] at hzero
  have ht := (mul_eq_zero.mp hzero).resolve_right hs.ne'
  simpa [ht] using htriv

/-- The projection formula also holds for a generically finite morphism.
The auxiliary ample divisor is removed by a limit on the source. -/
theorem genericallyFiniteTopDegree {n : ℕ} (I : IntersectionForm X n) (J : IntersectionForm Y n)
    (hy : IsNormal Y.S) (hpY : IsHProjective Y.toSpec)
    (f : Y.S ⟶ X.S) (hk : f ≫ X.toSpec = Y.toSpec)
    (e : X.F →+* Y.F)
    (he : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
      Spec.map (CommRingCat.ofHom e) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (hfin : letI := e.toAlgebra; Module.Finite X.F Y.F)
    (D : Fin n → Divisor X) (G : Fin n → Divisor Y)
    (h : ∀ i, Restricts f (D i) (G i)) :
    letI := e.toAlgebra
    J.value G = (Module.finrank X.F Y.F : ℝ) * I.value D := by
  have hπ : ProjectiveOver (X := X) (U := indexBase k) X.toSpec := ⟨hp,Category.comp_id _⟩
  have hρ : ProjectiveOver (X := Y) (U := indexBase k) Y.toSpec := ⟨hpY,Category.comp_id _⟩
  have hu : IsIso (indexBase k).toSpec := inferInstanceAs (IsIso (𝟙 _))
  have he' : Session1.Degree.Compatible f e := he
  let := e.toAlgebra
  have : Module.Finite X.F Y.F := hfin
  have : IsScalarTower k X.F Y.F := IsScalarTower.of_algebraMap_eq
    (fun x => (he'.scalars hk x).symm)
  exact Session1.Degree.projection hX hy hp hpY hu hπ hρ I.dimension J.dimension
    (I.volume_normalized hX hu hπ) (J.volume_normalized hy hu hρ) he' D G h

-- @proof int:normalization | 8831 | hard
/-- Under a finite dominant map of normal projective varieties the top
intersection scales by the full function field degree. -/
theorem finiteTopDegree {n : ℕ} (I : IntersectionForm X n) (J : IntersectionForm Y n)
    (hy : IsNormal Y.S) (hpY : IsHProjective Y.toSpec)
    (f : Y.S ⟶ X.S) (hf : AlgebraicGeometry.IsFinite f) (hk : f ≫ X.toSpec = Y.toSpec)
    (e : X.F →+* Y.F)
    (he : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
      Spec.map (CommRingCat.ofHom e) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (D : Fin n → Divisor X) (G : Fin n → Divisor Y)
    (h : ∀ i, Restricts f (D i) (G i)) :
    letI := e.toAlgebra
    J.value G = (Module.finrank X.F Y.F : ℝ) * I.value D := by
  have he' : Session1.Degree.Compatible f e := he
  exact genericallyFiniteTopDegree hX hp I J hy hpY f hk e he (he'.finite hf) D G h

-- @proof int:jets | 10000 | hard
/-- If the top growth of an ample system exceeds the local jet lengths, then
all sufficiently high multiples contain a nonzero section vanishing to the
prescribed linear order at the given point. -/
theorem highOrderSections {n : ℕ} (I : IntersectionForm X n)
    (D : Divisor X) (ha : AbsAmple D) (hc : Cartier D) (x : X.S)
    (hcl : IsClosed ({x} : Set X.S)) (r : ℕ)
    (h : let R := X.S.presheaf.stalk x
         ∃ v : ℝ, v < I.value (fun _ => D) ∧
           ∀ᶠ m : ℕ in atTop, (Module.length R (R ⧸ IsLocalRing.maximalIdeal R ^ (m*r))).toNat *
             (n.factorial : ℝ) ≤ v * (m : ℝ)^n) :
    ∀ᶠ m : ℕ in atTop, ∃ t : X.F, t ≠ 0 ∧ IsSection D ⊤ m t ∧
      ∃ f : X.F, LocalEquation (m • D) x f ∧
        ∃ a : X.S.presheaf.stalk x, a ∈ IsLocalRing.maximalIdeal _ ^ (m*r) ∧
          algebraMap (X.S.presheaf.stalk x) X.S.functionField a = t*f := by
  let R := X.S.presheaf.stalk x
  obtain ⟨v,hv,hl⟩ := h
  filter_upwards [hl, (I.normalized D hc ha).eventually (lt_mem_nhds hv),
    eventually_gt_atTop 0] with m hL hm hm0
  have hm' : 0 < (m : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hm0) n
  have hgt : (Module.length R (R ⧸ IsLocalRing.maximalIdeal R ^ (m*r))).toNat <
      hZero (m • D) := by
    have hh := hL.trans_lt ((lt_div_iff₀ hm').mp hm)
    rw [mul_comm _ (hZero _ : ℝ)] at hh
    have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    exact_mod_cast (mul_lt_mul_iff_of_pos_right hf).mp hh
  have hcart : Cartier (m • D) := by
    obtain ⟨_,hg⟩ := restrictCartier_exists hX (𝟙 X.S) hc
    exact (restrict_nat hg m).1
  obtain ⟨t,ht,hs,he⟩ := section_jet hX hp x hcl hcart (m*r) hgt
  refine ⟨t,ht,?_,he⟩
  simpa only [unroundedSectionTest _ _ _ _ ht, Nat.cast_one, one_mul,
    Finsupp.smul_apply, nsmul_eq_mul] using hs

end BCHM
end
end

