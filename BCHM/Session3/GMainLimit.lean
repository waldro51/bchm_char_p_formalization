module
public import BCHM.Session3.WideIsolate
public import BCHM.Session3.GStepsRows
import Mathlib.Tactic.Ring
import BCHM.Session3.ValCenter
import BCHM.Session1.PrincipalDegree
import Mathlib.Tactic.Linarith

/-! The residue field and value group of a cluster of a triangular
tower. Control of the residue field uses every selected point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {T : Variety k} {Z Y : Chart T} {v w : T.F → ℝ}

private theorem chart_constants [IsAlgClosed k] (Y : Chart T) (f : T.F)
    (hf : f ∈ Y.A) : ∃ t : k, f - scalar T t ∈ Y.m := by
  let R := Y.W.S.presheaf.stalk Y.w
  let g := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Y.W.toSpec.appTop
  let : Algebra k R := (g ≫ Y.W.S.presheaf.germ ⊤ Y.w trivial).hom.toAlgebra
  have := Y.W.locallyFiniteType
  have : Module.Finite k (ResidueField R) := Session1.residueFinite Y.W Y.w Y.closed
  have hb : Function.Bijective ((Ideal.Quotient.mk (maximalIdeal R)).comp (algebraMap k R)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := ResidueField R)
  have hw : IsNormal Y.W.S := Y.data.2.2.2.2.2.2.1.2.1
  obtain ⟨r,hr,-⟩ := regularInCodimensionOne hw ⊤ (Y.a.pull.symm (Y.ι f)) (by
    intro P hP
    rcases hf with e|h
    · simp [e,ord]
    · simpa using h P hP)
  let s := Y.W.S.presheaf.germ ⊤ Y.w trivial r
  obtain ⟨t,ht⟩ := hb.surjective (Ideal.Quotient.mk _ s)
  refine ⟨t,?_,s-algebraMap k R t,?_,?_⟩
  · obtain ⟨F,hF⟩ := (chartBase Y).1
    rw [hF] at hf ⊢
    exact Subring.sub_mem _ hf (Subring.subset_closure (.inl ⟨t,rfl⟩))
  · rw [← mem_nonunits_iff,← IsLocalRing.mem_maximalIdeal,← Ideal.Quotient.eq_zero_iff_mem,
      map_sub,sub_eq_zero]
    exact ht.symm
  · have hs : germ Y.W Y.w s = Y.a.pull.symm (Y.ι f) :=
      (Y.W.S.algebraMap_germ_eq_germToFunctionField (x := Y.w) (U := ⊤) trivial r).trans hr
    have hc : germ Y.W Y.w (algebraMap k R t) = scalar Y.W t :=
      Y.W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top Y.w) (g t)
    rw [map_sub,map_sub,Y.const,map_sub,← pull_scalar Y.a t,RingEquiv.symm_apply_apply,hs,hc]

theorem WideTower.residue [IsAlgClosed k] (R : WideTower Z)
    (h : ∀ i, (R.P i).AtPoint v) :
    ∀ f ∈ (R.Y 0).C, ∃ t : k, f = scalar T t ∨ 0 < v (f - scalar T t) := by
  intro f hf
  obtain ⟨i,hi⟩ := R.cofinal f hf
  obtain ⟨t,ht⟩ := chart_constants (R.P i) f ((R.selected i).1.1 hi)
  refine ⟨t,or_iff_not_imp_left.mpr fun hn => ?_⟩
  exact ((h i).2 _ ht.1 (sub_ne_zero.mpr hn)).mpr ht

theorem WideTower.rational (R : WideTower Z) (hw : Weight T v) (hrec : R.Recorded v)
    (hf : ∀ i, v (R.f i) = ((R.c i:ℝ)-R.c (i+1)) / ((R.e i:ℝ)*R.c 0)) :
    ∀ f, ∃ r : ℚ, v f = r := by
  have ha (g) (hg : g ∈ (R.Y 0).A) (hn : g ≠ 0) : ∃ r : ℚ, v g = r := by
    have hc : g ∈ (R.Y 0).C := by
      refine .inr (fun P _ => ?_)
      rcases hg with e|h
      · simp [e,ord]
      · simpa using h P trivial
    obtain ⟨i,he⟩ := hrec.level g hc hn
    rw [← he]
    exact ⟨(R.c i-R.c (i+1)) / (R.e i*R.c 0),by push_cast; exact hf i⟩
  intro f
  by_cases hn : f = 0
  · exact ⟨0,by simp [hn,hw.1]⟩
  obtain ⟨a,ha',b,hb,rfl⟩ := (chartBase (R.Y 0)).2 f
  have h₁ : a ≠ 0 := fun h => hn (by simp [h])
  have h₂ : b ≠ 0 := fun h => hn (by simp [h])
  obtain ⟨r,hr⟩ := ha a ha' h₁
  obtain ⟨s,hs⟩ := ha b hb h₂
  refine ⟨r-s,?_⟩
  rw [div_eq_mul_inv,hw.2.2.1 _ _ h₁ (inv_ne_zero h₂),hw.inverse,hr,hs,Rat.cast_sub,sub_eq_add_neg]

lemma chartA_sub_C (Y : Chart T) : Y.A ⊆ Y.C := by
  intro f hf
  refine .inr fun P _ => ?_
  rcases hf with e|h
  · simp [e,ord]
  · simpa using h P trivial

private lemma Transition.at_source (h : Transition Z Y) (hc : Y.AtPoint v) :
    Z.AtPoint v := by
  refine ⟨fun f hf => hc.1 f (h.1 hf),fun f hf hn => ?_⟩
  rw [h.2.1,hc.2 _ (h.1 hf) hn]
  exact (and_iff_right hf).symm

private lemma Descendant.at_source (h : Descendant Z Y) (hc : Y.AtPoint v) :
    Z.AtPoint v := by
  induction h with
  | refl => exact hc
  | tail _ ht ih => exact ih (ht.1.at_source hc)

private lemma Transition.residue (h : Transition Z Y) (hv : Weight T v) (hw : Weight T w)
    (hc : Y.AtPoint v) (hr : SameResidue Z.C v w) :
    SameResidue Y.C v w := by
  obtain ⟨s,hs,hn,hs',hi,he⟩ := h.2.2.1
  have hv0 : v s = 0 := by
    have hm := hc.1 _ hi
    rw [hv.inverse] at hm
    exact le_antisymm (neg_nonneg.mp hm) (hc.1 _ hs')
  have hw0 : w s = 0 := le_antisymm (not_lt.mp (fun hp =>
    hv0.le.not_gt ((hr.2 _ hs).mp hp))) (hr.1 _ hs)
  have hboth (f) (hf : f ∈ Y.C) : 0 ≤ w f ∧ (0 < w f ↔ 0 < v f) := by
    by_cases hf' : f = 0
    · simp [hf',hv.1,hw.1]
    rw [he] at hf
    obtain ⟨n,ha⟩ := hf
    have h₁ := hr.1 _ ha
    have h₂ := hr.2 _ ha
    rw [hw.2.2.1 _ _ (pow_ne_zero n hn) hf',hw.pow s hn,hw0,mul_zero,zero_add] at h₁ h₂
    rw [hv.2.2.1 _ _ (pow_ne_zero n hn) hf',hv.pow s hn,hv0,mul_zero,zero_add] at h₂
    exact ⟨h₁,h₂⟩
  exact ⟨fun f hf => (hboth f hf).1,fun f hf => (hboth f hf).2⟩

private lemma Descendant.residue (h : Descendant Z Y) (hv : Weight T v) (hw : Weight T w)
    (hc : Y.AtPoint v) (hr : SameResidue Z.C v w) :
    SameResidue Y.C v w := by
  induction h with
  | refl => exact hr
  | tail _ ht ih => exact ht.1.residue hv hw hc (ih (ht.1.at_source hc))

private lemma point_of_residue (hc : Y.AtPoint v) (hr : SameResidue Y.C v w) :
    Y.AtPoint w :=
  ⟨fun f hf => hr.1 f (chartA_sub_C Y hf),
    fun f hf hn => (hr.2 f (chartA_sub_C Y hf)).trans (hc.2 f hf hn)⟩

theorem WideTower.centres (R : WideTower Z) (hv : Weight T v) (hw : Weight T w)
    (hc : ∀ i, (R.P i).AtPoint v) (hr : SameResidue (R.Y 0).C v w) (i : ℕ) :
    (R.P i).AtPoint w ∧ NonnegativeOn (R.P i).C w := by
  have hi : Descendant (R.Y 0) (R.Y i) := by
    induction i with
    | zero => exact .refl
    | succ j ih => exact Relation.ReflTransGen.trans ih (R.next j)
  have h := (R.selected i).1
  have h' := h.residue hv hw (hc i) (hi.residue hv hw (h.at_source (hc i)) hr)
  exact ⟨point_of_residue (hc i) h',h'.1⟩


namespace WideTower
variable (R : WideTower Z)

/-- A row can be read on any birational model by translating only the
marked functions and the final generator. -/
def rowOn {M : Variety k} (e : T.F ≃+* M.F) (j : ℕ) (b : T.F) : Profile M :=
  (∑ i ∈ Finset.range j, Finsupp.single (e (R.f i)) (R.e i : ℝ)) +
    Finsupp.single (e b) (R.c j : ℝ)

lemma evaluate_row {M : Variety k} (e : T.F ≃+* M.F) (j : ℕ) (b : T.F) (u : M.F → ℝ) :
    evaluate (R.rowOn e j b) u =
      (∑ i ∈ Finset.range j, (R.e i:ℝ)*u (e (R.f i))) + (R.c j:ℝ)*u (e b) := by
  let φ : M.F → ℝ →+ ℝ := fun f => { toFun := fun t => t * u f, map_zero' := zero_mul _, map_add' := fun x y => add_mul x y _ }
  change Finsupp.liftAddHom φ (R.rowOn e j b) = _
  rw [rowOn,map_add,map_sum,Finsupp.liftAddHom_apply_single]
  simp only [Finsupp.liftAddHom_apply_single]
  rfl

lemma saturated (hr : ∀ i, v (R.f i) = ((R.c i:ℝ)-R.c (i+1)) / ((R.e i:ℝ)*R.c 0)) (j : ℕ) :
    (∑ i ∈ Finset.range j, (R.e i:ℝ)*v (R.f i)) + (R.c j:ℝ)*(1/R.c 0) = 1 := by
  induction j with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, zero_add]
    exact mul_div_cancel₀ _ (show (R.c 0:ℝ) ≠ 0 by exact_mod_cast (R.pos 0).ne')
  | succ j ih =>
    rw [Finset.sum_range_succ,hr]
    have he : 0 < (R.e j : ℝ) := by exact_mod_cast R.weight j
    rw [mul_comm (R.e j:ℝ) (R.c 0),← div_div, mul_div_cancel₀ _ he.ne']
    convert ih using 1
    ring

private lemma listed_minimum [IsAlgClosed k] (n : ℕ) (hv : Weight T v)
    (hi : idealOrder (R.I n) v = 1 / (R.c 0:ℝ)) :
    ∃ G : Finset T.F, G.Nonempty ∧ 0 ∉ G ∧
      (∀ g ∈ G, v g = 1 / (R.c 0:ℝ)) ∧
      (∀ g ∈ G, g ∈ spanOf T (R.I n)) ∧
      ∀ f ∈ R.I n, f ∈ spanOf T G := by
  obtain ⟨b,hb,hb'⟩ := R.generators n
  obtain ⟨G,hz,hG,hmin⟩ := simultaneousMinimum (R.I n) ⟨b,hb⟩ (R.generates n).2.1
    {v} (by intro w hw; rwa [Finset.mem_singleton.mp hw])
  have mem (F : Finset T.F) (f) (hf : f ∈ F) : f ∈ spanOf T F := by
    letI := T.scalars
    refine ⟨fun x => if x = f then 1 else 0,?_⟩
    rw [Finset.sum_eq_single_of_mem f hf]
    · simp [scalar]
    · intro x hx hne; simp [hne,scalar]
  have hsub : ∀ f ∈ R.I n, f ∈ spanOf T G := by rw [hG]; exact mem _
  refine ⟨G,?_,hz,fun g hg => (hmin g hg v (by simp)).trans hi,?_,hsub⟩
  · obtain ⟨a,he⟩ := hsub b hb
    by_contra h
    exact hb' (by simpa [Finset.not_nonempty_iff_eq_empty.mp h] using he)
  · rw [← hG]
    exact mem _

lemma terms (hw : Weight T w) {G : Finset T.F} {f : T.F}
    (h : f ∈ spanOf T G) (hn : f ≠ 0) :
    ∃ g ∈ G, g ≠ 0 ∧ w g ≤ w f := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨g,hg,hg',hle⟩ := hw.term_of_sum G (fun g => scalar T (a g) * g) hn
  have hn' := right_ne_zero_of_mul hg'
  rw [hw.2.2.1 _ _ (left_ne_zero_of_mul hg') hn',show w (scalar T (a g)) = 0 from hw.2.1 _,zero_add] at hle
  exact ⟨g,hg,hn',hle⟩


/-- Choose finite rows which identify the first `n` coordinates from
the upper estimates and the support inequalities on the selected stages. -/
theorem isolate_prefix [IsAlgClosed k] (n : ℕ) (hv : Weight T v)
    (hi : ∀ i, idealOrder (R.I i) v = 1 / (R.c 0:ℝ))
    (hf : ∀ i, v (R.f i) = ((R.c i:ℝ)-R.c (i+1)) / ((R.e i:ℝ)*R.c 0))
    (hc : ∀ i, (R.P i).AtPoint v) :
    ∃ G : Finset T.F, G.Nonempty ∧ 0 ∉ G ∧
      (∀ g ∈ G, v g = 1 / (R.c 0:ℝ)) ∧
      (∀ g ∈ G, g ∈ spanOf T (R.I n)) ∧
      (∀ w, Weight T w → SameResidue (R.Y 0).C v w →
        (∀ j ≤ n, (R.P j).Q w 1) →
        (∀ j ≤ n, ∀ g ∈ G, 1 ≤
          (∑ i ∈ Finset.range j, (R.e i:ℝ)*w (R.f i)) + (R.c j:ℝ)*w g) →
        ∀ i < n, w (R.f i) = v (R.f i)) := by
  obtain ⟨G,hG,hz,hg,hspan,hcover⟩ := R.listed_minimum n hv (hi n)
  refine ⟨G,hG,hz,hg,hspan,?_⟩
  intro w hw hr hq hrow
  let B (j : ℕ) := ∑ i ∈ Finset.range j, (R.e i:ℝ)*w (R.f i)
  have hcent := R.centres hv hw hc hr
  have hpos (i) : 0 < (R.c i:ℝ) := by exact_mod_cast R.pos i
  have lower (j : ℕ) (hj : j ≤ n) : 1 ≤ B j + (R.c j:ℝ) * idealOrder (R.I n) w := by
    rw [← sub_le_iff_le_add',← div_le_iff₀' (hpos j)]
    obtain ⟨f,hfn,hf'⟩ := R.generators n
    refine le_csInf ⟨w f,f,hfn,hf',rfl⟩ ?_
    rintro _ ⟨f,hfn,hf',rfl⟩
    obtain ⟨g,hgg,-,hle⟩ := terms hw (hcover f hfn) hf'
    rw [div_le_iff₀' (hpos j),sub_le_iff_le_add']
    exact (hrow j hj _ hgg).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (hpos j).le))
  have upper (j : ℕ) (hj : j ≤ n) : B j + (R.c j:ℝ) * idealOrder (R.I n) w ≤ 1 := by
    have hh := R.supports j w 1 (hq j hj) (hcent j).1 (hcent j).2
    apply le_trans _ hh
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (hpos j).le)
    obtain ⟨f,hfj,hf'⟩ := R.generators j
    refine le_csInf ⟨w f,f,hfj,hf',rfl⟩ ?_
    rintro _ ⟨f,hfj,hf',rfl⟩
    apply (R.generates n).order_le hw ((R.selected n).1.at_source (hcent n).1).1
    · exact (R.later hj).rings.2.1 ((R.generates j).1 hfj)
    · exact hf'
  have he : idealOrder (R.I n) w = 1 / (R.c 0:ℝ) := by
    apply (eq_div_iff (hpos 0).ne').mpr
    rw [mul_comm]
    simpa [B] using le_antisymm (upper 0 (Nat.zero_le n)) (lower 0 (Nat.zero_le n))
  have e (j : ℕ) (hj : j ≤ n) : B j + (R.c j:ℝ) * (1 / R.c 0) = 1 := by
    rw [← he]
    exact le_antisymm (upper j hj) (lower j hj)
  exact finiteRows n (fun i => R.e i) (fun i => (R.c i:ℝ)*(1 / R.c 0))
    (fun i => v (R.f i)) (fun i => w (R.f i))
    (fun i _ => by exact_mod_cast R.weight i) (fun j _ => R.saturated hf j)
    (fun j hj => (e j hj).le) (fun j hj => (e j hj).ge)


variable {M W : Variety k} {p : ℕ} [CharP k p]

/-- Profiles of the fixed prefix isolate the cluster as soon as a
smooth prime carrying it has been displayed and the score is identified
with the discrepancy on the selected charts. -/
theorem isolate [IsAlgClosed k] (hp : p.Prime)
    (hv : Weight T v) (hi : ∀ i, idealOrder (R.I i) v = 1 / (R.c 0:ℝ))
    (hf : ∀ i, v (R.f i) = ((R.c i:ℝ)-R.c (i+1)) / ((R.e i:ℝ)*R.c 0))
    (hc : ∀ i, (R.P i).AtPoint v) (hvC : NonnegativeOn (R.Y 0).C v)
    (a : Modification M W) (D : Prime W) (hm : Regular M) (hw : IsNormal W.S)
    (ha : IsAffine W.S) (J : Prime M) (hj : SmoothPrime J) (Θ : Divisor M) (ht : Θ J < 1)
    (e : T.F ≃+* M.F) (he : ∀ f, e f ∈ Complement a D ↔ f ∈ (R.Y 0).C)
    (he' : ∀ f, primeWeight J Θ (e f) = v f)
    (hrec : R.Recorded v)
    (hscores : ∀ w, (R.Y 0).Q (w ∘ e) 1 ↔ ∃ l, Scores J Θ w 1 l)
    (hQ : ∀ w l, SameResidue (Complement a D) (primeWeight J Θ) w →
      Scores J Θ w 1 l → Weight T (w ∘ e) ∧ ∀ i, (R.P i).Q (w ∘ e) 1) :
    ∃ (H : Profiles J Θ (Complement a D)) (n : ℕ) (G : Finset T.F),
      (∃ b ∈ R.I 0, H.b = e b) ∧
      (∀ w l, Scores J Θ w 1 l → (∀ i < n, w (e (R.f i)) = v (R.f i)) →
        Proportional w (primeWeight J Θ)) ∧
      Isolates H ∧ H.c = R.c 0 ∧ G.Nonempty ∧ 0 ∉ G ∧
      (∀ g ∈ G, v g = 1 / (R.c 0:ℝ) ∧ g ∈ spanOf T (R.I n)) ∧
      ∀ i, ∃ j ≤ n, ∃ g ∈ G, H.P i = R.rowOn e j g := by
  obtain ⟨F,hF,hz,hiso⟩ := finiteCoordinates hp hm hw ha a D hj ht
  obtain ⟨F,hentry,hiso⟩ := hrec.transfer e a D he he' hscores F hF hz hiso
  choose m hm' using hentry
  let n := Finset.univ.sup m + 1
  obtain ⟨G,hG,hG0,hval,hspan,hupper⟩ := R.isolate_prefix n hv hi hf hc
  let α := Fin (n+1) × ↥G
  have : Nonempty G := hG.to_subtype
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := α)).ne'
  let t := (Fintype.equivFinOfCardEq hr).symm
  obtain ⟨b,hb,hb'⟩ := R.generators 0
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image (R.I 0) v ⟨b,hb⟩
  have hb0 : b ≠ 0 := fun h => (R.generates 0).2.1 (h ▸ hb)
  have hb' : v b = 1 / (R.c 0:ℝ) := by
    rw [← hi 0]
    exact (IsLeast.csInf_eq (show IsLeast {t | ∃ f ∈ (R.I 0 : Set T.F), f ≠ 0 ∧ t = v f}
      (v b) from ⟨⟨b,hb,hb0,rfl⟩,by rintro _ ⟨f,hf,-,rfl⟩; exact hmin _ hf⟩)).symm
  have hc0 : 0 < (R.c 0:ℝ) := by exact_mod_cast R.pos 0
  let H : Profiles J Θ (Complement a D) := {
    pos := sub_pos.mpr ht
    n := r
    P := fun i => R.rowOn e (t i).1.val (t i).2.val
    unit := fun i => by
      rw [R.evaluate_row]
      simp only [he',hval _ (t i).2.property]
      exact R.saturated hf _
    nonneg := by
      intro f h
      obtain ⟨g,rfl⟩ := e.surjective f
      rw [he']
      exact hvC g ((he _).mp h)
    b := e b
    mem := (he _).mpr (chartA_sub_C _ ((R.generates 0).1 hb).1)
    c := R.c 0
    hc := hc0
    scale := by rw [he',hb',mul_div_cancel₀ _ hc0.ne'] }
  have id (w l) (h : Scores J Θ w 1 l) (hh : ∀ i < n, w (e (R.f i)) = v (R.f i)) :
      Proportional w (primeWeight J Θ) := by
    apply hiso w _ h
    intro f h
    let x : F := ⟨f,h⟩
    have hmx : m x < n := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ x))
    have heq := hh _ hmx
    rw [← he' (R.f (m x)),hm' x] at heq
    exact heq
  refine ⟨H,n,G,⟨b,hb,rfl⟩,id,?_,rfl,hG,hG0,fun g hg => ⟨hval g hg,hspan g hg⟩,fun i =>
    ⟨(t i).1.val,Nat.le_of_lt_succ (t i).1.isLt,(t i).2.val,(t i).2.property,rfl⟩⟩
  intro w q l hr hs hq hP
  let u : M.F → ℝ := fun f => q⁻¹ * w f
  have hp' := inv_pos.mpr hq
  have hu : Scores J Θ u 1 (q⁻¹*l) := by
    obtain ⟨a,t,j,⟨K,hK⟩,ht,hj,h₁,h₂⟩ := hs
    exact ⟨_,_,_,⟨K,hK.rescale hp'⟩,ht.rescale hp',hj.rescale hp',
      by rw [← mul_sub,← h₁,inv_mul_cancel₀ hq.ne'],by rw [h₂,mul_sub]⟩
  have hur : SameResidue (Complement a D) (primeWeight J Θ) u :=
    ⟨fun f h => mul_nonneg hp'.le (hr.1 f h),
      fun f h => (mul_pos_iff_of_pos_left hp').trans (hr.2 f h)⟩
  have hur' : SameResidue (R.Y 0).C v (u ∘ e) :=
    ⟨fun f h => hur.1 _ ((he _).mpr h), fun f h => by
      rw [← he'];exact hur.2 _ ((he _).mpr h)⟩
  obtain ⟨hu',hqu⟩ := hQ u _ hur hu
  have hprefix := hupper (u ∘ e) hu' hur' (fun j _ => hqu j)
  have hrows (j : ℕ) (hj : j ≤ n) (g) (hg : g ∈ G) :
      1 ≤ (∑ i ∈ Finset.range j, (R.e i:ℝ)*u (e (R.f i))) + (R.c j:ℝ)*u (e g) := by
    rw [← R.evaluate_row]
    obtain ⟨i,hi⟩ := t.surjective (⟨j,Nat.lt_succ_of_le hj⟩,⟨g,hg⟩)
    have hrow : q ≤ evaluate (R.rowOn e j g) w := by
      have hh := hP i
      change q ≤ evaluate (R.rowOn e (t i).1.val (t i).2.val) w at hh
      rw [hi] at hh
      exact hh
    have hmul := mul_le_mul_of_nonneg_left hrow hp'.le
    rw [inv_mul_cancel₀ hq.ne'] at hmul
    simpa only [u,evaluate,Finsupp.sum,Finset.mul_sum,mul_left_comm] using hmul
  obtain ⟨r,hr,heq⟩ := id u _ hu (hprefix hrows)
  refine ⟨q*r,mul_pos hq hr,fun f => ?_⟩
  rw [mul_assoc,← heq,show u f = q⁻¹*w f from rfl,mul_inv_cancel_left₀ hq.ne']

end WideTower
end BCHM.Graphs
end
