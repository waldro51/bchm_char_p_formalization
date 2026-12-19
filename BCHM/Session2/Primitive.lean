module

public import BCHM.Session2.InitialForm
import BCHM.Session2.Lattice
import BCHM.Session2.Residues
import BCHM.Session3.GStepsSupport
import BCHM.Divisors
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The pencil valuation at the point where the strict transform of the
first floor meets the exceptional prime. Of the terms of minimum weight,
retain the smallest exponent of the first parameter with nonzero residue.
After division by its monomial, all the other terms either vanish at this
point or have positive exceptional order. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.Primitive
open Lattice
variable {k : Type u} [Field k] {X Y W : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {G : Cut C} {J : PencilWeights C} {x : X.S} {P : Prime X} {f g : X.F}

/-- The image of the maximal ideal in the function field. -/
def van (x : X.S) : AddSubgroup X.F :=
  (IsLocalRing.maximalIdeal (X.S.presheaf.stalk x)).toAddSubgroup.map
    (algebraMap (X.S.presheaf.stalk x) X.S.functionField).toAddMonoidHom

theorem regular (hf : f ∈ van x) : Reg x f := by
  obtain ⟨u,_,hu⟩ := hf
  exact ⟨u,hu⟩

theorem nonnegative (hf : Reg x f) (h : P.val ⤳ x) : 0 ≤ ord P f := by
  by_cases h0 : f = 0
  · simp [h0,ord,Scheme.ord_zero]
  have ho := (localOfReg hf).resolve_left h0 P h
  simpa using ho

theorem atPrime (hx : IsNormal X.S) (hf : f ≠ 0) :
    f ∈ van P.val ↔ 1 ≤ ord P f := by
  have := primeDVR hx P
  constructor
  · rintro ⟨u,hu,he⟩
    change algebraMap _ X.S.functionField u = f at he
    have hne : u ≠ 0 := fun h => hf (by rw [← he,h,map_zero])
    rw [← he,ord,← Scheme.mem_maximalIdeal_iff_one_le_ord hne]
    exact hu
  · intro h
    obtain ⟨u,hu⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := P.val) f).mpr
      (le_trans zero_le_one h)
    have hne : u ≠ 0 := fun h => hf (by rw [← hu,h,map_zero])
    refine ⟨u,(Scheme.mem_maximalIdeal_iff_one_le_ord hne).mpr ?_,hu⟩
    rw [hu]; exact h

theorem special (h : P.val ⤳ x) (hf : Reg x f) : Reg P.val f := by
  obtain ⟨u,hu⟩ := hf
  refine ⟨X.S.presheaf.stalkSpecializes h u,?_⟩
  have hη : genericPoint X.S ⤳ P.val := genericPoint_specializes _
  exact (congrArg (fun g => (g : X.S.presheaf.stalk x ⟶ X.S.functionField) u)
    (X.S.presheaf.stalkSpecializes_comp hη h)).trans hu

theorem vanOfPrime (hx : IsNormal X.S) (h : P.val ⤳ x)
    (hf : Reg x f) (hv : f ∈ van P.val) : f ∈ van x := by
  by_cases h0 : f = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨u,hu⟩ := hf
  refine ⟨u,?_,hu⟩
  change u ∈ IsLocalRing.maximalIdeal _
  rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  intro hun
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hun
  have hi : Reg x f⁻¹ := ⟨b,(inv_eq_of_mul_eq_one_right (by rw [← hu,← map_mul,hb,map_one])).symm⟩
  have hpos := (atPrime hx h0).mp hv
  have hn := nonnegative hi h
  unfold ord at hn hpos
  rw [Scheme.ord_inv] at hn
  omega

theorem uniqueMinimum {ι : Type*} [Fintype ι] (hx : IsNormal X.S) (h : P.val ⤳ x)
    (z : ι → X.F) (i : ι) (hz : Reg x (z i)) (hu : z i ∉ van x)
    (hrest : ∀ j, j ≠ i → z j ∈ van x ⊔ van P.val) :
    (∑ j, z j) ≠ 0 ∧ ord P (∑ j, z j) = 0 := by
  have hr := (show ∀ j ∈ Finset.univ.erase i, z j ∈ van x ⊔ van P.val from
    fun j hj => hrest j (Finset.mem_erase.mp hj).1)
  have hh : (∑ j, z j) - z i ∈ van x ⊔ van P.val := by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    exact AddSubgroup.sum_mem _ hr
  obtain ⟨a,ha,b,hb,he⟩ := AddSubgroup.mem_sup.mp hh
  have hreg : Reg x (z i+a) := by
    obtain ⟨u,h₁⟩ := hz
    obtain ⟨v,h₂⟩ := regular ha
    exact ⟨u+v,by rw [map_add,h₁,h₂]⟩
  have he' : (∑ j, z j) = z i+a+b := by rw [add_assoc,he]; abel
  have hnv : (∑ j, z j) ∉ van P.val := by
    rw [he']
    intro hv
    have h₁ := vanOfPrime hx h hreg (show z i+a ∈ van P.val by
      simpa only [add_sub_cancel_right] using sub_mem hv hb)
    exact hu (by simpa only [add_sub_cancel_right] using sub_mem h₁ ha)
  have hn : (∑ j, z j) ≠ 0 := fun hz => hnv (hz.symm ▸ (van P.val).zero_mem)
  have hlt : ord P (∑ j, z j) < 1 := lt_of_not_ge fun h => hnv ((atPrime hx hn).mpr h)
  have hh' : Reg P.val (∑ j, z j) := by
    obtain ⟨u,h₁⟩ := special h hreg
    obtain ⟨v,h₂⟩ := regular hb
    exact ⟨u+v,by rw [map_add,h₁,h₂,← he']⟩
  have := nonnegative hh' (P := P) (specializes_refl _)
  exact ⟨hn,by omega⟩

theorem residue (a : Modification Y X) {y : Y.S} (he : a.f y = C.x)
    {s : G.G.F} (h : G.reduces f s) :
    Reg y (a.pull f) ∧ (a.pull f ∈ van y ↔ s = 0) := by
  obtain ⟨u,hu,hs⟩ := h
  obtain ⟨v,hv⟩ : ∃ v : X.S.presheaf.stalk (a.f y),
      algebraMap _ X.S.functionField v = f ∧ (IsUnit v ↔ IsUnit u) := by
    rw [he]; exact ⟨u,hu,Iff.rfl⟩
  have hi := (a.pull_stalk y v).trans (congrArg a.pull hv.1)
  refine ⟨⟨_,hi⟩,?_⟩
  have hiff : a.pull f ∈ van y ↔ a.f.stalkMap y v ∈ IsLocalRing.maximalIdeal _ := by
    refine ⟨?_,fun hm => ⟨_,hm,hi⟩⟩
    rintro ⟨w,hw,hw'⟩
    have e : w = a.f.stalkMap y v := IsFractionRing.injective _ Y.S.functionField
      ((show algebraMap _ Y.S.functionField w = _ from hw').trans hi.symm)
    exact e ▸ (show w ∈ IsLocalRing.maximalIdeal _ from hw)
  rw [hiff,← hs,← RingHom.mem_ker,G.ker,IsLocalRing.mem_maximalIdeal,
    IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,mem_nonunits_iff,
    isUnit_map_iff (a.f.stalkMap y).hom,hv.2]

theorem parameterOrder {L : Prime X} {H : Divisor X} {t : X.F}
    (a : Modification Y X) (ha : C.x ∉ support H) (ht : Principal (L.divisor-H) t)
    {B : Divisor Y} (hB : PullsTo a L.divisor B) (Q : Prime Y) (hQ : a.f Q.val ⤳ C.x) :
    (ord Q (a.pull t) : ℝ) = B Q := by
  let U : X.S.Opens := ⟨(support H)ᶜ,(Graphs.support_closed H).isOpen_compl⟩
  have he : EquationOn L.divisor U t := by
    refine ⟨ht.1,fun F hF => ?_⟩
    have h0 : H F = 0 := by_contra fun h => hF (Graphs.support_of_coeff h)
    simpa only [Finsupp.sub_apply,h0,sub_zero] using ht.2 F
  exact (he.pullCoeff a Q (hQ.mem_open U.isOpen ha)).unique (hB Q) D.dlt.1.2.1.1

structure Data (B : Pencil J) where
  S : Prime B.Y
  y : B.Y.S
  base : B.r.f y = C.x
  first : S.val ⤳ y
  exc : B.E.val ⤳ y
  diff : S ≠ B.E
  t : ∀ P : Prime B.Y, P.val ⤳ y →
    ord P (B.r.pull C.t) = (if S = P then 1 else 0) + if B.E = P then (J.a : ℤ) else 0
  u : ∀ P : Prime B.Y, P.val ⤳ y →
    ord P (B.r.pull C.u) = if B.E = P then (J.b : ℤ) else 0

theorem data (B : Pencil J) (hb : B.Properties) : Nonempty (Data B) := by
  obtain ⟨_,_,_,_,_,_,_,S,A,hS,hA,hs,ha,hμ,_⟩ := hb
  have hne : A ≠ S := fun h => D.distinct (Subtype.ext (by rw [← hS,← hA,h]))
  have hse : S ≠ B.E := by
    intro h
    rw [h,B.exceptional] at hS
    have h' := C.codim
    rw [hS,D.S.property] at h'
    norm_num at h'
  have hx : C.x ∈ D.S.locus ∩ D.A.locus := by rw [C.cut]; exact subset_closure rfl
  have : IsProper B.r.f := isProper_of_isProjectiveMorphism _ B.r.projective.1
  have hmem : C.x ∈ B.r.f '' S.locus :=
    closure_minimal (s := {D.S.val}) (t := B.r.f '' S.locus)
      (Set.singleton_subset_iff.mpr ⟨S.val,subset_closure rfl,hS⟩)
      (B.r.f.isClosedMap _ isClosed_closure) hx.1
  obtain ⟨y,hy,hy'⟩ := hmem
  have hs' := specializes_iff_mem_closure.mpr hy
  have hn : ¬ A.val ⤳ y := by
    intro hay
    rcases B.gx.2.1 y with h|h
    · have ho := nonnegative h (P := S) hs'
      have hh := hμ.2 S
      simp [Prime.divisor,hne,nsmul_eq_mul] at hh
      have hm : (0:ℝ) < J.m := by exact_mod_cast J.pos.1
      linarith [Int.cast_nonneg (R := ℝ) ho]
    · have ho := nonnegative h (P := A) hay
      rw [ord,Scheme.ord_inv] at ho
      have hh := hμ.2 A
      simp [Prime.divisor,hne.symm,nsmul_eq_mul] at hh
      have hl : (0:ℝ) < J.l := by exact_mod_cast J.pos.2
      unfold ord at hh
      exact (not_lt_of_ge (Int.cast_nonpos (R := ℝ) |>.mpr (neg_nonneg.mp ho))) (hh ▸ hl)
  have hp : y ∈ support (A.divisor + J.b • B.E.divisor) := by
    rw [Graphs.pull_support_eq D.dlt.1.2.1.1 B.gx.1 ⟨J.l,J.pos.2,J.cartier.2⟩
      (primeEffective _) ha,Set.mem_preimage,hy']
    exact Set.mem_iUnion₂.mpr ⟨D.A,Finsupp.mem_support_iff.mpr (by simp [Prime.divisor]),hx.2⟩
  have he : B.E.val ⤳ y := by
    obtain ⟨Q,hQ,hq⟩ := Set.mem_iUnion₂.mp hp
    have hq' : Q.val ⤳ y := specializes_iff_mem_closure.mpr hq
    have hnq : A ≠ Q := by rintro rfl; exact hn hq'
    by_contra h
    have heq : B.E ≠ Q := by rintro rfl; exact h hq'
    exact Finsupp.mem_support_iff.mp hQ (by simp [Prime.divisor,hnq,heq])
  have hp' (Q : Prime B.Y) (hq : Q.val ⤳ y) : B.r.f Q.val ⤳ C.x := by
    rw [← hy']; exact hq.map B.r.f.continuous
  refine ⟨⟨S,y,hy',hs',he,hse,fun Q hq => ?_,fun Q hq => ?_⟩⟩
  · have h := parameterOrder B.r C.avoids.1 C.divt hs Q (hp' Q hq)
    by_cases h₁ : S = Q <;> by_cases h₂ : B.E = Q <;>
      simp [Prime.divisor,h₁,h₂,nsmul_eq_mul,hse,hse.symm] at h ⊢ <;> try exact_mod_cast h
  · have hnq : A ≠ Q := by rintro rfl; exact hn hq
    have h := parameterOrder B.r C.avoids.2 C.divu ha Q (hp' Q hq)
    by_cases h₂ : B.E = Q <;>
      simp [Prime.divisor,hnq,h₂,nsmul_eq_mul] at h ⊢ <;> try exact_mod_cast h

variable {B : Pencil J} (T : Data B)

def term (B : Pencil J) (i j : ℕ) := B.r.pull C.t^i * B.r.pull C.u^j

theorem term_ne (B : Pencil J) (i j : ℕ) : term B i j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ ((map_ne_zero_iff _ B.r.pull.injective).mpr C.divt.1))
    (pow_ne_zero _ ((map_ne_zero_iff _ B.r.pull.injective).mpr C.divu.1))

theorem termOrder (Q : Prime B.Y) (hq : Q.val ⤳ T.y) (i j : ℕ) :
    ord Q (term B i j) = (if T.S = Q then (i:ℤ) else 0) +
      if B.E = Q then ((J.a*i+J.b*j : ℕ):ℤ) else 0 := by
  have ht := T.t Q hq
  have hu := T.u Q hq
  unfold ord at ht hu
  rw [term,ord,Scheme.ord_mul (pow_ne_zero _ ((map_ne_zero_iff _ B.r.pull.injective).mpr C.divt.1))
    (pow_ne_zero _ ((map_ne_zero_iff _ B.r.pull.injective).mpr C.divu.1)),Scheme.ord_pow,Scheme.ord_pow,ht,hu]
  split_ifs <;> push_cast <;> ring

include T in
theorem termE (i j : ℕ) : ord B.E (term B i j) = ((J.a*i+J.b*j : ℕ):ℤ) := by
  simpa [T.diff] using termOrder T B.E T.exc i j

theorem fractionOrder (Q : Prime B.Y) (hq : Q.val ⤳ T.y) (i j l m : ℕ) :
    ord Q (term B i j / term B l m) =
      ((if T.S = Q then (i:ℤ) else 0) +
        if B.E = Q then ((J.a*i+J.b*j : ℕ):ℤ) else 0) -
      ((if T.S = Q then (l:ℤ) else 0) +
        if B.E = Q then ((J.a*l+J.b*m : ℕ):ℤ) else 0) := by
  rw [← termOrder T Q hq,← termOrder T Q hq]
  exact Scheme.ord_div _ (term_ne B i j) (term_ne B l m)

theorem other (i j l m : ℕ) (hw : J.a*l+J.b*m ≤ J.a*i+J.b*j)
    {s : G.G.F} (hf : G.reduces f s)
    (h : J.a*l+J.b*m = J.a*i+J.b*j → s ≠ 0 → l < i) :
    B.r.pull f * (term B i j / term B l m) ∈ van T.y ⊔ van B.E.val := by
  let v := term B i j / term B l m
  have hv : v ≠ 0 := div_ne_zero (term_ne _ _ _) (term_ne _ _ _)
  have he : ord B.E v = ((J.a*i+J.b*j : ℕ):ℤ) - ((J.a*l+J.b*m : ℕ):ℤ) := by
    simpa [T.diff] using fractionOrder T B.E T.exc i j l m
  have hreg := residue B.r T.base hf
  have hex := residue B.r B.exceptional hf
  by_cases hzero : B.r.pull f = 0
  · rw [hzero,zero_mul]; exact zero_mem _
  have hz := mul_ne_zero hzero hv
  rcases eq_or_ne s 0 with rfl|hs
  · apply (le_sup_right : van B.E.val ≤ van T.y ⊔ van B.E.val)
    apply (atPrime B.gx.1 hz).mpr
    have hp := (atPrime B.gx.1 hzero).mp (hex.2.mpr rfl)
    change 1 ≤ ord B.E (B.r.pull f * v)
    rw [ord,Scheme.ord_mul hzero hv]
    unfold ord at hp he; omega
  rcases hw.eq_or_lt with heq|hlt
  · apply (le_sup_left : van T.y ≤ van T.y ⊔ van B.E.val)
    have hli := h heq hs
    have ho (Q : Prime B.Y) (hq : Q.val ⤳ T.y) :
        ord Q v = if T.S = Q then (i:ℤ) - l else 0 := by
      unfold v
      rw [fractionOrder T Q hq,heq]
      split_ifs <;> omega
    have hv' : Reg T.y v := regOfLocal B.gx.1 (.inr fun Q hq => by
      rw [Finsupp.zero_apply,add_zero,ho Q hq]
      exact Int.cast_nonneg (by split <;> omega))
    have hr : Reg T.y (B.r.pull f * v) := by
      obtain ⟨u,hu⟩ := hreg.1
      obtain ⟨t,ht⟩ := hv'
      exact ⟨u*t,by rw [map_mul,hu,ht]⟩
    refine vanOfPrime B.gx.1 T.first hr ((atPrime B.gx.1 hz).mpr ?_)
    have hnn := nonnegative hreg.1 T.first
    have ho' := ho T.S T.first
    rw [if_pos rfl] at ho'
    change 1 ≤ ord T.S (B.r.pull f * v)
    rw [ord,Scheme.ord_mul hzero hv]
    unfold ord at hnn ho'; omega
  · apply (le_sup_right : van B.E.val ≤ van T.y ⊔ van B.E.val)
    have hp := nonnegative hreg.1 T.exc
    apply (atPrime B.gx.1 hz).mpr
    change 1 ≤ ord B.E (B.r.pull f * v)
    rw [ord,Scheme.ord_mul hzero hv]
    unfold ord at hp he; omega

theorem order (B : Pencil J) (hb : B.Properties) (G : Cut C)
    (d : ℕ) (c : ℕ → ℕ → G.G.F) (h : Initial G J.a J.b d f c)
    (hne : ∃ i j, J.a*i + J.b*j = d ∧ c i j ≠ 0) :
    f ≠ 0 ∧ ord B.E (B.r.pull f) = (d : ℤ) := by
  obtain ⟨T⟩ := data B hb
  have hg : 0 < J.g := Nat.gcd_pos_of_pos_left _ J.pos.1
  have ha : 0 < J.a := Nat.div_pos (Nat.le_of_dvd J.pos.2 (Nat.gcd_dvd_right _ _)) hg
  have hb' : 0 < J.b := Nat.div_pos (Nat.le_of_dvd J.pos.1 (Nat.gcd_dvd_left _ _)) hg
  obtain ⟨M,w,hd,hw,hf⟩ := h
  let l := Nat.find hne
  obtain ⟨m,he,hc⟩ := Nat.find_spec hne
  change J.a*l+J.b*m = d at he
  have hl : l < M := by have := Nat.le_mul_of_pos_left l ha; omega
  have hm : m < M := by have := Nat.le_mul_of_pos_left m hb'; omega
  let i₀ : Fin M × Fin M := (⟨l,hl⟩,⟨m,hm⟩)
  let z (i j : ℕ) := B.r.pull (w i j) * (term B i j / term B l m)
  let q (i : Fin M × Fin M) := z i.1.val i.2.val
  have hq : q i₀ = B.r.pull (w l m) := by simp [q,i₀,z,div_self (term_ne B l m)]
  have hn (i : Fin M × Fin M) (hi : i ≠ i₀) : q i ∈ van T.y ⊔ van B.E.val := by
    rcases lt_or_ge (J.a*i.1.val + J.b*i.2.val) d with hlt|hge
    · simp [q,z,(hw _ _).2 hlt]
    apply other T _ _ _ _ (he.le.trans hge) (hw _ _).1
    intro heq hs
    have hw' := heq.symm.trans he
    have hlo : l ≤ i.1.val := Nat.find_min' hne ⟨i.2.val,hw',hs⟩
    refine lt_of_le_of_ne hlo fun he' => hi ?_
    rw [← he'] at heq
    have hj : m = i.2.val := Nat.eq_of_mul_eq_mul_left hb' (Nat.add_left_cancel heq)
    exact Prod.ext (Fin.ext he'.symm) (Fin.ext hj.symm)
  have hreg := residue B.r T.base (hw l m).1
  have hmin := uniqueMinimum B.gx.1 T.exc q i₀ (by rw [hq]; exact hreg.1)
    (by rw [hq,hreg.2]; exact hc) hn
  have heq : B.r.pull f = (∑ i, q i) * term B l m := by
    rw [hf,map_sum,Fintype.sum_prod_type,Finset.sum_mul,← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum,Finset.sum_mul,← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = (B.r.pull (w i.val j.val) * (term B i.val j.val / term B l m)) * term B l m
    rw [mul_assoc (B.r.pull (w i.val j.val)),div_mul_cancel₀ _ (term_ne B l m)]
    simp only [term,map_mul,map_pow,mul_assoc]
  have hf' := mul_ne_zero hmin.1 (term_ne B l m)
  refine ⟨fun hz => hf' (by rw [← heq,hz,map_zero]),?_⟩
  rw [heq,ord,Scheme.ord_mul hmin.1 (term_ne B l m)]
  have h₀ := hmin.2
  have h₁ := termE T l m
  rw [he] at h₁
  unfold ord at h₀ h₁
  rw [h₀,h₁,zero_add]

end BCHM.Comparison.Primitive
end
