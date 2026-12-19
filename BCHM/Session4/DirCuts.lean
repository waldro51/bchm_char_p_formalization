module

public import BCHM.Session4.InductionBound
public import BCHM.Adjunction
public import BCHM.Session4.DirRestricts
import BCHM.Session1.FrameRelations
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Abel
import BCHM.Session4.DirShiftBase
import BCHM.Session4.Rational
import BCHM.Session4.NonLocus
import Mathlib.Tactic.Linarith
public import BCHM.Session1.RealDegree
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import BCHM.Session1.BBRestriction
import BCHM.Session1.Linear
import BCHM.Session5.Twists
public import BCHM.Session4.DirGeneric
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import BCHM.Session4.ZeroFinite
public import BCHM.Session4.DirLow
import BCHM.Session4.DirRestart
import BCHM.Session4.DirAvoid
import BCHM.Session3.GStepsSupport
public import BCHM.Types.Strata
import BCHM.Session4.DirSNC
import BCHM.Session2.ResolutionProduct
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import BCHM.Session2.ResolutionStalk
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
import StacksFrontier.AlgebraicGeometry.Divisors.PuncturedSpectrumAffineCriterion
import BCHM.Session4.ExStepGeometry
import BCHM.Session4.ExRationalLC
import BCHM.Session5.DesModels

/-! Forgetting the rational section in a proper restriction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1
variable {k : Type u} [Field k] {X Y : Variety k} {f : Y.S ⟶ X.S}

private theorem normalized_equations (hx : IsNormal X.S)
    {D : Divisor X} (hd : Cartier D)
    (h : ∀ Q : Prime Y, ∃ (a : X.F) (b : Y.F), LocalEquation D (f Q.val) a ∧
      RestrictsFunction f a b ∧ b ≠ 0) :
    ∃ G, RestrictsCartier f D G ∧
      ∀ (Q : Prime Y) (a : X.F) (b : Y.F), LocalEquation D (f Q.val) a →
        RestrictsFunction f a b → b ≠ 0 → G Q = (ord Q b : ℝ) := by
  obtain ⟨G,hG⟩ := restrictCartier_exists hx f hd
  by_cases hz : Nonempty (Prime Y)
  · obtain ⟨Q⟩ := hz
    obtain ⟨a,b,⟨O,ho,ha⟩,hb,hb'⟩ := h Q
    obtain ⟨_,hc,t,s,ht,hs,he⟩ := hG
    have hη : f (genericPoint Y.S) ∈ O :=
      (genericPoint_specializes Q.val).mem_open (f ⁻¹ᵁ O).isOpen ho
    obtain ⟨r,hr,hr'⟩ := restrict_ratio hx (f := f) ⟨O,hη,ha⟩ ht
    let u := b*r⁻¹
    have hu : u ≠ 0 := mul_ne_zero hb' (inv_ne_zero hr')
    have ht' : RestrictsFunction f t u := by
      simpa only [u,inv_div,mul_div_cancel₀ _ ha.1,← mul_div_assoc,mul_comm a t]
        using restrict_mul hb (restrict_inv hr hr')
    obtain ⟨F,hF,_⟩ := principalExists (u/s) (div_ne_zero hu hs)
    have hcoef (P : Prime Y) :
        ∃ c d, LocalEquation D (f P.val) c ∧ RestrictsFunction f (c/t) d ∧
          d ≠ 0 ∧ (G+F) P = (ord P (u*d) : ℝ) := by
      obtain ⟨c,d,hc',hd',hn,hval⟩ := he P
      refine ⟨c,d,hc',hd',hn,?_⟩
      rw [Finsupp.add_apply,hval,hF.2,← Int.cast_add,add_comm]
      simp only [ord,← Scheme.ord_mul (div_ne_zero hu hs) (mul_ne_zero hs hn),
        ← mul_assoc,div_mul_cancel₀ _ hs]
    refine ⟨G+F,⟨hd,cartier_add hc (fun _ => ⟨⊤,u/s,trivial,hF.1,fun P _ => hF.2 P⟩),t,u,ht,hu,hcoef⟩,?_⟩
    intro P v w hv hw hn
    obtain ⟨c,d,hc',hd',hd0,hval⟩ := hcoef P
    have hr := restrict_mul ht' hd'
    have ht0 : t ≠ 0 := by obtain ⟨_,_,h,_⟩ := ht; exact h
    rw [mul_comm t,div_mul_cancel₀ _ ht0] at hr
    have heq := order_agreement (t := 1) hx P hc' hv
      (by obtain ⟨_,_,h,_⟩ := hv; exact h)
      (by simpa only [div_one] using hr) (by simpa only [div_one] using hw) hn
    rw [hval,heq]
  exact ⟨G,hG,fun Q => (hz ⟨Q⟩).elim⟩

theorem restricts_of_proper (hx : IsNormal X.S) {D : Divisor X} {G : Divisor Y}
    (h : ProperRestriction f D G) : Restricts f D G := by
  obtain ⟨n,c,A,hA,hD,he⟩ := h
  choose a b hab hG using he
  choose H hH hcoef using fun i =>
    normalized_equations hx (f := f) (hA i) (fun Q => ⟨_,_,hab Q i⟩)
  refine ⟨n,c,A,H,hH,hD,?_⟩
  ext Q
  rw [hG Q,Finset.sum_apply']
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finsupp.smul_apply,smul_eq_mul,hcoef i Q (a Q i) (b Q i)
      (hab Q i).1 (hab Q i).2.1 (hab Q i).2.2]

theorem restricts_of_principal {D L : Divisor X} {G : Divisor Y}
    (h : Restricts f D G) (he : LinEq D L) : Restricts f L G := by
  obtain ⟨t,ht⟩ := he
  have h₀ := restrict_zero f
  have hr : RestrictsCartier f (D-L) 0 := by
    have eq (x : X.S) : LocalEquation (D-L) x t := ⟨⊤,trivial,ht.1,fun P _ => ht.2 P⟩
    refine ⟨cartier_of_frames (fun x => ⟨_,eq x⟩),h₀.2.1,t,1,eq _,one_ne_zero,fun P =>
      ⟨t,1,eq _,?_,one_ne_zero,by simp [ord]⟩⟩
    rw [div_self ht.1]
    exact ⟨1,map_one _,map_one (f.stalkMap _).hom⟩
  obtain ⟨n,c,A,B,hAB,hD,hG⟩ := h
  refine ⟨n+1,Fin.cons (-1) c,Fin.cons (D-L) A,Fin.cons 0 B,
    fun i => ?_,?_,?_⟩
  · cases i using Fin.cases
    · exact hr
    · exact hAB _
  · simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,neg_one_smul,← hD]
    abel
  · simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,smul_zero,zero_add,← hG]

theorem restricts_adj {P : Prime X} {N : PrimeNormalization P}
    (hx : IsNormal X.S) {K B : Divisor X} {L G : Divisor N.T} (h : IsDifferent N K B L G) :
    Restricts N.ν (K + (P.divisor + B)) (L+G) := by
  obtain ⟨_,K',⟨t,ht⟩,_,hr⟩ := h
  apply restricts_of_principal (restricts_of_proper hx hr)
  exact ⟨t,by rwa [show K'+P.divisor+B-(K+(P.divisor+B))=K'-K by abel]⟩

end BCHM.Directed
end

/-! The first step of normalized adjunction. The index formula rules
out two distinct unit divisors above the same prime of the normalization.
The sum of the reduced cuts is therefore rational Cartier. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1 Session4 Strata
variable {k : Type u} [Field k] {X : Variety k} {K B : Divisor X} {P : Prime X}

theorem prime_locus_unique {P Q : Prime X} (h : P.val ∈ Q.locus) : P = Q := by
  have hpq : P.val ≤ Q.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr h)
  apply Subtype.ext
  by_contra hne
  have hh := Order.coheight_strictAnti (lt_of_le_not_ge hpq
    (fun hqp => hne (((Scheme.le_iff_specializes.mp hqp).antisymm (Scheme.le_iff_specializes.mp hpq)).eq)))
    (show Order.coheight Q.val < ⊤ by rw [Q.property]; exact WithTop.coe_lt_top 1)
  rw [P.property,Q.property] at hh
  exact (lt_irrefl _ hh)

theorem unit_iff_floor : B P = 1 ↔ P.val ∈ FloorLocus B := by
  refine ⟨fun h => Set.mem_iUnion₂.mpr ⟨P,h,subset_closure (Set.mem_singleton _)⟩,fun h => ?_⟩
  obtain ⟨Q,hQ,h⟩ := Set.mem_iUnion₂.mp h
  rwa [prime_locus_unique h]

theorem support_prime_iff : P ∈ B.support ↔ P.val ∈ support B := by
  refine ⟨fun h => Set.mem_iUnion₂.mpr ⟨P,h,subset_closure (Set.mem_singleton _)⟩,fun h => ?_⟩
  obtain ⟨Q,hQ,h⟩ := Set.mem_iUnion₂.mp h
  rwa [prime_locus_unique h]

theorem qCartier_sum {ι : Type*} (s : Finset ι) (g : ι → Divisor X)
    (h : ∀ i ∈ s, QCartier (g i)) : QCartier (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨1,one_pos,by rw [one_smul]; exact (restrict_zero (𝟙 X.S)).1⟩
  | @insert i s hi ih =>
    obtain ⟨m,hm,hM⟩ := h i (Finset.mem_insert_self _ _)
    have hn : QCartier (-g i) := ⟨m,hm,by rw [smul_neg]; exact cartier_neg hM⟩
    rw [Finset.sum_insert hi,add_comm,← sub_neg_eq_add]
    exact (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))).subDiv hn

private theorem repeats (l : Prime X → ℕ) :
    ∃ n, ∃ b : Fin n → ℝ, (∀ i, b i ∈ B '' B.support) ∧
      ∑ i, b i = ∑ R ∈ B.support, (l R : ℝ) * B R := by
  let A := Σ R : B.support, Fin (l R)
  let a : A → ℝ := fun i => B i.1
  let e := (Fintype.equivFin A).symm
  refine ⟨_,a ∘ e,fun i => ⟨_,(e i).1.property,rfl⟩,?_⟩
  rw [show ∑ i, (a ∘ e) i = ∑ i, a i from e.sum_comp a]
  unfold A a
  rw [Fintype.sum_sigma]
  simpa [nsmul_eq_mul] using Finset.sum_attach B.support (fun R => (l R : ℝ) * B R)

theorem coeff_le_one (h : LC K B) (P : Prime X) : B P ≤ 1 := by
  obtain ⟨d,⟨L,_,hl,he⟩,hd⟩ := h.2.2 X h.2.1.1 (.identity X) P
  have heq := identityCoeff _ _ he
  rw [Finsupp.add_apply,hl P P rfl] at heq
  linarith

variable [IsAlgClosed k] {p : ℕ} [CharP k p]

theorem bare_plt (hp : p.Prime) (hf : QFactorial X)
    (h : Dlt K (P.divisor+B)) (hb : 0 ≤ B) : Plt K P.divisor := by
  have hP : 0 ≤ P.divisor := fun Q => by simp [Prime.divisor,Finsupp.single_apply]; split <;> simp
  have hd := dlt_lower h (realCartierOfFactorial hf (K+P.divisor)) hP (le_add_of_nonneg_right hb)
  have hu : ∀ Q, P.divisor Q = 1 ↔ Q = P := by
    intro Q
    by_cases he : Q = P
    · simp [he,Prime.divisor]
    simp [Prime.divisor,Finsupp.single_apply,he,Ne.symm he]
  have hz := dlt_unique hp hd hu
  refine ⟨hd.1,fun T ht a E he d hl => ?_⟩
  obtain ⟨u,hu,hn⟩ := hd.1.2.2 T ht a E
  obtain rfl := discrepancyUnique hd.1.2.1 ht hu hl
  exact hn.lt_of_ne (fun h0 => he (by rw [hz T ht a E (h0.symm ▸ hl),P.property]))

variable [InductionBound.{u} p]

theorem marked_bound (hp : p.Prime) (hr : InScope p X) (hf : QFactorial X)
    (h : Dlt K (P.divisor+B)) (hb : 0 ≤ B) {N : PrimeNormalization P}
    {L G : Divisor N.T} (hg : IsDifferent N K B L G) (hl : LC L G) (Q : Prime N.T) :
    G Q ∈ differences (insert 0 (Set.range (P.divisor+B))) ∧
    ∀ R S : Prime X, B R = 1 → B S = 1 → N.ν Q.val ∈ R.locus → N.ν Q.val ∈ S.locus → R = S := by
  have h₀ := bare_plt hp hf h hb
  obtain ⟨K',he,hs,_⟩ := hg.2
  obtain ⟨D,hD⟩ := restrictAdjoint hp hr.inRange K 0 (by simpa using h₀.1) rfl N K' L he hs
  obtain ⟨m,l,hm,hd,hval,hpos⟩ := markedDifferent hp hr.inRange K B h₀ hf hb hg.1 N L D G
    ⟨rfl,K',he,hs,hD⟩ hg Q
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum : ∑ R ∈ B.support, (l R : ℝ) * B R ≤ 1 := by
    apply (div_le_div_iff_of_pos_right hm').mp
    linarith only [hval,hd,coeff_le_one hl Q]
  refine ⟨?_,?_⟩
  · obtain ⟨n,b,hb',he⟩ := repeats (B := B) l
    refine .inr ⟨m,n,b,hm,fun i => ?_,he.trans_le hsum,?_⟩
    · obtain ⟨R,hR,hRi⟩ := hb' i
      have hn : P ≠ R := fun h => Finsupp.mem_support_iff.mp hR (h ▸ hg.1)
      exact .inr ⟨R,by simp [Prime.divisor,Finsupp.single_apply,hn,hRi]⟩
    rw [he,hval,hd,sub_div]
    abel
  intro R S hR hS hr hs
  by_contra hne
  have hR' : R ∈ B.support := Finsupp.mem_support_iff.mpr (by rw [hR]; exact one_ne_zero)
  have hS' : S ∈ B.support := Finsupp.mem_support_iff.mpr (by rw [hS]; exact one_ne_zero)
  have ha : (1 : ℝ) ≤ l R := by exact_mod_cast (hpos R hR').mpr hr
  have hb' : (1 : ℝ) ≤ l S := by exact_mod_cast (hpos S hS').mpr hs
  have hle : ∑ T ∈ ({R,S} : Finset (Prime X)), (l T : ℝ)*B T ≤ 1 :=
    by
      refine le_trans ?_ hsum
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro A hA
        rcases Finset.mem_insert.mp hA with rfl|h
        · exact hR'
        rw [Finset.mem_singleton.mp h]; exact hS'
      · exact fun T _ _ => mul_nonneg (Nat.cast_nonneg _) (hb T)
  simp [hne,hS,hR] at hle
  linarith only [ha,hb',hle]

theorem reduced_floor (hp : p.Prime) (hr : InScope p X) (hf : QFactorial X) (h : Dlt K (P.divisor+B))
    (hP : B P = 0) (N : Normalization P.locus) (G : Divisor N.T)
    (he : FloorLocus G = N.map ⁻¹' FloorLocus B)
    (hu : ∀ Q : Prime N.T, ∀ R S : Prime X, B R = 1 → B S = 1 →
      N.map Q.val ∈ R.locus → N.map Q.val ∈ S.locus → R = S) :
    QCartier (G-Fraction G) := by
  have hP' : (P.divisor+B) P = 1 := by simp [Prime.divisor,hP]
  have hs : Stratum (P.divisor+B) P.locus := by
    refine ⟨{P},Finset.singleton_nonempty P,?_,isIrreducible_singleton.closure,?_,?_⟩
    · simpa using hP'
    · simp
    · exact fun _ _ hs _ => hs P (Finset.mem_singleton_self P)
  let I := B.support.filter (fun R => B R = 1)
  have hI (R) : R ∈ I ↔ B R = 1 := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h =>
      Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_,h⟩⟩
    exact h.trans_ne one_ne_zero
  have cut (R : Prime X) : ∃ D : Divisor N.T, QCartier D ∧
      ∀ Q : Prime N.T, D Q = if B R = 1 ∧ N.map Q.val ∈ R.locus then 1 else 0 := by
    by_cases hRunit : B R = 1
    · have hne : P ≠ R := fun he => one_ne_zero (hRunit.symm.trans (he ▸ hP))
      obtain ⟨D,hd,_,hs,hc⟩ := unitCuts_range hp hr hf K _ h _ hs N R
        (by simp [Prime.divisor,Finsupp.single_apply,hne,hRunit])
        (fun h => hne (prime_locus_unique (h (subset_closure (Set.mem_singleton _)))))
      refine ⟨D,hd,fun Q => ?_⟩
      have hm : Q ∈ D.support ↔ N.map Q.val ∈ R.locus := by rw [support_prime_iff,hs]; rfl
      by_cases hq : Q ∈ D.support
      · rw [ite_eq_left ⟨hRunit,hm.mp hq⟩]
        exact (hc Q hq).1
      rw [ite_eq_right (fun h => hq (hm.mpr h.2))]
      exact Finsupp.notMem_support_iff.mp hq
    exact ⟨0,⟨1,one_pos,by rw [one_smul]; exact (restrict_zero (𝟙 N.T.S)).1⟩,
      fun Q => by simp [hRunit]⟩
  choose D hd hD using cut
  suffices G-Fraction G = ∑ R ∈ I, D R by rw [this]; exact qCartier_sum I D (fun R _ => hd R)
  ext Q
  have heq : G Q = 1 ↔ N.map Q.val ∈ FloorLocus B := by rw [unit_iff_floor,he]; rfl
  rw [Finsupp.sub_apply,Fraction,Finsupp.filter_apply,Finset.sum_apply']
  by_cases hg : G Q = 1
  · obtain ⟨R,hR,hq⟩ := Set.mem_iUnion₂.mp (heq.mp hg)
    rw [Finset.sum_eq_single_of_mem R ((hI R).mpr hR)]
    · rw [ite_eq_right (not_not.mpr hg),sub_zero,hg,hD,ite_eq_left ⟨hR,hq⟩]
    intro S hS hne
    rw [hD,ite_eq_right]
    exact fun h => hne (hu Q S R h.1 hR h.2 hq)
  rw [ite_eq_left hg,sub_self]
  symm
  apply Finset.sum_eq_zero
  intro R _
  rw [hD,ite_eq_right]
  exact fun h => hg (heq.mpr (Set.mem_iUnion₂.mpr ⟨R,h.1,h.2⟩))

theorem prime_adjoint (hp : p.Prime) (hr : InScope p X) (hf : QFactorial X)
    (h : Dlt K B) (hP : B P = 1) (N : Normalization P.locus) :
    ∃ L G, Dlt L G ∧ Restricts N.map (K+B) (L+G) ∧ QCartier (G-Fraction G) ∧
      (∀ T : Set N.T.S, Stratum G T ↔ Stratum B (N.map '' T) ∧ N.map '' T ⊂ P.locus) ∧
      FloorLocus G = N.map ⁻¹' FloorLocus (B-P.divisor) ∧
      ∀ Q : Prime N.T, G Q ∈ differences (insert 0 (Set.range B)) := by
  let D := B-P.divisor
  have he : B = P.divisor+D := by unfold D; abel
  have hd : D P = 0 := by simp [D,Prime.divisor,hP]
  have hD : 0 ≤ D := by
    intro R
    by_cases he : P = R
    · subst R
      exact hd.ge
    simpa [D,Prime.divisor,Finsupp.single_apply,he] using h.1.1 R
  let M : PrimeNormalization P :=
    ⟨N.V,N.T,N.i,N.closed,N.base,N.image,N.a,N.finite,N.normal⟩
  rw [he] at h ⊢
  obtain ⟨L,G,hg,hl⟩ := lcAdjunction hp hr.inRange K D h.1 hd M
  obtain ⟨hdlt,_,hc,hfloor⟩ := dltAdjunction hp hr.inRange K D h hd hf M L G hg
  have hb := marked_bound hp hr hf h hD hg hl
  exact ⟨L,G,hdlt,restricts_adj h.1.2.1.1 hg,
    reduced_floor hp hr hf h hd N G hfloor (fun Q => (hb Q).2),hc,by simpa [add_comm] using hfloor,fun Q => (hb Q).1⟩

end BCHM.Directed
end

/-! Restoration on the normalized strata occurring in iterated adjunction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1 Strata
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]
    {X W : Variety k} {K B : Divisor X} {L G : Divisor W}

theorem generic_regular_normalized (hp : p.Prime) (hr : InScope p X)
    (hf : QFactorial X) (h : Dlt K B) {Z : Set X.S} (hz : Stratum B Z)
    (N : Normalization Z) (y : N.T.S) (hy : Stratum B (N.map '' closure {y})) :
    IsRegularLocalRing (N.T.S.presheaf.stalk y) := by
  have := N.closed
  have := N.finite
  have : AlgebraicGeometry.IsFinite N.map := by unfold Normalization.map; infer_instance
  rw [image_closure _ N.map.isClosedMap] at hy
  have hreg : IsRegularLocalRing (N.V.S.presheaf.stalk (N.a.f y)) :=
    regular_stratum h.1.2.1.1 N.i (by rw [N.image]; exact hz) _
      (generic_snc hp hr hf h _ hy)
  have := iso_stalk N.a y (finite_regular_iso N.a N.finite _ hreg)
  exact IsRegularLocalRing.of_ringEquiv (asIso (N.a.f.stalkMap y)).commRingCatIsoToRingEquiv

theorem restore_on_stratum (hp : p.Prime) (hr : InScope p X)
    (hf : QFactorial X) (h : Dlt K B) {Z : Set X.S} (hz : Stratum B Z)
    (N : Normalization Z) (hN : InScope p N.T)
    {L G : Divisor N.T} (hG : Dlt L G) (hq : QCartier (G-Fraction G))
    (hc : ∀ T : Set N.T.S, Stratum G T → Stratum B (N.map '' T)) :
    ∃ (T : Variety k) (a : Modification T N.T) (M F : Divisor T),
      Small a ∧ QFactorial T ∧ Dlt M F ∧ PushesTo a M L ∧ PullsTo a (L+G) (M+F) ∧
      ∀ x : N.T.S, Stratum G (closure {x}) ∨ Order.coheight x ≤ 2 → IsoAt a.f x := by
  obtain ⟨T,a,M,F,hs,hf',hd,hM,hP,hi⟩ := factorialize_floor hp hN hG hq
  exact ⟨T,a,M,F,hs,hf',hd,hM,hP,fun x hx => hi x (hx.imp_left fun hx' =>
    generic_regular_normalized hp hr hf h hz N x (hc _ hx'))⟩

end BCHM.Directed
end

/-! Zero discrepancy forces the centre into the generic SNC strata.
The valuation bound gives maximality, and a perturbation of a single
nonunit component excludes its presence at that centre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {X W : Variety k} {K B : Divisor X} {L G : Divisor W}

private theorem smooth_unit (h : SubPair K B) (hs : ∀ x, SNCAt B x)
    (hb : ∀ P, B P ≤ 1) (hw : IsNormal W.S) (a : Modification W X) (E : Prime W)
    (hd : LogDiscrepancy a K B E 0) (P : Prime X) (hn : B P ≠ 0)
    (hP : a.f E.val ∈ P.locus) : B P = 1 := by
  by_contra hne
  let t := 1-B P
  have ht : 0 < t := sub_pos.mpr ((hb P).lt_of_ne hne)
  have hr := fun x => (hs x).1
  have hc := Dilution.primeCartierOnRegular h.1 hr P
  have hq : QCartier P.divisor := ⟨1,one_pos,by rwa [one_smul]⟩
  have hpos : 0 ≤ P.divisor :=
    fun Q => by simp [Prime.divisor,Finsupp.single_apply]; split <;> simp
  obtain ⟨H,hH,_,_⟩ := pullbackExists h.1 hw a _ (realOfQ hq)
  have he : 0 < H E := by
    apply lt_of_le_of_ne ((hH E).nonneg h.1 hpos)
    apply Ne.symm
    apply (in_support (D := H) E).mp
    rw [Graphs.pull_support_eq h.1 hw hq hpos hH]
    exact Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr (by simp [Prime.divisor]),hP⟩
  have hl : SubLC K (B+t • P.divisor) := by
    have h' : SubPair K (B+t • P.divisor) :=
      ⟨h.1,h.2.1,Dilution.realCartierOnRegular h.1 hr _⟩
    refine (sncSubLC _ _ h' (fun x => snc_of_subset _ B ?_ x (hs x))).mpr ?_
    · intro Q hQ hQ'
      exact hQ (by simp [hQ',Prime.divisor,show P ≠ Q from fun he => hn (he ▸ hQ')])
    · intro Q
      by_cases hu : P = Q
      · subst Q; simp [Prime.divisor,t]
      simpa [Prime.divisor,hu] using hb Q
  obtain ⟨L,hl',hL,hc'⟩ := hd
  have heq := hc'.add_smul (hH E) t
  rw [add_assoc] at heq
  have hlt := lc_bound hl hw hl' hL heq
  linarith only [hlt,mul_pos ht he]

theorem zero_stratum (hp : p.Prime) (h : Dlt K B) (v : Place X)
    (hd : LogDiscrepancy v.a K B v.E 0) : Stratum B (closure {v.center}) := by
  have hfrac : 0 ≤ Fraction B := by
    intro P
    by_cases he : B P = 1
    · simp [Fraction,he]
    simpa [Fraction,he] using h.1.1 P
  obtain ⟨W,a,L,G,hsub,hl,hg,hs,hb,_,hiso,_⟩ :=
    resolve_dlt_pencil_iso hp h 0 realZero le_rfl hfrac
  have hx := h.1.2.1
  have hw := hsub.1
  obtain ⟨T,r,s,ht,hcomm⟩ := commonModel hx.1 a v.a
  obtain ⟨F,hF⟩ := (s.primeOver v.normal v.E).exists
  have hlog := (crepantDiscrepancy a r (composeModification s v.a) hcomm ht
    K B L G hx hsub hl hg F 0).mpr (discrepancyOver hx hd s ht F hF)
  have he : a.f (r.f F.val) = v.center := by
    rw [← Scheme.Hom.comp_apply,hcomm,Scheme.Hom.comp_apply,hF]
    rfl
  have hi : IsoAt a.f (a.f (r.f F.val)) := by rw [he]; exact hiso v hd
  let J := B.support.filter fun P => B P = 1 ∧ v.center ∈ P.locus
  have hJ : J.Nonempty := by
    obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp (zeroInFloor hp h v hd)
    exact ⟨P,Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (hP.trans_ne one_ne_zero),hP,hxP⟩⟩
  refine stratum_point.mpr ⟨J,hJ,fun P hP => (Finset.mem_filter.mp hP).2,?_⟩
  intro y hy hkeep
  obtain ⟨z,rfl⟩ := Resolution.surjective a y
  rw [← he] at hy ⊢
  have hz := specializes_of_iso a hi hy
  apply congrArg a.f
  apply zero_maximal hp hsub hs hb T ht r F hlog z hz
  intro Q hQ hxQ
  have hG := smooth_unit hsub hs hb ht r F hlog Q hQ hxQ
  have hspec := specializes_iff_mem_closure.mpr hxQ
  let P : Prime X := ⟨_,codim_of_iso a Q (iso_gen a hi hspec)⟩
  have hc := NV.pullPush a hx.1 hg P Q rfl
  rw [Finsupp.add_apply,Finsupp.add_apply,hl P Q rfl] at hc
  have hP : B P = 1 := (add_left_cancel hc).symm.trans hG
  have hP' : v.center ∈ P.locus := by rw [← he]; exact (hspec.map a.f.continuous).mem_closure
  have hmem := hkeep P (Finset.mem_filter.mpr
    ⟨Finsupp.mem_support_iff.mpr (hP.trans_ne one_ne_zero),hP,hP'⟩)
  exact (specializes_of_iso a (iso_gen a hi hz) (specializes_iff_mem_closure.mpr hmem)).mem_closure

end BCHM.Directed
end

/-! The map of normalized strata on a birational model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Directed
open Strata
variable {k : Type u} [Field k] {X W Y : Variety k}
private theorem normalized_lift (a : Modification W X) (hw : IsNormal W.S)
    (b : Modification Y X) (hb : AlgebraicGeometry.IsFinite b.f) :
    ∃ c : Modification W Y, c.f ≫ b.f = a.f := by
  obtain ⟨T,r,s,he,hcl⟩ := Resolution.graph a b
  have hr : AlgebraicGeometry.IsFinite r.f := by
    rw [← pullback.lift_fst r.f s.f he]
    infer_instance
  have hri := isIso_of_isIntegralHom_of_isBirational_of_isNormal r.f r.birational
  let q := inv r.f ≫ s.f
  have hq : r.f ≫ q = s.f := IsIso.hom_inv_id_assoc _ _
  have hp : ProjectiveOver q := by
    refine ⟨IsProjectiveMorphism.of_iso (asIso r.f) (Iso.refl Y.S) (by simpa using hq)
      s.projective.1,?_⟩
    rw [← cancel_epi r.f,← Category.assoc,hq,s.projective.2,r.projective.2]
  obtain ⟨c,hc⟩ := Resolution.modification_of_birational q hp
    (Resolution.birational_of_section r.f q (by rw [hq]; exact s.birational))
  exact ⟨c,by rw [hc,← cancel_epi r.f,← Category.assoc,hq,he]⟩

open Scheme.IdealSheafData in
theorem normalized_modification {Z : Set X.S} (N : Normalization Z)
    (hW : IsNormal W.S) (f : W.S ⟶ X.S) (hp : ProjectiveOver f)
    (hZ : closure {f (genericPoint W.S)} = Z)
    (hf' : Function.Surjective (f.stalkMap (genericPoint W.S))) :
    ∃ b : Modification W N.T, f = b.f ≫ N.map := by
  have := N.closed
  have him : Set.range f ⊆ Set.range N.i := by
    rw [N.image,← hZ]
    rintro _ ⟨x,rfl⟩
    exact specializes_iff_mem_closure.mp ((genericPoint_specializes x).map f.continuous)
  have hker : N.i.ker ≤ f.ker := by
    rw [← map_bot f,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,map_vanishingIdeal,
      ← le_support_iff_le_vanishingIdeal,Closeds.closure_le,Closeds.coe_top,Set.image_univ]
    exact him.trans N.i.range_subset_ker_support
  let g := IsClosedImmersion.lift N.i f hker
  have hg : g ≫ N.i = f := IsClosedImmersion.lift_fac N.i f hker
  have gen : g (genericPoint W.S) = genericPoint N.V.S := by
    refine (Specializes.antisymm ?_ (genericPoint_specializes _)).eq
    apply specializes_iff_mem_closure.mpr
    rw [N.i.isClosedEmbedding.isEmbedding.closure_eq_preimage_closure_image]
    simp only [Set.mem_preimage,Set.image_singleton]
    rw [← Scheme.Hom.comp_apply,hg,hZ]
    exact N.image.subset (Set.mem_range_self _)
  have hiso : IsIso (g.stalkMap (genericPoint W.S)) := by
    rw [← hg,Scheme.Hom.stalkMap_comp] at hf'
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_,?_⟩
    · have h : IsField (N.V.S.presheaf.stalk (g (genericPoint W.S))) := by
        rw [gen]; exact Field.toIsField N.V.S.functionField
      let _ := h.toField
      exact RingHom.injective (g.stalkMap (genericPoint W.S)).hom
    · intro z
      obtain ⟨u,hu⟩ := hf' z
      exact ⟨N.i.stalkMap _ u,hu⟩
  have hpg : ProjectiveOver g := by
    refine ⟨IsProjectiveMorphism.of_comp g N.i (by rw [hg]; exact hp.1),?_⟩
    rw [← N.base,← Category.assoc,hg,hp.2]
  obtain ⟨d,hd⟩ := Resolution.modification_of_birational g hpg (Resolution.generic_birational g gen hiso)
  obtain ⟨b,hb⟩ := normalized_lift d hW N.a N.finite
  exact ⟨b,by rw [Normalization.map,← Category.assoc,hb,hd,hg]⟩

theorem iso_of_finite_composition {V : Variety k} (a : Modification W X)
    (b : Modification Y V) (f : Y.S ⟶ W.S)
    (hv : IsNormal V.S) [AlgebraicGeometry.IsFinite f]
    (y : Y.S) (he : ∀ t, b.f t = b.f y → a.f (f t) = a.f (f y))
    (hi : IsoAt a.f (a.f (f y))) :
    IsoAt b.f (b.f y) := by
  have := V.compact
  have : AlgebraicGeometry.IsNoetherian V.S := ⟨⟩
  have := isProper_of_isProjectiveMorphism b.f b.projective.1
  have := IsNormal.stalk_normal (b.f y)
  apply exists_isIso_restrict_of_finite_fiber_of_normal b.f b.birational (b.f y)
  apply (f.finite_preimage_singleton (f y)).subset
  intro t ht
  exact (iso_injective a hi (he t ht)).symm

end BCHM.Directed
end

/-! Crepant descent at the last normalization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {X Y W : Variety k} {D : Divisor X} {L G : Divisor W}

theorem descend_adjoint (hp : p.Prime) (a : Modification W Y)
    (hy : IsNormal Y.S) (h : Dlt L G) (hf : IsNormal X.S) {f : Y.S ⟶ X.S}
    (hr : Restricts (a.f ≫ f) D (L+G))
    (hi : ∀ x, Stratum G (closure {x}) → IsoAt a.f (a.f x)) :
    ∃ K B, Dlt K B ∧ Restricts f D (K+B) ∧ PushesTo a L K ∧ PushesTo a G B ∧
      PullsTo a (K+B) (L+G) := by
  have hw := h.1.2.1.1
  obtain ⟨H,hres,hh⟩ := descend_restriction hf a hr
  obtain ⟨K,hK,hpush⟩ := Scaling.canonical_down a hw hy h.1.2.1.2.1
  let B := H-K
  have hKB : K+B = H := add_sub_cancel _ _
  have hB : PushesTo a G B := by
    intro P E he
    have h₁ := NV.pullPush a hy hh P E he
    rw [Finsupp.add_apply,hpush P E he] at h₁
    exact add_left_cancel (h₁.trans (show K P + B P = H P from
      congrArg (fun F : Divisor Y => F P) hKB).symm)
  have hl : PullsTo a (K+B) (L+G) := hKB.symm ▸ hh
  have hs : SubPair K B := by
    refine ⟨hy,hK,?_⟩
    rw [hKB]
    obtain ⟨n,c,A,R,hR,_,e⟩ := hres
    exact ⟨n,c,R,fun i => (hR i).2.1,e⟩
  have : IsProper a.f := isProper_of_isProjectiveMorphism _ a.projective.1
  obtain ⟨V,hV,hzero⟩ := h.2
  have hopen : IsOpen {z | IsoAt a.f z} := by
    refine isOpen_iff_forall_mem_open.mpr fun z hz => ?_
    obtain ⟨U,hU,hI⟩ := hz
    exact ⟨U,fun y hy => ⟨U,hy,hI⟩,U.isOpen,hU⟩
  let O : Y.S.Opens := ⟨(a.f '' (V : Set W.S)ᶜ)ᶜ ∩ {z | IsoAt a.f z},
    ((a.f.isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl).inter hopen⟩
  refine ⟨K,B,⟨⟨?_,subLCDescends a hw K B L G hs hpush hl h.1.2⟩,
    O,?_,?_⟩,by rw [hKB]; exact hres,hpush,hB,hl⟩
  · intro P
    obtain ⟨E,he⟩ := (a.primeOver hy P).exists
    rw [← hB P E he]
    exact h.1.1 E
  · intro y hy'
    obtain ⟨x,rfl⟩ := Resolution.surjective a y
    exact snc_down a hy hB x hy'.2 (hV x (by_contra fun hn => hy'.1 ⟨x,hn,rfl⟩))
  · intro T ht b E hd
    obtain ⟨U,r,s,hu,hcomm⟩ := commonModel hy a b
    obtain ⟨F,hF⟩ := (s.primeOver ht E).exists
    have he : a.f (r.f F.val) = b.f E.val := by
      rw [← Scheme.Hom.comp_apply,hcomm,Scheme.Hom.comp_apply,hF]
    have hlog := (crepantDiscrepancy a r (composeModification s b) hcomm hu
      K B L G hs h.1.2.1 hpush hl F 0).mpr
      (discrepancyOver hs (v := ⟨T,ht,b,E⟩) hd s hu F hF)
    have hI := hi _ (zero_stratum hp h ⟨U,hu,r,F⟩ hlog)
    have hmem := hzero U hu r F hlog
    rw [← he]
    refine ⟨?_,hI⟩
    rintro ⟨x,hx,hx'⟩
    exact hx ((iso_injective a hI hx') ▸ hmem)

end BCHM.Directed
end
