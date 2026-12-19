module
public import BCHM.Session2.DilutionCharts
public import BCHM.Session2.DilutionStrata
public import BCHM.Session2.DilutionRegular
public import BCHM.Session2.DilutionChoice
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass from incidence and jet estimates on finitely many intersections
to a bound for a sum of moving divisors, independent of the number of terms. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Dilution
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
attribute [local instance] Variety.scalars

private theorem mapBound {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (f : A →+* B) [IsLocalHom f] (T : Set A) (h : ∀ t ∈ T, f t = 0)
    {z : A} {m n : ℕ} (hz : f z ∉ maximalIdeal B ^ m) (hmn : m ≤ n) :
    z ∉ Ideal.span T + maximalIdeal A ^ n := by
  have he : Ideal.span T ≤ (maximalIdeal B ^ m).comap f := by
    apply Ideal.span_le.mpr
    exact fun t ht => Ideal.mem_comap.mpr (by rw [h t ht]; exact zero_mem _)
  have hm : (maximalIdeal A).map f ≤ maximalIdeal B :=
    Ideal.map_le_iff_le_comap.mpr (fun t ht hu => ht (isUnit_of_map_unit f t hu))
  have he' : maximalIdeal A ^ n ≤ (maximalIdeal B ^ m).comap f := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact (Ideal.pow_right_mono hm n).trans (Ideal.pow_le_pow_right hmn)
  exact fun h' => hz (sup_le he he' h')

private theorem genericAvoidance (Y : Scheme.{u}) (f : Y ⟶ X.S) [IsClosedImmersion f] :
    ∃ S : Finset X.S, ∀ A : Divisor X, (∀ x ∈ S, x ∉ support A) →
      ∀ y : Y, ∃ z : Y, z ⤳ y ∧ f z ∉ support A := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  have : NoetherianSpace Y := f.isClosedEmbedding.isInducing.noetherianSpace
  have : Finite (irreducibleComponents Y) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let H := Set.finite_range fun C : irreducibleComponents Y => f (genericPoints.ofComponent C).val
  refine ⟨H.toFinset,?_⟩
  intro A ha y
  let C : irreducibleComponents Y :=
    ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y⟩
  exact ⟨_,(genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent,
    ha _ (H.mem_toFinset.mpr ⟨C,rfl⟩)⟩

def branchEquations (R : Divisor X) (x : X.S) : Set (X.S.presheaf.stalk x) :=
  {s | ∃ P : Prime X, R P = 1 ∧ x ∈ P.locus ∧ LocalEquation P.divisor x (Graphs.germ X x s)}

private theorem oneIntersection (hn : IsNormal X.S) (R : Divisor X) (hs : ∀ x, SNCAt R x)
    (J : Finset (Prime X)) (hj : J ⊆ R.support)
    (D : Divisor X) (hd : Cartier D)
    (V : Submodule k X.F) [Module.Finite k V] (hsec : ∀ s ∈ V, IsSection D ⊤ 1 s) :
    ∃ (b : ℕ) (S : Finset X.S), ∀ A : Divisor X, ∀ s ∈ V, Principal (A-D) s →
      (∀ w ∈ S, w ∉ support A) → ∀ x : X.S, IsClosed ({x} : Set X.S) →
      J = R.support.filter (fun P => x ∈ P.locus) →
      ∃ t : X.S.presheaf.stalk x, LocalEquation A x (Graphs.germ X x t) ∧
        t ∉ Ideal.span (branchEquations R x) + maximalIdeal _ ^ b := by
  let I := intersectionIdeal J
  let f := I.subschemeι
  obtain ⟨hy,hker⟩ := smoothIntersection R J (fun P hP => Finsupp.mem_support_iff.mp (hj hP)) hs
  obtain ⟨b,hb⟩ := restrictedSectionBound hn f hy D hd V hsec
  obtain ⟨S,hS⟩ := genericAvoidance I.subscheme f
  refine ⟨b,S,fun A s hs' hA havoid x hx hJ => ?_⟩
  have hm : x ∈ Set.range f := by
    rw [show Set.range f = (I.support : Set X.S) from Scheme.IdealSheafData.range_subschemeι I]
    apply (memIntersection J x).mpr
    intro P hP
    rw [hJ] at hP
    exact (Finset.mem_filter.mp hP).2
  obtain ⟨y,rfl⟩ := hm
  obtain ⟨t,ht,ht'⟩ := hb A s hs' hA y hx (hS A havoid y)
  refine ⟨t,ht,mapBound (f.stalkMap y).hom _ ?_ ht' le_rfl⟩
  rintro z ⟨P,hP,hPx,he⟩
  have hm : P ∈ J := by
    rw [hJ]
    exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by rw [hP];exact one_ne_zero),hPx⟩
  exact hker y P hm z he

theorem systemPointBound (hn : IsNormal X.S) (R : Divisor X) (hs : ∀ x, SNCAt R x)
    (D : Divisor X) (hd : Cartier D)
    (V : Submodule k X.F) [Module.Finite k V] (hsec : ∀ s ∈ V, IsSection D ⊤ 1 s) :
    ∃ (b : ℕ) (S : Finset X.S), ∀ A : Divisor X, ∀ s ∈ V, Principal (A-D) s →
      (∀ w ∈ S, w ∉ support A) → ∀ x : X.S, IsClosed ({x} : Set X.S) →
      ∃ t : X.S.presheaf.stalk x, LocalEquation A x (Graphs.germ X x t) ∧
        t ∉ Ideal.span (branchEquations R x) + maximalIdeal _ ^ b := by
  choose b S h using fun J : R.support.powerset =>
    oneIntersection hn R hs J.val (Finset.mem_powerset.mp J.property) D hd V hsec
  refine ⟨Finset.univ.sup b, Finset.univ.biUnion S, fun A s hs' ha hS x hx => ?_⟩
  let J : R.support.powerset :=
    ⟨_, Finset.mem_powerset.mpr (Finset.filter_subset (fun P => x ∈ P.locus) R.support)⟩
  obtain ⟨t,ht,ht'⟩ := h J A s hs' ha
    (fun w hw => hS w (Finset.mem_biUnion.mpr ⟨J,Finset.mem_univ _,hw⟩)) x hx rfl
  exact ⟨t,ht,fun hm => ht' (sup_le_sup (le_refl (Ideal.span (branchEquations R x)))
    (Ideal.pow_le_pow_right (Finset.le_sup (f := b) (Finset.mem_univ J))) hm)⟩

theorem limitBound {p b : ℕ} (hp : p.Prime) (hb : 0 < b) {v δ : ℝ}
    (h : ∀ e : ℕ, (((p^e-1)/b : ℕ) : ℝ) * v ≤ ((p^e-1 : ℕ) : ℝ) * δ) :
    v ≤ (b:ℝ) * δ := by
  by_contra! he
  have hpos := sub_pos.mpr he
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt ((b:ℝ) * |v| / (v-b*δ) + 1)
    (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  let q := p^e-1
  have hgt : (b:ℝ) * |v| < q * (v-b*δ) := by
    apply (div_lt_iff₀ hpos).mp
    unfold q
    rw [Nat.cast_sub (Nat.one_le_pow e p hp.pos), Nat.cast_pow,Nat.cast_one]
    exact lt_sub_iff_add_lt.mpr he
  have hq : (q:ℝ) = ((q%b:ℕ):ℝ) + b * ((q/b:ℕ):ℝ) := by
    exact_mod_cast (Nat.mod_add_div q b).symm
  have hr : ((q%b:ℕ):ℝ)*v ≤ (b:ℝ)*|v| :=
    (mul_le_mul_of_nonneg_left (le_abs_self v) (Nat.cast_nonneg (q % b))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt q hb).le) (abs_nonneg _))
  have hv : ((q/b:ℕ):ℝ)*v ≤ (q:ℝ)*δ := h e
  linarith only [hgt,hr,congrArg (· * v) hq,mul_le_mul_of_nonneg_left hv
    (show (0:ℝ) ≤ b by positivity)]

private theorem pullSum {ι : Type*} (s : Finset ι) (a : Modification W X)
    (E : Prime W) (A : ι → Divisor X) (w : ι → ℝ)
    (h : ∀ i, PullbackCoeff a (A i) E (w i)) :
    PullbackCoeff a (∑ i ∈ s, A i) E (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact ⟨⊤,0,Fin.elim0,Fin.elim0,trivial,fun i => Fin.elim0 i,by simp,by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    simpa only [one_smul,one_mul] using (h i).add_smul ih 1

theorem totalEstimate {ι : Type*} [Fintype ι] (hn : IsNormal X.S)
    (a : Modification W X) (E : Prime W)
    (A : ι → Divisor X) (hc : ∀ i, Cartier (A i)) (v δ : ℝ)
    (hv : PullbackCoeff a (∑ i, A i) E v) (hδ : 0 ≤ δ) (b d : ℕ)
    (hinc : ((Finset.univ : Finset ι).filter (fun i => a.f E.val ∈ support (A i))).card ≤ d)
    (h : ∀ i, ∀ r : ℝ, PullbackCoeff a (A i) E r → r ≤ b * δ) :
    v ≤ ((b*(d+1) : ℕ) : ℝ) * δ := by
  choose G hG _ using fun i => (hc i).pull hn a
  let w := fun i => G i E
  have he := hv.unique (pullSum Finset.univ a E A w (fun i => hG i E)) hn
  rw [he,← Finset.sum_filter_of_ne (p := fun i => a.f E.val ∈ support (A i))]
  · refine (Finset.sum_le_sum fun i _ => h i _ (hG i E)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hc' : (((Finset.univ : Finset ι).filter
        fun i => a.f E.val ∈ support (A i)).card : ℝ) ≤ (d : ℝ) + 1 := by
      exact_mod_cast hinc.trans (Nat.le_succ d)
    exact (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ (b:ℝ)*δ)).trans_eq (by ring)
  intro i _ hw
  by_contra hnot
  have hlocal : LocalEquation (A i) (a.f E.val) 1 := by
    refine equation_of_generization _ _ one_ne_zero fun P hp => ?_
    have hP : P ∉ (A i).support := fun hP => hnot (Set.mem_iUnion₂.mpr
      ⟨P,hP,specializes_iff_mem_closure.mp hp⟩)
    simp [Finsupp.notMem_support_iff.mp hP,ord]
  obtain ⟨U,hU,heq⟩ := hlocal
  exact hw (by simpa [ord,w] using (hG i E).unique (heq.pullCoeff a E hU) hn)

end BCHM.Dilution
end
