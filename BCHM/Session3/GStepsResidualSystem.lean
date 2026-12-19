module

public import BCHM.Session3.GStepsIndexBoundary
public import BCHM.Session3.GStepsIndexRestriction
public import BCHM.Session3.GStepsSamples
import BCHM.Session2.Residues
import BCHM.Session2.AdjunctionRestriction
import BCHM.Session4.StageRestrict
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Residual members on the normalized floor. Linear combinations
on the floor lift by using the same coefficients on the original
generators and a common rational denominator of minimal order. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Bounded Inversion
variable {k : Type u} [Field k] {X T U : Variety k} {Y : Chart T}
    {P : Prime X} {N : PrimeNormalization P} {D : Divisor X} {H : Divisor N.T}
    {r : ℕ} {I : Finset T.F} {g : Fin r → T.F} {G : Fin r → Divisor Y.Y}

theorem proper_zero (N : PrimeNormalization P) : ProperRestriction N.ν 0 0 :=
  ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simp,
    fun _ => ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simp⟩⟩

theorem proper_smul (h : ProperRestriction N.ν D H) (t : ℝ) :
    ProperRestriction N.ν (t • D) (t • H) := by
  simpa using add_proper (proper_zero N) h t

theorem proper_sum {ι : Type*} {D : ι → Divisor X} {H : ι → Divisor N.T}
    (h : ∀ i, ProperRestriction N.ν (D i) (H i)) (J : Finset ι) :
    ProperRestriction N.ν (∑ i ∈ J, D i) (∑ i ∈ J, H i) := by
  induction J using Finset.induction_on with
  | empty => simpa using proper_zero N
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    simpa using add_proper (h i) ih 1

theorem residual_integral {f : T.F} {D : Divisor Y.Y} (h : Residual Y f D) :
    D Y.S = 0 ∧ IntegralDiv D := by
  have h0 : D Y.S = 0 := by
    have he := h.2.2 Y.S
    simpa [Prime.divisor,Chart.v] using he
  refine ⟨h0,fun P => ?_⟩
  by_cases e : Y.S = P
  · subst P; exact ⟨0,by simp [h0]⟩
  exact ⟨ord P (Y.ι f),by simpa [Prime.divisor,Finsupp.single_apply,e] using h.2.2 P⟩

theorem restrict_effective (hx : IsNormal X.S) (N : PrimeNormalization P)
    (hd : QCartier D) (he : 0 ≤ D) (hz : D P = 0) :
    ∃ H : Divisor N.T, 0 ≤ H ∧ QCartier H ∧ ProperRestriction N.ν D H := by
  obtain ⟨m,hm,hc⟩ := hd
  have hn : N.ν (genericPoint N.T.S) ∉ support (m • D) := by
    rw [(generic_prime N).1,Index.in_support]
    simp [hz]
  obtain ⟨J,hJ,hr,hpos,-⟩ := BPF.properEffectiveCartier N.normal hx hc (nsmul_nonneg he m) hn
  have hn' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine ⟨(m:ℝ)⁻¹ • J,smul_nonneg (by positivity) hpos,⟨m,hm,?_⟩,?_⟩
  · rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ hn']
    exact hJ.2.1
  · have h := proper_smul hr (m:ℝ)⁻¹
    rwa [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hn'] at h

attribute [local instance] Variety.scalars

theorem scalar_residue (i : U.S ⟶ X.S) (hi : i ≫ X.toSpec = U.toSpec) (c : k) :
    RestrictsFunction i (scalar X c) (scalar U c) := by
  let η := genericPoint U.S
  let t := (Scheme.ΓSpecIso (.of k)).inv c
  refine ⟨X.S.presheaf.germ ⊤ (i η) trivial (X.toSpec.appTop t),
    X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _,?_⟩
  refine (i.germ_stalkMap_apply ⊤ η (Opens.mem_top _) (X.toSpec.appTop t)).trans ?_
  change _ = U.S.germToFunctionField ⊤ (U.toSpec.appTop t)
  rw [← hi,Scheme.Hom.comp_appTop]
  rfl

theorem in_span (I : Finset T.F) :
    spanOf T I = (Submodule.span k (I : Set T.F) : Set T.F) := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    simp only [scalar,← Algebra.smul_def]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span hi)
  · intro hx
    obtain ⟨a,_,ha⟩ := Submodule.mem_span_finset.mp hx
    exact ⟨a,by simpa only [scalar,← Algebra.smul_def] using ha.symm⟩

private theorem span_lift (N : PrimeNormalization Y.S)
    (hg : ∀ i, g i ∈ spanOf T I ∧ Y.v (g i) = idealOrder I Y.v ∧ Residual Y (g i) (G i))
    (o : Fin r) {u : Fin r → N.T.F}
    (hu : ∀ i, RestrictsFunction N.ν (Y.ι (g i) / Y.ι (g o)) (u i))
    (s : N.T.F) (hs : s ∈ Submodule.span k (Set.range u)) :
    ∃ f ∈ spanOf T I, RestrictsFunction N.ν (Y.ι f / Y.ι (g o)) s ∧
      ∀ Q : Prime Y.Y, Q ≠ Y.S → Y.ι f ≠ 0 → 0 ≤ ord Q (Y.ι f) := by
  rw [in_span]
  have hx := Y.data.2.1.1.2.1.1
  induction hs using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨i,rfl⟩ := hx'
    refine ⟨_,(in_span I).le (hg i).1,hu i,fun Q hQ _ => ?_⟩
    have he := (hg i).2.2.2.2 Q
    have h : G i Q = (ord Q (Y.ι (g i)) : ℝ) := by
      simpa [Prime.divisor,Finsupp.single_apply,hQ.symm] using he
    exact_mod_cast (show (0:ℝ) ≤ (ord Q (Y.ι (g i)):ℝ) from ((hg i).2.2.1 Q).trans_eq h)
  | zero =>
    refine ⟨0,Submodule.zero_mem _,?_,fun _ _ h => (h (map_zero _)).elim⟩
    rw [map_zero,zero_div]
    exact ⟨0,map_zero _,map_zero (N.ν.stalkMap _).hom⟩
  | add x y _ _ h h' =>
    obtain ⟨f,hf,hf',hf''⟩ := h
    obtain ⟨t,ht,ht',ht''⟩ := h'
    refine ⟨f+t,Submodule.add_mem _ hf ht,?_,fun Q hQ hne => ?_⟩
    · rw [map_add,add_div]
      exact Comparison.restrictAdd hf' ht'
    · rw [map_add] at hne ⊢
      by_cases h1 : Y.ι f = 0
      · rw [h1,zero_add] at hne ⊢; exact ht'' Q hQ hne
      by_cases h2 : Y.ι t = 0
      · rw [h2,add_zero] at hne ⊢; exact hf'' Q hQ hne
      have := primeStalkDVR hx Q
      exact (le_min (hf'' Q hQ h1) (ht'' Q hQ h2)).trans (Scheme.ord_add (x := Q.val) hne)
  | smul c x _ h =>
    obtain ⟨f,hf,hf',hf''⟩ := h
    refine ⟨scalar T c * f,?_,?_,fun Q hQ hne => ?_⟩
    · rw [scalar,← Algebra.smul_def]
      exact Submodule.smul_mem _ c hf
    · have hi : N.ν ≫ Y.Y.toSpec = N.T.toSpec := by
        rw [PrimeNormalization.ν,Category.assoc,N.overK,N.n.projective.2]
      rw [map_mul,Y.const,mul_div_assoc,Algebra.smul_def]
      exact Comparison.restrictMul (scalar_residue N.ν hi c) hf'
    · rw [map_mul,Y.const] at hne ⊢
      obtain ⟨hc,hf0⟩ := mul_ne_zero_iff.mp hne
      have hmem : scalar Y.Y c ∈ Submodule.span k ({1} : Set Y.Y.F) :=
        Submodule.mem_span_singleton.mpr ⟨c,by simp [scalar,Algebra.smul_def]⟩
      have he := (constantPrincipal _ hmem hc).2 Q
      have hz : ord Q (scalar Y.Y c) = 0 := Int.cast_eq_zero.mp he.symm
      unfold ord at hz
      rw [ord,Scheme.ord_mul hc hf0,hz,zero_add]
      exact hf'' Q hQ hf0

theorem principal_ratio {f t : T.F} {D E : Divisor Y.Y}
    (hf : Residual Y f D) (ht : Residual Y t E) (h : Y.v f = Y.v t) :
    Principal (D-E) (Y.ι f / Y.ι t) := by
  refine ⟨div_ne_zero hf.2.1 ht.2.1,fun Q => ?_⟩
  rw [ord,Scheme.ord_div _ hf.2.1 ht.2.1,Int.cast_sub]
  change _ = (ord Q (Y.ι f) : ℝ) - (ord Q (Y.ι t) : ℝ)
  rw [← hf.2.2,← ht.2.2,h,← Finsupp.sub_apply,add_sub_add_right_eq_sub]

private theorem recover (N : PrimeNormalization Y.S)
    (hg : ∀ i, g i ∈ spanOf T I ∧ Y.v (g i) = idealOrder I Y.v ∧ Residual Y (g i) (G i))
    (o : Fin r) {J : Divisor N.T} (hJ : ProperRestriction N.ν (G o) J)
    {u : Fin r → N.T.F}
    (hu : ∀ i, RestrictsFunction N.ν (Y.ι (g i) / Y.ι (g o)) (u i))
    (s : N.T.F) (hs : s ∈ Submodule.span k (Set.range u)) (hs0 : s ≠ 0) :
    ∃ (f : T.F) (D : Divisor Y.Y) (H : Divisor N.T),
      f ∈ spanOf T I ∧ Y.v f = idealOrder I Y.v ∧ Residual Y f D ∧
      0 ≤ H ∧ ProperRestriction N.ν D H ∧ Principal (H-J) s := by
  have hx := Y.data.2.1.1.2.1.1
  obtain ⟨f,hf,hu',hreg⟩ := span_lift N hg o hu s hs
  have hf0 : Y.ι f ≠ 0 := by
    intro h
    rw [h,zero_div] at hu'
    exact hs0 (Comparison.restrictUnique hu' ⟨0,map_zero _,map_zero (N.ν.stalkMap _).hom⟩)
  have ho := Adjunction.orderOfRestriction hx (generic_prime N).1 hu' hs0
  have he : Y.v f = Y.v (g o) := by
    rw [ord,Scheme.ord_div _ hf0 (hg o).2.2.2.1] at ho
    exact congrArg (fun z : ℤ => (z:ℝ)) (sub_eq_zero.mp ho)
  obtain ⟨F,hF,-⟩ := principalExists _ hf0
  let D := F - Y.v f • Y.S.divisor
  have hD : Residual Y f D := by
    refine ⟨fun Q => ?_,by rwa [show D + Y.v f • Y.S.divisor = F from sub_add_cancel _ _]⟩
    by_cases e : Q = Y.S
    · subst Q; simp [D,hF.2,Chart.v,Prime.divisor]
    simpa [D,hF.2,Prime.divisor,Finsupp.single_apply,Ne.symm e] using
      (show (0 : ℝ) ≤ (ord Q (Y.ι f) : ℝ) by exact_mod_cast hreg Q e hf0)
  obtain ⟨H,hH,_,hr⟩ := restrict_effective hx N (Y.data.1 _ (residual_integral hD).2)
    hD.1 (residual_integral hD).1
  refine ⟨f,D,H,hf,he.trans (hg o).2.1,hD,hH,hr,?_⟩
  exact Index.restrict_principal hx
    (by simpa only [neg_one_smul,sub_eq_add_neg] using add_proper hr hJ (-1))
    (principal_ratio hD (hg o).2.2 he) hu' hs0

/-- Use the finite subspace spanned by leading residues of the selected
members. Every member of this subspace comes from an order-minimal member
of the original generating space, including after taking new averages. -/
theorem residual_mark (N : PrimeNormalization Y.S) (hr : 0 < r)
    (hg : ∀ i, g i ∈ spanOf T I ∧ Y.v (g i) = idealOrder I Y.v ∧ Residual Y (g i) (G i)) :
    ∃ (M : Mark N.T) (A : Fin r → Divisor N.T),
      (∀ i, ProperRestriction N.ν (G i) (A i) ∧
        ∃ s ∈ M.V, Principal (A i - M.G) s) ∧
      M.G = A ⟨0,hr⟩ ∧
      ∀ D : Divisor N.T, (∃ s ∈ M.V, Principal (D-M.G) s) →
        ∃ (f : T.F) (H : Divisor Y.Y), f ∈ spanOf T I ∧ Y.v f = idealOrder I Y.v ∧
          Residual Y f H ∧ ProperRestriction N.ν H D := by
  let o : Fin r := ⟨0,hr⟩
  have hx := Y.data.2.1.1.2.1.1
  choose A _ hq hA using fun i => restrict_effective hx N
    (Y.data.1 _ (residual_integral (hg i).2.2).2) (hg i).2.2.1
    (residual_integral (hg i).2.2).1
  have hl (i) := principal_ratio (hg i).2.2 (hg o).2.2
    ((hg i).2.1.trans (hg o).2.1.symm)
  have ho (i) : ord Y.S (Y.ι (g i) / Y.ι (g o)) = 0 := by
    apply Int.cast_eq_zero (α := ℝ) |>.mp
    rw [← (hl i).2,Finsupp.sub_apply,(residual_integral (hg i).2.2).1,
      (residual_integral (hg o).2.2).1,sub_self]
  choose u hu hu0 using fun i =>
    Adjunction.restrictionOfOrder hx (generic_prime N).1 (hl i).1 (ho i)
  let V := Submodule.span k (Set.range u)
  have hne : V ≠ ⊥ := by
    intro h
    have ho' : u o ∈ V := Submodule.subset_span ⟨o,rfl⟩
    exact hu0 o (by simpa [h] using ho')
  have he (s : N.T.F) (hs : s ∈ V) (hne : s ≠ 0) (Q : Prime N.T) :
      0 ≤ A o Q + (ord Q s : ℝ) := by
    obtain ⟨_,_,H,_,_,_,hH,_,hp⟩ := recover N hg o (hA o) hu s hs hne
    rw [← hp.2,Finsupp.sub_apply,add_sub_cancel]
    exact hH Q
  let M : Mark N.T := ⟨A o,V,Module.Finite.span_of_finite k (Set.finite_range u),hne,hq o,he⟩
  refine ⟨M,A,fun i => ⟨hA i,u i,Submodule.subset_span ⟨i,rfl⟩,?_⟩,rfl,?_⟩
  · exact Index.restrict_principal hx
      (by simpa only [M,neg_one_smul,sub_eq_add_neg] using add_proper (hA i) (hA o) (-1))
      (hl i) (hu i) (hu0 i)
  · rintro D ⟨s,hs,hp⟩
    obtain ⟨f,H,D',hf,hv,hH,_,hr',hp'⟩ := recover N hg o (hA o) hu s hs hp.1
    have heq : D-M.G = D'-M.G := Finsupp.ext fun Q => (hp.2 Q).trans (hp'.2 Q).symm
    exact ⟨_,_,hf,hv,hH,(sub_left_inj.mp heq).symm ▸ hr'⟩

end BCHM.Graphs.SystemGap
end
