module

public import BCHM.Session3.GStepsSingle
public import BCHM.Session3.GStepsNoExtraction
import BCHM.Session4.AdjointPush
import BCHM.Session1.Linear
import Mathlib.Algebra.Group.Submonoid.Pointwise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Coefficients on a retained normalized prime

The replacement was made on the initial model. Its coefficient set is
finite on the entire sequence, even though the unrestricted base has
changed. A single application of the different formula consequently
gives well-founded coefficients for the normalized cuts.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session4 Session3 Directed
variable {k : Type u} [Field k] {W U X : Variety k} {s : Stage W} {P : Prime s.X}

def sums (I : Set ℝ) : Set ℝ := (AddSubmonoid.closure I : Set ℝ) ∩ Set.Iic 1

def coefficients (I : Set ℝ) : Set ℝ :=
  insert 1 ((fun x : ℝ × ℕ => 1-(1-x.1)/x.2) '' (sums I ×ˢ Set.Ici 1))

theorem coefficients_wf {I : Set ℝ} (hi : I.Finite) (h : ∀ x ∈ I, 0 ≤ x) :
    (coefficients I).IsWF := by
  have hs : (sums I).IsPWO :=
    (hi.isWF.isPWO.addSubmonoid_closure h).mono Set.inter_subset_left
  have hf : MonotoneOn (fun x : ℝ × ℕ => 1-(1-x.1)/x.2) (sums I ×ˢ Set.Ici 1) := by
    intro a ha b hb hab
    have hpos : (0:ℝ) < a.2 := Nat.cast_pos.mpr ha.2
    exact sub_le_sub_left (div_le_div₀ (sub_nonneg.mpr ha.1.2)
      (sub_le_sub_left hab.1 1) hpos (Nat.cast_le.mpr hab.2)) 1
  exact ((hs.prod (Set.isPWO_of_wellQuasiOrderedLE (Set.Ici (1:ℕ)))).image_of_monotoneOn
    hf).isWF.insert 1

theorem range_finite (B : Divisor X) : (Set.range B).Finite := by
  apply ((B.support.finite_toSet.image B).insert 0).subset
  rintro _ ⟨Q,rfl⟩
  by_cases h : B Q = 0
  · exact .inl h
  · exact .inr ⟨Q,Finsupp.mem_support_iff.mpr h,rfl⟩

/-- The actual adjunction divisor is a line bundle restriction of the
unmodified canonical representative. The principal adjustment made for
the residue is absorbed in a choice of trivialization. -/
theorem restrict_adjoint {N : PrimeNormalization P} (hx : IsNormal s.X.S)
    {K B : Divisor s.X} {L Θ : Divisor N.T} (h : IsDifferent N K B L Θ) :
    Restricts N.ν (K + (P.divisor + B)) (L+Θ) := by
  obtain ⟨_,K',⟨t,ht⟩,_,hr⟩ := h
  have eq (x : s.X.S) : LocalEquation (K'-K) x t := ⟨⊤,trivial,ht.1,fun Q _ => ht.2 Q⟩
  have hp : RestrictsCartier N.ν (K'-K) 0 := by
    refine ⟨cartier_of_frames (fun x => ⟨_,eq x⟩),(restrict_zero N.ν).2.1,
      t,1,eq _,one_ne_zero,fun Q => ⟨t,1,eq _,?_,one_ne_zero,by simp [ord]⟩⟩
    rw [div_self ht.1]
    exact ⟨1,map_one _,map_one (N.ν.stalkMap _).hom⟩
  have hp' : Restricts N.ν (K'-K) 0 :=
    ⟨1,fun _ => 1,fun _ => K'-K,fun _ => 0,fun _ => hp,by simp,by simp⟩
  have he := restrictLinear (restrictProper hx hr) hp' (-1)
  rw [smul_zero,add_zero,neg_one_smul,
    show K'+P.divisor+B+ -(K'-K) = K+(P.divisor+B) by abel] at he
  exact he

structure Cut (A : OpenReplacement s P) (N : PrimeNormalization P) where
  L : Divisor N.T
  Θ : Divisor N.T
  diff : IsDifferent N s.K (A.B - P.divisor) L Θ
  klt : KltPair L Θ

variable {A : OpenReplacement s P} {N : PrimeNormalization P}

def Cut.pair (T : Cut A N) : Pair k := ⟨N.T,T.L,T.Θ,T.klt⟩

theorem Cut.restrict (T : Cut A N) : Restricts N.ν (s.K+A.B) (T.L+T.Θ) := by
  simpa only [add_sub_cancel] using restrict_adjoint (s := s) A.pair.1.2.1.1 T.diff

variable [IsAlgClosed k] {p : ℕ} [CharP k p]

theorem cut_exists (hp : p.Prime) (hd : InRange p s.X) (A : OpenReplacement s P)
    (N : PrimeNormalization P) : Nonempty (Cut A N) := by
  have he : P.divisor+(A.B-P.divisor) = A.B := by abel
  have hb : (A.B-P.divisor) P = 0 := by simp [Prime.divisor,A.unit]
  have h : Dlt s.K (P.divisor+(A.B-P.divisor)) := by rw [he]; exact A.pair
  obtain ⟨L,Θ,hΘ,_⟩ := lcAdjunction hp hd _ _ h.1 hb N
  exact ⟨⟨L,Θ,hΘ,(dltAdjunction hp hd _ _ h hb s.fac N L Θ hΘ).2.1
    (by rw [he]; exact Single.plt A)⟩⟩

theorem Cut.bound (hp : p.Prime) (hd : InRange p s.X)
    (T : Cut A N) {I : Set ℝ} (hi : Set.range A.B ⊆ I) (Q : Prime N.T) :
    T.Θ Q ∈ coefficients I := by
  let G := A.B-P.divisor
  have h : LC s.K (P.divisor + G) := by
    rw [show P.divisor+G = A.B by unfold G; abel]
    exact A.pair.1
  rcases differentCoefficient hp hd _ _ h N _ _ T.diff Q with hq|⟨m,l,hm,he,_⟩
  · exact .inl hq
  let a := ∑ R ∈ G.support, (l R : ℝ)*G R
  have hsum : a ≤ 1 := by
    have hlt : 1-(1-a)/m < 1 := he ▸ kltBelowOne _ _ T.klt Q
    have hpos : (0:ℝ) < m := by exact_mod_cast hm
    have hdiv : 0 < (1-a)/m := by linarith only [hlt]
    exact (sub_pos.mp (by simpa using (lt_div_iff₀ hpos).mp hdiv)).le
  refine .inr ⟨(a,m),⟨⟨?_,hsum⟩,hm⟩,he.symm⟩
  apply (AddSubmonoid.closure I).sum_mem
  intro R hR
  have hn : P ≠ R := fun e => Finsupp.mem_support_iff.mp hR (e ▸ T.diff.1)
  have hg : G R ∈ I := hi ⟨R,by simp [G,Prime.divisor,hn]⟩
  rw [← nsmul_eq_mul]
  exact (AddSubmonoid.closure I).nsmul_mem (AddSubmonoid.subset_closure hg) _

variable {f : W.S ⟶ U.S} {D : OpenSteps f} {z : U.S}
    {R : ∀ i, Prime (D.S i).stage.X}
    (B : ∀ i, OpenReplacement (D.S i).stage (R i))
    (step : ∀ i, Nonempty (OpenSteps.SingleStep (z := z) D R i (B i) (B (i+1))))

include step in
theorem initial (i : ℕ) : Set.range (B i).B ⊆ Set.range (B 0).B := by
  induction i with
  | zero => exact Set.Subset.rfl
  | succ i ih =>
    rintro _ ⟨Q,rfl⟩
    obtain ⟨u⟩ := step i
    have := u.isOpen
    let P := Open.prime u.j Q
    have he := u.boundary _ (Directed.preceding (D.w i) P) P rfl (overPrime_eq (D.w i) P)
    exact ih ⟨_,he.symm.trans (((Open.proper u.j).mp u.openBoundary).2 Q).symm⟩

include step in
theorem cut_wf (hp : p.Prime) (hd : InRange p (D.S 0).stage.X)
    (N : ∀ i, PrimeNormalization (R i)) (T : ∀ i, Cut (B i) (N i)) :
    {b | ∃ i, ∃ Q : Prime (T i).pair.X, (T i).pair.B Q = b}.IsWF := by
  apply (coefficients_wf (range_finite (B 0).B)
    (by rintro _ ⟨P,rfl⟩; exact (B 0).pair.1.1 P)).mono
  rintro _ ⟨i,Q,rfl⟩
  exact (T i).bound hp ⟨hd.1,(D.dimension_le i).trans_lt hd.2⟩
    (initial B step i) Q

include step in
theorem small_on_right (hp : p.Prime) (hd : InRange p (D.S 0).stage.X)
    (N : ∀ i, PrimeNormalization (R i)) (T : ∀ i, Cut (B i) (N i))
    (g : ∀ i, Diagram (T i).pair (T (i+1)).pair) :
    ∀ᶠ i in atTop, ∀ E : Prime (g i).W, Order.coheight ((g i).b.f E.val) = 1 →
      Order.coheight ((g i).a.f E.val) = 1 :=
  eventually_no_extraction _ g hp (cut_wf B step hp hd N T)

end BCHM.Graphs.Cuts
end
