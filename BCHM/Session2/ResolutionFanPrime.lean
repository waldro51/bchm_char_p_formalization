module

public import BCHM.Session2.ResolutionFanJoint
import BCHM.Session4.ExRationalLC
import BCHM.Session4.ExDimension
import BCHM.Session2.ResolutionStalk
import BCHM.Session3.GStepsSupport
import BCHM.Session1.Linear

/-! The descended components are disjoint off adjacent pairs and
span changes of the trace of any divisor from the original variety. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FanBase
open Session4 Session1
variable {k : Type u} [Field k] {X Y Z W : Variety k} {m : ℕ}
variable {g : Modification Y Z} {p : Modification Y X} {q : Modification Z X}

private theorem rational {A : Divisor X} (h : IntegralDiv A) : RationalDiv A := by
  intro P
  obtain ⟨n,hn⟩ := h P
  exact ⟨n, by simp [hn]⟩

theorem pushPull (hx : IsNormal X.S) (hy : IsNormal Y.S) (hz : IsNormal Z.S)
    (he : g.f ≫ q.f = p.f) {M : Divisor X} {H : Divisor Y} {G : Divisor Z}
    (hg : PushesTo g H G) (hh : PullsTo p M H) (hc : RCartier M) :
    PullsTo q M G ∧ PullsTo g G H := by
  obtain ⟨D,hD,_,_⟩ := pullbackExists hx hz q M hc
  have hD' : PullsTo g D H := fun P => (pullCoeffComposite he hx hz hc hD P _).mpr (hh P)
  obtain rfl := (pushforwardUnique g hz hy H).unique hg (hD'.pushesTo hz hy)
  exact ⟨hD,hD'⟩

theorem factorial (hx : IsNormal X.S) (hz : IsNormal Z.S) (hfac : QFactorial X)
    (J : Fin (m+1) → Prime Z) (hinj : Function.Injective J) (hr : ∀ i, RCartier (J i).divisor)
    (hex : ∀ Q : Prime Z, Exceptional q Q → ∃ i, J i = Q) :
    QFactorial Z := by
  intro M hM
  obtain ⟨H,hH,_⟩ := pushforwardUnique q hx hz M
  obtain ⟨G,hG,hR,hp⟩ := pullbackExists hx hz q H (realCartierOfFactorial hfac _)
  have heq : (∑ i, (M-G) (J i) • (J i).divisor) = M-G := by
    ext P
    rw [Finset.sum_apply']
    by_cases h : P ∈ Set.range J
    · obtain ⟨j,rfl⟩ := h
      simp only [Finsupp.smul_apply,Prime.divisor,Finsupp.single_apply,hinj.eq_iff,
        smul_eq_mul,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    have hn (j : Fin (m+1)) : J j ≠ P := fun e => h ⟨j,e⟩
    have hc : Order.coheight (q.f P.val) = 1 := by_contra fun h' => h (hex P h')
    let Q : Prime X := ⟨q.f P.val,hc⟩
    simp [Prime.divisor,hn,hH Q P rfl,hp Q P rfl]
  have hreal : RCartier (M-G) := by
    rw [← heq]
    exact realSum _ _ fun i => realSmul (hr i) _
  exact rationalCartierOfReal (by simpa only [sub_add_cancel] using realAdd hreal hR) (rational hM)

private theorem primeSupport (P : Prime X) : support P.divisor = P.locus := by
  ext x
  simp [support,Prime.divisor]

theorem disjoint (hy : IsNormal Y.S) (hz : IsNormal Z.S)
    {E : Fin (m+1) → Prime Y} {J : Fin (m+1) → Prime Z}
    (hsep : separated E) (hr : ∀ i, RCartier (J i).divisor)
    (hp : ∀ i, PullsTo g (J i).divisor (E i).divisor) : separated J := by
  have he (i : Fin (m+1)) : (E i).locus = g.f ⁻¹' (J i).locus := by
    have hq := rationalCartierOfReal (hr i) (rational (primeIntegral _))
    simpa only [primeSupport] using Graphs.pull_support_eq hz hy hq (primeEffective _) (hp i)
  intro i j h
  apply Set.disjoint_left.mpr
  intro z hi hj
  obtain ⟨y,rfl⟩ := Resolution.surjective g z
  exact Set.disjoint_left.mp (hsep i j h) (by rw [he]; exact hi) (by rw [he]; exact hj)

theorem pushWeighted (hz : IsNormal Z.S)
    {E : Fin (m+1) → Prime Y} {J : Fin (m+1) → Prime Z}
    (hj : ∀ i, g.f (E i).val = (J i).val) (w : Fin (m+1) → ℕ) :
    PushesTo g (∑ i, w i • (E i).divisor) (∑ i, w i • (J i).divisor) := by
  intro Q P hp
  have he (i) : E i = P ↔ J i = Q := by
    constructor
    · intro h
      exact Subtype.ext ((hj i).symm.trans (h.symm ▸ hp))
    · intro h
      exact (g.primeOver hz Q).unique (h ▸ hj i) hp
  simp only [Finset.sum_apply',Finsupp.nsmul_apply,Prime.divisor,Finsupp.single_apply,he]

end BCHM.Comparison.FanBase
end
end
