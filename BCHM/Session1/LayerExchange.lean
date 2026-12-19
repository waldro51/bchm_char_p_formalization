module

public import BCHM.Session1.LayerGrid
import Mathlib.Tactic.Ring

/-! Exchange of vanishing conditions between a product of systems
and a fixed sufficiently high multidegree. -/
@[expose] public noncomputable section
open Module Submodule
open scoped Pointwise Classical
universe u
namespace BCHM.Session1.Loss
open Multi
variable {k R F K : Type u} [Field k] [CommRing R] [Field K] [Field F]
  [Algebra k R] [Algebra k F] [Algebra k K] {r s : ℕ}

private lemma move (p : R →ₐ[k] K) (A : Fin r → Submodule k R) {a b c : Fin r → ℕ}
    (hac : a ≤ c) {x y z : R} (hx : x ∈ vanish p (grid A a))
    (hy : y ∈ grid A b) (hz : z ∈ grid A c) :
    x*y*z ∈ grid A (a+b) * vanish p (grid A c) := by
  obtain ⟨d,rfl⟩ : ∃ d : Fin r → ℕ, c = a+d :=
    ⟨fun i => c i - a i,funext fun i => (Nat.add_sub_of_le (hac i)).symm⟩
  rw [grid_add] at hz
  rw [grid_add,grid_add]
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro u hu v hv
    rw [show x*y*(u*v) = u*y*(x*v) by ring]
    exact mul_mem_mul (mul_mem_mul hu hy) (show x*v ∈ vanish p (grid A a * grid A d) from
      ⟨mul_mem_mul hx.1 hv,show p (x*v) = 0 by rw [map_mul,show p x = 0 from hx.2,zero_mul]⟩)
  · intro u v hu hv
    rw [mul_add]
    exact add_mem hu hv

private def lowerTerms (x : Fin r → Fin s → R) (e : Exponents r s) :=
  term x '' {a | weight a = weight e ∧ key a < key e}

private lemma raise_relation (p : R →ₐ[k] K) (x : Fin r → Fin s → R) (e : Exponents r s)
    (h : bad k (fun i => p ∘ x i) e) :
    ∃ z ∈ span k (lowerTerms x e), p z = p (term x e) := by
  have he : p.toLinearMap '' lowerTerms x e = earlier (fun i => p ∘ x i) e := by
    ext t
    constructor
    · rintro ⟨_,⟨a,⟨ha,hb⟩,rfl⟩,rfl⟩
      exact ⟨a,ha,hb,(term_map p x a).symm⟩
    rintro ⟨a,ha,hb,rfl⟩
    exact ⟨_,⟨a,⟨ha,hb⟩,rfl⟩,term_map p x a⟩
  change p (term x e) ∈ (span k (lowerTerms x e)).map p.toLinearMap
  rw [Submodule.map_span,he,term_map]
  exact h

private lemma reduce_relation (p : R →ₐ[k] K) (A : Fin r → Submodule k R)
    (x : Fin r → Fin s → R)
    (hgrid : ∀ d, grid A d = span k (term x '' {e | weight e = d}))
    (a b : Exponents r s) (h : bad k (fun i => p ∘ x i) a)
    (L : Submodule k R)
    (hL : ∀ t ∈ vanish p (grid A (weight a)), t * term x b ∈ L)
    (hl : ∀ j, weight j = weight (a+b) → key j < key (a+b) → term x j ∈ L) :
    term x (a+b) ∈ L := by
  obtain ⟨z,hz,hpz⟩ := raise_relation p x a h
  have he : term x a - z ∈ vanish p (grid A (weight a)) := by
    refine ⟨?_,show p (term x a-z) = 0 by rw [map_sub,hpz,sub_self]⟩
    rw [hgrid]
    refine sub_mem (subset_span ⟨a,rfl,rfl⟩) (span_mono ?_ hz)
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨j,hj.1,rfl⟩
  rw [term_add]
  have ht := hL _ he
  rw [sub_mul] at ht
  suffices z * term x b ∈ L by simpa using add_mem ht this
  clear ht he hpz
  induction hz using span_induction with
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
  | smul t u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hu
  | mem z hz =>
    obtain ⟨j,⟨hj,hj'⟩,rfl⟩ := hz
    rw [← term_add]
    exact hl _ (by rw [weight_add,weight_add,hj]) (add_lt_add_left hj' (key b))

theorem exchange (f : R →ₐ[k] F) (hf : Function.Injective f)
    (p : R →ₐ[k] K) (A : Fin r → Submodule k R) (ha : ∀ i, (A i).FG) :
    ∃ M : ℕ, ∀ c : Fin r → ℕ, (∀ i, M ≤ c i) → ∀ d : Fin r → ℕ,
      vanish p (grid A d) * grid A c ≤ grid A d * vanish p (grid A c) := by
  obtain ⟨s,x,hx⟩ := grid_generators A ha
  let y := fun i => p ∘ x i
  obtain ⟨N,hN⟩ := bounded_test k y
  have hg := grid_span f hf A x hx
  refine ⟨s*N,fun c hc d => Submodule.mul_le.mpr ?_⟩
  intro u hu z hz
  let L := LinearMap.ker p.toLinearMap ⊓
    (grid A d * vanish p (grid A c)).comap (LinearMap.mulRight k z)
  let G := span k (Set.range (fun a : good k y d => term x a.val))
  have hle : grid A d ≤ L ⊔ G := by
    rw [hg]
    apply span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    let E := {a : Exponents r s | weight a = d}
    have hw : WellFounded (fun i j : E => key i.val < key j.val) :=
      Set.wellFoundedOn_image.mp ((finite_weight d).image key).isWF
    suffices ∀ j : E, term x j.val ∈ L ⊔ G from this ⟨e,he⟩
    intro j
    induction j using hw.induction with
    | h j ih =>
      by_cases h : bad k y j.val
      · let a := base (trim N j.val)
        have h' : bad k y a := (hN _).mp h
        have h₀ (i) : weight a i ≤ c i := (weight_base_le _ i).trans (hc i)
        have hab : ∃ b : Exponents r s, j.val = a+b := by
          refine ⟨fun i l => j.val i l - a i l,funext fun i => funext fun l => ?_⟩
          exact (Nat.add_sub_of_le (show a i l ≤ j.val i l from min_le_left _ _)).symm
        obtain ⟨b,hb⟩ := hab
        have he' : weight (a+b) = d := hb ▸ (show weight j.val = d from j.property)
        rw [hb]
        refine reduce_relation p A x hg a b h' _ ?_ ?_
        · intro t ht
          apply mem_sup_left
          refine ⟨show p (t*term x b) = 0 by
            rw [map_mul,show p t = 0 from ht.2,zero_mul],?_⟩
          change t * term x b * z ∈ grid A d * vanish p (grid A c)
          rw [weight_add] at he'
          rw [← he']
          exact move p A h₀ ht (by rw [hg]; exact subset_span ⟨b,rfl,rfl⟩) hz
        · intro v hv hv'
          refine ih ⟨v,hv.trans he'⟩ ?_
          change key v < key j.val
          rw [hb]
          exact hv'
      exact mem_sup_right (subset_span ⟨⟨j.val,j.property,h⟩,rfl⟩)
  obtain ⟨t,ht,w,hw,he⟩ := Submodule.mem_sup.mp (hle hu.1)
  have hw' : p w = 0 := by
    have hp : p u = 0 := hu.2
    rwa [← he,map_add,show p t = 0 from ht.1,zero_add] at hp
  rw [← he,good_inj p x d w hw hw',add_zero]
  exact ht.2

end BCHM.Session1.Loss
end
