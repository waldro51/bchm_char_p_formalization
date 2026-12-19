module

public import BCHM.Session4.OrbitBoundary
public import BCHM.Session4.OrbitGlue

/-! Given an invariant on the exceptional closed subset, multiply its
lifts over the generic orbit. On the boundary, every factor has the
same value. This makes the product single valued even if vertices
coalesce. -/

@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.BPF.Orbit.Graph
variable {A B K L : Type u} [CommRing A] [CommRing B] [Field K] [Field L]
    {G : Graph A B} {I J : Ideal A} {x : A →+* K}

/-- Invariance of values, only over the given closed set. -/
def Invariant (G : Graph A B) (J : Ideal A) (f : A) : Prop :=
  ∀ {L : Type u} [Field L] [IsAlgClosed L] {y z : A →+* L},
    J ≤ RingHom.ker y → G.Path y z → y f = z f

namespace Tuple
variable (T : Tuple G x)

def product (f : A) : T.C := ∏ i, T.v i f

variable [IsAlgClosed K] [IsAlgClosed L]

theorem productBoundary (r : T.C →+* L) (i : T.ι) (hr : J ≤ RingHom.ker (r.comp (T.v i)))
    {f : A} (hf : G.Invariant J f) :
    r (T.product f) = r (T.v i f) ^ Fintype.card T.ι := by
  rw [product,map_prod,← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_congr rfl fun j _ => (hf hr (T.related r i j)).symm

theorem productOpen (r s : T.C →+* L) (hr : T.Complete r) (hs : T.Complete s)
    (i j : T.ι) (he : r.comp (T.v i) = s.comp (T.v j)) (f : A) :
    r (T.product f) = s (T.product f) := by
  have hperm (l : T.ι) : ∃ m, s.comp (T.v m) = r.comp (T.v l) := by
    apply (hs.2 j _).mp
    rw [← he]
    exact T.related r _ _
  choose σ hσ using hperm
  have hbij : Function.Bijective σ := by
    apply Finite.injective_iff_bijective.mp
    intro a b hab
    exact hr.1 ((hσ a).symm.trans (hab ▸ hσ b))
  rw [product,map_prod,map_prod]
  exact Fintype.prod_equiv (Equiv.ofBijective σ hbij) _ _ fun l =>
    (DFunLike.congr_fun (hσ l) f).symm

theorem descendProduct [IsNoetherianRing A] {p : ℕ} (hp : p.Prime) (hc : (p : A) = 0)
    (hopen : ∀ {L : Type u} [Field L] [IsAlgClosed L] (r : T.C →+* L) (i : T.ι),
      ¬ J ≤ RingHom.ker (r.comp (T.v i)) → T.Complete r)
    {f : A} (hf : G.Invariant J f) :
    ∃ e : ℕ, ∃ a : A,
      (∀ {L : Type u} [Field L] (y : A →+* L), J ≤ RingHom.ker y →
        y a = (y f ^ Fintype.card T.ι) ^ (p^e)) ∧
      ∀ i, T.v i a = T.product f ^ (p^e) := by
  let q := Ideal.Quotient.mk J
  let d := q (f ^ Fintype.card T.ι)
  have hq : q.IsIntegral := RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective
  have h₁ {L : Type u} [Field L] [IsAlgClosed L] (r s : (A ⧸ J) →+* L)
      (h : r.comp q = s.comp q) : r d = s d :=
    DFunLike.congr_fun h _
  have h₂ {L : Type u} [Field L] [IsAlgClosed L] (r : (A ⧸ J) →+* L)
      (i : T.ι) (s : T.C →+* L) (h : r.comp q = s.comp (T.v i)) :
      r d = s (T.product f) := by
    have hy : J ≤ RingHom.ker (s.comp (T.v i)) := by
      rw [← h]
      exact fun a ha => RingHom.mem_ker.mpr
        (by rw [RingHom.comp_apply,show q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero])
    rw [T.productBoundary s i hy hf]
    change (r.comp q) (f ^ _) = _
    rw [h,map_pow,RingHom.comp_apply]
  have h₃ {L : Type u} [Field L] [IsAlgClosed L] (i j : T.ι) (r s : T.C →+* L)
      (h : r.comp (T.v i) = s.comp (T.v j)) : r (T.product f) = s (T.product f) := by
    by_cases hy : J ≤ RingHom.ker (r.comp (T.v i))
    · have hz : J ≤ RingHom.ker (s.comp (T.v j)) := by rwa [← h]
      rw [T.productBoundary r i hy hf,T.productBoundary s j hz hf]
      exact congrArg (· ^ Fintype.card T.ι) (DFunLike.congr_fun h f)
    · exact T.productOpen r s (hopen r i hy) (hopen s j (by rwa [← h])) i j h f
  obtain ⟨e,a,ha,ha'⟩ := glueWith hp hc q hq T.v T.integral d (T.product f) h₁ h₂ h₃
  refine ⟨e,a,?_,ha'⟩
  intro L _ y hy
  let r := Ideal.Quotient.lift J y fun _ h => RingHom.mem_ker.mp (hy h)
  change r (q a) = _
  rw [ha,map_pow]
  change (y (f ^ Fintype.card T.ι)) ^ _ = _
  rw [map_pow]

end Tuple
end BCHM.BPF.Orbit.Graph
end
