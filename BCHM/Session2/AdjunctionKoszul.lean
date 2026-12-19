module
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Patching over a subset of codimension at least three. The second
Koszul cohomology of a second syzygy embeds, compatibly with the given
endomorphism, in the cokernel of a fixed map between two free modules.
In particular its power torsion has an exponent independent of the
chosen parameter triple. -/
@[expose] public noncomputable section
open Module LinearMap
open scoped Classical
universe u
namespace BCHM.Adjunction.Patch
variable {S : Type u} [CommRing S] [IsDomain S] {a b c : S}
variable {F G M : Type u} [AddCommGroup F] [AddCommGroup G] [AddCommGroup M]
  [Module S F] [Module S G] [Module S M]

/-- Divisibility formulation of weak regularity. -/
structure Regular (a b c : S) : Prop where
  nonzero : a ≠ 0
  pair : ∀ x, a ∣ b*x → a ∣ x
  triple : ∀ x u v, c*x = a*u-b*v → ∃ r s, x = a*r-b*s

private theorem scalar (h : Regular a b c) (x y u v : S)
    (he : c*x = a*u-b*v) (hy : y = -v) :
    ∃ r s t, x = a*s-b*r ∧ y = a*t-c*r := by
  obtain ⟨s,r,heq⟩ := h.triple x u v he
  have hd : a ∣ b*(y+c*r) := ⟨c*s-u,by
    rw [heq,← neg_neg v,← hy] at he
    linear_combination -he⟩
  obtain ⟨t,ht⟩ := h.pair _ hd
  exact ⟨r,s,t,heq,(eq_sub_iff_add_eq.mpr ht)⟩

theorem first [Module.Free S F] [Module.Finite S F] (h : Regular a b c)
    (x y : F) (he : b • x = a • y) : ∃ z : F, x = a • z := by
  let e := (Module.Free.chooseBasis S F).equivFun
  have hv (i) : a ∣ e x i := by
    apply h.pair
    exact ⟨e y i,by simpa using congrFun (congrArg e he) i⟩
  choose z hz using hv
  exact ⟨e.symm z,e.injective (by rw [map_smul,LinearEquiv.apply_symm_apply]; exact funext hz)⟩

theorem second [Module.Free S F] [Module.Finite S F] (h : Regular a b c)
    (x y z : F) (he : c • x = b • y - a • z) :
    ∃ r s t : F, x = a • s - b • r ∧ y = a • t - c • r := by
  let e := (Module.Free.chooseBasis S F).equivFun
  have hh (i) : ∃ r s t, e x i = a*s-b*r ∧ e y i = a*t-c*r := by
    refine scalar h _ _ (-e z i) (-e y i) ?_ (neg_neg _).symm
    have hi : c * e x i = b*e y i - a*e z i := by
      simpa using congrFun (congrArg e he) i
    rw [hi];ring
  choose r s t hu hv using hh
  refine ⟨e.symm r,e.symm s,e.symm t,e.injective ?_,e.injective ?_⟩
  · rw [map_sub,map_smul,map_smul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact funext hu
  · rw [map_sub,map_smul,map_smul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact funext hv

private theorem powers (i : M →ₗ[S] F) (f : End S M) (g : End S F)
    (hi : ∀ x, i (f x) = g (i x)) (m : ℕ) (x : M) :
    i ((f^m) x) = (g^m) (i x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,hi,ih]

private theorem stable [IsNoetherianRing S] [Module.Finite S G]
    (j : F →ₗ[S] G) (g : End S F) (h : End S G) (hj : ∀ x, j (g x) = h (j x)) :
    ∃ n : ℕ, ∀ t : G, (h^(n+1)) t ∈ LinearMap.range j → (h^n) t ∈ LinearMap.range j := by
  let H (n : ℕ) := (LinearMap.range j).comap (h^n)
  have hm : Monotone H := by
    apply monotone_nat_of_le_succ
    intro n t ht
    obtain ⟨x,hx⟩ := (show (h^n) t ∈ LinearMap.range j from ht)
    exact ⟨g x,by change j (g x) = (h^(n+1)) t;rw [hj,hx,pow_succ',Module.End.mul_apply]⟩
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian S G) ⟨H,hm⟩
  refine ⟨n,fun t ht => ?_⟩
  have he : H n = H (n+1) := hn _ n.le_succ
  change t ∈ H n
  rw [he]
  exact ht

/-- Patch three fractions given modulo a high power of the equation. -/
theorem patch [IsNoetherianRing S] [Module.Free S F] [Module.Finite S F]
    [Module.Free S G] [Module.Finite S G]
    (i : M →ₗ[S] F) (j : F →ₗ[S] G) (hi : Function.Injective i)
    (hij : ∀ x, j (i x) = 0) (hex : ∀ y, j y = 0 → ∃ x, i x = y)
    (f : End S M) (hf : Function.Injective f)
    (g : End S F) (h : End S G) (hg : ∀ x, i (f x) = g (i x))
    (hh : ∀ x, j (g x) = h (j x)) :
    ∃ n : ℕ, ∀ (a b c : S), Regular a b c → ∀ x y z r s t : M,
      a • y - b • x = (f^(n+1)) r → a • z - c • x = (f^(n+1)) s →
      b • z - c • y = (f^(n+1)) t → ∃ u v, x = a • u + f v := by
  obtain ⟨n,hn⟩ := stable j g h hh
  refine ⟨n,fun a b c hr x y z r s t hxy hxz hyz => ?_⟩
  have he : c • r = b • s - a • t := by
    have hmono (m : ℕ) : Function.Injective (⇑(f^m)) := by
      induction m with
      | zero => exact Function.injective_id
      | succ m ih =>
        rw [pow_succ']
        exact hf.comp ih
    apply hmono (n+1)
    rw [map_smul,map_sub,map_smul,map_smul,← hxy,← hxz,← hyz,smul_sub,smul_sub,smul_sub,
      smul_comm c a,smul_comm c b,smul_comm b a]
    abel
  obtain ⟨u,v,w,hr',hs'⟩ := second hr (i r) (i s) (i t)
    (by rw [← map_smul,he,map_sub,map_smul,map_smul])
  obtain ⟨d,hd⟩ := first hr (j u) (j v) (by
    have h0 := hij r
    rw [hr',map_sub,map_smul,map_smul,sub_eq_zero] at h0
    exact h0.symm)
  obtain ⟨l,hl⟩ := first hr (i x - (g^(n+1)) u) (i y - (g^(n+1)) v) (by
    have h0 := congrArg i hxy
    rw [map_sub,map_smul,map_smul,powers i f g hg,hr',map_sub,map_smul,map_smul] at h0
    rw [smul_sub,smul_sub]
    rw [← sub_eq_zero]
    refine Eq.trans ?_ (sub_eq_zero.mpr h0.symm)
    abel)
  have hd' : -(h^(n+1)) d = j l := by
    apply smul_right_injective G hr.nonzero
    have h0 := congrArg j hl
    rw [map_sub,hij,powers j g h hh,hd,map_smul,map_smul,zero_sub] at h0
    dsimp only
    rwa [smul_neg]
  obtain ⟨q,hq⟩ := hn d ⟨-l,by rw [map_neg,← hd',neg_neg]⟩
  obtain ⟨v',hv'⟩ := hex ((g^n) u - a • q) (by
    rw [map_sub,powers j g h hh,hd,map_smul,map_smul,hq,sub_self])
  obtain ⟨u',hu'⟩ := hex (l+g q) (by
    rw [map_add,hh,hq,← hd',pow_succ',Module.End.mul_apply,neg_add_cancel])
  refine ⟨u',v',hi ?_⟩
  rw [map_add,map_smul,hg,hv',hu',map_sub,map_smul,smul_add,← Module.End.mul_apply,← pow_succ']
  rw [sub_eq_iff_eq_add.mp hl]
  abel


theorem dualPatch [IsNoetherianRing S] [Module.Finite S M]
    (f : End S M) (hf : Function.Injective f.dualMap) :
    ∃ n : ℕ, ∀ (a b c : S), Regular a b c → ∀ x y z r s t : Dual S M,
      a • y - b • x = (f.dualMap^(n+1)) r → a • z - c • x = (f.dualMap^(n+1)) s →
      b • z - c • y = (f.dualMap^(n+1)) t → ∃ u v, x = a • u + f.dualMap v := by
  obtain ⟨m,i,hi⟩ := Module.Finite.exists_fin' S M
  obtain ⟨l,k,hk⟩ := Module.Finite.exists_fin' S (ker i)
  let j := (ker i).subtype.comp k
  obtain ⟨g,hg⟩ := Module.projective_lifting_property i (f.comp i) hi
  have hkg (y : ker i) : g y ∈ ker i := by
    rw [mem_ker,← LinearMap.comp_apply,hg,LinearMap.comp_apply,mem_ker.mp y.property,map_zero]
  let g' := (g.comp (ker i).subtype).codRestrict (ker i) hkg
  obtain ⟨h,hh⟩ := Module.projective_lifting_property k (g'.comp k) hk
  refine patch i.dualMap j.dualMap (LinearMap.dualMap_injective_of_surjective hi)
    (fun x => ?_) (fun y hy => ?_) f.dualMap hf g.dualMap h.dualMap (fun x => ?_) (fun x => ?_)
  · apply LinearMap.ext
    intro u
    change x (i (k u)) = 0
    rw [mem_ker.mp (k u).property,map_zero]
  · have hle : ker i ≤ ker y := by
      intro x hx
      obtain ⟨u,hu⟩ := hk ⟨x,hx⟩
      have h0 : y (k u) = 0 := DFunLike.congr_fun hy u
      rw [hu] at h0
      exact mem_ker.mpr h0
    exact ⟨i.liftOfSurjective hi ⟨y,hle⟩,by apply LinearMap.ext;intro u;simp⟩
  · apply LinearMap.ext
    intro u
    change x (f (i u)) = x (i (g u))
    rw [← LinearMap.comp_apply i g,hg,LinearMap.comp_apply]
  · apply LinearMap.ext
    intro u
    change x (g (k u)) = x (k (h u))
    rw [← LinearMap.comp_apply k h,hh]
    rfl

end BCHM.Adjunction.Patch
end
