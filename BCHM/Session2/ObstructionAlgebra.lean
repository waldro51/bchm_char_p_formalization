module
public import BCHM.Session2.AdjunctionDepth
public import BCHM.Session2.AdjunctionKoszul
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-! A finite obstruction module for a two-term complex. Embed the
kernel as a second syzygy, then patch lifts of multiples of a cocycle
over a regular triple. The resulting obstruction lies in the second
finite free module. The same construction works for each cocycle,
without requiring a uniform bound on the denominators of the lifts. -/
@[expose] public noncomputable section
open Module LinearMap
open scoped Classical
universe u
namespace BCHM.Comparison.Obstruction
open Adjunction.Patch

variable {S C Z F G : Type u} [CommRing S] [IsDomain S]
  [AddCommGroup C] [AddCommGroup Z] [AddCommGroup F] [AddCommGroup G]
  [Module S C] [Module S Z] [Module S F] [Module S G]
  (d : C →ₗ[S] Z) (i : ker d →ₗ[S] F) (j : F →ₗ[S] G)

/-- A lift of a multiple of z and compatible choices of that lift
outside every prime of height at most two. -/
def Witness (z : Z) (g : G) : Prop :=
  ∃ (a : S) (x : C) (r : F), a ≠ 0 ∧ d x = a • z ∧ j r = a • g ∧
    ∀ P : PrimeSpectrum S, P.asIdeal.height < 3 →
      ∃ (b : S) (_ : b ∉ P.asIdeal) (y : C) (s : F) (t : ker d),
        b • x - a • y = t.val ∧ b • r - a • s = i t

theorem add {z z' : Z} {g g' : G} (h : Witness d i j z g) (h' : Witness d i j z' g') :
    Witness d i j (z+z') (g+g') := by
  obtain ⟨a,x,r,ha,hx,hr,h⟩ := h
  obtain ⟨a',x',r',ha',hx',hr',h'⟩ := h'
  refine ⟨a*a',a' • x + a • x',a' • r + a • r',mul_ne_zero ha ha',?_,?_,fun P hP => ?_⟩
  · rw [map_add,map_smul,map_smul,hx,hx']
    module
  · rw [map_add,map_smul,map_smul,hr,hr']
    module
  obtain ⟨b,hb,y,s,t,hy,hs⟩ := h P hP
  obtain ⟨b',hb',y',s',t',hy',hs'⟩ := h' P hP
  refine ⟨b*b',P.isPrime.mul_notMem hb hb',b' • y + b • y',b' • s + b • s',
    (a'*b') • t + (a*b) • t',?_,?_⟩
  · change _ = (a'*b') • t.val + (a*b) • t'.val
    rw [← hy,← hy']
    module
  · rw [map_add,map_smul,map_smul,← hs,← hs']
    module

theorem scale (c : S) {z : Z} {g : G} (h : Witness d i j z g) :
    Witness d i j (c • z) (c • g) := by
  obtain ⟨a,x,r,ha,hx,hr,h⟩ := h
  refine ⟨a,c • x,c • r,ha,by rw [map_smul,hx,smul_comm],
    by rw [map_smul,hr,smul_comm],fun P hP => ?_⟩
  obtain ⟨b,hb,y,s,t,hy,hs⟩ := h P hP
  refine ⟨b,hb,c • y,c • s,c • t,?_,?_⟩
  · change _ = c • t.val
    rw [← hy,smul_sub,smul_comm c b,smul_comm c a]
  · rw [map_smul,← hs,smul_sub,smul_comm c b,smul_comm c a]

theorem zero : Witness d i j 0 0 :=
  ⟨1,0,0,one_ne_zero,by simp,by simp,fun P _ =>
    ⟨1,P.isPrime.one_notMem,0,0,0,by simp,by simp⟩⟩

theorem sum {n : ℕ} (w : Fin n → Z) (v : Fin n → G) (hw : ∀ l, Witness d i j (w l) (v l))
    (c : Fin n → S) (s : Finset (Fin n)) :
    Witness d i j (∑ l ∈ s, c l • w l) (∑ l ∈ s, c l • v l) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero d i j
  | @insert l s hl ih =>
    rw [Finset.sum_insert hl,Finset.sum_insert hl]
    exact add d i j (scale d i j _ (hw l)) ih

/-- Divisibility can be tested on the prescribed family of localizations. -/
def Saturated (S C : Type u) [CommRing S] [AddCommGroup C] [Module S C] : Prop :=
  ∀ (a : S), a ≠ 0 → ∀ x : C,
    (∀ P : PrimeSpectrum S, P.asIdeal.height < 3 →
      ∃ b ∉ P.asIdeal, ∃ y : C, b • x = a • y) → ∃ y : C, x = a • y

theorem vanish [IsTorsionFree S Z] [IsTorsionFree S G]
    (hi : Function.Injective i) (hij : ∀ m, j (i m) = 0)
    (hex : ∀ u, j u = 0 → ∃ m, i m = u) (hc : Saturated S C)
    {z : Z} (h : Witness d i j z 0) : z ∈ range d := by
  obtain ⟨a,x,r,ha,hx,hr,h⟩ := h
  obtain ⟨m,rfl⟩ := hex r (by simpa using hr)
  obtain ⟨u,hu⟩ := hc a ha (x-m.val) (by
    intro P hP
    obtain ⟨b,hb,y,s,t,hy,hs⟩ := h P hP
    have hjs : j s = 0 := by
      have hh := congrArg j hs
      rw [map_sub,map_smul,map_smul,hij,hij,smul_zero,zero_sub,neg_eq_zero] at hh
      exact (smul_eq_zero.mp hh).resolve_left ha
    obtain ⟨v,rfl⟩ := hex s hjs
    have hv : b • m - a • v = t := hi (by rw [map_sub,map_smul,map_smul,hs])
    have ht : b • m.val - a • v.val = t.val := congrArg Subtype.val hv
    refine ⟨b,hb,y-v.val,?_⟩
    rw [smul_sub,smul_sub]
    rw [← ht] at hy
    rw [sub_eq_iff_eq_add.mp hy]
    abel)
  refine ⟨u,smul_right_injective Z ha ?_⟩
  change a • d u = a • z
  rw [← map_smul,← hu,map_sub,mem_ker.mp m.property,sub_zero,hx]

variable [Module.Free S F] [Module.Finite S F] [Module.Free S G] [Module.Finite S G]

theorem encode (hij : ∀ m, j (i m) = 0) (z : Z)
    (J : Ideal S) (hJ : ∀ P : PrimeSpectrum S, J ≤ P.asIdeal → 3 ≤ P.asIdeal.height)
    (hl : ∀ a ∈ J, a • z ∈ range d)
    (a b c : S) (ha : a ∈ J) (hb : b ∈ J) (hc : c ∈ J) (hs : Regular a b c) :
    ∃ g : G, Witness d i j z g := by
  obtain ⟨x,hx⟩ := hl a ha
  obtain ⟨y,hy⟩ := hl b hb
  obtain ⟨w,hw⟩ := hl c hc
  have diff (l m : S) (u v : C) (hu : d u = l • z) (hv : d v = m • z) :
      l • v - m • u ∈ ker d := by
    rw [mem_ker,map_sub,map_smul,map_smul,hv,hu,smul_comm,sub_self]
  let t : ker d := ⟨a • y - b • x,diff a b x y hx hy⟩
  let v : ker d := ⟨a • w - c • x,diff a c x w hx hw⟩
  let u : ker d := ⟨b • w - c • y,diff b c y w hy hw⟩
  have h : c • t = b • v - a • u := by
    apply Subtype.ext
    change c • (a • y - b • x) = b • (a • w - c • x) - a • (b • w - c • y)
    module
  obtain ⟨r,s,_,hr,_⟩ := second hs (i t) (i v) (i u)
    (by rw [← map_smul,h,map_sub,map_smul,map_smul])
  obtain ⟨g,hg⟩ := first hs (j r) (j s) (by
    have h₁ := congrArg j hr
    rw [hij,map_sub,map_smul,map_smul] at h₁
    exact (sub_eq_zero.mp h₁.symm).symm)
  refine ⟨g,a,x,r,hs.nonzero,hx,hg,fun P hP => ?_⟩
  obtain ⟨l,hlJ,hlP⟩ := Set.not_subset.mp
    (show ¬(J : Set S) ⊆ P.asIdeal from fun h => hP.not_ge (hJ P h))
  obtain ⟨q,hq⟩ := hl l hlJ
  let e : ker d := ⟨a • q - l • x,diff a l x q hx hq⟩
  let f : ker d := ⟨b • q - l • y,diff b l y q hy hq⟩
  have hh : b • e = a • f + l • t := by
    apply Subtype.ext
    change b • (a • q - l • x) = a • (b • q - l • y) + l • (a • y - b • x)
    module
  obtain ⟨s',hs'⟩ := first hs (i e + l • r) (i f + l • s) (by
    rw [smul_add,← map_smul,hh,map_add,map_smul,map_smul,hr]
    module)
  refine ⟨l,hlP,q,s',-e,?_,?_⟩
  · change _ = -(a • q - l • x)
    abel
  · rw [map_neg,← hs']
    abel

theorem generators [IsRegularRing S] [IsTorsionFree S Z]
    (hi : Function.Injective i) (hij : ∀ m, j (i m) = 0)
    (hex : ∀ u, j u = 0 → ∃ m, i m = u) (hc : Saturated S C)
    (L : Submodule S Z) (clear : ∀ z ∈ L, ∃ J : Ideal S,
      (∀ P : PrimeSpectrum S, J ≤ P.asIdeal → 3 ≤ P.asIdeal.height) ∧
      ∀ a ∈ J, a • z ∈ range d) :
    ∃ (n : ℕ) (w : Fin n → Z), (∀ l, w l ∈ L) ∧
      ∀ z ∈ L, ∃ c : Fin n → S, z - ∑ l, c l • w l ∈ range d := by
  let B : Submodule S G := {
    carrier := {g | ∃ z ∈ L, Witness d i j z g}
    zero_mem' := ⟨0,L.zero_mem,zero d i j⟩
    add_mem' := by
      rintro _ _ ⟨z,hz,h⟩ ⟨w,hw,h'⟩
      exact ⟨_,L.add_mem hz hw,add d i j h h'⟩
    smul_mem' := by
      rintro a _ ⟨z,hz,h⟩
      exact ⟨_,L.smul_mem a hz,scale d i j _ h⟩ }
  obtain ⟨n,v,hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian B)
  have h (l) : ∃ z ∈ L, Witness d i j z (v l) := by
    change v l ∈ B
    rw [← hv]
    exact Submodule.subset_span (Set.mem_range_self l)
  choose w hw hw' using h
  refine ⟨n,w,hw,fun z hz => ?_⟩
  obtain ⟨J,hJ,hclear⟩ := clear z hz
  have hne : ¬ J ≤ ⊥ := by
    intro he
    have hh := hJ ⟨⊥,inferInstance⟩ he
    change 3 ≤ (⊥ : Ideal S).height at hh
    rw [Ideal.height_bot] at hh
    norm_num at hh
  obtain ⟨a,ha,ha'⟩ := Set.not_subset.mp (show ¬ (J : Set S) ⊆ (⊥ : Ideal S) from hne)
  have ha0 : a ≠ 0 := ha'
  obtain ⟨b,hb,c,hc',hs⟩ := regularPowers J hJ 1 a ha ha0
  simp only [pow_one] at hs
  obtain ⟨g,hg⟩ := encode d i j hij z J hJ hclear a b c ha hb hc' hs
  have hg' : g ∈ B := ⟨z,hz,hg⟩
  rw [← hv] at hg'
  obtain ⟨t,ht⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hg'
  have he := add d i j hg (scale d i j (-1) (sum d i j w v hw' t Finset.univ))
  rw [ht,neg_one_smul,neg_one_smul,add_neg_cancel,← sub_eq_add_neg] at he
  exact ⟨t,vanish d i j hi hij hex hc he⟩

end BCHM.Comparison.Obstruction
end
