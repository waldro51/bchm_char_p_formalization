module

public import BCHM.Session2.LocalOrders
public import BCHM.Session2.Residues
public import BCHM.Session3.FlipOpen
public import BCHM.Session2.ResolutionPencilGraph
import BCHM.Session1.Restriction
import BCHM.Session2.ResolutionStalk
import BCHM.Session3.OpenDiscrepancy
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! Transfer across small models of the same base open, including the
residue field of a prescribed prime. No compatibility of the chosen
base chart with the structure maps to the ground field is needed. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.PencilGraph
open Session3
variable {k : Type u} [Field k] {X Y Z W V U : Variety k}
  {a : Modification X V} {b : Modification Y Z} {j : Z.S ⟶ V.S}
  {e : X.F ≃+* Y.F}

theorem order (hv : IsNormal V.S) (hz : IsNormal Z.S) (ha : Small a) (hb : Small b)
    [IsOpenImmersion j] (he : ∀ t, RestrictsFunction (b.f ≫ j) t (e (a.pull t)))
    {P : Prime X} {Q : Prime Y} (h : a.f P.val = j (b.f Q.val)) (s : X.F) :
    ord P s = ord Q (e s) := by
  have := Open.dominant j
  have : IsDominant b.f := b.birational.isDominant
  obtain ⟨t,rfl⟩ := a.pull.surjective s
  have hh := restrictUnique (he t) (restrictsDominant (b.f ≫ j) t)
  rw [dominantFunctionFieldMap_comp,RingHom.comp_apply,Open.pull_eq] at hh
  rw [hh,ord,ord,Resolution.ord_pull a hv P.val (ha P),
    Resolution.ord_pull b hz Q.val (hb Q),h]
  exact (ord_dominantFunctionFieldMap_of_isOpenImmersion j t _).symm

theorem sections (hv : IsNormal V.S) (hz : IsNormal Z.S) (ha : Small a) (hb : Small b)
    [IsOpenImmersion j] (he : ∀ t, RestrictsFunction (b.f ≫ j) t (e (a.pull t)))
    {D : Divisor X} {H : Divisor Y}
    (hd : ∀ (P : Prime X) (Q : Prime Y), a.f P.val = j (b.f Q.val) → D P = H Q)
    {O : V.S.Opens} (ho : Set.range j = (O : Set V.S)) (n : ℕ) (s : X.F) :
    IsSection D (a.f ⁻¹ᵁ O) n s ↔ IsSection H ⊤ n (e s) := by
  by_cases hs : s = 0
  · simp [hs,IsSection]
  rw [unroundedSectionTest _ _ _ _ hs,
    unroundedSectionTest _ _ _ _ ((map_ne_zero _).mpr hs)]
  constructor
  · intro h Q _
    let R : Prime V := ⟨j (b.f Q.val),(coheight_eq_of_isOpenImmersion j).trans (hb Q)⟩
    obtain ⟨P,hP,_⟩ := a.primeOver hv R
    rw [← order hv hz ha hb he (Q := Q) hP,← hd P Q hP]
    exact h P (show a.f P.val ∈ (O : Set V.S) by rw [hP,← ho];exact Set.mem_range_self _)
  intro h P hP
  obtain ⟨w,hw⟩ : ∃ w : Z.S, j w = a.f P.val := by
    change a.f P.val ∈ Set.range j
    rw [ho]; exact hP
  let R : Prime Z := ⟨w,by rw [← coheight_eq_of_isOpenImmersion j,hw,ha P]⟩
  obtain ⟨Q,hQ,_⟩ := b.primeOver hz R
  have h' : a.f P.val = j (b.f Q.val) := by rw [hQ]; exact hw.symm
  rw [order hv hz ha hb he h',hd P Q h']
  exact h Q trivial

variable {P : Prime X} {Q : Prime Y}

private theorem transfer (hx : IsNormal X.S) (hy : IsNormal Y.S) (ν : Normalization P U) (μ : Normalization Q W)
    (ho : ∀ t, ord P t = ord Q (e t))
    {s : X.F} {u : U.F} (hs : RestrictsFunction ν.ι s u) :
    ∃ w, RestrictsFunction μ.ι (e s) w := by
  have := primeDVR hy Q
  apply restrictOfReg μ
  apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
  change 0 ≤ ord Q (e s)
  rw [← ho]
  obtain ⟨a,ha,_⟩ := hs
  have hr : Reg P.val s := by rw [← ν.generic];exact ⟨_,ha⟩
  have := primeDVR hx P
  exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp hr

private theorem unique (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (ν : Normalization P U) (μ : Normalization Q W)
    (ho : ∀ t, ord P t = ord Q (e t))
    {s t : X.F} {u : U.F} {w v : W.F}
    (hs : RestrictsFunction ν.ι s u) (ht : RestrictsFunction ν.ι t u)
    (hs' : RestrictsFunction μ.ι (e s) w) (ht' : RestrictsFunction μ.ι (e t) v) : w = v := by
  by_cases h : s = t
  · exact restrictUnique (h ▸ hs') ht'
  have hz : RestrictsFunction ν.ι (s-t) 0 := by
    obtain ⟨r,hr,hr'⟩ := hs
    obtain ⟨z,hz,hz'⟩ := ht
    exact ⟨r-z,by rw [map_sub,hr,hz],by rw [map_sub,hr',hz',sub_self]⟩
  have hp := (restrictZeroIff hx ν (sub_ne_zero.mpr h)).mp hz
  rw [ho] at hp
  have hv := (restrictZeroIff hy μ ((map_ne_zero _).mpr (sub_ne_zero.mpr h))).mpr hp
  rw [map_sub] at hv
  exact restrictUnique hs' (by simpa using restrictAdd hv ht')

theorem residues (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (ν : Normalization P U) (μ : Normalization Q W)
    (ho : ∀ t, ord P t = ord Q (e t)) :
    ∃ σ : U.F ≃+* W.F, ∀ t s, RestrictsFunction ν.ι t s →
      RestrictsFunction μ.ι (e t) (σ s) := by
  choose f hf using ν.birational
  choose g hg using fun s => transfer hx hy ν μ ho (hf s)
  have comm (t s) (h : RestrictsFunction ν.ι t s) : RestrictsFunction μ.ι (e t) (g s) := by
    obtain ⟨u,hu⟩ := transfer hx hy ν μ ho h
    exact unique hx hy ν μ ho h (hf s) hu (hg s) ▸ hu
  let φ : U.F →+* W.F := {
    toFun := g
    map_zero' := restrictUnique (comm 0 0 ⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩)
      ⟨0,by rw [map_zero,map_zero],map_zero (μ.ι.stalkMap _).hom⟩
    map_one' := restrictUnique (comm 1 1 ⟨1,map_one _,map_one (ν.ι.stalkMap _).hom⟩)
      ⟨1,by rw [map_one,map_one],map_one (μ.ι.stalkMap _).hom⟩
    map_add' s t := restrictUnique (comm _ _ (restrictAdd (hf s) (hf t)))
      (by rw [map_add]; exact restrictAdd (hg s) (hg t))
    map_mul' s t := restrictUnique (comm _ _ (restrictMul (hf s) (hf t)))
      (by rw [map_mul]; exact restrictMul (hg s) (hg t)) }
  have hs : Function.Surjective φ := by
    intro w
    obtain ⟨t,ht⟩ := μ.birational w
    have h' (t : Y.F) : ord Q t = ord P (e.symm t) := by rw [ho,e.apply_symm_apply]
    obtain ⟨s,hs⟩ := transfer hy hx μ ν h' ht
    exact ⟨s,restrictUnique (comm _ _ hs) (by rw [e.apply_symm_apply];exact ht)⟩
  exact ⟨RingEquiv.ofBijective φ ⟨φ.injective,hs⟩,comm⟩

end BCHM.Comparison.PencilGraph
end
end
