module

public import BCHM.Session2.LatticeClear
import BCHM.Session2.TraceSheaf
import BCHM.Session3.Weil
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! The ideal of local scalars carrying one rational lattice into
another. Its support misses every point where the inclusion holds. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Lattice
variable {k : Type u} [Field k] {X : Variety k} {r : ℕ}
    (M N : Lattice X r) {x : X.S}

theorem inclusionNear (h : M.stalk x ⊆ N.stalk x) :
    ∃ W : X.S.Opens, x ∈ W ∧ ∀ y ∈ W, M.stalk y ⊆ N.stalk y := by
  obtain ⟨U,m,b,hx,hb⟩ := M.finite x
  have hv (i : Fin m) : b i ∈ N.stalk x := by
    apply h
    exact (hb x hx _).mpr ⟨fun j => if j = i then 1 else 0,
      fun j => by dsimp only; split; exact (ringAt x).one_mem; exact (ringAt x).zero_mem,by simp⟩
  choose V hV hv' using fun i => N.near (hv i)
  let W : X.S.Opens := ⟨⋂ i, (V i : Set X.S),isOpen_iInter_of_finite (fun i => (V i).isOpen)⟩
  refine ⟨U ⊓ W,⟨hx,Set.mem_iInter.mpr hV⟩,fun y hy z hz => ?_⟩
  obtain ⟨c,hc,rfl⟩ := (hb y hy.1 _).mp hz
  exact N.sum _ fun i => N.mul (hc i) (hv' i y (Set.mem_iInter.mp hy.2 i))

def carries (x : X.S) (s : X.F) : Prop := ∀ v ∈ M.stalk x, s • v ∈ N.stalk x

theorem clearCarries {U : X.S.Opens} [Nonempty U] (f : Γ(X.S,U)) (a : X.F)
    (h : ∀ y ∈ X.S.basicOpen f, M.carries N y a) :
    ∃ n : ℕ, ∀ y ∈ U, M.carries N y ((X.S.germToFunctionField U f)^n*a) := by
  let t := X.S.germToFunctionField U f
  have hx (x : U) : ∃ (W : X.S.Opens) (n : ℕ), x.val ∈ W ∧ ∀ i ≥ n, ∀ y ∈ W,
      M.carries N y (t^i*a) := by
    obtain ⟨V,m,b,hx,hb⟩ := M.finite x.val
    obtain ⟨V',l,b',hx',hb'⟩ := N.finite x.val
    obtain ⟨W,hw,hxW,hs⟩ := exists_isAffineOpen_mem_and_subset
      (show x.val ∈ U ⊓ (V ⊓ V') from ⟨x.property,hx,hx'⟩)
    have : Nonempty W := ⟨⟨_,hxW⟩⟩
    have hle : W ≤ U := fun _ hy => (hs hy).1
    let g := X.S.presheaf.map (homOfLE hle).op f
    have he : X.S.germToFunctionField W g = t := TopCat.Presheaf.germ_res_apply _ _ _ _ _
    have hv (j : Fin m) (y) (hy : y ∈ X.S.basicOpen g) : a • b j ∈ N.stalk y := by
      have hyw := X.S.basicOpen_le g hy
      have hyt : y ∈ X.S.basicOpen f := by
        unfold g at hy
        rw [Scheme.basicOpen_res] at hy
        exact hy.2
      apply h y hyt
      exact (hb y (hs hyw).2.1 _).mpr ⟨fun i => if i = j then 1 else 0,
        fun i => by dsimp only; split; exact (ringAt y).one_mem; exact (ringAt y).zero_mem,by simp⟩
    choose n hn using fun j => N.chartPower hw b' (fun y hy => hb' y (hs hy).2.2) g (hv j)
    refine ⟨W,Finset.univ.sup n,hxW,fun i hi y hy z hz => ?_⟩
    obtain ⟨c,hc,rfl⟩ := (hb y (hs hy).2.1 z).mp hz
    rw [Finset.smul_sum]
    apply N.sum
    intro j
    rw [smul_comm _ (c j),mul_smul]
    apply N.mul (hc j)
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le ((Finset.le_sup (f := n) (Finset.mem_univ j)).trans hi)
    rw [hd,Nat.add_comm,pow_add,mul_smul,← he]
    exact N.mul ((ringAt y).pow_mem (regSection hy _) _) (hn j y hy)
  choose W n hw hn using hx
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  obtain ⟨s,hs⟩ := (NoetherianSpace.isCompact (U : Set X.S)).elim_finite_subcover
    (fun x => (W x : Set X.S)) (fun x => (W x).isOpen)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hw _⟩)
  refine ⟨s.sup n,fun y hy => ?_⟩
  obtain ⟨x,hx',hxy⟩ := Set.mem_iUnion₂.mp (hs hy)
  exact hn x _ (Finset.le_sup hx') y hxy

def conductorIdeal (U : X.S.affineOpens) : Ideal Γ(X.S,U.val) where
  carrier := {s | ∀ (_ : Nonempty U.val), ∀ y ∈ U.val,
    M.carries N y (X.S.germToFunctionField U.val s)}
  zero_mem' := fun _ y _ v _ => by rw [map_zero,zero_smul]; exact N.zero y
  add_mem' := fun {a b} ha hb h y hy v hv => by
    rw [map_add,add_smul]; exact N.add (ha h y hy v hv) (hb h y hy v hv)
  smul_mem' := fun a b hb h y hy v hv => by
    rw [smul_eq_mul,map_mul,mul_smul]; exact N.mul (regSection hy _) (hb h y hy v hv)

theorem conductorMap (U : X.S.affineOpens) (f : Γ(X.S,U.val)) :
    (M.conductorIdeal N U).map (X.S.presheaf.map (homOfLE (X.S.basicOpen_le f)).op).hom =
      M.conductorIdeal N (X.S.affineBasicOpen f) := by
  let V := X.S.basicOpen f
  let r := (X.S.presheaf.map (homOfLE (X.S.basicOpen_le f)).op).hom
  have hres [Nonempty U.val] [Nonempty V] (a : Γ(X.S,U.val)) :
      X.S.germToFunctionField V (r a) = X.S.germToFunctionField U.val a :=
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have hall (hV : Nonempty V) : Nonempty U.val := by
    obtain ⟨x,hx⟩ := Classical.choice hV
    exact ⟨⟨x,X.S.basicOpen_le f hx⟩⟩
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha hV y hy
    have ht := hall hV
    have : Nonempty V := hV
    change M.carries N y (X.S.germToFunctionField V (r a))
    rw [hres a]
    exact ha ht y (X.S.basicOpen_le f hy)
  intro z hz
  by_cases hv : V = ⊥
  · have : Subsingleton Γ(X.S,V) := by rw [hv]; infer_instance
    exact (Subsingleton.elim (0 : Γ(X.S,V)) z) ▸ Ideal.zero_mem _
  have : Nonempty V := (Set.ne_empty_iff_nonempty.mp (show (V : Set X.S) ≠ ∅
    from fun e => hv (Opens.ext e))).to_subtype
  have ht := hall this
  have inst := U.property.isLocalization_basicOpen f
  change z ∈ (M.conductorIdeal N U).map (algebraMap Γ(X.S,U.val) Γ(X.S,V))
  obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq (.powers f) z
  have ha : r a ∈ M.conductorIdeal N (X.S.affineBasicOpen f) := by
    change algebraMap Γ(X.S,U.val) Γ(X.S,V) a ∈ _
    rw [← IsLocalization.mk'_spec' _ _ s]
    exact Ideal.mul_mem_left _ _ hz
  obtain ⟨d,hd⟩ := M.clearCarries N f (X.S.germToFunctionField U.val a)
    (fun y hy => by rw [← hres]; exact ha this y hy)
  apply (IsLocalization.mk'_mem_map_algebraMap_iff (.powers f) _ _ _ _).mpr
  exact ⟨f^d,⟨d,rfl⟩,fun _ => by rw [map_mul,map_pow]; exact hd⟩

def conductor : X.S.IdealSheafData where
  ideal := M.conductorIdeal N
  map_ideal_basicOpen := M.conductorMap N

theorem conductorAway (h : M.stalk x ⊆ N.stalk x) : x ∉ (M.conductor N).support := by
  obtain ⟨V,hV,hv⟩ := M.inclusionNear N h
  obtain ⟨U,hu,hx,hs⟩ := exists_isAffineOpen_mem_and_subset hV
  apply Frobenius.outsideSupport
  exact ⟨⟨U,hu⟩,hx,1,fun _ y hy v hz => by rw [map_one,one_smul]; exact hv y (hs hy) hz,by simp⟩

theorem conductorActs {a : X.F} (h : InIdeal (M.conductor N) x a) :
    M.carries N x a := by
  obtain ⟨U,hU,t,ht,rfl⟩ := h
  have : Nonempty U.val := ⟨⟨x,hU⟩⟩
  rw [X.S.algebraMap_germ_eq_germToFunctionField hU]
  exact ht this _ hU

end BCHM.Comparison.Lattice
end
