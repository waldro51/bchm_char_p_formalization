module

public import BCHM.Types.BasePointFree
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.Topology.NoetherianSpace
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {X Z : Scheme.{u}} {g : X ⟶ Z} {n : ℕ} {L : Line Z} {O : X.Opens}

def Line.generator (L : Line Z) (g : X ⟶ Z) (n : ℕ) (O : X.Opens) (x : X) : Prop :=
  ∃ s : ∀ i, Γ(X, O ⊓ (g ⁻¹ᵁ L.V i)),
    (∀ i j y, ∀ hy : y ∈ O, ∀ hi : g y ∈ L.V i, ∀ hj : g y ∈ L.V j,
      X.presheaf.germ (O ⊓ (g ⁻¹ᵁ L.V i)) y ⟨hy, hi⟩ (s i) =
      g.stalkMap y (Z.presheaf.germ (L.V i ⊓ L.V j) (g y) ⟨hi, hj⟩ (L.u i j).val)^n *
      X.presheaf.germ (O ⊓ (g ⁻¹ᵁ L.V j)) y ⟨hy, hj⟩ (s j)) ∧
    ∃ i, ∃ h : x ∈ O ⊓ (g ⁻¹ᵁ L.V i), IsUnit (X.presheaf.germ _ x h (s i))

abbrev Line.frame (L : Line Z) (g : X ⟶ Z) (O : X.Opens) (i : L.I) :=
  O ⊓ (g ⁻¹ᵁ L.V i)

def Line.ratio (L : Line Z) (g : X ⟶ Z) (i j : L.I)
    (y : X) (hi : g y ∈ L.V i) (hj : g y ∈ L.V j) :=
  g.stalkMap y (Z.presheaf.germ (L.V i ⊓ L.V j) (g y) ⟨hi,hj⟩ (L.u i j).val)

theorem Line.ratio_cocycle (L : Line Z) (g : X ⟶ Z) (i j l : L.I)
    (y : X) (hi : g y ∈ L.V i) (hj : g y ∈ L.V j) (hl : g y ∈ L.V l) :
    L.ratio g i j y hi hj * L.ratio g j l y hj hl = L.ratio g i l y hi hl := by
  unfold ratio
  rw [← map_mul]
  exact congrArg (g.stalkMap y) (L.cocycle i j (g y) ⟨hi,hj⟩ l hl)

theorem Line.ratio_unit (L : Line Z) (g : X ⟶ Z) (i j : L.I)
    (y : X) (hi : g y ∈ L.V i) (hj : g y ∈ L.V j) :
    IsUnit (L.ratio g i j y hi hj) :=
  ((L.u i j).isUnit.map (Z.presheaf.germ (L.V i ⊓ L.V j) (g y) ⟨hi,hj⟩).hom).map (g.stalkMap y).hom

theorem Line.generator_refinement {x : X} {I : Type u} (a : I → L.I)
    (A : I → X.Opens) (ha : ∀ i, A i ≤ L.frame g O (a i))
    (hc : ∀ y ∈ O, ∃ i, y ∈ A i)
    (s : ∀ i, Γ(X,A i))
    (hs : ∀ i j y, ∀ hi : y ∈ A i, ∀ hj : y ∈ A j,
      X.presheaf.germ _ y hi (s i) =
        L.ratio g (a i) (a j) y (ha i hi).2 (ha j hj).2 ^ n * X.presheaf.germ _ y hj (s j))
    (i₀ : I) (h₀ : x ∈ A i₀) (hu : IsUnit (X.presheaf.germ _ x h₀ (s i₀))) :
    L.generator g n O x := by
  let V := L.frame g O
  let W (j : L.I) (i : I) := V j ⊓ A i
  let t (j : L.I) (i : I) : Γ(X,W j i) :=
    (g.appLE (L.V j ⊓ L.V (a i)) (W j i) (fun _ h => ⟨h.1.2,(ha i h.2).2⟩)
      (L.u j (a i)).val)^n * X.presheaf.map (homOfLE inf_le_right).op (s i)
  have gt (j : L.I) (i : I) (y : X) (h : y ∈ W j i) :
      X.presheaf.germ _ y h (t j i) =
      L.ratio g j (a i) y h.1.2 (ha i h.2).2 ^ n * X.presheaf.germ _ y h.2 (s i) := by
    unfold t Scheme.Hom.appLE Line.ratio
    erw [map_mul,map_pow,ConcreteCategory.comp_apply,TopCat.Presheaf.germ_res_apply,
      TopCat.Presheaf.germ_res_apply,Scheme.Hom.germ_stalkMap_apply]
  have compat (j : L.I) : TopCat.Presheaf.IsCompatible X.presheaf (W j) (t j) := by
    intro i l
    apply TopCat.Presheaf.section_ext X.sheaf
    intro y hy
    change X.presheaf.germ (W j i ⊓ W j l) y hy
        (X.presheaf.map (Opens.infLELeft _ _).op (t j i)) =
      X.presheaf.germ (W j i ⊓ W j l) y hy
        (X.presheaf.map (Opens.infLERight _ _).op (t j l))
    erw [TopCat.Presheaf.germ_res_apply,TopCat.Presheaf.germ_res_apply,
      gt j i y hy.1,gt j l y hy.2,hs i l y hy.1.2 hy.2.2,← mul_assoc,
      ← mul_pow,L.ratio_cocycle]
  have glue (j : L.I) : ∃ G : Γ(X,V j), ∀ i, ∀ y (hy : y ∈ W j i),
      X.presheaf.germ (V j) y hy.1 G = X.presheaf.germ (W j i) y hy (t j i) := by
    have hcover : V j ≤ iSup (W j) := by
      intro y hy
      obtain ⟨i,hi⟩ := hc y hy.1
      exact Opens.mem_iSup.mpr ⟨i,hy,hi⟩
    obtain ⟨G,hG,_⟩ := X.sheaf.existsUnique_gluing' (W j) (V j)
      (fun i => homOfLE inf_le_left) hcover (t j) (compat j)
    refine ⟨G,fun i y hy => ?_⟩
    have hres : X.presheaf.map (homOfLE (inf_le_left : W j i ≤ V j)).op G = t j i := hG i
    have hh := congrArg (X.presheaf.germ (W j i) y hy) hres
    rwa [TopCat.Presheaf.germ_res_apply] at hh
  choose G hG using glue
  refine ⟨G,?_,a i₀,ha i₀ h₀,?_⟩
  · intro j l y hy hj hl
    obtain ⟨i,hi⟩ := hc y hy
    have hj' : y ∈ W j i := ⟨⟨hy,hj⟩,hi⟩
    have hl' : y ∈ W l i := ⟨⟨hy,hl⟩,hi⟩
    erw [hG j i y hj',hG l i y hl',gt j i y hj',gt l i y hl']
    change _ = L.ratio g j l y hj hl ^ n * _
    erw [← mul_assoc,← mul_pow,L.ratio_cocycle g j l (a i) y hj hl (ha i hi).2]
  · have h : x ∈ W (a i₀) i₀ := ⟨ha i₀ h₀,h₀⟩
    erw [hG _ i₀ x h,gt _ _ x h]
    exact ((L.ratio_unit g _ _ x (ha i₀ h₀).2 (ha i₀ h₀).2).pow n).mul hu

theorem Line.generator_of_cover {x : X} {I : Type u} (a : I → L.I)
    (hc : ∀ y ∈ O, ∃ i, g y ∈ L.V (a i))
    (s : ∀ i, Γ(X,L.frame g O (a i)))
    (hs : ∀ i j y, ∀ hi : y ∈ L.frame g O (a i), ∀ hj : y ∈ L.frame g O (a j),
      X.presheaf.germ _ y hi (s i) =
        L.ratio g (a i) (a j) y hi.2 hj.2 ^ n * X.presheaf.germ _ y hj (s j))
    (i₀ : I) (h₀ : x ∈ L.frame g O (a i₀)) (hu : IsUnit (X.presheaf.germ _ x h₀ (s i₀))) :
    L.generator g n O x := by
  exact Line.generator_refinement a (fun i => L.frame g O (a i)) (fun _ => le_rfl)
    (fun y hy => (hc y hy).imp fun _ hi => ⟨hy,hi⟩) s hs i₀ h₀ hu

private abbrev restr {V W : X.Opens} (h : W ≤ V) (s : Γ(X,V)) : Γ(X,W) :=
  X.presheaf.map (homOfLE h).op s

private theorem restr_germ {V W : X.Opens} (h : W ≤ V) (s : Γ(X,V)) (x : X) (hx : x ∈ W) :
    X.presheaf.germ _ x hx (restr h s) = X.presheaf.germ _ x (h hx) s :=
  X.presheaf.germ_res_apply _ _ _ _

variable [NoetherianSpace X]

/-- Clear denominators on an arbitrary frame and record the equality on germs. -/
private theorem clearOne (f : Γ(X,O)) (U : X.Opens) (s : Γ(X,X.basicOpen f ⊓ U)) :
    ∃ (m : ℕ) (t : Γ(X,O ⊓ U)), ∀ x (hx : x ∈ X.basicOpen f ⊓ U),
      X.presheaf.germ (O ⊓ U) x ⟨X.basicOpen_le f hx.1,hx.2⟩ t =
        X.presheaf.germ O x (X.basicOpen_le f hx.1) f ^ m * X.presheaf.germ _ x hx s := by
  let h : O ⊓ U ≤ O := inf_le_left
  let z := restr h f
  have he : X.basicOpen z = X.basicOpen f ⊓ U := by
    unfold z restr
    rw [Scheme.basicOpen_res,inf_right_comm,inf_eq_right.mpr (X.basicOpen_le f)]
  let w := restr he.le s
  obtain ⟨m,t,ht⟩ := exists_eq_pow_mul_of_isCompact_of_isQuasiSeparated X (O ⊓ U)
    (NoetherianSpace.isCompact _) (fun _ _ _ _ _ _ _ _ => NoetherianSpace.isCompact _) z w
  refine ⟨m,t,fun x hx => ?_⟩
  have hx' : x ∈ X.basicOpen z := he.ge hx
  have hh := congrArg (X.presheaf.germ _ x hx') ht
  change X.presheaf.germ _ x hx' (restr (X.basicOpen_le z) t) =
    X.presheaf.germ _ x hx' ((restr (X.basicOpen_le z) z)^m * w) at hh
  unfold w z at hh
  erw [restr_germ,map_mul,map_pow,restr_germ,restr_germ,restr_germ] at hh
  exact hh

private theorem clearOverlap (f : Γ(X,O)) (U : X.Opens) (hle : U ≤ O) (s : Γ(X,U))
    (hs : ∀ x (hx : x ∈ U), x ∈ X.basicOpen f → X.presheaf.germ U x hx s = 0) :
    ∃ m : ℕ, ∀ d ≥ m, ∀ x (hx : x ∈ U),
      X.presheaf.germ O x (hle hx) f ^ d * X.presheaf.germ U x hx s = 0 := by
  let z := restr hle f
  have hz : X.basicOpen z ≤ X.basicOpen f := by
    unfold z restr
    rw [Scheme.basicOpen_res]
    exact inf_le_right
  have he : restr (X.basicOpen_le z) s = 0 := by
    apply TopCat.Presheaf.section_ext X.sheaf
    intro x hx
    erw [restr_germ,hs x _ (hz hx),map_zero]
  obtain ⟨m,hm⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact X
    (NoetherianSpace.isCompact _) s z he
  refine ⟨m,fun d hd x hx => ?_⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hd
  have h := congrArg (X.presheaf.germ U x hx) hm
  rw [map_mul,map_pow,map_zero] at h
  unfold z at h
  rw [restr_germ] at h
  rw [Nat.add_comm,pow_add,mul_assoc,h,mul_zero]

private theorem clearRatio (f : Γ(X,O)) (i j : L.I) (a : Γ(X,L.frame g O i))
    (b : Γ(X,L.frame g O j))
    (h : ∀ y, ∀ hi : y ∈ L.frame g O i, ∀ hj : y ∈ L.frame g O j, y ∈ X.basicOpen f →
      X.presheaf.germ _ y hi a = L.ratio g i j y hi.2 hj.2 ^ n * X.presheaf.germ _ y hj b) :
    ∃ m : ℕ, ∀ d ≥ m, ∀ y, ∀ hi : y ∈ L.frame g O i, ∀ hj : y ∈ L.frame g O j,
      X.presheaf.germ _ y hi.1 f ^ d * X.presheaf.germ _ y hi a =
        L.ratio g i j y hi.2 hj.2 ^ n * (X.presheaf.germ _ y hj.1 f ^ d *
          X.presheaf.germ _ y hj b) := by
  let U := L.frame g O i ⊓ L.frame g O j
  let u := g.appLE (L.V i ⊓ L.V j) U (fun _ h => ⟨h.1.2,h.2.2⟩) (L.u i j).val
  let s : Γ(X,U) := restr inf_le_left a - u^n * restr inf_le_right b
  have hs (y : X) (hy : y ∈ U) :
      X.presheaf.germ _ y hy s = X.presheaf.germ _ y hy.1 a -
        L.ratio g i j y hy.1.2 hy.2.2 ^ n * X.presheaf.germ _ y hy.2 b := by
    unfold s u Scheme.Hom.appLE Line.ratio
    erw [map_sub,map_mul,map_pow,restr_germ,restr_germ,ConcreteCategory.comp_apply,
      TopCat.Presheaf.germ_res_apply,Scheme.Hom.germ_stalkMap_apply]
    rfl
  obtain ⟨m,hm⟩ := clearOverlap f U (fun _ h => h.1.1) s
    (fun y hy hf => by erw [hs y hy,h y hy.1 hy.2 hf,sub_self])
  refine ⟨m,fun d hd y hi hj => ?_⟩
  have h' := hm d hd y ⟨hi,hj⟩
  erw [hs y ⟨hi,hj⟩,mul_sub,sub_eq_zero] at h'
  erw [h',mul_left_comm]

/- Extend a generator across the complement of a basic open. Clear its
coefficients first, then clear the finitely many compatibility equalities. -/
set_option backward.isDefEq.respectTransparency false in
theorem Line.generator.clear {x : X} (f : Γ(X,O)) (h : L.generator g n (X.basicOpen f) x) :
    L.generator g n O x := by
  obtain ⟨s,hs,i₀,hi₀,hu⟩ := h
  have hc : Set.univ ⊆ ⋃ i, (L.V i : Set Z) := by
    intro z _
    exact Set.mem_iUnion.mpr (Opens.mem_iSup.mp (show z ∈ iSup L.V from
      L.cover.symm ▸ Opens.mem_top z))
  have hcov : (O : Set X) ⊆ ⋃ i, (g ⁻¹ᵁ L.V i : Set X) :=
    fun y _ => by
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hc (Set.mem_univ (g y)))
      exact Set.mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨J,hJ⟩ := (NoetherianSpace.isCompact (O : Set X)).elim_finite_subcover _
    (fun i => (g ⁻¹ᵁ L.V i).isOpen) hcov
  let I := insert i₀ J
  have hI (y : X) (hy : y ∈ O) : ∃ i : I, g y ∈ L.V i.val := by
    obtain ⟨i,hi,hyi⟩ := Set.mem_iUnion₂.mp (hJ hy)
    exact ⟨⟨i,Finset.mem_insert_of_mem hi⟩,hyi⟩
  choose m t ht using fun i => clearOne f (g ⁻¹ᵁ L.V i) (s i)
  let d := I.sup m
  let v (i : I) := L.frame g O i.val
  let b (i : I) : Γ(X,v i) := restr inf_le_left f ^ (d-m i.val) * t i.val
  have hb (i : I) (y : X) (hi : y ∈ v i) (hy : y ∈ X.basicOpen f) :
      X.presheaf.germ _ y hi (b i) =
      X.presheaf.germ _ y hi.1 f ^ d * X.presheaf.germ (X.basicOpen f ⊓ g ⁻¹ᵁ L.V i.val) y ⟨hy,hi.2⟩ (s i.val) := by
    have hle : m i.val ≤ d := Finset.le_sup i.property
    unfold b
    erw [map_mul,map_pow,restr_germ,ht i.val y ⟨hy,hi.2⟩,← mul_assoc,
      ← pow_add,Nat.sub_add_cancel hle]
  have ha (i j : I) (y : X) (hi : y ∈ v i) (hj : y ∈ v j) (hy : y ∈ X.basicOpen f) :
      X.presheaf.germ _ y hi (b i) = L.ratio g i.val j.val y hi.2 hj.2 ^ n *
        X.presheaf.germ _ y hj (b j) := by
    erw [hb i y hi hy,hb j y hj hy,hs i.val j.val y hy hi.2 hj.2,mul_left_comm]
    rfl
  choose k hk using fun i j : I => clearRatio (L := L) (g := g) f i.val j.val
    (b i) (b j) (ha i j)
  let e := Finset.univ.sup (fun i : I => Finset.univ.sup (k i))
  have he (i j : I) : k i j ≤ e :=
    (Finset.le_sup (f := k i) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun i : I => Finset.univ.sup (k i)) (Finset.mem_univ i))
  let i : I := ⟨i₀,Finset.mem_insert_self ..⟩
  have hx : x ∈ v i := ⟨X.basicOpen_le f hi₀.1,hi₀.2⟩
  refine Line.generator_of_cover (fun j : I => j.val) hI
    (fun j => restr inf_le_left f ^ e * b j) ?_ i hx ?_
  · intro j l y hj hl
    erw [map_mul,map_pow,restr_germ]
    conv_rhs => arg 2; erw [map_mul,map_pow,restr_germ]
    exact hk j l _ (he j l) y hj hl
  · have hunit := (X.mem_basicOpen f x hx.1).mp hi₀.1
    erw [map_mul,map_pow,restr_germ,hb i x hx hi₀.1]
    exact (hunit.pow _).mul ((hunit.pow _).mul hu)

end BCHM.BPF
end
end
