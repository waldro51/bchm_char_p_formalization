module

public import BCHM.Session4.OrbitPower
public import BCHM.Session4.StageOverlapPower
import StacksFrontier.AlgebraicGeometry.NoetherianApproximation.Reduction
import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Descent of functions invariant on geometric points of the relation of pairs. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.Frobenius
open scoped Classical
universe u
namespace BCHM.BPF.ConeStein
variable {E T D : Scheme.{u}} {p : ℕ}

private def rest (U : E.Opens) : Γ(E,⊤) ⟶ Γ(E,U) :=
  E.presheaf.map (homOfLE le_top).op

private theorem rest_appLE (a : D ⟶ E) (U : E.Opens) (V : D.Opens) (h : V ≤ a ⁻¹ᵁ U) :
    rest U ≫ a.appLE U V h = a.appTop ≫ rest V := by
  unfold rest
  rw [a.map_appLE]
  rfl

variable (v : E ⟶ T) [IsFinite v] (s : Γ(E,⊤))
    (hs : ∀ {K : Type u} [Field K] [IsAlgClosed K] (d : Γ(pullback v v,⊤) →+* K),
      d ((pullback.fst v v).appTop s) = d ((pullback.snd v v).appTop s))

include hs in
/-- A pair of affine points over the same point gives an evaluation on the
ring of global functions on the fibre product, via its affine chart. -/
private theorem invariantOnChart (V : T.Opens) (hV : IsAffineOpen V)
    {K : Type u} [Field K] [IsAlgClosed K] (x y : Γ(E,v ⁻¹ᵁ V) →+* K)
    (he : x.comp (v.app V).hom = y.comp (v.app V).hom) :
    x (rest _ s) = y (rest _ s) := by
  let U := v ⁻¹ᵁ V
  let W := pullback.fst v v ⁻¹ᵁ U ⊓ pullback.snd v v ⁻¹ᵁ U
  have hU := hV.preimage v
  have H := isPushout_appLE_of_isPullback (IsPullback.of_hasPullback v v)
    hV hU le_rfl hU le_rfl (show W = _ from rfl)
  rw [Scheme.Hom.appLE_eq_app] at H
  have hh : v.app V ≫ CommRingCat.ofHom x = v.app V ≫ CommRingCat.ofHom y :=
    CommRingCat.hom_ext he
  let d := H.desc _ _ hh
  have ht := hs (rest W ≫ d).hom
  change d (rest W ((pullback.fst v v).appTop s)) =
    d (rest W ((pullback.snd v v).appTop s)) at ht
  rw [← CommRingCat.comp_apply (pullback.fst v v).appTop, ← CommRingCat.comp_apply
    (pullback.snd v v).appTop, ← rest_appLE _ U W inf_le_left, ← rest_appLE _ U W inf_le_right,
    ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Category.assoc, Category.assoc,
    H.inl_desc, H.inr_desc] at ht
  exact ht

include hs in
private theorem localPower [IsLocallyNoetherian T]
    (hp : p.Prime) (hc : IsInCharacteristic T p) (V : T.affineOpens) :
    ∃ e : ℕ, ∃ t : Γ(T,V.val), v.app V.val t = (rest _ s)^(p^e) := by
  have := IsLocallyNoetherian.component_noetherian V
  exact Orbit.powerOnImage hp (cast_eq_zero_of_isInCharacteristic hc V.val)
    (v.app V.val).hom (v.finite_app V.val V.property).to_isIntegral _
    (invariantOnChart v s hs V.val V.property)

omit [IsFinite v] in
private theorem app_res {U V : T.Opens} (h : U ≤ V) (t : Γ(T,V)) :
    v.app U (T.presheaf.map (homOfLE h).op t) =
      E.presheaf.map (homOfLE (v.preimage_mono h)).op (v.app V t) := by
  rw [← CommRingCat.comp_apply,v.naturality]
  rfl

section Glue
variable [IsLocallyNoetherian T] [CompactSpace T]

include hs in
/-- On a finite cover of a Noetherian target in characteristic p, a function
constant on geometric fibres descends after a Frobenius power. First choose
a common exponent on a finite affine covering. Surjectivity makes the
discrepancies on the overlaps nilpotent, so one more power makes the
local functions agree exactly. -/
theorem descendPower (hp : p.Prime) (hc : IsInCharacteristic T p)
    (hv : Function.Surjective v) :
    ∃ e : ℕ, ∃ t : Γ(T,⊤), v.appTop t = s^(p^e) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n,A,hA⟩ := T.exists_finite_affineOpens_sup_eq_top ⊥
  let W (i : Fin n) := (A i).val
  have hw : ⊤ ≤ iSup W := (show iSup W = ⊤ by simpa [W] using hA).ge
  choose e t ht using fun i => localPower v s hs hp hc (A i)
  let d := Finset.univ.sup e
  have h (i : Fin n) : ∃ a : Γ(T,W i), v.app (W i) a = rest _ (s^(p^d)) := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le
      (show e i ≤ d from Finset.le_sup (f := e) (Finset.mem_univ i))
    refine ⟨t i ^ (p^m),?_⟩
    rw [map_pow,ht i,hm,pow_add,pow_mul,map_pow,map_pow]
  choose a ha using h
  obtain ⟨b,hb⟩ := equalityPower hc v hv
  have hmatch : TopCat.Presheaf.IsCompatible T.presheaf W (fun i => (a i)^(p^b)) := by
    intro i j
    change T.presheaf.map (homOfLE inf_le_left).op ((a i)^(p^b)) =
      T.presheaf.map (homOfLE inf_le_right).op ((a j)^(p^b))
    rw [map_pow,map_pow]
    apply hb (W i ⊓ W j)
    rw [app_res,app_res,ha,ha]
    unfold rest
    rw [← CommRingCat.comp_apply,← CommRingCat.comp_apply,← Functor.map_comp,
      ← Functor.map_comp]
    rfl
  obtain ⟨g,hg,_⟩ := T.sheaf.existsUnique_gluing' W ⊤ (fun _ => homOfLE le_top)
    hw _ hmatch
  refine ⟨d+b,g,?_⟩
  have hw' : ⊤ ≤ ⨆ i, v ⁻¹ᵁ W i := by
    intro x _
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hw (show v x ∈ (⊤ : T.Opens) from trivial))
    exact Opens.mem_iSup.mpr ⟨i,hi⟩
  refine E.sheaf.eq_of_locally_eq' _ _ (fun _ => homOfLE le_top) hw' _ _ (fun i => ?_)
  change rest (v ⁻¹ᵁ W i) (v.app ⊤ g) = rest _ (s^(p^(d+b)))
  refine (app_res v (V := ⊤) (U := W i) le_top g).symm.trans
    ((congrArg (v.app _) (hg i)).trans ?_)
  rw [map_pow, ha, pow_add, pow_mul, map_pow _ (s ^ _) _]

end Glue

theorem descend {k : Type u} [Field k] [CharP k p] (hp : p.Prime)
    (b : T ⟶ Spec (.of k)) [LocallyOfFiniteType b] [CompactSpace T]
    (v : E ⟶ T) [IsFinite v] (hv : Function.Surjective v)
    (s : Γ(E,⊤)) (hs : ∀ {K : Type u} [Field K] [IsAlgClosed K]
      (d : Γ(pullback v v,⊤) →+* K),
      d ((pullback.fst v v).appTop s) = d ((pullback.snd v v).appTop s)) :
    ∃ e : ℕ, ∃ t : Γ(T,⊤), v.appTop t = s^(p^e) := by
  have := LocallyOfFiniteType.isLocallyNoetherian b
  exact descendPower v s hs hp (isInCharacteristic_of_over (Over.mk b)) hv

end BCHM.BPF.ConeStein
end
