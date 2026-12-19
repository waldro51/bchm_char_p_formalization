module
import BCHM.Session2.Lattice

public import BCHM.Session2.WallMorphism
public import BCHM.Session2.WallUpper
import BCHM.Session2.ResolutionStalk
import BCHM.Session1.ProjectiveAmple
import BCHM.Numerical
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! The projection from the normalized comparison to the affine first
wall chart. On the function fields of the distinguished primes the map
is the old residue identification. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
open Session1
variable {k : Type u} [Field k] {X W Y Z U : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R : FanModel F W} {p : Modification R.Y X}
  {B : View R i Y} {S : Side C D.S} {G : Cut C}

theorem transformStalk (hx : IsNormal X.S) (hy : IsNormal Y.S) (L : Prime X) (E : Prime Y)
    (e : X.F ≃+* Y.F) (he : ∀ f, ord E (e f) = ord L f) :
    ∃ φ : Y.S.presheaf.stalk E.val →+* X.S.presheaf.stalk L.val,
      Function.Surjective φ ∧ ∀ v, e (algebraMap _ X.S.functionField (φ v)) =
        algebraMap _ Y.S.functionField v := by
  have := primeDVR hx L
  have := primeDVR hy E
  let a := algebraMap (X.S.presheaf.stalk L.val) X.S.functionField
  let b := algebraMap (Y.S.presheaf.stalk E.val) Y.S.functionField
  obtain ⟨φ,hφ⟩ := liftHom (e.symm.toRingHom.comp b) a
    (IsFractionRing.injective _ X.S.functionField) (fun v => by
      apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := L.val) _).mpr
      change 0 ≤ ord L (e.symm (b v))
      rw [← he,e.apply_symm_apply]
      exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := E.val) _).mp ⟨v,rfl⟩)
  have heq (v) : e (a (φ v)) = b v := by rw [hφ];exact e.apply_symm_apply _
  refine ⟨φ,?_,heq⟩
  intro u
  have hn : 0 ≤ ord E (e (a u)) := by
    rw [he]
    exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := L.val) _).mp ⟨u,rfl⟩
  obtain ⟨v,hv⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := E.val) _).mpr hn
  exact ⟨v,IsFractionRing.injective _ X.S.functionField (e.injective ((heq v).trans hv))⟩

theorem project {π : Z.S ⟶ Y.S} {g : Y.S ⟶ W.S} {f : Z.S ⟶ W.S}
    (hg : g ≫ W.toSpec = Y.toSpec) (hf : ProjectiveOver f) (he : π ≫ g = f) :
    ProjectiveOver π := by
  have : IsSeparated (g ≫ W.toSpec) := by rw [hg]; exact Y.quasiProjective.isSeparated
  have := IsSeparated.of_comp g W.toSpec
  exact ⟨IsProjectiveMorphism.of_comp π g (by rw [he]; exact hf.1),
    by rw [← hg,← Category.assoc,he,hf.2]⟩

theorem ampleProject [IsAlgClosed k] {π : Z.S ⟶ Y.S} {g : Y.S ⟶ W.S} {f : Z.S ⟶ W.S}
    (hz : IsNormal Z.S) (hp : ProjectiveOver π) (hf : ProjectiveOver f)
    (he : π ≫ g = f) {H : Divisor Z} (ha : Ample f H) : Ample π H := by
  apply (ampleConeCriterion _ hp hz _ (ampleReal ha)).mpr
  intro α h hn
  apply (ampleConeCriterion _ hf hz _ (ampleReal ha)).mp ha α _ hn
  refine closure_mono ?_ h
  rintro β ⟨n,C,r,hC,hr⟩
  refine ⟨n,C,r,fun l => ⟨?_,(hC l).2⟩,hr⟩
  rw [← he]
  exact fun x y => congrArg g ((hC l).1 x y)

theorem fieldTop (q : Modification X W) (s : Γ(W.S,⊤)) :
    q.pull (W.S.germToFunctionField ⊤ s) = X.S.germToFunctionField ⊤ (q.f.appTop s) := by
  obtain ⟨z⟩ := (show Nonempty X.S from inferInstance)
  rw [← W.S.algebraMap_germ_eq_germToFunctionField (x := q.f z) (U := ⊤) trivial,
    ← X.S.algebraMap_germ_eq_germToFunctionField (x := z) (U := ⊤) trivial,
    Resolution.stalk_comm]
  exact congrArg (algebraMap _ X.S.functionField) (q.f.germ_stalkMap_apply ⊤ z trivial s)

theorem restrictTop (f : Z.S ⟶ X.S) (s : Γ(X.S,⊤)) :
    RestrictsFunction f (X.S.germToFunctionField ⊤ s)
      (Z.S.germToFunctionField ⊤ (f.appTop s)) := by
  let η := genericPoint Z.S
  exact ⟨_,X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top (f η)) s,
    f.germ_stalkMap_apply ⊤ η trivial s⟩

theorem overWall (B : View R i Y) (S : Side C D.S) (π : S.T.S ⟶ Y.S)
    (he : ∀ (f : X.F) (s : S.U.F), RestrictsFunction S.ν.ι f s →
      RestrictsFunction π (B.move D f) (S.field s)) :
    π ≫ B.π = S.π := by
  have := D.affine
  apply ext_of_isAffine
  ext a
  apply S.T.S.germToFunctionField_injective ⊤
  let s := S.U.S.germToFunctionField ⊤ (S.ν.ι.appTop (D.f.f.appTop a))
  have hs : S.field s = S.T.S.germToFunctionField ⊤ (S.π.appTop a) := by
    apply S.s.pull.injective
    rw [Side.field,RingEquiv.trans_apply,RingEquiv.apply_symm_apply]
    unfold s
    rw [fieldTop,fieldTop]
    have h := congrArg Scheme.Hom.appTop S.comm
    simp only [Scheme.Hom.comp_appTop] at h
    exact congrArg (fun f : Γ(W.S,⊤) ⟶ Γ(S.V.S,⊤) =>
      S.V.S.germToFunctionField ⊤ (f a)) h
  have hh := he _ _ (restrictTop S.ν.ι (D.f.f.appTop a))
  rw [← fieldTop,View.move,RingEquiv.trans_apply,RingEquiv.symm_apply_apply,B.acts] at hh
  rw [Scheme.Hom.comp_appTop]
  exact (restrictUnique (restrictTop π (B.π.appTop a)) hh).trans hs

theorem projection (A : Polar B C) (a : InitialMap C R p) (hi : i.val = 0)
    (M : Marked S G) :
    ∃ π : S.T.S ⟶ Y.S, ProjectiveOver π ∧ π (genericPoint S.T.S) = B.E.val ∧
      π ≫ B.π = S.π ∧ ∀ (f : X.F) (s : S.U.F), RestrictsFunction S.ν.ι f s ↔
        RestrictsFunction π (B.move D f) (S.field s) := by
  have he (f : X.F) : ord B.E (B.move D f) = ord D.S f := by
    rw [B.leftValue a,show i.castSucc = 0 from Fin.ext hi,ord,
      Resolution.ord_pull p D.dlt.1.2.1.1 _ (by rw [a.zero,D.S.property]),a.zero]
    rfl
  let η := genericPoint S.U.S
  have hl : ∃ φ : Y.S.presheaf.stalk B.E.val →+* X.S.presheaf.stalk (S.ν.ι η),
      Function.Surjective φ ∧ ∀ v, B.move D (algebraMap _ X.S.functionField (φ v)) =
        algebraMap _ Y.S.functionField v := by
    dsimp [η]
    rw [S.ν.generic]
    exact transformStalk D.dlt.1.2.1.1 B.normal _ _ _ he
  obtain ⟨φ,hφ,hv⟩ := hl
  let ρ := S.field.toRingHom.comp ((S.ν.ι.stalkMap η).hom.comp φ)
  have : IsLocalHom φ := IsLocalHom.of_surjective φ hφ
  have : IsLocalHom ρ := by unfold ρ; infer_instance
  have := B.affine
  obtain ⟨π,hπ,hσ,_⟩ := realize (Z := S.T) B.E.val ρ (fun u z => by
    let x := Y.S.presheaf.germ ⊤ B.E.val trivial u
    have h : B.move D (algebraMap _ X.S.functionField (φ x)) ∈ Sections ((0:ℤ) • A.P) := by
      rw [hv,zero_smul]
      intro y
      apply Lattice.localOfReg
      rw [show algebraMap _ Y.S.functionField x = _ from
        Y.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) u]
      exact ⟨_,Y.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top y) u⟩
    have hb := upper A a hi M h (show RestrictsFunction S.ν.ι _
      (S.ν.ι.stalkMap η (φ x)) from ⟨_,rfl,rfl⟩)
    rw [zero_smul] at hb
    exact regOfLocal S.normal (hb z))
  have hr (f : X.F) (s : S.U.F) (h : RestrictsFunction S.ν.ι f s) :
      RestrictsFunction π (B.move D f) (S.field s) := by
    obtain ⟨x,rfl,rfl⟩ := h
    obtain ⟨v,rfl⟩ := hφ x
    rw [hv]
    exact hσ v
  have hc := overWall B S π hr
  refine ⟨π,project B.overBase S.projective hc,hπ,hc,fun f s => ⟨hr f s,fun h => ?_⟩⟩
  have hg : Reg B.E.val (B.move D f) := by
    rw [← hπ]
    obtain ⟨v,hv,_⟩ := h
    exact ⟨v,hv⟩
  obtain ⟨v,hv'⟩ := hg
  have h' := hv v
  rw [hv'] at h'
  have h₀ : RestrictsFunction S.ν.ι f (S.ν.ι.stalkMap η (φ v)) :=
    ⟨φ v,(B.move D).injective h',rfl⟩
  rw [S.field.injective (restrictUnique h (hr _ _ h₀))]; exact h₀

end BCHM.Comparison.WallChart
end
