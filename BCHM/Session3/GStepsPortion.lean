module

public import BCHM.Session3.GStepsOpenLinks
public import BCHM.Session3.GStepsModification
import BCHM.Session4.OpenMargin
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! # Repeated restriction to a common base

A portion of a cut is given by a cartesian square with two open
immersions. It is harmless to replace a portion by another one over
the same domain, including after restricting again. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session3 SmallModels
variable {k : Type u} [Field k] [IsAlgClosed k]
    {U W V : Variety k} {S : CutModel W} {T : CutModel V} {Z : CutModel U}
    {u : V.S ⟶ W.S} {v : U.S ⟶ V.S} {w : U.S ⟶ W.S}

attribute [local instance] Portion.op

abbrev Portion.openCut (S : CutModel W) (O : W.S.Opens)
    (ho : (O : Set W.S).Nonempty) (h : ((S.π ⁻¹ᵁ O) : Set S.X.S).Nonempty) :
    CutModel (Open.openPart W O ho) :=
  ⟨Open.openPart S.X _ h,cut S.π O ho h,cutProjective S.proj O ho h,
    Open.normalOpenPart S.X S.normal _,Open.factorial (S.π ⁻¹ᵁ O).ι S.fac,
    Open.divisor (S.π ⁻¹ᵁ O).ι S.D, Open.divisor (S.π ⁻¹ᵁ O).ι S.C⟩

def Portion.ofOpen (S : CutModel W) (O : W.S.Opens)
    (ho : (O : Set W.S).Nonempty) (h : ((S.π ⁻¹ᵁ O) : Set S.X.S).Nonempty) :
    Portion S (openCut S O ho h) O.ι :=
  ⟨(S.π ⁻¹ᵁ O).ι,show IsOpenImmersion (S.π ⁻¹ᵁ O).ι from inferInstance,rfl,
    (morphismRestrict_ι _ _).symm,
    (Scheme.Opens.range_ι (S.π ⁻¹ᵁ O)).trans
      (congrArg (Set.preimage S.π) (Scheme.Opens.range_ι O)).symm,rfl,rfl⟩

theorem Portion.exists (S : CutModel W) (u : V.S ⟶ W.S) [IsOpenImmersion u]
    (hu : u ≫ W.toSpec = V.toSpec) (h : ∃ x, S.π x ∈ Set.range u) :
    ∃ T, Nonempty (Portion S T u) := by
  let O := u.opensRange
  have ho : (O : Set W.S).Nonempty := Set.range_nonempty u
  have hx : ((S.π ⁻¹ᵁ O) : Set S.X.S).Nonempty := h
  let T := openCut S O ho hx
  let q := ofOpen S O ho hx
  let e : (Open.openPart W O ho).S ≅ V.S := u.isoOpensRange.symm
  have he : e.hom ≫ u = O.ι := by
    rw [← cancel_epi e.inv,Iso.inv_hom_id_assoc]
    exact u.isoOpensRange_hom_ι.symm
  have he' : e.hom ≫ V.toSpec = (Open.openPart W O ho).toSpec := by
    rw [← hu,← Category.assoc,he]
  have hp : ProjectiveOver (X := T.X) (U := V) (T.π ≫ e.hom) :=
    ⟨IsProjectiveMorphism.of_iso (Iso.refl _) e (by simp) T.proj.1,
      by rw [Category.assoc,he',T.proj.2]⟩
  let T' : CutModel V := ⟨T.X,_,hp,T.normal,T.fac,T.D,T.C⟩
  refine ⟨T',⟨⟨q.i,q.op,q.overK,?_,?_,q.adj,q.scale⟩⟩⟩
  · change q.i ≫ S.π = (T.π ≫ e.hom) ≫ u
    rw [Category.assoc,he]
    exact q.square
  · rw [q.image,O.range_ι]
    rfl

def Portion.trans (q : Portion S T u) (r : Portion T Z v) [IsOpenImmersion u]
    (he : v ≫ u = w) : Portion S Z w where
  i := r.i ≫ q.i
  op := inferInstance
  overK := by rw [Category.assoc,q.overK,r.overK]
  square := by rw [Category.assoc,q.square,← Category.assoc,r.square,Category.assoc,he]
  image := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      refine ⟨Z.π z,?_⟩
      change w (Z.π z) = ((r.i ≫ q.i) ≫ S.π) z
      rw [Category.assoc,q.square,← Category.assoc,r.square,Category.assoc,he]
      rfl
    · rintro ⟨z,hz⟩
      rw [← he] at hz
      obtain ⟨y,rfl⟩ := q.image.ge (show S.π x ∈ Set.range u from ⟨_,hz⟩)
      have hy : T.π y = v z := by
        apply u.isOpenEmbedding.injective
        change (T.π ≫ u) y = _
        rw [← q.square]
        exact hz.symm
      obtain ⟨a,ha⟩ := r.image.ge (show T.π y ∈ Set.range v from ⟨_,hy.symm⟩)
      exact ⟨a,congrArg q.i ha⟩
  adj := by rw [r.adj,q.adj]; ext; simp only [Open.coeff,Open.prime_comp]
  scale := by rw [r.scale,q.scale]; ext; simp only [Open.coeff,Open.prime_comp]

theorem Portion.ample (q : Portion S T u) (r : Portion S Z w)
    [IsOpenImmersion u] [IsOpenImmersion w] (h : Set.range w ⊆ Set.range u)
    {A : Divisor S.X} (ha : Ample T.π (Open.divisor q.i A)) :
    Ample Z.π (Open.divisor r.i A) := by
  let v := IsOpenImmersion.lift u w h
  have hv : v ≫ u = w := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (v ≫ u) := hv.symm ▸ ‹IsOpenImmersion w›
  have : IsOpenImmersion v := IsOpenImmersion.of_comp v u
  have hi : Set.range r.i ⊆ Set.range q.i := by
    rw [q.image,r.image]
    exact Set.preimage_mono h
  let j := IsOpenImmersion.lift q.i r.i hi
  have hj : j ≫ q.i = r.i := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (j ≫ q.i) := hj.symm ▸ r.op
  have : IsOpenImmersion j := IsOpenImmersion.of_comp j q.i
  have hs : j ≫ T.π = Z.π ≫ v := by
    apply (cancel_mono u).mp
    rw [Category.assoc,← q.square,← Category.assoc,hj,r.square,Category.assoc,hv]
  have him : Set.range j = T.π ⁻¹' Set.range v := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨Z.π z,congrArg (fun m : Z.X.S ⟶ V.S => m z) hs.symm⟩
    · rintro ⟨a,ha⟩
      have hw' : S.π (q.i x) = w a := by
        change (q.i ≫ S.π) x = _
        rw [q.square,← hv,Scheme.Hom.comp_apply,← ha]
        rfl
      obtain ⟨z,hz⟩ := r.image.ge (show S.π (q.i x) ∈ Set.range w from ⟨_,hw'.symm⟩)
      exact ⟨z,q.i.isOpenEmbedding.injective
        ((congrArg (fun m : Z.X.S ⟶ S.X.S => m z) hj).trans hz)⟩
  have e : Open.divisor r.i A = Open.divisor j (Open.divisor q.i A) := by
    ext P
    simp only [Open.coeff,← Open.prime_comp,hj]
  rw [e]
  exact Open.ample j v hs him ha

theorem Portion.nef (q : Portion S T u) {r : ℝ} (hn : Nef S.π (S.D + r • S.C)) :
    Nef T.π (T.D + r • T.C) := by
  have e : T.D + r • T.C = Open.divisor q.i (S.D + r • S.C) := by
    rw [q.adj,q.scale]
    ext P
    simp only [Open.coeff,Finsupp.add_apply,Finsupp.smul_apply]
  rw [e]
  exact Session4.onOpenNef S.normal T.normal S.proj T.proj q.i q.overK u q.square hn

end BCHM.Graphs.Cuts
end
