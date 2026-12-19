module

public import BCHM.Session5.MatrixCurve
public import BCHM.Session5.MatrixRestrict
public import BCHM.Session5.MatrixParameters
public import BCHM.Session5.Products
import BCHM.Session5.CompletionDegree
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Connecting two first factors by the line bundle of the varying first column. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Matrices
variable {k : Type u} [Field k] {X T Y : Variety k} {n d : ℕ}
attribute [local instance] Variety.scalars

private theorem sectionAt (P : Product X T) (s : Spec (.of k) ⟶ T.S)
    (hs : s ≫ T.toSpec = 𝟙 _) : ∃ p : X.S ⟶ P.W.S,
      p ≫ P.fst = 𝟙 _ ∧ p ≫ P.snd = X.toSpec ≫ s := by
  have h : 𝟙 X.S ≫ X.toSpec = (X.toSpec ≫ s) ≫ T.toSpec := by
    rw [Category.id_comp,Category.assoc,hs,Category.comp_id]
  exact ⟨_,P.square.lift_fst _ _ h,P.square.lift_snd _ _ h⟩

theorem endpoint (P : Product X T) {l : T.S ⟶ Y.S} (hl : l ≫ Y.toSpec = T.toSpec)
    {σ : X.F →ₐ[k] P.W.F} (hf : FieldMap P.fst σ)
    {v : Fin d → X.F} {c : Fin n → Fin n → Fin d → Γ(Y.S,⊤)}
    {b : Spec (.of k) ⟶ Y.S} (hb : b ≫ Y.toSpec = 𝟙 _) (hthrough : Through l b)
    {A B D : Divisor X} (he : A+B = D) (hn : IsNormal X.S)
    (hv : ∀ j, IsSection D ⊤ 1 (v j))
    {N : Fin n → Fin n → X.F} (hex : expansion v c b N) (hfac : Factors N A B)
    {M : Fin n → Fin n → P.W.F} (hm : M = fun i j => value (P.snd ≫ l) σ v (c i j))
    (hr : Rank M) {E : Divisor P.W} (hc : Cartier E)
    {r : Fin n} (hcol : ∀ (x : P.W.S) i j, Pivot M x i j →
      M i r ≠ 0 ∧ LocalEquation E x (M i r)⁻¹) :
    ∃ t : T.S, IsClosed ({t} : Set T.S) ∧ P.atSecond E t A := by
  obtain ⟨s,hs,hsl⟩ := hthrough
  obtain ⟨p,hp,hps⟩ := sectionAt P s hs
  have h : P.fst ≫ X.toSpec = (P.snd ≫ l) ≫ Y.toSpec := by
    rw [Category.assoc,hl,P.square.w]
  have hpb : p ≫ P.snd ≫ l = X.toSpec ≫ b := by rw [← Category.assoc,hps,Category.assoc,hsl]
  subst M
  refine ⟨_,closedSection s hs,p,hp,?_,firstFactor hr hc hcol he
    (specialize_value hf hp h hb hpb hn hv hex) hfac⟩
  intro x
  rw [← Scheme.Hom.comp_apply,hps,Scheme.Hom.comp_apply]
  exact congrArg s (Subsingleton.elim _ _)

set_option maxHeartbeats 1000000 in
theorem family [IsAlgClosed k] (join : Joins k) (hn : IsNormal X.S)
    (hp : IsHProjective X.toSpec) (D : Divisor X)
    (hfin : Module.Finite k (Submodule.span k {z : X.F | IsSection D ⊤ 1 z}))
    (n : ℕ) (A B : ℕ → Divisor X)
    (h : ∀ j, A j + B j = D ∧ ∃ M : Fin n → Fin n → X.F,
      RankOneMatrix D M ∧ Factors M (A j) (B j)) :
    ∃ i j : ℕ, i < j ∧ CurveEquiv (A i) (A j) := by
  choose N hN hf using fun j => (h j).2
  obtain ⟨d,v,S,hS,r,hv,hr⟩ := basis hn D hfin N hN
  obtain ⟨i,j,Y,a,b,c,hij,ha,hb,hi,hj,hm⟩ := parameters N hN v S r hr
  obtain ⟨U,hu,hU⟩ := goodOpen hn hp hv c
  obtain ⟨T,l,ht,hd,hl,hlu,ha',hb'⟩ := joinInside join U a b ha hb
    (hu _ ha _ hi (hN i)) (hu _ hb _ hj (hN j))
  obtain ⟨P⟩ := Product.exists_product hn (Completion.normalOfRegular ht)
  obtain ⟨s,hs,hsa⟩ := ha'
  obtain ⟨p,hp',-⟩ := sectionAt P s hs
  have hs' : Function.Surjective P.fst :=
    fun x => ⟨p x,by rw [← Scheme.Hom.comp_apply,hp'];rfl⟩
  obtain ⟨σ,hσ⟩ := genericFieldMap P.overK hs'.denseRange
  let g := P.snd ≫ l
  have hg : g ≫ Y.toSpec = P.W.toSpec := by rw [Category.assoc,hl,P.snd_overK]
  have hgr : Set.range g ⊆ U := by
    rintro _ ⟨w,rfl⟩
    exact hlu ⟨P.snd w,rfl⟩
  let M := fun i j => value g σ v (c i j)
  have hM : Rank M :=
    ⟨hm g hg σ,hU P.fst g (P.overK.trans hg.symm) hgr σ hσ⟩
  obtain ⟨r,E,hE,hcol⟩ := column hM
  obtain ⟨x,hx,hx'⟩ := endpoint P hl hσ ha ⟨s,hs,hsa⟩ (h i).1 hn hv hi
    (hf i) rfl hM hE hcol
  obtain ⟨y,hy,hy'⟩ := endpoint P hl hσ hb hb' (h j).1 hn hv hj
    (hf j) rfl hM hE hcol
  exact ⟨i,j,hij,T,P,E,x,y,ht,hd,hE,hx,hy,hx',hy'⟩

end BCHM.NR.Matrices
end
