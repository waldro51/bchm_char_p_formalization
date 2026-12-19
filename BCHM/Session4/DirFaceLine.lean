module

public import BCHM.Session4.DirFaceStein
public import BCHM.Session4.Generation
public import BCHM.Session4.PullLine
import BCHM.Session4.LocalSemi
import BCHM.Session4.StageLineCompare
import BCHM.GeographySteps
import BCHM.Session5.Relative
import BCHM.Bridge
import BCHM.Session1.Linear
import BCHM.Session1.FrameRelations
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import Mathlib.Tactic.FieldSimp

/-! Restricting a polarization from a reduced closed subset. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 NV
variable {k : Type u} [Field k] {X Y W Z U : Variety k}

set_option backward.isDefEq.respectTransparency false in
/-- Pullback across a possibly nondominant map. Only charts meeting its
image require a rational comparison. -/
theorem pull_line {L : Line X.S} {D : Divisor X} {M : Divisor W}
    (h : Presents L D) (hx : IsNormal X.S) {g : W.S ⟶ X.S}
    (hm : RestrictsCartier g D M) : Presents (L.pull g) M := by
  obtain ⟨f,hf,htr⟩ := h
  obtain ⟨_,_,t,s,ht,hs,hM⟩ := hm
  have aux (i : L.I) :
      ∃ b : W.F, b ≠ 0 ∧
        (∀ x : W.S, g x ∈ L.V i → RestrictsFunction g (f i / t) b) := by
    by_cases h : ∃ x : W.S, g x ∈ L.V i
    · obtain ⟨x,hx'⟩ := h
      have hη : g (genericPoint W.S) ∈ L.V i :=
        (genericPoint_specializes x).mem_open (g ⁻¹ᵁ L.V i).isOpen hx'
      obtain ⟨b,hb,hb'⟩ := restrict_ratio hx (f := g) ⟨L.V i,hη,hf i⟩ ht
      exact ⟨b,hb',fun _ _ => hb⟩
    exact ⟨1,one_ne_zero,fun x hx => (h ⟨x,hx⟩).elim⟩
  choose b hb hbr using aux
  refine ⟨fun i => s * b i,fun i => ⟨mul_ne_zero hs (hb i),fun P hp => ?_⟩,
    fun i j hne => ?_⟩
  · obtain ⟨a,c,ha,hc,hc',hP⟩ := hM P
    have hord := order_agreement hx P ha ⟨L.V i,hp,hf i⟩ (hf i).1 hc (hbr i _ hp) (hb i)
    unfold ord at *
    rw [hP,Scheme.ord_mul hs hc',Scheme.ord_mul hs (hb i),hord]
  · have ho : Nonempty (g ⁻¹ᵁ (L.V i ⊓ L.V j)) := hne
    obtain ⟨x,hx'⟩ := Classical.choice ho
    have : Nonempty (L.V i ⊓ L.V j : X.S.Opens) := ⟨⟨g x,hx'⟩⟩
    change W.S.germToFunctionField (g ⁻¹ᵁ (L.V i ⊓ L.V j))
      (g.app _ (L.u i j).val) = s * b i / (s * b j)
    rw [← W.S.algebraMap_germ_eq_germToFunctionField hx',
      ← Scheme.Hom.germ_stalkMap_apply g _ x hx']
    have he := restrict_germ g x (X.S.presheaf.germ _ (g x) hx' (L.u i j).val)
    rw [X.S.algebraMap_germ_eq_germToFunctionField (U := L.V i ⊓ L.V j) (x := g x) hx',
      htr i j] at he
    have hu := restrict_mul (hbr i x hx'.1) (restrict_inv (hbr j x hx'.2) (hb j))
    have ht' : t ≠ 0 := by obtain ⟨_,_,ht,_⟩ := ht; exact ht
    rw [← div_eq_mul_inv,div_div_div_cancel_right₀ ht'] at hu
    rw [mul_div_mul_left _ _ hs]
    exact restrict_unique he hu

open Scheme.IdealSheafData in
set_option backward.isDefEq.respectTransparency false in
theorem semi_closed {S : Scheme.{u}} {i : S ⟶ X.S} [IsClosedImmersion i]
    {g : Y.S ⟶ X.S} (h : Set.range g ⊆ Set.range i)
    {L : Line X.S} {π : X.S ⟶ U.S} (hs : SemiPull π L i) :
    SemiPull (g ≫ π) (L.pull g) (𝟙 Y.S) := by
  have hker : i.ker ≤ g.ker := by
    rw [← map_bot g,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,map_vanishingIdeal,
      ← le_support_iff_le_vanishingIdeal,Closeds.closure_le,Closeds.coe_top,Set.image_univ]
    exact h.trans i.range_subset_ker_support
  let f := IsClosedImmersion.lift i g hker
  have hf : f ≫ i = g := IsClosedImmersion.lift_fac i g hker
  obtain ⟨n,hn,hs⟩ := hs
  refine ⟨n,hn,fun V => ?_⟩
  rw [Category.id_comp,generatesPull,Category.id_comp]
  let O := (g ≫ π) ⁻¹ᵁ V.1
  have hh : Generates L (O.ι ≫ g) n ⊤ := by
    have h' := (hs V).pullTopOfRange (O.ι ≫ f) (fun x => by
      change ((O.ι ≫ f) ≫ i ≫ π) x ∈ V.1
      rw [Category.assoc,← Category.assoc f,hf]
      exact x.property)
    rwa [Category.assoc,hf] at h'
  exact Generates.ofOpen O.ι O.range_ι hh

theorem semi_restrict {π : X.S ⟶ U.S} {Z : Set X.S}
    (hx : IsNormal X.S) {M : Divisor X} (hm : SemiOn π M Z)
    (i : Y.S ⟶ X.S) (hi : Set.range i ⊆ Z) :
    ∃ G, Restricts i M G ∧ Semiample (i ≫ π) G := by
  obtain ⟨m,L,T,j,hm,hL,hj,_,he,hs⟩ := hm
  have hgen := semi_closed (g := i) (he.symm ▸ hi) hs
  have hc : Cartier (m • M) := by
    obtain ⟨f,hf,_⟩ := hL
    intro x
    obtain ⟨l,hl⟩ := Opens.mem_iSup.mp (show x ∈ iSup L.V from L.cover.symm ▸ (Opens.mem_top _))
    exact ⟨L.V l,f l,hl,hf l⟩
  obtain ⟨A,hA⟩ := restrictCartier_exists hx i hc
  have ha := semiampleOfLine hA.2.1 (pull_line hL hx hA) hgen
  let c := (m : ℝ)⁻¹
  have hc' : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr hm)
  refine ⟨c • A,⟨1,fun _ => c,fun _ => m • M,fun _ => A,fun _ => hA,?_,by simp⟩,
    ⟨1,fun _ => c,fun _ => A,fun _ => ⟨hc',ha⟩,?_⟩⟩
  · rw [Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ]
    exact (inv_smul_smul₀ (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0) M).symm
  · simpa only [Fin.sum_univ_one] using RelLinEq.refl (i ≫ π) (c • A)

theorem initial_polar [IsAlgClosed k] {π : X.S ⟶ U.S} {F : Set X.S}
    (hx : IsNormal X.S) (hπ : ProjectiveOver π) {M : Divisor X} (hm : SemiOn π M F)
    (i : Y.S ⟶ X.S) (hy : IsNormal Y.S) (hi : ProjectiveOver i) (hr : Set.range i ⊆ F) :
    ∃ δ : ℝ, 0 < δ ∧ Polar i π M δ := by
  obtain ⟨G,hG,hsemi⟩ := semi_restrict hx hm i hr
  have hp := proj_comp hi hπ
  obtain ⟨Z,t,q,hc,hq,he,⟨H,A,hH,hA,hl⟩,_⟩ := jointContraction hp hy _ hsemi
  obtain ⟨δ,hδ,hpos⟩ := Geography.positiveDegree hc.2.1 H hH
  have hG' : RCartier G := by
    obtain ⟨n,c,D,E,h,_,e⟩ := hG
    exact ⟨n,c,E,fun i => (h i).2.1,e⟩
  have hA' : RCartier A := by
    obtain ⟨n,c,D,E,h,_,e⟩ := hA
    exact ⟨n,c,E,fun i => (h i).2.1,e⟩
  refine ⟨δ,hδ,Z,q,t,H,hc.2.1,hq,hc.1,he,ampleReal hH,hpos,fun C hv => ?_⟩
  rw [← deg_eq hy hx C hi hG,← deg_eq hy hc.2.1 C hc.1 hA]
  have hd := (numericalOfLinear _ hp hy G A hl).2 C hv
  rw [sub_eq_add_neg,← neg_one_smul ℝ A,linearDegree hy C G A (-1) hG' hA'] at hd
  linarith

end BCHM.BPF.Face
end
