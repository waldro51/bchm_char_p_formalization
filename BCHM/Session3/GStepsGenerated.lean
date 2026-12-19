module

public import BCHM.Session4.Lines
public import BCHM.Adjunction
import BCHM.Session1.FrameRelations
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

/-! Generation of a Cartier restriction implies generation of the
pulled back line bundle, even for maps into the support of the divisor.
All transition factors are compared in the function field of the source. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1 BPF
variable {k : Type u} [Field k] {X Y U : Variety k} {π : X.S ⟶ U.S}
    {D : Divisor X} {G : Divisor Y} {f : Y.S ⟶ X.S}

set_option backward.isDefEq.respectTransparency false in
private lemma evaluate_section (hy : IsNormal Y.S) {O V : Y.S.Opens} {w a : Y.F}
    (he : EquationOn G V a) (hw : IsSection G O 1 w) (hw' : w ≠ 0) :
    ∃ s : Γ(Y.S,O ⊓ V), ∀ y : Y.S, ∀ h : y ∈ O ⊓ V,
      algebraMap (Y.S.presheaf.stalk y) Y.S.functionField
        (Y.S.presheaf.germ (O ⊓ V) y h s) = a*w ∧
      (GeneratesAt G 1 w y → IsUnit (Y.S.presheaf.germ (O ⊓ V) y h s)) := by
  by_cases hne : Nonempty (O ⊓ V : Y.S.Opens)
  · have ho (P : Prime Y) (h : P.val ∈ V) :
        (ord P (a*w) : ℝ) = (ord P w : ℝ) + (1 : ℕ) * G P := by
      rw [he.2 P h,ord,Scheme.ord_mul he.1 hw',Int.cast_add]
      simp [ord,add_comm]
    obtain ⟨s,hs,_⟩ := regularInCodimensionOne hy (O ⊓ V) (a*w) (by
      intro P hp
      have h := (unroundedSectionTest _ _ _ _ hw').mp hw P hp.1
      rw [← ho P hp.2] at h
      exact_mod_cast h)
    refine ⟨s, fun y h => ?_⟩
    have hh := (Y.S.algebraMap_germ_eq_germToFunctionField h s).trans hs
    refine ⟨hh,?_⟩
    rintro ⟨_,W,hW,hgen⟩
    obtain ⟨z,hz,hz'⟩ := germ_unit_of_order_zero hy (V := W ⊓ V) ⟨hW,h.2⟩
      (a*w) (mul_ne_zero he.1 hw') (fun P hp => by
        exact Int.cast_injective (α := ℝ) (by rw [ho P hp.2,hgen P hp.1,Int.cast_zero]))
    exact (FaithfulSMul.algebraMap_injective _ _ (hz'.trans hh.symm)) ▸ hz
  · exact ⟨0, fun y h => (hne ⟨⟨y,h⟩⟩).elim⟩

set_option backward.isDefEq.respectTransparency false in
theorem generated_restriction (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hr : RestrictsCartier f D G) {L : Line X.S} (hl : Presents L D)
    (hg : Generated (f ≫ π) G) : SemiPull π L f := by
  obtain ⟨_,_,t,s,ht,hs,hQ⟩ := hr
  obtain ⟨a,ha,hu⟩ := hl
  have hloc (i : L.I) : ∃ b : Y.F, EquationOn G (f ⁻¹ᵁ L.V i) (s*b) ∧
      ∀ y : Y.S, f y ∈ L.V i → RestrictsFunction f (a i/t) b := by
    by_cases he : f (genericPoint Y.S) ∈ L.V i
    · obtain ⟨b,hb,hb0⟩ := restrict_ratio hx (f := f) ⟨L.V i,he,ha i⟩ ht
      refine ⟨b,⟨mul_ne_zero hs hb0,?_⟩,fun _ _ => hb⟩
      intro Q hQ'
      obtain ⟨a',b',ha',hb',hb0',heq⟩ := hQ Q
      rw [heq,ord,ord,Scheme.ord_mul hs hb0',Scheme.ord_mul hs hb0]
      rw [show Y.S.ord b' Q.val = Y.S.ord b Q.val from
        order_agreement hx Q ha' ⟨L.V i,hQ',ha i⟩ (ha i).1 hb' hb hb0]
    · have hn (y : Y.S) (hy : f y ∈ L.V i) : False :=
        he ((genericPoint_specializes y).mem_open (f ⁻¹ᵁ L.V i).isOpen hy)
      exact ⟨1,⟨mul_ne_zero hs one_ne_zero,fun P h => (hn P.val h).elim⟩,
        fun y h => (hn y h).elim⟩
  choose b hb hb' using hloc
  refine ⟨1,one_pos,fun V x hxV => ?_⟩
  obtain ⟨w,hw,hg⟩ := hg.2 V x hxV
  choose r hr using fun i => evaluate_section hy (hb i) hw hg.1
  refine ⟨r,?_,?_⟩
  · intro i j y hyV hi hj
    have : Nonempty (L.V i ⊓ L.V j : X.S.Opens) := ⟨⟨f y,hi,hj⟩⟩
    let z := X.S.presheaf.germ (L.V i ⊓ L.V j) (f y) ⟨hi,hj⟩ (L.u i j).val
    have hz := restrict_germ f y z
    have he : algebraMap (X.S.presheaf.stalk (f y)) X.S.functionField z = a i/a j :=
      (X.S.algebraMap_germ_eq_germToFunctionField (U := L.V i ⊓ L.V j)
        (x := f y) ⟨hi,hj⟩ _).trans (hu i j)
    rw [he] at hz
    have hm := restrict_mul hz (hb' j y hj)
    rw [div_mul_div_cancel₀ (ha j).1] at hm
    have hc := restrict_unique (hb' i y hi) hm
    apply IsFractionRing.injective (Y.S.presheaf.stalk y) Y.S.functionField
    rw [pow_one,map_mul,(hr i y ⟨hyV,hi⟩).1,(hr j y ⟨hyV,hj⟩).1,hc]
    change s * (_ * b j) * w = algebraMap _ Y.S.functionField (f.stalkMap y z) * (s * b j * w)
    ac_rfl
  · obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ((show iSup L.V = ⊤ from L.cover).symm ▸
      (Opens.mem_top (f x)) : f x ∈ iSup L.V)
    exact ⟨i,⟨hxV,hi⟩,(hr i x ⟨hxV,hi⟩).2 hg⟩

section
open CategoryTheory.Limits
variable {S T W B : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
private def inducedLine (L : Line S) (i : T ⟶ S) : Line T where
  I := L.I
  V j := i ⁻¹ᵁ L.V j
  cover := i.iSup_preimage_eq_top L.cover
  u j l := Units.map (i.app (L.V j ⊓ L.V l)).hom.toMonoidHom (L.u j l)
  cocycle := by
    intro j l x hx q hq
    have h := congrArg (i.stalkMap x) (L.cocycle j l (i x) hx q hq)
    erw [map_mul,Scheme.Hom.germ_stalkMap_apply,Scheme.Hom.germ_stalkMap_apply,
      Scheme.Hom.germ_stalkMap_apply] at h
    exact h

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private lemma inducedLine_semi (v : S ⟶ B) (L : Line S) (i : T ⟶ S) (g : W ⟶ T) :
    SemiPull (i ≫ v) (inducedLine L i) g ↔ SemiPull v L (g ≫ i) := by
  unfold SemiPull
  rw [Category.assoc]
  have he (n : ℕ) (O : W.Opens) :
      Generates (inducedLine L i) g n O ↔ Generates L (g ≫ i) n O := by
    unfold Generates
    have h (j l : L.I) (x : W) (hj : i (g x) ∈ L.V j) (hl : i (g x) ∈ L.V l) :
        g.stalkMap x (T.presheaf.germ ((i ⁻¹ᵁ L.V j) ⊓ (i ⁻¹ᵁ L.V l)) (g x)
          ⟨hj,hl⟩ ((inducedLine L i).u j l).val) =
          (g ≫ i).stalkMap x (S.presheaf.germ (L.V j ⊓ L.V l) ((g ≫ i) x)
            ⟨hj,hl⟩ (L.u j l).val) := by
      rw [Scheme.Hom.stalkMap_comp]
      exact congrArg (g.stalkMap x)
        (i.germ_stalkMap_apply (L.V j ⊓ L.V l) (g x) ⟨hj,hl⟩ (L.u j l).val).symm
    constructor
    · intro hg x hx
      obtain ⟨s,hs,hu⟩ := hg x hx
      refine ⟨s,fun j l y hy hj hl => ?_,hu⟩
      rw [← h j l y hj hl]
      exact hs j l y hy hj hl
    · intro hg x hx
      obtain ⟨s,hs,hu⟩ := hg x hx
      refine ⟨s,fun j l y hy hj hl => ?_,hu⟩
      have e := hs j l y hy hj hl
      rw [← h j l y hj hl] at e
      exact e
  simp only [he]

private lemma connected_of_universally_injective (g : T ⟶ S) [UniversallyInjective g] :
    ConnectedOver g Set.univ := by
  intro K _ _ t
  apply Set.Subsingleton.isPreconnected
  intro x _ y _
  have h : Function.Injective (pullback.snd g t) :=
    (inferInstance : UniversallyInjective g).universally_injective _ _ _
      (IsPullback.of_hasPullback g t).flip
  exact h (Subsingleton.elim _ _)

end

/-- Applying descent only to the normalization of the reduced Cartier
support. This isolates the nonnormal descent assertion from the
base point freeness assertion on the normalized prime. -/
theorem semiOn_of_normalization (hx : IsNormal X.S) {P : Prime X}
    (N : PrimeNormalization P) (hn : UniversallyInjective N.n.f)
    (hs : Function.Surjective N.n.f)
    (m : ℕ) (hm : 0 < m) {A : Divisor N.T} (hr : RestrictsCartier N.ν (m • D) A)
    (hg : SemiampleQ (N.ν ≫ π) A)
    (descend : ∀ L : Line N.S.S, Function.Surjective N.n.f → ConnectedOver N.n.f Set.univ →
      SemiPull (N.i ≫ π) L N.n.f → SemiPull (N.i ≫ π) L (𝟙 N.S.S)) :
    SemiOn π D P.locus := by
  obtain ⟨n,hpos,hgen⟩ := hg
  have hres := restrict_nat hr n
  obtain ⟨L,hL⟩ := lineOfCartier hx hres.1
  have h := generated_restriction hx N.normal hres hL hgen
  have h' := descend (inducedLine L N.i) hs (connected_of_universally_injective N.n.f)
    ((inducedLine_semi π L N.i N.n.f).mpr h)
  rw [inducedLine_semi,Category.id_comp] at h'
  exact ⟨n*m,L,N.S.S,N.i,Nat.mul_pos hpos hm,by rwa [mul_smul],N.closed,
    inferInstance,N.image,h'⟩

end BCHM.Graphs
end
