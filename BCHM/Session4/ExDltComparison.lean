module

public import BCHM.Session4.ExDiscrepancyComparison
import BCHM.Session4.ExGraph
import BCHM.Session4.DirRestart
import BCHM.Session4.DirSNC
import BCHM.Session4.DirSupport
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X Z : Variety k}

private theorem isoLocusOpen {S T : Scheme.{u}} (f : S ⟶ T) :
    IsOpen {z | IsoAt f z} := by
  refine isOpen_iff_forall_mem_open.mpr fun z hz => ?_
  obtain ⟨V, hV, hI⟩ := hz
  exact ⟨V, fun y hy => ⟨V, hy, hI⟩, V.isOpen, hV⟩

/-- Effectivity of a comparison with opposite ample adjoints is strict
at every lost source prime. -/
theorem negativeFromAmpleComparison (f : Modification X Z) (φ : BirationalContraction f.f)
    (g : Modification φ.Y Z) (hg : g.f = φ.ρ) (hfC : Contraction f.f) (hgC : Contraction g.f)
    (hx : IsNormal X.S) {D : Divisor X} {G : Divisor φ.Y} (hD : RCartier D) (hG : RCartier G)
    (ht : TransformsTo φ D G) (hn : Ample f.f (-D)) (hp : Ample g.f G)
    {M N : Divisor φ.W} (hM : PullsTo φ.a D M) (hN : PullsTo φ.b G N) (hle : N ≤ M) :
    Negative φ D G := by
  have hcomm : φ.a.f ≫ f.f = φ.b.f ≫ g.f := hg.symm ▸ φ.overBase
  refine ⟨⟨hG, fun E => ⟨M E, N E, hM E, hN E, hle E, ?_⟩⟩, ?_⟩
  · intro hE
    let P : Prime X := ⟨φ.a.f E.val, φ.noExtraction E hE⟩
    let Q : Prime φ.Y := ⟨φ.b.f E.val, hE⟩
    exact ((pullPush φ.b φ.normal φ.normalW hG hN) Q E rfl).trans
      ((ht E P Q rfl rfl).trans (((pullPush φ.a hx φ.normalW hD hM) P E rfl).symm))
  · intro E hE hExc
    refine ⟨M E, N E, hM E, hN E, lt_of_le_of_ne (hle E) ?_⟩
    intro hEq
    have hi := (Directed.isoOfZeroOnGraph φ.a φ.b f g hcomm hx φ.normal φ.normalW hfC hgC
      hn hp hM hN hle E hEq).1
    haveI : IsIso (f.f.stalkMap (φ.a.f E.val)) := Directed.iso_stalk f _ hi
    have he := ringKrullDim_eq_of_ringEquiv
      (asIso (f.f.stalkMap (φ.a.f E.val))).commRingCatIsoToRingEquiv
    rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, hE] at he
    have hfE : Order.coheight (f.f (φ.a.f E.val)) = 1 := WithBot.coe_injective he
    have hcentres := congrArg (fun u : φ.W.S ⟶ Z.S => u E.val) hcomm
    exact hExc (Resolution.coheight_one g hfC.2.1 _ (hcentres ▸ hfE))

/-- A step between contractions with opposite ample adjoints preserves
dlt when the compatible pullback comparison is effective. -/
theorem dltFromAmpleComparison (f : Modification X Z) (φ : BirationalContraction f.f)
    (g : Modification φ.Y Z) (hg : g.f = φ.ρ) (hfC : Contraction f.f) (hgC : Contraction g.f)
    {K B : Divisor X} {L G : Divisor φ.Y} (h : Dlt K B)
    (hL : IsCanonical L) (hLG : RCartier (L+G)) (htK : TransformsTo φ K L)
    (htB : TransformsTo φ B G) (hneg : Ample f.f (-(K+B))) (hpos : Ample g.f (L+G))
    {M N : Divisor φ.W} (hM : PullsTo φ.a (K+B) M) (hN : PullsTo φ.b (L+G) N)
    (hle : N ≤ M) : Dlt L G := by
  have hx := h.1.2.1.1
  have hz := hfC.2.1
  have hyg : SubPair L G := ⟨φ.normal, hL, hLG⟩
  have hLC : LC L G := ⟨Directed.transform_nonneg φ htB h.1.1,
    Directed.compare_lc φ h.1.2 hL htK hLG hM hN hle⟩
  obtain ⟨V, hV, hzero⟩ := h.2
  have hc : φ.a.f ≫ f.f = φ.b.f ≫ g.f := hg.symm ▸ φ.overBase
  obtain ⟨T, hT, _⟩ := pushforwardUnique f hz hx B
  have hGpush : PushesTo g G T := by
    intro Q P hQ
    obtain ⟨E, hE⟩ := (φ.b.primeOver φ.normal P).exists
    let P₀ : Prime X := ⟨φ.a.f E.val, φ.noExtraction E (by rw [hE]; exact P.property)⟩
    have he : f.f P₀.val = Q.val := by
      change f.f (φ.a.f E.val) = Q.val
      rw [← Scheme.Hom.comp_apply, hc, Scheme.Hom.comp_apply, hE, hQ]
    exact (htB E P₀ P rfl hE).trans (hT Q P₀ he)
  have := isProper_of_isProjectiveMorphism _ f.projective.1
  let V₀ : Z.S.Opens :=
    ⟨(f.f '' (V : Set X.S)ᶜ)ᶜ ∩ ({z | IsoAt f.f z} ∩ {z | IsoAt g.f z}),
      ((f.f.isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl).inter
        ((isoLocusOpen f.f).inter (isoLocusOpen g.f))⟩
  refine ⟨hLC, g.f ⁻¹ᵁ V₀, ?_, ?_⟩
  · intro y hy
    change g.f y ∉ f.f '' (V : Set X.S)ᶜ ∧ IsoAt f.f (g.f y) ∧ IsoAt g.f (g.f y) at hy
    obtain ⟨x, hx'⟩ := Resolution.surjective f (g.f y)
    have hxV : x ∈ V := by
      by_contra hxV
      exact hy.1 ⟨x, hxV, hx'⟩
    have hsnc := Directed.snc_down f hz hT x (hx'.symm ▸ hy.2.1) (hV x hxV)
    rw [hx'] at hsnc
    exact Directed.snc_up g hz hGpush y hy.2.2 hsnc
  · intro A hA m E hE
    obtain ⟨R, r, s, hR, hr, F, H, J, hF, hH, hJ, hJH, hEq, hFzero⟩ :=
      zeroDiscrepancyGraphLift φ h.1.2 hyg htK hM hN hle m hA E hE
    let a := composeModification r φ.a
    let b := composeModification r φ.b
    have hab : a.f ≫ f.f = b.f ≫ g.f := by
      change (r.f ≫ φ.a.f) ≫ f.f = (r.f ≫ φ.b.f) ≫ g.f
      rw [Category.assoc, Category.assoc, hc]
    have hcentres : f.f (a.f F.val) = g.f (b.f F.val) :=
      congrArg (fun u : R.S ⟶ Z.S => u F.val) hab
    have hcentre' : b.f F.val = m.f E.val := by
      change (r.f ≫ φ.b.f) F.val = m.f E.val
      rw [hr, Scheme.Hom.comp_apply, hF]
    obtain ⟨hIsof, hIsog⟩ := Directed.isoOfZeroOnGraph a b f g hab hx φ.normal hR hfC hgC
      hneg hpos hH hJ hJH F hEq
    have hmem := hzero R hR a F hFzero
    change g.f (m.f E.val) ∉ f.f '' (V : Set X.S)ᶜ ∧
      IsoAt f.f (g.f (m.f E.val)) ∧ IsoAt g.f (g.f (m.f E.val))
    rw [← hcentre', ← hcentres]
    refine ⟨?_, hIsof, hcentres.symm ▸ hIsog⟩
    rintro ⟨x, hx', he⟩
    exact hx' ((Directed.iso_injective f hIsof he) ▸ hmem)

end BCHM.Session4
end
end
