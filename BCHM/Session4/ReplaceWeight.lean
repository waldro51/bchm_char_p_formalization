module

public import BCHM.Session4.ReplaceGraph
public import BCHM.Session4.DirJetTrivial
public import BCHM.Session4.ExDimension
public import BCHM.Session4.PatchTwist

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Patch
open Session4
variable {k : Type u} [Field k] {X Y U W Z : Variety k}
    {π : X.S ⟶ U.S} {L : Divisor X} {R : Quotient π L} {A : LocalStart R}
    {T : LocalReplacement A}

theorem fibreFrame (a : Modification W Y) {D : Divisor W} {y : Y.S}
    {f : W.F} (hf : f ≠ 0)
    (h : ∀ w, a.f w = y → LocalEquation D w f) :
    ∃ V : Y.S.Opens, y ∈ V ∧ EquationOn D (a.f ⁻¹ᵁ V) f := by
  let S := {w | LocalEquation D w f}
  have hs : IsOpen S := by
    apply isOpen_iff_forall_mem_open.mpr
    intro w hw
    obtain ⟨V,hv,he⟩ := hw
    exact ⟨V,fun x hx => ⟨V,hx,he⟩,V.isOpen,hv⟩
  have : IsProper a.f := isProper_of_isProjectiveMorphism a.f a.projective.1
  let B := a.f '' Sᶜ
  have hb : IsClosed B := a.f.isClosedMap _ hs.isClosed_compl
  refine ⟨⟨Bᶜ,hb.isOpen_compl⟩,?_,hf,?_⟩
  · rintro ⟨w,hw,he⟩
    exact hw (h w he)
  · intro E hE
    have hh : E.val ∈ S := by
      by_contra he
      exact hE ⟨E.val,he,rfl⟩
    obtain ⟨V,hv,_,he⟩ := hh
    exact he E hv

/-- A common rational frame on each fibre descends a divisible
multiple of the divisor. Properness extends each frame to a neighbourhood. -/
theorem descendFrames (a : Modification W Y) (hy : IsNormal Y.S) (hw : IsNormal W.S)
    {D : Divisor W} {m : ℕ} (hm : 0 < m)
    (h : ∀ y : Y.S, ∃ f : W.F, f ≠ 0 ∧ ∀ w, a.f w = y → LocalEquation (m • D) w f) :
    ∃ M, QCartier M ∧ PullsTo a M D := by
  obtain ⟨M,hM,_⟩ := pushforwardUnique a hy hw D
  have frame (y : Y.S) : ∃ (V : Y.S.Opens) (f : Y.F),
      y ∈ V ∧ EquationOn (m • M) V f ∧ EquationOn (m • D) (a.f ⁻¹ᵁ V) (a.pull f) := by
    obtain ⟨f,hf,he⟩ := h y
    obtain ⟨V,hv,hh⟩ := fibreFrame a hf he
    refine ⟨V,a.pull.symm f,hv,⟨(map_ne_zero _).mpr hf,?_⟩,by rwa [a.pull.apply_symm_apply]⟩
    intro P hp
    obtain ⟨E,hE⟩ := (a.primeOver hy P).exists
    have he' := hh.2 E (show a.f E.val ∈ V by rwa [hE])
    rw [Finsupp.smul_apply,hM P E hE] at he'
    rwa [Finsupp.smul_apply,← a.ord_pull hy hw E P hE,a.pull.apply_symm_apply]
  refine ⟨M,⟨m,hm,fun y => ?_⟩,?_⟩
  · obtain ⟨V,f,hv,he,_⟩ := frame y
    exact ⟨V,f,hv,he⟩
  · have hh : PullsTo a (m • M) (m • D) := by
      intro E
      obtain ⟨V,f,hv,he,hu⟩ := frame (a.f E.val)
      refine ⟨V,1,fun _ => 1,fun _ => f,hv,fun _ => he.1,?_,?_⟩
      · intro Q hQ
        simpa using he.2 Q hQ
      · simpa using hu.2 E hv
    have hi := pullsSmul a hh (m : ℝ)⁻¹
    simp only [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (show (m : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hm.ne')] at hi
    exact hi

/-- On the old chart use any Cartier frame. Everywhere else one
frame suffices, since the old projections all land on the chosen fibre. -/
theorem weight (hx : IsNormal X.S) (hq : QCartier L) (G : Gluing T)
    (hn : IsNormal G.Y) (hp : IsHProjective G.v)
    (a : Modification Z R.W) (b : Modification Z (target G hn hp)) (hz : IsNormal Z.S)
    (hc : ∀ (z : Z.S) (x : G.O.S), R.a.f (a.f z) = G.i x ↔ b.f z = G.j x) :
    ∃ D, QCartier D ∧ ∃ M H, PullsTo R.a L M ∧ PullsTo a M H ∧ PullsTo b D H := by
  obtain ⟨m,hm,hcL,V,u,hv,hu,hf⟩ := Jets.localTrivialization hx A hq
  have hr : RCartier L := by
    have h := Session1.realSmul (Session1.realCartier hcL) (m : ℝ)⁻¹
    rwa [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')] at h
  obtain ⟨M,hM,hrM,_⟩ := pullbackExists hx R.normal R.a L hr
  obtain ⟨H,hH,_,_⟩ := pullbackExists R.normal hz a M hrM
  let r := composeModification a R.a
  have hh : PullsTo r L H := PullsTo.compose rfl hx R.normal hM hH hr
  have hh' : PullsTo r (m • L) (m • H) := by
    simpa only [Nat.cast_smul_eq_nsmul ℝ] using pullsSmul r hh (m : ℝ)
  have ep (z : Z.S) (f : X.F) (he : LocalEquation (m • L) (r.f z) f) :
      LocalEquation (m • H) z (r.pull f) := by
    obtain ⟨B,hB,hf,he⟩ := he
    exact ⟨r.f ⁻¹ᵁ B,hB,(map_ne_zero _).mpr hf,fun P hP =>
      pullFrameOrder hx hz r hcL hh' P ⟨B,hP,hf,he⟩⟩
  have e (y : (target G hn hp).S) : ∃ f : Z.F, f ≠ 0 ∧
      ∀ z, b.f z = y → LocalEquation (m • H) z f := by
    by_cases hy : y ∈ Set.range G.j
    · obtain ⟨x,hx'⟩ := hy
      obtain ⟨B,f,hB,hf,he⟩ := hcL (G.i x)
      refine ⟨r.pull f,(map_ne_zero _).mpr hf,fun z hz => ep z f ?_⟩
      have hzx : r.f z = G.i x := (hc z x).mpr (hz.trans hx'.symm)
      rw [hzx]
      exact ⟨B,hB,hf,he⟩
    · refine ⟨r.pull u,(map_ne_zero _).mpr hu,fun z hz => ep z u ?_⟩
      have hi : r.f z ∈ R.I.support := by
        by_contra h
        obtain ⟨x,hx'⟩ := G.original.symm.subset h
        exact hy ⟨x,((hc z x).mp hx'.symm).symm.trans hz⟩
      obtain ⟨x,hx'⟩ := centreOpen A hi
      rw [← hx'] at hi ⊢
      exact hf x (show A.f x ∈ V by rwa [(centreIff A x).mp hi])
  obtain ⟨D,hd,hb⟩ := descendFrames b hn hz hm e
  exact ⟨D,hd,M,H,hM,hH,hb⟩

end BCHM.BPF.Patch
end
