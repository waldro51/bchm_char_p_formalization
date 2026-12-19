module

public import BCHM.Session5.JointWeights
public import BCHM.Session5.Small
public import BCHM.Session5.Twists
public import BCHM.Session5.Principal

/-! Adjust the rational trivializations downstairs and compose the
resulting birational contraction with a marked nonpositive model. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session5
open Session1
variable {k : Type u} [Field k] {X Z U : Variety k}

theorem ampleTransfer [IsAlgClosed k] {q : Z.S ⟶ U.S}
    (hq : ProjectiveOver q) (hz : IsNormal Z.S)
    {L H : Divisor Z} (ha : Ample q L) (he : RelLinEq q H L) : Ample q H := by
  have hn := numericalOfLinear q hq hz _ _ he
  have hl := ampleReal ha
  have hh : RCartier H := by simpa using realAdd hn.1 hl
  refine (ampleConeCriterion q hq hz _ hh).mpr fun α hα hne => ?_
  rw [cone_eq hh hl (fun _ hv => degree_eq hz hh hl hn hv) hα]
  exact (ampleConeCriterion q hq hz _ hl).mp ha α hα hne

theorem adjustRestriction [IsAlgClosed k] {g : X.S ⟶ Z.S} {q : Z.S ⟶ U.S}
    (hg : Contraction g) (hq : ProjectiveOver q) {D G : Divisor X} {L : Divisor Z}
    (ha : Ample q L) (hr : Restricts g L G) (he : RelLinEq (g ≫ q) D G) :
    ∃ H, Ample q H ∧ Restricts g H D := by
  obtain ⟨n,c,T,hT,hD⟩ := he
  choose B hB ht using fun i => descendTwist g q hg.2.2.1 (hT i)
  have hb : Restricts g (∑ i, c i • B i) (D-G) :=
    ⟨n,c,B,T,ht,rfl,hD⟩
  have hr' := restrictLinear hr hb 1
  rw [one_smul,one_smul,add_comm G,sub_add_cancel] at hr'
  refine ⟨_,ampleTransfer hq hg.2.1 ha ?_,hr'⟩
  exact ⟨n,c,B,hB,add_sub_cancel_left ..⟩

/-- The generic frame changes the honest pullback by a principal divisor.
On a modification the correcting rational function comes from the target. -/
private theorem changeFrame (a : Modification X Z) (q : Z.S ⟶ U.S)
    {D : Divisor X} {L : Divisor Z} (h : RestrictsCartier a.f L D) :
    ∃ H, RelLinEq q H L ∧ PullsTo a H D := by
  obtain ⟨_,_,t,s,⟨_,_,ht,_⟩,hs,hE⟩ := h
  let u := a.pull.symm s / t
  have hu : u ≠ 0 := div_ne_zero ((map_ne_zero_iff _ a.pull.symm.injective).mpr hs) ht
  obtain ⟨M,hM,_⟩ := principalExists u hu
  refine ⟨L+M, (RelLinEq.ofTwist (principalTwist hM q)).congrDiff (by simp),fun E => ?_⟩
  obtain ⟨v,b,hv,⟨r,hr,hr'⟩,_,he⟩ := hE E
  have hb : a.pull (v / t) = b := by
    rw [← hr,← a.pull_stalk]
    change X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S)) _ = b
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    exact hr'
  have hloc : LocalEquation M (a.f E.val) u := ⟨⊤,trivial,hu,fun P _ => hM.2 P⟩
  obtain ⟨V,hV,hf⟩ := frame_mul hv hloc
  have heq : a.pull (v * u) = s*b := by
    rw [show v * u = a.pull.symm s * (v / t) by rw [← mul_div_assoc,mul_comm v,mul_div_assoc],
      map_mul,a.pull.apply_symm_apply,hb]
  rw [he, ← heq]
  exact hf.pullCoeff a E hV

theorem amplePull [IsAlgClosed k] (a : Modification X Z) {q : Z.S ⟶ U.S}
    (hq : ProjectiveOver q) (hz : IsNormal Z.S)
    {L : Divisor Z} {D : Divisor X} (ha : Ample q L) (hr : Restricts a.f L D) :
    ∃ H, Ample q H ∧ PullsTo a H D := by
  obtain ⟨n,c,A,B,h,he,hD⟩ := hr
  choose H hH hh using fun i => changeFrame a q (h i)
  refine ⟨∑ i, c i • H i,ampleTransfer hq hz ha ?_,?_⟩
  · rw [he]
    exact RelLinEq.sum _ (fun i => (hH i).smul (c i))
  · rw [hD]
    exact sumPull _ _ hh

variable {π : X.S ⟶ U.S}

private theorem overTargetPrime (φ : BirationalContraction π)
    (a : Modification φ.Y Z) (hz : IsNormal Z.S)
    (E : Prime φ.W) (hE : Order.coheight ((Resolution.compose a φ.b).f E.val) = 1) :
    Order.coheight (φ.b.f E.val) = 1 := by
  let P : Prime Z := ⟨_,hE⟩
  obtain ⟨R,hr,_⟩ := a.primeOver hz P
  obtain ⟨J,hj,_⟩ := φ.b.primeOver φ.normal R
  have he' : (Resolution.compose a φ.b).f J.val = P.val := (congrArg a.f hj).trans hr
  have heq : E = J := ((Resolution.compose a φ.b).primeOver hz P).unique rfl he'
  rw [heq,hj,R.property]

theorem canonicalTarget [IsAlgClosed k] (φ : BirationalContraction π)
    (a : Modification φ.Y Z) {q : Z.S ⟶ U.S} (hz : IsNormal Z.S) (hq : ProjectiveOver q)
    (hc : a.f ≫ q = φ.ρ) {D : Divisor X} {G : Divisor φ.Y} {L : Divisor Z}
    (hn : NonPositive φ D G) (ha : Ample q L) (hr : Restricts a.f L G) :
    ∃ ψ : BirationalContraction π, LogCanonicalModel ψ D := by
  obtain ⟨H,hH,hp⟩ := amplePull a hq hz ha hr
  let ψ : BirationalContraction π := {
    Y := Z
    normal := hz
    ρ := q
    projective := hq
    W := φ.W
    normalW := φ.normalW
    a := φ.a
    b := Resolution.compose a φ.b
    overBase := φ.overBase.trans (by rw [← hc,← Category.assoc]; rfl)
    noExtraction := fun E hE => φ.noExtraction E (overTargetPrime φ a hz E hE) }
  refine ⟨ψ,H,⟨ampleReal hH,fun E => ?_⟩,hH⟩
  obtain ⟨d,e,hd,he,hle,heq⟩ := hn.2 E
  exact ⟨d,e,hd,(pullThrough hz φ.normal φ.normalW φ.b (ampleReal hH) hn.1 hp E e).mp he,
    hle, fun hE => heq (overTargetPrime φ a hz E hE)⟩

end BCHM.Session5
end
end
