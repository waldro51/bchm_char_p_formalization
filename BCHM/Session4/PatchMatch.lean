module

public import BCHM.Session4.PatchCentres
public import BCHM.Session4.PatchOrder
public import BCHM.Session4.PatchBounds
public import BCHM.Divisors
import BCHM.Session2.ResolutionStalk

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {k : Type u} [Field k] {X U W : Variety k}
    {π : X.S ⟶ U.S} {L : Divisor X} {R : Quotient π L} {A : LocalStart R}

def nearFibre (A : LocalStart R) (r : Modification W X) (V : A.U.S.Opens) : W.S.Opens := by
  have := A.openSource.1
  exact r.f ⁻¹ᵁ (A.i ''ᵁ (A.f ⁻¹ᵁ V))

theorem nearMem (A : LocalStart R) (r : Modification W X) (V : A.U.S.Opens) (w : W.S) :
    w ∈ nearFibre A r V ↔ ∃ x : A.X₀.S, A.f x ∈ V ∧ A.i x = r.f w := Iff.rfl

theorem nearContains (A : LocalStart R) (r : Modification W X) {V : A.U.S.Opens}
    (hv : A.z ∈ V) {E : Divisor W}
    (he : support E = r.f ⁻¹' (R.I.support : Set X.S)) :
    support E ⊆ nearFibre A r V := by
  intro w hw
  rw [he] at hw
  obtain ⟨x,hx⟩ := centreOpen A hw
  apply (nearMem A r V w).mpr
  exact ⟨x,((centreIff A x).mp (hx.symm ▸ hw)).symm ▸ hv,hx⟩

theorem awayOrder (T : LocalReplacement A) (r : Modification W X) (hx : IsNormal X.S)
    (P : Prime W) (Q : Prime T.T) (N : Prime T.O)
    (hP : A.i (T.i N.val) = r.f P.val) (hQ : T.j N.val = Q.val) :
    (∀ t : T.T.F, ord P (across T r t) = ord Q t) ∧
      ∃ Z : Prime X, r.f P.val = Z.val ∧ T.H Z = T.H' Q := by
  have := T.puncture.1
  have := T.puncture.2.1
  have := A.openSource.1
  obtain ⟨Z,hZ⟩ := primeImage (T.i ≫ A.i) N
  change A.i (T.i N.val) = Z.val at hZ
  have hz := hP.symm.trans hZ
  refine ⟨fun t => ?_,Z,hz,T.pol.2.2.1 Z Q N hZ hQ⟩
  have hp : Order.coheight (r.f P.val) = 1 := by rw [hz]; exact Z.property
  let s := (identify T).symm t
  have he : fieldPull (T.i ≫ A.i) s = fieldPull T.j t := by
    exact (fieldPull (T.i ≫ A.i)).apply_symm_apply (fieldPull T.j t)
  have h₁ := orderOnOpen (T.i ≫ A.i) N s
  have h₂ := orderOnOpen T.j N t
  rw [he,Scheme.Hom.comp_apply,hP] at h₁
  rw [hQ] at h₂
  exact (Resolution.ord_pull r hx P.val hp s).trans (h₁.symm.trans h₂)

theorem punctureOver (T : LocalReplacement A) (x : T.O.S) :
    A.f (T.i x) = T.v (T.j x) :=
  congrArg (fun f : T.O.S ⟶ A.U.S => f x) T.puncture.2.2.1

theorem forwardOff (T : LocalReplacement A) (r : Modification W X) (hx : IsNormal X.S)
    {d : ℕ} {F E : Divisor W} (hF : PushesTo r F (d • T.H))
    (he : support E = r.f ⁻¹' (R.I.support : Set X.S)) (V : A.U.S.Opens)
    (P : Prime W) (hp : P.val ∈ nearFibre A r V) (hp' : P.val ∉ support E)
    (hiso : ∀ x, x ∉ R.I.support → IsoAt r.f x) :
    ∃ Q : Prime T.T, Q.val ∈ (⊤ : T.T.S.Opens) ∧ (d • T.S) Q = 0 ∧ F P = (d • T.H') Q ∧
      ∀ t, ord P (across T r t) = ord Q t := by
  have := T.puncture.1
  have := T.puncture.2.1
  have := A.openSource.1
  obtain ⟨x,_,hx'⟩ := (nearMem A r V _).mp hp
  rw [he] at hp'
  have h₀ : r.f P.val ∉ R.I.support := hp'
  have hdim : Order.coheight (r.f P.val) = 1 := by
    obtain ⟨O,ho,hi⟩ := hiso _ h₀
    let Q : (r.f ⁻¹ᵁ O).toScheme := ⟨P.val,ho⟩
    calc
      _ = Order.coheight ((r.f ∣_ O) Q) := by
        rw [← morphismRestrict_base_coe r.f O Q]
        exact coheight_eq_of_isOpenImmersion O.ι
      _ = Order.coheight Q := coheight_eq_of_isOpenImmersion (r.f ∣_ O)
      _ = Order.coheight P.val := (coheight_eq_of_isOpenImmersion (r.f ⁻¹ᵁ O).ι).symm
      _ = 1 := P.property
  have hxO : x ∈ Set.range T.i := by
    rw [T.puncture.2.2.2.1]
    exact fun h => h₀ (hx' ▸ (centreIff A x).mpr h)
  let Z : Prime X := ⟨_,hdim⟩
  obtain ⟨N,hN⟩ := primePreimage (T.i ≫ A.i) Z (by
    obtain ⟨z,hz⟩ := hxO
    exact ⟨z,by rw [Scheme.Hom.comp_apply,hz]; exact hx'⟩)
  obtain ⟨Q,hQ⟩ := primeImage T.j N
  have hQ' : Q.val ∉ support T.S := by
    rw [← hQ]
    exact (show T.j N.val ∈ (support T.S)ᶜ from T.puncture.2.2.2.2 ▸ Set.mem_range_self _)
  obtain ⟨hord,Z',hz',hpol⟩ := awayOrder T r hx P Q N hN hQ
  refine ⟨Q,trivial,?_,?_,hord⟩
  · have hzero := Finsupp.notMem_support_iff.mp (mt (primeSupport T.S Q).mpr hQ')
    rw [Finsupp.smul_apply,hzero,smul_zero]
  · rw [hF Z' P hz',Finsupp.smul_apply,Finsupp.smul_apply,hpol]

theorem reverseOff (T : LocalReplacement A) (r : Modification W X) (hx : IsNormal X.S)
    {d : ℕ} {F E : Divisor W} (hF : PushesTo r F (d • T.H))
    (he : support E = r.f ⁻¹' (R.I.support : Set X.S)) (V : A.U.S.Opens) (b : ℕ)
    (Q : Prime T.T) (hq : Q.val ∈ T.v ⁻¹ᵁ V) (hq' : Q.val ∉ support T.S) :
    ∃ P : Prime W, P.val ∈ nearFibre A r V ∧ (d • E) P = 0 ∧
      (d • T.H' - b • (d • T.S)) Q = F P ∧
      ∀ t, ord Q ((across T r).symm t) = ord P t := by
  have := T.puncture.1
  have := T.puncture.2.1
  have := A.openSource.1
  obtain ⟨N,hN⟩ := primePreimage T.j Q (by rwa [T.puncture.2.2.2.2])
  obtain ⟨Z,hZ⟩ := primeImage (T.i ≫ A.i) N
  obtain ⟨P,hP⟩ := (r.primeOver hx Z).exists
  have heq := hZ.trans hP.symm
  obtain ⟨hord,Z',hz',hpol⟩ := awayOrder T r hx P Q N heq hN
  refine ⟨P,?_,?_,?_,fun t => ?_⟩
  · apply (nearMem A r V P.val).mpr
    exact ⟨T.i N.val,by rw [punctureOver,hN]; exact hq,heq⟩
  · have hne : P.val ∉ support E := by
      rw [he]
      exact punctureImage T ⟨N.val,heq⟩
    rw [Finsupp.smul_apply,Finsupp.notMem_support_iff.mp (mt (primeSupport E P).mpr hne),smul_zero]
  · have hzero := Finsupp.notMem_support_iff.mp (mt (primeSupport T.S Q).mpr hq')
    rw [hF Z' P hz',Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,
      Finsupp.smul_apply,Finsupp.smul_apply,hzero,smul_zero,smul_zero,sub_zero,hpol]
  · rw [← hord,RingEquiv.apply_symm_apply]

end BCHM.BPF.Patch
end
