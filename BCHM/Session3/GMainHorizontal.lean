module
public import BCHM.Session3.GMainDetect
public import BCHM.Session3.GMainGeneric
public import BCHM.Session2.TraceCoordinates
import BCHM.Session1.SharpFrame
import BCHM.Session3.SpreadGeometry
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk

/-! Transport the sharp Cartier coefficient functional on the ambient
function field to the generic fibre. Local rings at horizontal primes
are unchanged by passage to this fibre. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.Canonical
open Comparison Comparison.Frobenius
attribute [local instance] Variety.scalars
variable {k E F : Type u} [Field k] [Field E] [Field F]
    {p n : ℕ} {X U : Variety k}

def TraceBasis (n : ℕ) (j : Fin p) (T : E →+ E) : Prop :=
  ∃ y : Fin n → E, Function.Bijective (BCHM.Comparison.Frobenius.evaluate y p) ∧ ∃ a : E, a ≠ 0 ∧
    ∀ z c, a*z = BCHM.Comparison.Frobenius.evaluate y p c → a*T z = c (fun _ => j)

theorem TraceBasis.transfer {T : E →+ E} {j : Fin p} (h : TraceBasis n j T)
    (e : E ≃+* F) (S : F →+ F) (hs : ∀ z, S (e z) = e (T z)) :
    TraceBasis n j S := by
  obtain ⟨y,hy,a,ha,hw⟩ := h
  let x := fun i => e (y i)
  have he (c) : e (BCHM.Comparison.Frobenius.evaluate y p c) = BCHM.Comparison.Frobenius.evaluate x p (e ∘ c) := by
    simp only [BCHM.Comparison.Frobenius.evaluate,x,map_sum,map_mul,map_prod,map_pow,Function.comp_apply]
  have he' (c) : e (BCHM.Comparison.Frobenius.evaluate y p (e.symm ∘ c)) = BCHM.Comparison.Frobenius.evaluate x p c := by
    rw [he,show e ∘ (e.symm ∘ c) = c from funext fun i => e.apply_symm_apply (c i)]
  refine ⟨x,⟨fun c d hcd => ?_,fun z => ?_⟩,e a,(map_ne_zero _).mpr ha,?_⟩
  · have h' := hy.1 (e.injective ((he' c).trans (hcd.trans (he' d).symm)))
    exact funext fun i => e.symm.injective (congrFun h' i)
  · obtain ⟨c,hc⟩ := hy.2 (e.symm z)
    exact ⟨_,(he c).symm.trans ((congrArg e hc).trans (e.apply_symm_apply z))⟩
  · intro z c hc
    obtain ⟨u,rfl⟩ := e.surjective z
    have hz : a*u = BCHM.Comparison.Frobenius.evaluate y p (e.symm ∘ c) := e.injective (by rw [he',map_mul,hc])
    rw [hs,← map_mul,hw u _ hz,Function.comp_apply,RingEquiv.apply_symm_apply]

theorem trace_frame [IsAlgClosed k] [CharP k p] [Fact p.Prime]
    (hn : IsNormal X.S) (K : Frame X n) (j : Fin p) (hj : j.val+1=p) :
    ∃ T : X.F →+ X.F, ExactTrace p K.K T ∧ TraceBasis n j T := by
  have hp : p.Prime := Fact.out
  have : CharP X.F p := CharP.of_ringHom_of_ne_zero (algebraMap k X.F) _ hp.ne_zero
  let T := Frobenius.operator K p 1
  have ht (a z : X.F) : T (a^p*z) = a*T z := by
    simpa only [T,pow_one] using operator_mul K p 1 a z
  refine ⟨T,⟨ht,fun P z hz => ?_,fun P m => ?_⟩,?_⟩
  · have hz' : z ≠ 0 := by rintro rfl;exact hz (map_zero _)
    simpa only [pow_one,Nat.cast_sub hp.pos,Nat.cast_one] using
      Dilution.traceOrder hn K P 1 hz' hz (operator_trace K p 1 z)
  · obtain ⟨x,hx,hx',ho⟩ := Session1.Transport.sharpFrame (p := p) hn K P
    have := primeStalkDVR hn P
    obtain ⟨r,hr⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
    let u := (algebraMap _ X.S.functionField r)^m
    have hu : u ≠ 0 := zpow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero hr.ne_zero)
    have he : ord P u = m := Scheme.ord_zpow_algebraMap_irreducible hr m
    have htx : T (u^p*x) = u := by rw [ht,show T x = 1 from hx,mul_one]
    refine ⟨u^p*x,by rw [htx];exact hu,by rw [htx];exact he,?_⟩
    rw [ord,Scheme.ord_mul (pow_ne_zero _ hu) hx',Scheme.ord_pow,
      show Scheme.ord u P.val = m from he,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    unfold ord at ho
    linarith
  · obtain ⟨y,a,ha⟩ := chooseCoordinates K
    have ha' : a ≠ 0 := fun h => K.nz (by rw [ha,h,zero_smul])
    refine ⟨y,baseCoordinates K y a ha,a,ha',fun z c hc => ?_⟩
    have htrace : Trace K p z (c (fun _ => j)/a) :=
      ⟨y,a,c,j,hj,ha,hc,mul_div_cancel₀ _ ha'⟩
    have ht' : T z = c (fun _ => j)/a := (trace_iff K p 1 _ _).mp (by simpa using htrace)
    rw [ht',mul_div_cancel₀ _ ha']

theorem horizontal_trace [IsAlgClosed k] [CharP k p] [Fact p.Prime]
    (hn : IsNormal X.S) {π : X.S ⟶ U.S} {Z : Variety U.F} (i : Z.S ⟶ X.S)
    [IsDominant i] (hcart : IsPullback i Z.toSpec π (U.S.fromSpecStalk (genericPoint U.S)))
    {K : Divisor X} (hk : IsCanonical K) (hd : topologicalKrullDim X.S = n)
    {L : Divisor Z} (hl : ∀ (P : Prime Z) (Q : Prime X), i P.val = Q.val → L P = K Q)
    (j : Fin p) (hj : j.val+1=p) :
    ∃ T : Z.F →+ Z.F, ExactTrace p L T ∧ TraceBasis n j T := by
  obtain ⟨m,hm,w,hw,hK⟩ := hk
  have hmn : m = n := by exact_mod_cast hm.symm.trans hd
  subst m
  let A : Frame X n := ⟨hd,w,hw,K,hK⟩
  obtain ⟨T,ht,hf⟩ := trace_frame hn A j hj
  obtain ⟨_,_,hiso⟩ := localization_normal hn π Z i hcart
  have : IsPreimmersion i := MorphismProperty.of_isPullback hcart.flip inferInstance
  have he : Function.Bijective (dominantFunctionFieldMap i) := by
    refine ⟨(dominantFunctionFieldMap i).injective,fun z => ?_⟩
    let y := genericPoint Z.S
    have := hiso y
    obtain ⟨a,ha⟩ := (asIso (i.stalkMap y)).commRingCatIsoToRingEquiv.surjective z
    refine ⟨algebraMap (X.S.presheaf.stalk (i y)) X.S.functionField a,?_⟩
    rw [dominant_stalk]
    change Z.S.presheaf.stalkSpecializes (specializes_refl y) (i.stalkMap y a) = _
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    exact ha
  let e : X.F ≃+* Z.F := RingEquiv.ofBijective _ he
  let Q (P : Prime Z) : Prime X :=
    ⟨i P.val,(coheight_eq_of_isDominant_of_isPreimmersion i P.val).trans P.property⟩
  have ho (P : Prime Z) (u : X.F) : ord P (e u) = ord (Q P) u :=
    ord_dominantFunctionFieldMap_of_isPreimmersion i u P.val
  let S := e.toAddMonoidHom.comp (T.comp e.symm.toAddMonoidHom)
  have hS (z : X.F) : S (e z) = e (T z) := by
    change e (T (e.symm (e z))) = _
    rw [RingEquiv.symm_apply_apply]
  refine ⟨S,⟨fun x z => ?_,fun P z hz => ?_,fun P r => ?_⟩,hf.transfer e S hS⟩
  · obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective z
    rw [← map_pow,← map_mul,hS,ht.power,map_mul,hS]
  · obtain ⟨x,rfl⟩ := e.surjective z
    rw [hS] at hz
    rw [hS,ho,ho,hl P (Q P) rfl]
    exact ht.bound _ _ ((map_ne_zero e).mp hz)
  · obtain ⟨x,hx,hr,hb⟩ := ht.sharp (Q P) r
    refine ⟨e x,by rw [hS];exact (map_ne_zero e).mpr hx,?_,?_⟩
    · rw [hS,ho,hr]
    · rw [ho,hl P (Q P) rfl]
      exact hb

end BCHM.Graphs.Canonical
end
