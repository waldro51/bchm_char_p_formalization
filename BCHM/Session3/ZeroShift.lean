module
public import BCHM.Session3.ZeroSlopes
public import BCHM.Session3.ZeroNeighbourhood
public import BCHM.Session3.LocalGeneration
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.Tactic.Abel

/-! A rational positive slope transfers small ample models in both directions.
The principal relation descends to the base and makes the change of the
polarization a rational Cartier twist. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Session3.Zero
open Graphs Comparison Glue
variable {k : Type u} [Field k] {X Y W T : Variety k}

theorem principal_open {a : Modification X W} {D : Divisor X} (x : W.S)
    (h : Descends a.f D) :
    ∃ V : W.S.Opens, x ∈ V ∧ ∀ (Y : Variety k) (i : Y.S ⟶ X.S) [IsOpenImmersion i],
      Set.range i ⊆ a.f ⁻¹' (V : Set W.S) → QPrincipal (Open.divisor i D) := by
  obtain ⟨m,hm,_,I,V,s,hV,he,_⟩ := h
  obtain ⟨l,hl⟩ := Opens.mem_iSup.mp (hV.ge (Opens.mem_top x))
  refine ⟨V l,hl,fun Y i _ hi => ?_⟩
  have : IsDominant i := Open.dominant i
  refine ⟨m,dominantFunctionFieldMap i (s l),hm,(map_ne_zero _).mpr (he l).1,fun P => ?_⟩
  rw [Finsupp.nsmul_apply,Open.coeff,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
  exact (he l).2 (Open.prime i P) (hi (Set.mem_range_self _))

theorem push_prime (a : Modification X W) (hw : IsNormal W.S) (hs : Small a)
    (S : Prime X) : ∃ F : Divisor W, IntegralDiv F ∧ PushesTo a S.divisor F := by
  let Q : Prime W := ⟨_,hs S⟩
  refine ⟨Q.divisor,fun P => ?_,fun P R hR => ?_⟩
  · by_cases he : Q = P
    · exact ⟨1,by simp [Prime.divisor,he]⟩
    exact ⟨0,by simp [Prime.divisor,he]⟩
  have he : S = R ↔ Q = P := by
    refine ⟨fun h => Subtype.ext ((congrArg (fun T : Prime X => a.f T.val) h).trans hR),?_⟩
    intro h
    exact (a.primeOver hw P).unique (congrArg Subtype.val h) hR
  simp [Prime.divisor,Finsupp.single_apply,he]

theorem shift_base (a : Modification X W) (hx : IsNormal X.S) (hw : IsNormal W.S)
    {L S : Divisor X} {D F : Divisor W} {c : ℝ} {m : ℕ}
    (hD : PushesTo a (m • L) D) (hF : PushesTo a S F) (h : QPrincipal (L-c • S)) :
    QCartier (D-((m:ℝ)*c) • F) := by
  obtain ⟨n,s,hn,hs,he⟩ := h
  let u := a.pull.symm s
  have hu : u ≠ 0 := (map_ne_zero _).mpr hs
  have ht (P : Prime W) : (n • (D-((m:ℝ)*c) • F)) P = (ord P (u^m) : ℝ) := by
    obtain ⟨E,hE⟩ := (a.primeOver hw P).exists
    have ho : ord E s = ord P u := by
      simpa only [u,RingEquiv.apply_symm_apply] using a.ord_pull hw hx E P hE (f := u)
    have ht := he E
    rw [Finsupp.nsmul_apply,nsmul_eq_mul,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,ho] at ht
    have hpow : (ord P (u^m) : ℝ) = (m : ℝ) * (ord P u : ℝ) := by
      simp [ord,Scheme.ord_pow]
    rw [Finsupp.nsmul_apply,nsmul_eq_mul,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,
      ← hD P E hE,← hF P E hE,Finsupp.nsmul_apply,nsmul_eq_mul,hpow,← ht]
    ring
  exact ⟨n,hn,fun x => ⟨⊤,_,trivial,pow_ne_zero _ hu,fun P _ => ht P⟩⟩

theorem recover (hx : IsNormal X.S) {D F : Divisor X} (hd : IntegralDiv D)
    (h : Model F) {c : ℝ} (hc : 0 < c) (ht : QCartier (D-c • F)) : Model D := by
  obtain ⟨m,hm,hL⟩ := ht
  have h' := scaleModel (scaleModel h hc) (Nat.cast_pos.mpr hm : 0 < (m : ℝ))
  rw [Nat.cast_smul_eq_nsmul] at h'
  have hneg : Cartier (-(m • (D-c • F))) := by simpa using Comparison.cartierInt hL (-1)
  have hi : IntegralDiv (m • (c • F)) := by
    rw [show m • (c • F) = m • D - m • (D-c • F) by rw [smul_sub,sub_sub_cancel]]
    intro P
    obtain ⟨n,hn⟩ := hd P
    obtain ⟨_,s,hp,_,he⟩ := hL P.val
    refine ⟨(m:ℤ)*n-ord P s,?_⟩
    rw [Finsupp.sub_apply,he _ hp,Finsupp.nsmul_apply,nsmul_eq_mul,hn]
    push_cast
    rfl
  have hg := shift hx hi hneg h'
  rw [sub_neg_eq_add,smul_sub,add_sub_cancel] at hg
  exact invertScale hm hg

theorem floor_model (a : Modification X W) (hx : IsNormal X.S) (hw : IsNormal W.S)
    (hf : QFactorial X) {S K B : Divisor X} {F : Divisor W} (hF : PushesTo a S F)
    (hr : RationalDiv (K+B)) {c : ℝ} (hc : 0 < c) (hp : QPrincipal ((K+B)-c • S))
    (h : FlipExists a K B) : Model F := by
  obtain ⟨m,hm,hM⟩ := Session5.qcOfRat hf hr
  obtain ⟨D,hd,hD⟩ := Resolution.push_integral a hw _ hM
  exact rescale hw hd (model_of_flip a hx hm hD h) (mul_pos (Nat.cast_pos.mpr hm) hc)
    (shift_base a hx hw hD hF hp)

end BCHM.Session3.Zero
end
