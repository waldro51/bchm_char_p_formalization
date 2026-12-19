module
public import BCHM.Session2.LowerWeight
import BCHM.Session2.TraceModel
import BCHM.Session2.TraceSplit
import BCHM.Session2.AmbientWeight
import BCHM.Divisors
import Mathlib.Tactic.Linarith

/-! Transfer a sufficiently high trace preimage first to the chart,
then to the resolved strict transform. The residue cost is supported
on the pulled back bad divisor. The larger margin also accounts for
the canonical coefficients away from this divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.ShiftTest
variable {k : Type u} [Field k] {X Y : Variety k} {n : ℕ} {A : Setup k n}
  {M : Envelope A} {D : Divisor M.V}

theorem pullTwist {a : Modification Y X} {J K : Divisor X} {P H : Divisor Y}
    (hj : PullsTo a J P) (hk : PullsTo a K H) (q : ℕ) :
    PullsTo a (q • J - (q-1) • K) (q • P - (q-1) • H) := by
  intro E
  simpa only [Nat.cast_smul_eq_nsmul,Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul]
    using coeffSub (coeffSmul (hj E) (q:ℝ)) (coeffSmul (hk E) ((q-1:ℕ):ℝ))

theorem traceMargin (V : Chart M D) {l : ℕ} (U : Ambient.Model V.ambient l)
    {W' H' R' G : Divisor U.Z} {R H : Divisor V.Y}
    (hr : PullsTo U.h R R') (hh : PullsTo U.h H H') (hr' : 0 ≤ R')
    (hs : ∀ Q, V.K.K Q < H Q → 0 < R Q)
    {c : ℝ} (hc : 0 < c) (h : c • (U.B + R') ≤ G - (W'-H')) (a : ℕ) :
    ∃ N : ℕ, ∀ q ≥ N, q • W' - (q-1) • H' ≤ U.R.K + RoundUp (q • G) - a • U.B := by
  have hn : 0 ≤ U.B + R' := add_nonneg U.bad.2.2 hr'
  have hb (P : Prime U.Z) (hp : U.R.K P < H' P) : P ∈ (U.B + R').support := by
    apply Finsupp.mem_support_iff.mpr
    rw [Finsupp.add_apply]
    by_cases hz : U.B P = 0
    · let Q : Prime V.Y := ⟨_,U.off P hz⟩
      rw [U.residue.2 Q P rfl,hh.pushesTo V.normal U.ν.normal Q P rfl] at hp
      rw [hz,zero_add,hr.pushesTo V.normal U.ν.normal Q P rfl]
      exact (hs Q hp).ne'
    exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (show 0 ≤ U.B P from U.bad.2.2 P) (Ne.symm hz))
      (show 0 ≤ R' P from hr' P)).ne'
  obtain ⟨N,hN⟩ := absorbError _ _ U.R.K _ _ hn c hc h hb a
  refine ⟨N,fun q hq => (hN q hq).trans (sub_le_sub_left ?_ _)⟩
  exact nsmul_le_nsmul_right (le_add_of_nonneg_right hr') _

set_option maxHeartbeats 1200000 in
theorem includeSection [IsAlgClosed k] {p e : ℕ} [CharP k p] (hp : p.Prime)
    (he : 0 < e) (S : ShiftTest M) (V : Chart M D) (ha : Approximable A V.r V.B V.H)
    {i : ℕ} {C Ξ : Divisor M.T} (hc : Cartier C)
    {P : Divisor A.S} {P' R H E : Divisor V.Y}
    (hp₀ : Restriction A.ν.ι A.P P) (hp' : PullsTo V.r P P')
    (hr : PullsTo V.π (S.V₀ - C + Ξ - S.Λ) R) (hh : PullsTo V.π (S.K.K+Ξ) H)
    (hr' : 0 ≤ R) (hs : ∀ Q, V.K.K Q < H Q → 0 < R Q)
    {η : ℚ} (hη : 0 < η) (hb : 0 < S.slope η i)
    {c : ℝ} (hc' : 0 < c) (hu : PullsTo V.π (S.U i) E)
    (h : (4*c) • (V.B + R) ≤ R + E - (η:ℝ) • (P'-V.H))
    (f : M.T.F) (hf : ∀ j : ℕ, let q := (p^e)^j
      ∃ b ∈ Sections (q • (S.C i+C) - (q-1) • (S.K.K+Ξ)), Trace S.K q b f) :
    f ∈ M.system S.J.J (S.m i) := by
  obtain ⟨W,hW,_⟩ := (cartierAdd (S.cartier i) hc).pull M.normal V.π
  obtain ⟨L,Z,hL,hl,hZ,heq⟩ := S.chartTwist V η hp₀ hp' hr hh hu hW
  rw [heq] at h
  obtain ⟨l,U,F,G,W',H',R',hF,hFL,hG,hpush,hw,hh',hr₀,hr₁,hcost⟩ :=
    S.finalWeight hp V ha hη hb hc' hr' hL hl hZ h
  obtain ⟨a,_,e₀,hlift⟩ := residueLifting hp A.smallMap A.affine A.normalX A.ν
    (S.m i • A.P + S.J.J) (by simp [A.Pavoids,S.J.avoids]) U.Y U.Z U.g U.normal U.L U.eq.1
    U.ν U.closed U.a U.eq.2.1 U.K U.R U.residue.1 F G U.B hF hFL hG hpush
    U.bad.2.1 U.bad.2.2 (fun z _ => U.snc z)
  obtain ⟨N,hN⟩ := traceMargin V U hr₀ hh' hr₁ hs hc' hcost a
  let j := max e₀ N
  let q := (p^e)^j
  have hq : 0 < q := pow_pos (pow_pos hp.pos _) _
  have hj : N ≤ q := (le_max_right e₀ N).trans (Nat.lt_pow_self (one_lt_pow₀ hp.one_lt he.ne')).le
  have hje : e₀ ≤ e*j := (show e₀ ≤ j from le_max_left _ _).trans (by simpa only [one_mul] using Nat.mul_le_mul_right j (show 1 ≤ e from he))
  have hl' := hlift (e*j) hje
  rw [pow_mul] at hl'
  obtain ⟨b,hb',ht⟩ := hf j
  obtain ⟨w,hw',ht'⟩ := liftTrace V.π M.normal V.normal S.K V.K (V.pushFrame S)
    (pullTwist hW hh q) hq hb' ht
  obtain ⟨z,hz,htz⟩ := liftTrace U.h V.normal U.ν.normal V.K U.R U.residue.2
    (pullTwist hw hh' q) hq hw' ht'
  have him := hl' z (fun x => localMono (hN q hj) (hz x)) _ htz
  unfold Envelope.system
  rw [natCast_zsmul]
  refine ⟨_,him,?_⟩
  apply V.π.pull.injective
  rw [V.field_eq]
  apply U.h.pull.injective
  rw [V.r.pull_comp U.h U.a U.eq.2.2.symm,RingEquiv.apply_symm_apply]

end BCHM.Comparison.ShiftTest
end
