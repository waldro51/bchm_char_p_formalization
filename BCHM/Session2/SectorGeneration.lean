module

public import BCHM.Session2.SectorGap
import BCHM.Session2.Sections
import BCHM.Session3.GStepsSupport
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Powers preserve agreement of local lifts on the reduced support.
A change of the divisor away from that support only shrinks their domains. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
variable {k : Type u} [Field k] {X W : Variety k} {D H : Divisor X}
  {x : X.S} {f g : X.F}

theorem differenceFactor (hx : IsNormal X.S) (hf : Local D x f) (hg : Local D x g) (n : ℕ) :
    ∃ a, Local (n • D) x a ∧ f^(n+1) - g^(n+1) = a * (f-g) := by
  induction n with
  | zero => exact ⟨1,.inr fun _ _ => by simp [ord],by simp⟩
  | succ n ih =>
    obtain ⟨a,ha,e⟩ := ih
    have hh : Local ((n+1) • D) x (-(a*g)) := by
      simpa [Local,ord,succ_nsmul] using localMul ha hg
    refine ⟨f^(n+1) - -(a*g),localSub hx (localPow hf _) hh,?_⟩
    linear_combination g * e

theorem vanishingPower (hx : IsNormal X.S) (hf : Local D x f) (hg : Local D x g)
    (h : Vanishes D x (f-g)) {n : ℕ} (hn : 0 < n) :
    Vanishes (n • D) x (f^n - g^n) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨a,ha,e⟩ := differenceFactor hx hf hg n
  rw [e]
  by_cases h₀ : a = 0
  · exact .inl (by rw [h₀,zero_mul])
  by_cases h₁ : f-g = 0
  · exact .inl (by rw [h₁,mul_zero])
  obtain ⟨P,hP,hv⟩ := h.resolve_left h₁
  refine .inr ⟨P,hP,?_⟩
  have hb := ha.resolve_left h₀ P hP
  rw [succ_nsmul,Finsupp.add_apply,ord,Scheme.ord_mul h₀ h₁,Int.cast_add]
  unfold ord at hb hv
  rw [add_add_add_comm]
  exact add_pos_of_nonneg_of_pos hb hv

theorem generatedNear (hx : IsNormal X.S) {Z Z' : Set X.S} (hq : QCartier H)
    {a : ℕ} (ha : 0 < a) (hg : GeneratedOn D Z)
    (hne : ∀ x ∈ Z, ∀ P : Prime X, P.val ⤳ x → H P = (a • D) P)
    (hz : Z' ⊆ Z) : GeneratedOn H Z' := by
  obtain ⟨r,hr,hH⟩ := hq
  obtain ⟨d,I,V,n,f,hd,_,hcov,hs,hgen,hv⟩ := hg
  let O : X.S.Opens := ⟨(support (H - a • D))ᶜ,(Graphs.support_closed _).isOpen_compl⟩
  have hO (x) (h : x ∈ Z') : x ∈ O := by
    intro h'
    obtain ⟨P,hP,hx'⟩ := Set.mem_iUnion₂.mp h'
    exact Finsupp.mem_support_iff.mp hP (by rw [Finsupp.sub_apply,
      hne x (hz h) P (specializes_iff_mem_closure.mpr hx'),sub_self])
  have he (P : Prime X) (h : P.val ∈ O) : H P = a * D P := by
    have h' : (H - a • D) P = 0 := of_not_not fun e => h (Graphs.support_of_coeff e)
    rwa [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,sub_eq_zero] at h'
  have he' (P : Prime X) (h : P.val ∈ O) : ((d*r) • H) P = ((r*a) • d • D) P := by
    simp only [Finsupp.smul_apply,nsmul_eq_mul,he P h,Nat.cast_mul]
    ring
  refine ⟨d*r,I,fun i => V i ⊓ O,n,fun i j => (f i j)^(r*a),Nat.mul_pos hd hr,
    by rw [mul_smul]; exact cartierNat hH _,?_,?_,?_,?_⟩
  · intro x h
    obtain ⟨i,hi⟩ := hcov x (hz h)
    exact ⟨i,hi,hO x h⟩
  · intro i j
    refine sectionOn.mpr fun x h => ?_
    exact (localPow (sectionOn.mp (hs i j) x h.1) (r*a)).imp_right fun h' P hp => by
      rw [he' P (hp.mem_open O.isOpen h.2)]; exact h' P hp
  · intro i x h hi
    obtain ⟨j,hj,V',hV,hg⟩ := hgen i x (hz h) hi.1
    refine ⟨j,pow_ne_zero _ hj,V' ⊓ O,⟨hV,hi.2⟩,fun P hp => ?_⟩
    have ht := hg P hp.1
    rw [he P hp.2,ord,Scheme.ord_pow]
    unfold ord at ht
    push_cast
    linear_combination (r:ℝ)*a * ht
  · intro i l j x h hi hl
    have ht := vanishingPower hx (sectionOn.mp (hs i j) x hi.1)
      (sectionOn.mp (hs l j) x hl.1) (hv i l j x (hz h) hi.1 hl.1) (Nat.mul_pos hr ha)
    refine ht.imp_right ?_
    rintro ⟨P,hp,ht⟩
    exact ⟨P,hp,by rw [he' P (hp.mem_open O.isOpen hi.2)];exact ht⟩

variable [IsAlgClosed k] {m : ℕ} {F : Fan m} {U : FanModel F W} {w v : Fin m}

theorem finishIndex (U : FanModel F W) (w : Fin m) : QCartier (2 • finish F w U.E) := by
  obtain ⟨n,hn,hc⟩ := U.fac _ (finishIntegral U w)
  exact ⟨n,hn,by rw [smul_comm];exact cartierNat hc _⟩

theorem generation {A : TwoFloors X W} (s : Status A U w (Fin.last m))
    (hv : v.succ = Fin.last m) (hg : GeneratedOn U.total (axes U w)) :
    GeneratedOn (2 • finish F w U.E) (support (gap F w v U.E)) := by
  refine generatedNear s.dlt.1.2.1.1 (finishIndex U w)
    (Nat.mul_pos (show 0 < 2 by decide) (width_pos s.center)) hg ?_ (gap_support U w hv)
  intro x hx P hp
  simp only [mul_smul,Finsupp.smul_apply,unchangedNear U w x hx P hp]

end BCHM.Comparison.Sector
end
