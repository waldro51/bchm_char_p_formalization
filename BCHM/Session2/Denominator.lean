module

import BCHM.Session2.RestrictedOrders
import BCHM.Session1.SystemsTwists
public import BCHM.Session2.Prescribe
public import BCHM.Session2.InitialForm
public import BCHM.Session2.Joint
import BCHM.Session2.TraceMargin
import BCHM.Session5.AmpleSums
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! A single side suffices to compute the kernel at a prime of the cut.
We clear the second parameter on the first side and then use the kernel
of restriction to the first floor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Denominator
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W} {C : Crossing D}
    {G : Cut C} {R : Side C D.S} {E : Prime R.T} {ν : Normalization E G.G}
    {v f : X.F} {e : ℕ} {i j : ℤ}

theorem signed {ι : Y.S ⟶ X.S} {H : Divisor X} {B : Divisor Y}
    (hr : Restriction ι H B) (i : ℤ) : Restriction ι (i • H) (i • B) := by
  obtain ⟨m,n,rfl⟩ : ∃ m n : ℕ, i = (m:ℤ) - n := ⟨i.toNat,(-i).toNat,by omega⟩
  rw [sub_smul,sub_smul,natCast_zsmul,natCast_zsmul,natCast_zsmul,natCast_zsmul]
  exact restrictionSub (restrictionNat hr m) (restrictionNat hr n)

theorem weights (hH : Restriction ν.ι R.H G.H) (hQ : Restriction ν.ι R.Q G.Q)
    (i j : ℤ) : Restriction ν.ι (R.weight i j) (i • G.H + j • G.Q) := by
  simpa only [Side.weight,neg_smul,sub_neg_eq_add] using
    restrictionSub (signed hH i) (signed hQ (-j))

theorem avoids {L : Prime X} {a : Normalization L Y} {H : Divisor X} {B : Divisor Y}
    (hx : IsNormal X.S) (hr : Restriction a.ι H B) (P : Prime Y) : H L = 0 := by
  obtain ⟨d,hd,_,_,h⟩ := hr
  obtain ⟨t,s,⟨V,hV,ht,hord⟩,hs,hs0,_⟩ := h P
  have ho : 0 ≤ ord L t := by
    have := primeDVR hx L
    apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg t).mp
    rw [← a.generic]
    obtain ⟨w,hw,_⟩ := hs
    exact ⟨w,hw⟩
  have hle : ord L t < 1 := by
    by_contra! hle
    exact hs0 (restrictUnique hs ((restrictZeroIff hx a ht).mpr hle))
  have hm : L.val ∈ V := by
    rw [← a.generic]
    exact ((genericPoint_specializes P.val).map a.ι.continuous).mem_open V.isOpen hV
  have he := hord L hm
  rw [Finsupp.smul_apply,nsmul_eq_mul,show ord L t = 0 by omega,Int.cast_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

theorem generator {L : Prime X} {a : Normalization L Y} {H : Divisor X} {B : Divisor Y}
    (hx : IsNormal X.S) (hr : Restriction a.ι H B) (P : Prime Y)
    {s : X.F} {b : Y.F} (h : RestrictsFunction a.ι s b)
    (hs : s ∈ Sections (e • H)) (hg : GeneratesAt H e s (a.ι P.val)) :
    GeneratesAt B e b P.val := by
  obtain ⟨hs0,V,hv,he⟩ := hg
  have hm : L.val ∈ V := by
    rw [← a.generic]
    exact ((genericPoint_specializes P.val).map a.ι.continuous).mem_open V.isOpen hv
  have ho : ord L s = 0 := by simpa [avoids hx hr P] using he L hm
  obtain ⟨hb,hb'⟩ := restrictInvOfOrdZero hx hs0 ho h
  refine ⟨hb,a.ι ⁻¹ᵁ V,hv,fun Q hQ => ?_⟩
  have h₁ := restrictionOrder hx a.ι Q b hb (hs _) h (restrictionNat hr e)
  have h₂ := restrictionOrder hx a.ι Q _ (inv_ne_zero hb) (show Local (-(e • H)) (a.ι Q.val) s⁻¹ from
    .inr fun F hF => by
      simp only [ord,Scheme.ord_inv,Int.cast_neg,Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul]
      unfold ord at he
      linarith only [he F (hF.mem_open V.isOpen hQ)]) hb'
    (show Restriction a.ι (-(e • H)) (-(e • B)) by
      simpa using restrictionSub (restrictionNat hr 0) (restrictionNat hr e))
  simp only [ord,Scheme.ord_inv,Int.cast_neg,Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

def Compatible (G : Cut C) (R : Side C D.S) {E : Prime R.T} (ν : Normalization E G.G) : Prop :=
  ∀ (a : X.F) (b : G.G.F), G.reduces a b →
    ∃ c : R.U.F, RestrictsFunction R.ν.ι a c ∧ RestrictsFunction ν.ι (R.field c) b

theorem choose (hr : R.Valid) (hH : Restriction ν.ι R.H G.H) (hh : QCartier G.H)
    (h : Compatible G R ν) (P : Prime G.G) (hx : ν.ι P.val ∉ R.I.support) :
    ∃ (v : X.F) (e : ℕ) (b : G.G.F) (w : R.U.F), 0 < e ∧ v ∈ Sections (e • C.P) ∧
      Cartier (e • G.H) ∧ G.reduces v b ∧ GeneratesAt G.H e b P.val ∧
      RestrictsFunction R.ν.ι v w ∧ R.field w ∈ IdealSections R.I (e • R.H) := by
  have := D.affine
  obtain ⟨d,hd,hc⟩ := hh
  obtain ⟨m,hm,ha⟩ := Session5.ampleMultiple (Bounded.rationalOfQCartier hr.1) hr.2.1
  obtain ⟨N,hN⟩ := hr.2.2.2.2.2.2.2
  obtain ⟨l,s,hl,hlN,hld,hs,hg⟩ := idealAtPoint R.normal ha _ hx d N hd
  rw [← mul_smul] at hs
  have hen : N ≤ l*m := hlN.trans (Nat.le_mul_of_pos_right _ hm)
  have him : s ∈ R.image (l*m : ℕ) 0 :=
    (hN _ _).2 (by simp; exact_mod_cast hen)
      (by simpa only [Side.weight,zero_smul,add_zero,natCast_zsmul] using hs)
  have hsec : s ∈ Sections ((l*m) • R.H) := by
    simpa only [Side.weight,zero_smul,add_zero,natCast_zsmul] using (hN _ _).1 him
  obtain ⟨w,⟨v,hv,hvw⟩,rfl⟩ := him
  obtain ⟨a,ha'⟩ := InitialForm.wtReg hv
  obtain ⟨w',hw',hb⟩ := h v (G.res a) ⟨a,ha',rfl⟩
  rw [← restrictUnique hvw hw'] at hb
  refine ⟨v,l*m,_,w,Nat.mul_pos hl hm,?_,?_,⟨a,ha',rfl⟩,generator R.normal hH P hb hsec
    (genScale hg),hvw,hs⟩
  · simpa only [Weight,zero_smul,add_zero,natCast_zsmul] using hv
  · obtain ⟨r,hr⟩ := dvd_mul_of_dvd_left hld m
    rw [hr,mul_comm,mul_smul]
    exact cartierNat hc _

theorem evaluation (hr : R.Valid) (hH : Restriction ν.ι R.H G.H)
    (hQ : Restriction ν.ι R.Q G.Q) (h : Compatible G R ν) (P : Prime G.G)
    (hf : f ∈ Sections (Weight C i j)) {s : G.G.F} (hs : G.reduces f s) :
    ∃ c : R.U.F, RestrictsFunction R.ν.ι f c ∧ R.field c ∈ Sections (R.weight i j) ∧
      RestrictsFunction ν.ι (R.field c) s ∧ Local (i • G.H + j • G.Q) P.val s := by
  obtain ⟨c,hc,hb⟩ := h f s hs
  obtain ⟨_,hN⟩ := hr.2.2.2.2.2.2.2
  have ht : R.field c ∈ Sections (R.weight i j) := (hN i j).1 ⟨c,⟨f,hf,hc⟩,rfl⟩
  refine ⟨c,hc,ht,hb,?_⟩
  by_cases hz : s = 0
  · exact .inl hz
  refine .inr fun Q _ => restrictionOrder R.normal ν.ι Q s hz (ht _) hb (weights hH hQ i j)

theorem clear (hr : R.Valid) {w : R.U.F} (he : 0 < e)
    (hw : R.field w ∈ IdealSections R.I (e • R.H)) {s : R.T.F}
    (hs : s ∈ Sections (R.weight i j)) :
    ∃ n : ℕ, R.field w ^ n * s ∈ R.image (i + (n : ℤ)*e) j := by
  obtain ⟨N,hN⟩ := hr.2.2.2.2.2.2.2
  obtain ⟨m,hm⟩ := exists_nat_gt ((N : ℚ) - i + D.ρ * j)
  have hle : (m : ℚ) ≤ ((m+1 : ℕ) : ℚ) * e := by
    have hl : m ≤ (m+1)*e := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ he)
    exact_mod_cast hl
  refine ⟨m+1,(hN _ _).2 (by push_cast at *; linarith only [hm,hle]) ?_⟩
  have hs' : R.field w ^ m * s ∈ Sections (m • (e • R.H) + R.weight i j) := fun x =>
    localMul (localPow (localOfProduct R.normal (hw x)) _) (hs x)
  have h' := idealMul hw hs'
  rw [pow_succ,mul_right_comm]
  convert h' using 2
  simp only [Side.weight,add_smul,mul_smul,natCast_zsmul,add_smul,one_smul]
  abel

theorem liftZero (hr : R.Valid) (ho : OtherDivisor R 0 1 C.u E.divisor)
    (hH : Restriction ν.ι R.H G.H) (hQ : Restriction ν.ι R.Q G.Q)
    (h : Compatible G R ν) (P : Prime G.G)
    {w : R.U.F} (he : 0 < e) (hw : R.field w ∈ IdealSections R.I (e • R.H))
    (hv : v ∈ Sections (e • C.P)) (hvw : RestrictsFunction R.ν.ι v w)
    (hf : f ∈ Sections (Weight C i j)) (hs : G.reduces f 0) :
    ∃ (n : ℕ) (t : X.F), ∃ r ∈ Sections (Weight C (i+(n:ℤ)*e-1) j), t ∈ Sections (Weight C (i+(n:ℤ)*e) (j-1)) ∧
        v^n*f = C.t*r + C.u*t := by
  obtain ⟨c,hc,ht,hz,_⟩ := evaluation hr hH hQ h P hf hs
  have h0 : R.weight i j E = 0 := by simp [Side.weight,avoids R.normal hH P,avoids R.normal hQ P]
  have hvan := (kernelAtPrime R.normal ν h0 ht).mp hz
  obtain ⟨a,ha,ha'⟩ := ho
  have hp : Principal (R.weight i (j-1) - (R.weight i j - E.divisor)) (R.field a) := by
    rw [show R.weight i (j-1) - (R.weight i j - E.divisor) = E.divisor - R.weight 0 1 by
      simp only [Side.weight,sub_smul,one_smul,zero_smul]; abel]
    exact ha'
  have hdiv : R.field c / R.field a ∈ Sections (R.weight i (j-1)) :=
    fun x => principalReturn hp (hvan x)
  obtain ⟨n,b,⟨t,ht',hb⟩,heq⟩ := clear hr he hw hdiv
  have hh : a*b = w^n*c := by
    apply R.field.injective
    rw [map_mul,map_mul,map_pow,heq,mul_left_comm,mul_div_cancel₀ _ ha'.1]
  have hres : RestrictsFunction R.ν.ι (v^n*f-C.u*t) 0 := by
    have h1 := restrictMul (restrictPow hvw n) hc
    have h2 := restrictMul ha hb
    rw [hh] at h2
    obtain ⟨a₁,h₁,h₁'⟩ := h1
    obtain ⟨a₂,h₂,h₂'⟩ := h2
    exact ⟨a₁-a₂,by rw [map_sub,h₁,h₂],by rw [map_sub,h₁',h₂',sub_self]⟩
  let l := i+(n:ℤ)*e
  have hsec : v^n*f-C.u*t ∈ Sections (Weight C l j) := by
    intro x
    apply localSub D.dlt.1.2.1.1
    · rw [show Weight C l j = n • (e • C.P) + Weight C i j by
        simp only [l,Weight,add_smul,mul_smul,natCast_zsmul]; abel]
      exact localMul (localPow (hv x) n) (hf x)
    · have hu : Local C.Q x C.u :=
        localMono (by rw [neg_sub]; exact sub_le_self _ (primeEffective _)) (negativeLocal C.divu x)
      rw [show Weight C l j = C.Q + Weight C l (j-1) by
        simp only [Weight,sub_smul,one_smul]; abel]
      exact localMul hu (ht' x)
  have hS : C.x ∈ D.S.locus := by
    have hm : C.x ∈ D.S.locus ∩ D.A.locus := by rw [C.cut]; exact subset_closure rfl
    exact hm.1
  have hz' (A : Divisor X) (h : C.x ∉ support A) : A D.S = 0 := by
    by_contra hn
    exact h (Set.mem_iUnion₂.mpr ⟨D.S,Finsupp.mem_support_iff.mpr hn,hS⟩)
  have hg := (kernelAtPrime D.dlt.1.2.1.1 R.ν
    (by simp only [Weight,Finsupp.add_apply,Finsupp.smul_apply,hz' _ C.avoids.1,hz' _ C.avoids.2,
      smul_zero,add_zero]) hsec).mp hres
  have hpr : Principal (Weight C (l-1) j - (Weight C l j - D.S.divisor)) C.t := by
    rw [show Weight C (l-1) j - (Weight C l j - D.S.divisor) = D.S.divisor - C.P by
      simp only [Weight,sub_smul,one_smul]; abel]
    exact C.divt
  refine ⟨n,t,_,fun x => principalReturn hpr (hg x),ht',?_⟩
  rw [mul_div_cancel₀ _ C.divt.1,sub_add_cancel]

end BCHM.Comparison.Denominator
end
