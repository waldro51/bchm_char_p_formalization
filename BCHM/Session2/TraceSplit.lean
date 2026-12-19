module

import BCHM.Session1.Linear
import BCHM.Divisors
public import BCHM.Session2.Prescribe
import BCHM.Session2.DilutionRegular
import BCHM.Session2.ResolutionLocus
import BCHM.Session3.ParameterForms
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local trace splittings. In parameter coordinates the monomial with
every exponent q-1 has trace one. Its divisor contains every component
of a reduced normal crossing divisor through the given point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}
attribute [local instance] Variety.scalars

theorem sncSplitting [PerfectField k] (hx : IsNormal X.S) (K : Frame X n)
    (B Θ : Divisor X) (hs : Θ.support ⊆ B.support) (hle : ∀ P, Θ P < 1)
    (x : X.S) (hc : SNCAt B x) (q : ℕ) (hq : 0 < q) :
    ∃ w, Local ((1 - (q : ℝ)) • (K.K+Θ)) x w ∧ Trace K q w 1 := by
  obtain ⟨_,d,t,hd,ht,j,_,hj⟩ := hc
  refine parameterTrace hx K x t hd ht Θ (fun P _ => (hle P).le) ?_ q hq
  intro P hp hu
  let Q : {P : Prime X // B P ≠ 0 ∧ x ∈ P.locus} :=
    ⟨P,Finsupp.mem_support_iff.mp (hs (Finsupp.mem_support_iff.mpr hu.ne')),
      specializes_iff_mem_closure.mp hp⟩
  obtain ⟨V,hv,_,he⟩ := hj Q
  have h := he P (hp.mem_open V.isOpen hv)
  simp only [Q,Prime.divisor,Finsupp.single_eq_same] at h
  exact ⟨j Q, by exact_mod_cast h.symm⟩

theorem primeSplitting [PerfectField k] (hx : IsNormal X.S) (K : Frame X n)
    (E : Prime X) (Ξ : Divisor X) (hle : Ξ E < 1) (q : ℕ) (hq : 0 < q) :
    ∃ w, Local ((1 - (q : ℝ)) • (K.K+Ξ)) E.val w ∧ Trace K q w 1 := by
  have := primeDVR hx E
  obtain ⟨v,hv⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk E.val)
  have ht : Ideal.span (Set.range (fun _ : Fin 1 => v)) =
      IsLocalRing.maximalIdeal (X.S.presheaf.stalk E.val) := by
    rw [Set.range_const, (IsDiscreteValuationRing.irreducible_iff_uniformizer v).mp hv]
  refine parameterTrace hx K E.val (fun _ : Fin 1 => v) ?_ ht Ξ ?_ ?_ q hq
  · simp [ringKrullDim_stalk_eq_coheight,E.property]
  · intro P hp
    obtain rfl := samePrime hp
    exact hle.le
  · intro P hp _
    obtain rfl := samePrime hp
    exact ⟨0,Scheme.ord_algebraMap_irreducible hv⟩

/-- Choose one common exponent. -/
theorem chooseTracePower {p : ℕ} (hp : p.Prime) (s : Finset ℝ)
    (h : ∀ x ∈ s, x < 1) :
    ∃ e : ℕ, 0 < e ∧ 1 < p^e-1 ∧
      ∀ x ∈ s, ((p^e-1 : ℕ) : ℝ)*x < ((p^e-1 : ℕ) : ℝ) - 1 := by
  let b (x : ℝ) := (1-x)⁻¹
  have hb (x) (hx : x ∈ s) : 0 ≤ b x := inv_nonneg.mpr (sub_nonneg.mpr (h x hx).le)
  obtain ⟨N,hN⟩ := exists_nat_gt (∑ x ∈ s, b x)
  let e := N+2
  have hq : e < p^e := Nat.lt_pow_self hp.one_lt
  refine ⟨e,by unfold e; omega,by unfold e at *; omega,fun x hx => ?_⟩
  have ht : N < p^e-1 := by unfold e at *; omega
  have hu : 1/(1-x) < ((p^e-1 : ℕ) : ℝ) := by
    rw [one_div]
    exact (Finset.single_le_sum hb hx).trans_lt (hN.trans (Nat.cast_lt.mpr ht))
  linarith only [(div_lt_iff₀ (sub_pos.mpr (h x hx))).mp hu]

theorem frameCanonical (K : Frame X n) : IsCanonical K.K :=
  ⟨n,K.dim,K.ω,K.nz,K.coeff⟩

theorem frameIntegral (K : Frame X n) : IntegralDiv K.K := fun P =>
  let ⟨m,hm,_⟩ := K.coeff P
  ⟨m,hm⟩

theorem integralCartier (hx : IsNormal X.S)
    (hr : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x))
    {D : Divisor X} (hd : IntegralDiv D) : Cartier D := by
  choose m hm using hd
  have he : D = ∑ P ∈ D.support, m P • P.divisor := by
    conv_lhs => rw [← D.sum_single]
    apply Finset.sum_congr rfl
    intro P _
    ext Q
    by_cases h : P = Q <;> simp [Prime.divisor,h,hm,zsmul_eq_mul]
  rw [he]
  exact cartierSum _ _ (fun P => cartierInt (Dilution.primeCartierOnRegular hx hr P) _)

theorem primeBoundary {U : Variety k} [IsAffine U.S] {π : X.S ⟶ U.S} {H : Divisor X}
    (hx : IsNormal X.S) (ha : Ample π H) (K : Frame X n) (E : Prime X)
    (t : ℝ) (d : ℕ) (hd : 1 < d) (ht : (d : ℝ)*t < (d : ℝ)-1) :
    ∃ Ξ : Divisor X, RationalDiv Ξ ∧ 0 ≤ Ξ ∧ t < Ξ E ∧ Ξ E < 1 ∧
      Cartier (d • (K.K+Ξ)) := by
  obtain ⟨m,hm⟩ := frameIntegral K E
  let z : ℤ := d*m+d-1
  have hz : (z : ℝ) = d * K.K E + d - 1 := by simp [z,hm]
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨D,G,hD,hE,hG,hge,_⟩ := prescribe hx hx (Modification.identity X) ha E z
    (d • K.K) ∅ (fun P hp => by
      obtain rfl : P = E := Subtype.ext hp
      rw [Finsupp.smul_apply,nsmul_eq_mul,hz]
      linarith)
  have hg (P) : G P = D P := identityCoeff _ _ (hG P)
  let Ξ := (d : ℝ)⁻¹ • D - K.K
  have he (P) : d * Ξ P = D P - d * K.K P := by
    simp only [Ξ, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, mul_sub,
      mul_inv_cancel_left₀ hd0.ne']
  refine ⟨Ξ,fun P => ?_,fun P => ?_,?_,?_,?_⟩
  · obtain ⟨a,ha⟩ := integralOfCartier hD P
    obtain ⟨b,hb⟩ := frameIntegral K P
    exact ⟨(d : ℚ)⁻¹*a-b, by simp [Ξ,ha,hb,smul_eq_mul]⟩
  · have hh := hge P
    rw [hg,Finsupp.smul_apply,nsmul_eq_mul] at hh
    exact nonneg_of_mul_nonneg_right ((he P).symm ▸ sub_nonneg.mpr hh) hd0
  · apply lt_of_mul_lt_mul_left _ hd0.le
    rw [he,hE,hz]
    linarith
  · apply lt_of_mul_lt_mul_left _ hd0.le
    rw [he,hE,hz]
    linarith
  · suffices d • (K.K+Ξ) = D by rwa [this]
    ext P
    rw [Finsupp.smul_apply,nsmul_eq_mul,Finsupp.add_apply,mul_add,he]
    ring


theorem centrePositive {Y : Variety k} (a : Modification Y X) (E : Prime Y) :
    1 ≤ Order.coheight (a.f E.val) := by
  by_contra! h
  have hm := Order.coheight_eq_zero.mp (Order.lt_one_iff.mp h)
  obtain ⟨V,hv,hi⟩ := Resolution.iso_generic a
  have hv' : a.f E.val ∈ V :=
    (Scheme.le_iff_specializes.mp (hm (Scheme.le_iff_specializes.mpr
      (genericPoint_specializes _)))).mem_open V.isOpen hv
  let w : (a.f ⁻¹ᵁ V).toScheme := ⟨E.val,hv'⟩
  have he : Order.coheight E.val = Order.coheight (a.f E.val) := by
    calc
      _ = Order.coheight ((a.f ⁻¹ᵁ V).ι w) := rfl
      _ = Order.coheight w := coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ V).ι
      _ = Order.coheight ((a.f ∣_ V) w) := (coheight_eq_of_isOpenImmersion (a.f ∣_ V)).symm
      _ = Order.coheight (a.f w.val) := by
        rw [← morphismRestrict_base_coe a.f V w]
        exact (coheight_eq_of_isOpenImmersion V.ι).symm
  exact h.not_ge (E.property.symm.trans he).le

theorem sncBoundary [PerfectField k] {p : ℕ} (hp : p.Prime)
    (hx : IsNormal X.S) (K : Frame X n) (B T : Divisor X) (hc : ∀ x, SNCAt B x)
    (h : ∀ P, T P < 1) :
    ∃ (e : ℕ) (Θ : Divisor X), 0 < e ∧ 0 ≤ Θ ∧ RationalDiv Θ ∧ Θ.support ⊆ B.support ∧
      (∀ P, Θ P < 1) ∧ Cartier ((p^e-1) • (K.K+Θ)) ∧
      (∀ P ∈ B.support, T P < Θ P) ∧
      ∀ x : X.S, ∃ w, Local ((1 - ((p^e : ℕ) : ℝ)) • (K.K+Θ)) x w ∧
        Trace K (p^e) w 1 := by
  obtain ⟨e,he,hq,hlt⟩ := chooseTracePower hp (B.support.image T) (by
    intro t ht
    obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp ht
    exact h P)
  let d := p^e-1
  have hd : (1 : ℝ) < d := by exact_mod_cast hq
  have hd0 : 0 < (d : ℝ) := by linarith
  let u : ℝ := ((d:ℝ)-1)/d
  have hu : 0 < u := div_pos (by linarith) hd0
  have hu' : u < 1 := (div_lt_iff₀ hd0).mpr (by linarith)
  let Θ : Divisor X := ∑ P ∈ B.support, Finsupp.single P u
  have ht (P : Prime X) : Θ P = if P ∈ B.support then u else 0 := by
    simp [Θ,Finset.sum_apply', Finsupp.single_apply]
  have hs : Θ.support ⊆ B.support := by
    intro P hP
    exact of_not_not fun hn => Finsupp.mem_support_iff.mp hP (by rw [ht,ite_eq_right hn])
  have hle (P) : Θ P < 1 := by rw [ht]; split <;> first | exact hu' | exact zero_lt_one
  refine ⟨e,Θ,he,fun P => ?_,fun P => ?_,hs,hle,?_,fun P hP => ?_,
    fun x => sncSplitting hx K B Θ hs hle x (hc x) _ (pow_pos hp.pos e)⟩
  · change 0 ≤ Θ P
    rw [ht]; split <;> first | exact hu.le | exact le_rfl
  · by_cases hP : P ∈ B.support
    · exact ⟨((d:ℚ)-1)/d,by simp [ht,hP,u]⟩
    exact ⟨0,by simp [ht,hP]⟩
  · apply integralCartier hx (fun x => (hc x).1)
    intro P
    obtain ⟨m,hm⟩ := frameIntegral K P
    change ∃ z : ℤ, (d • (K.K+Θ)) P = (z : ℝ)
    rw [Finsupp.smul_apply,nsmul_eq_mul,Finsupp.add_apply,hm,ht]
    split
    · refine ⟨(d:ℤ)*m+d-1,?_⟩
      push_cast
      unfold u
      field_simp
      ring
    exact ⟨d*m,by simp⟩
  · rw [ht,ite_eq_left hP]
    exact (lt_div_iff₀ hd0).mpr (by
      rw [mul_comm]
      exact hlt _ (Finset.mem_image_of_mem T hP))


theorem finitePullSupports (hx : IsNormal X.S) {Y : Variety k} (a : Modification Y X)
    {r : ℕ} (H : Fin r → Divisor X) (hH : ∀ j, Cartier (H j)) :
    ∃ s : Finset (Prime Y), ∀ (u : Fin r → ℝ) (P : Prime Y) (d : ℝ),
      PullbackCoeff a (∑ i, u i • H i) P d → d ≠ 0 → P ∈ s := by
  choose G hG _ using fun i => (hH i).pull hx a
  refine ⟨Finset.univ.biUnion (fun i => (G i).support),fun u P d hd hne => ?_⟩
  by_contra hn
  have hz (s : Finset (Fin r)) : PullbackCoeff a (∑ i ∈ s, u i • H i) P 0 := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact coeffZero a P
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hi0 : G i P = 0 := Finsupp.notMem_support_iff.mp
        (fun h => hn (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩))
      simpa only [hi0,mul_zero,add_zero] using coeffAdd (coeffSmul (hG i P) (u i)) ih
  exact hne (hd.unique (hz _) hx)

theorem realOfQCartier {D : Divisor X} (h : QCartier D) : RCartier D := by
  obtain ⟨n, hn, hc⟩ := h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr := Session1.realSmul (Session1.realCartier hc) (n : ℝ)⁻¹
  rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn', one_smul] at hr

theorem transferReal {A : Setup k n} {M : Envelope A} {D : Divisor A.X} {c : ℚ}
    {G : Divisor M.T} (h : M.transfer D c G) : RCartier G := by
  obtain ⟨m,b,s,hm,_,_,hf⟩ := h
  have hq : QCartier (G - (c:ℝ) • M.H) :=
    ⟨m,hm,fun _ => ⟨⊤,_,trivial,hf.1,fun P _ => hf.2 P⟩⟩
  simpa only [sub_add_cancel] using Session1.realAdd (realOfQCartier hq)
    (Session1.realSmul (Session1.ampleReal M.ample) (c : ℝ))

end BCHM.Comparison
end
