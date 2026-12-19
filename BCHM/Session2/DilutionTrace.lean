module
public import BCHM.Session2.DilutionCoordinates
public import BCHM.Session2.TracePowers
public import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Valuative bound for the rational Cartier operator. If the input vanishes
too much, expansion in a local differential frame makes every coefficient
divisible by a uniformizer after dividing by the prescribed output. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Dilution
open Comparison
variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p] [Fact p.Prime]
  {X W : Variety k}
attribute [local instance] Variety.scalars

private theorem mapLocalValue {R S : Type u} [CommRing R] [Field S]
    (h : R →+* S) (t : Fin n → R) (q : ℕ) (c : (Fin n → Fin q) → R) (a : S) :
    a^q * h (localValue t q c) =
      Frobenius.evaluate (fun i => h (t i)) q (fun i => a * h (c i)) := by
  simp only [localValue,Frobenius.evaluate,map_sum,map_mul,map_prod,map_pow,Finset.mul_sum,
    mul_pow,mul_assoc]

private theorem orderEstimate (E : Prime X)
    (f g a π : X.F) (hf : f ≠ 0) (hg : g ≠ 0) (ha : a ≠ 0) (hπ : π ≠ 0)
    (hπ' : ord E π = 1) {q : ℕ}
    (h : ((q-1 : ℕ) : ℝ) * (1 + (ord E a : ℝ)) + q * (ord E g : ℝ) < (ord E f : ℝ))
    (hq : 0 < q) : 0 ≤ ord E ((a*f) / (a*g*π)^q) := by
  have h' : ((q-1 : ℕ) : ℤ) * (1 + ord E a) + (q : ℤ) * ord E g < ord E f := by
    exact_mod_cast h
  rw [Int.natCast_sub hq, Nat.cast_one] at h'
  unfold ord at h' hπ' ⊢
  rw [Scheme.ord_div _ (mul_ne_zero ha hf) (pow_ne_zero _ (mul_ne_zero (mul_ne_zero ha hg) hπ)),
    Scheme.ord_mul ha hf, Scheme.ord_pow, Scheme.ord_mul (mul_ne_zero ha hg) hπ,
    Scheme.ord_mul ha hg,hπ']
  linarith only [Int.add_one_le_of_lt h']

private theorem frameTraceOrder (hx : IsNormal X.S) (K : Frame X n) (E : Prime X)
    (e : ℕ) {f g : X.F} (hf : f ≠ 0) (hg : g ≠ 0) (h : Trace K (p^e) f g)
    (s : Fin n → X.S.presheaf.stalk E.val)
    (hs : letI := X.stalkScalars E.val
          Submodule.span (X.S.presheaf.stalk E.val)
            (Set.range fun i => D k (X.S.presheaf.stalk E.val) (s i)) = ⊤)
    (a : X.F) (ha : a ≠ 0)
    (ha' : K.ω = a • wedge X (fun i => Graphs.germ X E.val (s i))) :
    (ord E f : ℝ) ≤ ((p^e-1 : ℕ) : ℝ) * (1 + (ord E a : ℝ)) + (p^e : ℕ) * (ord E g : ℝ) := by
  let R := X.S.presheaf.stalk E.val
  let ι : R →+* X.F := algebraMap R X.S.functionField
  let := X.stalkScalars E.val
  have := X.stalk_essFinite E.val
  have hp := (Fact.out : p.Prime)
  have : CharP R p := CharP.of_ringHom_of_ne_zero (algebraMap k R) p hp.ne_zero
  have : CharP X.F p := CharP.of_ringHom_of_ne_zero (algebraMap k X.F) p hp.ne_zero
  have : IsDiscreteValuationRing R := primeStalkDVR hx E
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.exists_irreducible R
  let π := ι u
  have hπ : π ≠ 0 := Scheme.algebraMap_functionField_ne_zero hu.ne_zero
  have hπ' : ord E π = 1 := Scheme.ord_algebraMap_irreducible hu
  have hq := pow_pos hp.pos e
  by_contra! hh
  have hreg := orderEstimate E f g a π hf hg ha hπ hπ' hh hq
  obtain ⟨z,hz⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr hreg
  obtain ⟨c,hc⟩ := localExpansion s hs (p := p) e z
  let B := a*g*π
  have hB : B ≠ 0 := mul_ne_zero (mul_ne_zero ha hg) hπ
  let j : Fin (p^e) := ⟨p^e-1, by omega⟩
  let J := fun _ : Fin n => j
  have hv : Trace K (p^e) f ((B * ι (c J))/a) := by
    refine ⟨_,a,fun i => B * ι (c i), j,Nat.sub_add_cancel hq,ha',?_,mul_div_cancel₀ _ ha⟩
    change a * f = Frobenius.evaluate (fun i => ι (s i)) (p^e) _
    rw [← mapLocalValue, hc]
    change ι z = a*f/B^(p^e) at hz
    rw [hz,mul_div_cancel₀ _ (pow_ne_zero _ hB)]
  have he := Frobenius.traceUniquePower K e h hv
  have he' : a * g = B * ι (c J) := by
    simpa only [mul_div_cancel₀ _ ha] using congrArg (a * ·) he
  unfold B at he'
  rw [mul_assoc (a * g)] at he'
  have hu' : (1:R) = u * c J := by
    apply IsFractionRing.injective R X.S.functionField
    rw [map_one,map_mul]
    exact mul_left_cancel₀ (mul_ne_zero ha hg) (by rw [mul_one];exact he')
  exact hu.not_isUnit (isUnit_of_dvd_one ⟨_,hu'⟩)

theorem traceOrder (hx : IsNormal X.S) (K : Frame X n) (E : Prime X)
    (e : ℕ) {f g : X.F} (hf : f ≠ 0) (hg : g ≠ 0) (h : Trace K (p^e) f g) :
    (ord E f : ℝ) ≤ ((p^e-1 : ℕ) : ℝ) * (1 + K.K E) + (p^e : ℕ) * (ord E g : ℝ) := by
  let R := X.S.presheaf.stalk E.val
  have : IsDiscreteValuationRing R := primeStalkDVR hx E
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hu' : Ideal.span (Set.range fun _ : Fin 1 => u) = IsLocalRing.maximalIdeal R := by
    rw [Set.range_const, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hu]
  have hd : ringKrullDim R = ((1 : ℕ) : WithBot ℕ∞) := by
    simpa using IsDiscreteValuationRing.ringKrullDim_eq_one R
  obtain ⟨s,_,_,hs⟩ := X.parameters E.val K.dim _ hd hu'
  let := X.stalkScalars E.val
  have : IsScalarTower k R X.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top E.val) _).symm
  let t := fun i => Graphs.germ X E.val (s i)
  have ht : wedge X t ≠ 0 := generator_nonzero (K := X.F) s hs (X.topLine n K.dim)
  obtain ⟨b,hb⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n K.dim) K.nz (wedge X t)
  have hb0 : b ≠ 0 := fun hz => ht (by rw [← hb,hz,zero_smul])
  obtain ⟨m,hm,hmin⟩ := K.coeff E
  have h' := parameter_frame_order hx E.val s hs K.ω K.nz hb0 hb.symm E (specializes_refl _)
  have heq : K.K E = (ord E b⁻¹ : ℝ) := by
    rw [hm,ord,Scheme.ord_inv]
    exact congrArg (Int.cast : ℤ → ℝ) (neg_eq_iff_eq_neg.mp (hmin.unique h'))
  rw [heq]
  exact frameTraceOrder hx K E e hf hg h s hs _ (inv_ne_zero hb0)
    (by change K.ω = b⁻¹ • wedge X t; rw [← hb,inv_smul_smul₀ hb0])

private theorem unitTopOrder {R : Type u} [CommRing R] (ι : R →+* X.F)
    (hx : IsNormal X.S) (K : Frame X n) (E : Prime X) (e : ℕ) {d : X.F}
    (hd : d ≠ 0) (s : Fin n → R) (hs : wedge X (fun i => ι (s i)) = d • K.ω)
    (z : R) (c : (Fin n → Fin (p^e)) → R) (j : Fin (p^e))
    (hj : j.val + 1 = p^e) (hz : z = localValue s (p^e) c)
    (hc : c (fun _ => j) = 1) :
    ι z ≠ 0 ∧ (ord E (ι z) : ℝ) ≤ ((p^e-1 : ℕ) : ℝ) * (1 + K.K E + (ord E d : ℝ)) := by
  have hf : K.ω = d⁻¹ • wedge X (fun i => ι (s i)) := by rw [hs,inv_smul_smul₀ hd]
  have hg : ι z = Frobenius.evaluate (fun i => ι (s i)) (p^e) (fun i => ι (c i)) := by
    simp only [hz,localValue,Frobenius.evaluate,map_sum,map_mul,map_prod,map_pow]
  have h : Trace K (p^e) (d * ι z) d := by
    refine ⟨_,d⁻¹,fun i => ι (c i),j,hj,hf,?_,?_⟩
    · rw [inv_mul_cancel_left₀ hd]
      exact hg
    · simp only [inv_mul_cancel₀ hd,hc,map_one]
  have hq := pow_pos (Fact.out : p.Prime).pos e
  have hn : ι z ≠ 0 := by
    have : CharP X.F p := CharP.of_ringHom_of_ne_zero (algebraMap k X.F) p
      (Fact.out : p.Prime).ne_zero
    intro he
    rw [he,mul_zero] at h
    apply hd
    exact Frobenius.traceUniquePower K e h
      ⟨_,_,fun _ => 0,j,hj,hf,by simp [zero_pow hq.ne'],mul_zero _⟩
  have hb := traceOrder hx K E e (mul_ne_zero hd hn) hd h
  rw [ord,Scheme.ord_mul hd hn, Int.cast_add,Nat.cast_sub hq,Nat.cast_one] at hb
  rw [Nat.cast_sub hq,Nat.cast_one]
  unfold ord at hb ⊢
  exact ⟨hn,by linarith⟩

private theorem liftedOrder (hx : IsNormal X.S) (hw : IsNormal W.S)
    (a : Modification W X) (E : Prime W)
    (K R : Divisor X) (hk : IsCanonical K) (δ r : ℝ)
    (hd : LogDiscrepancy a K R E δ) (hr : PullbackCoeff a R E r)
    (x : X.S) (hspec : a.f E.val ⤳ x) {m : ℕ} (u : Fin m → X.S.presheaf.stalk x)
    (hm : ringKrullDim (X.S.presheaf.stalk x) = m)
    (hu : Ideal.span (Set.range u) = IsLocalRing.maximalIdeal _) (e : ℕ)
    (z : X.S.presheaf.stalk x) (hz : z ∉ Ideal.span (Set.range fun i => u i ^ (p^e))) :
    (ord E (a.pull (Graphs.germ X x z)) : ℝ) ≤ ((p^e-1 : ℕ) : ℝ) * (δ+r) := by
  obtain ⟨L,hL,hpush,hcoeff⟩ := hd
  have hcan := canonicalLift a hx hw K hk
  obtain ⟨n,hn,ω,hω,hmin⟩ := hk
  obtain ⟨hn',ν,hν,hform,hcomp⟩ := a.liftFrame hx hw hn ω hω
  obtain ⟨A,hA⟩ := canonicalFromFrame hw hn' ν hν
  have hA' : PushesTo a A K := by
    intro P F he
    obtain ⟨m,hm,hs⟩ := hA F
    obtain ⟨b,hb,hb'⟩ := hmin P
    rw [hcomp F P he] at hs
    rw [hm,hb,neg_inj.mp (hs.unique hb')]
  have hAL := hcan.unique ⟨⟨n,hn',ν,hν,hA⟩,hA'⟩ ⟨hL,hpush⟩
  subst A
  let G : Frame W n := ⟨hn',ν,hν,L,hA⟩
  let B := X.S.presheaf.stalk x
  let := X.stalkScalars x
  have := X.stalk_essFinite x
  have : CharP B p := CharP.of_ringHom_of_ne_zero (algebraMap k B) p
    (Fact.out : p.Prime).ne_zero
  have : IsScalarTower k B X.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _).symm
  obtain ⟨s,_,_,hs⟩ := X.parameters x hn u hm hu
  let g := fun i => Graphs.germ X x (s i)
  have hg : wedge X g ≠ 0 := generator_nonzero (K := X.F) s hs (X.topLine n hn)
  obtain ⟨f,hf⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn) hω (wedge X g)
  have hf0 : f ≠ 0 := fun hz => hg (by rw [← hf,hz,zero_smul])
  obtain ⟨V,hv,heq⟩ := canonicalParameterEquation hx x s hs ω hω hmin hf0 hf.symm
  have he := (heq.pullCoeff a E (hspec.mem_open V.isOpen hv)).add_smul hr 1
  rw [one_smul,one_mul,map_inv₀,ord,Scheme.ord_inv,Int.cast_neg] at he
  have he' := hcoeff.unique he hx
  have hδ : δ+r = 1 + G.K E + (ord E (a.pull f) : ℝ) := by
    change δ+r = 1 + L E + _
    unfold ord
    linarith only [he']
  obtain ⟨w,c,j,hj,hwz,hc⟩ := topCoefficient s hs e u hu z hz
  let ι := a.pull.toRingHom.comp (algebraMap B X.S.functionField)
  obtain ⟨h0,hb⟩ := unitTopOrder ι hw G E e ((map_ne_zero_iff _ a.pull.injective).mpr hf0)
    s (hform g f hf.symm) _ c j hj hwz hc
  rw [map_mul] at h0 hb
  rw [hδ]
  rw [ord,Scheme.ord_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0),
    Int.cast_add] at hb
  exact (le_add_of_nonneg_left (a.pull_germ_nonneg E hspec w)).trans hb

theorem boundaryProduct (R : Divisor X) (hR : ∀ P, R P = 0 ∨ R P = 1)
    (x : X.S) {m : ℕ} (t : Fin m → X.S.presheaf.stalk x)
    (j : Session3.Through R x → Fin m) (hj : Function.Injective j)
    (he : ∀ P, LocalEquation P.val.divisor x (Graphs.germ X x (t (j P)))) :
    ∃ S : Finset (Fin m), (∀ i ∈ S, ∃ P : Prime X, R P = 1 ∧ x ∈ P.locus ∧
      LocalEquation P.divisor x (Graphs.germ X x (t i))) ∧
      LocalEquation R x (Graphs.germ X x (∏ i ∈ S, t i)) := by
  letI : Fintype (Session3.Through R x) :=
    (R.support.finite_toSet.subset
      (show {P : Prime X | R P ≠ 0 ∧ x ∈ P.locus} ⊆ (R.support : Set (Prime X)) from
        fun P hP => Finsupp.mem_support_iff.mpr hP.1)).fintype
  have h1 (P : Session3.Through R x) := (hR P.val).resolve_left P.property.1
  have hne (P : Session3.Through R x) : Graphs.germ X x (t (j P)) ≠ 0 := by
    obtain ⟨_,_,hf,_⟩ := he P
    exact hf
  refine ⟨Finset.univ.image j,?_,?_⟩
  · intro i hi
    obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨P.val,h1 P,P.property.2,he P⟩
  rw [Finset.prod_image hj.injOn, Graphs.germ, map_prod]
  apply equation_of_generization _ _ (Finset.prod_ne_zero_iff.mpr (fun P _ => hne P))
  intro Q hQ
  rw [ord,Scheme.ord_prod _ _ _ (fun P _ => hne P),Int.cast_sum]
  have hterm (P : Session3.Through R x) : (ord Q (Graphs.germ X x (t (j P))) : ℝ) =
      P.val.divisor Q := by
    obtain ⟨V,hv,_,he⟩ := he P
    exact (he Q (hQ.mem_open V.isOpen hv)).symm
  change R Q = ∑ P : Session3.Through R x, (ord Q (Graphs.germ X x (t (j P))) : ℝ)
  simp only [hterm]
  by_cases h0 : R Q = 0
  · rw [h0]
    exact (Finset.sum_eq_zero fun P _ => by
      have hn : P.val ≠ Q := fun h => P.property.1 (h.symm ▸ h0)
      simp [Prime.divisor,hn]).symm
  let q : Session3.Through R x := ⟨Q,h0,specializes_iff_mem_closure.mp hQ⟩
  rw [Finset.sum_eq_single q]
  · simp [q,Prime.divisor,(hR Q).resolve_left h0]
  · intro P _ hp
    have hn : P.val ≠ Q := fun h => hp (Subtype.ext h)
    simp [Prime.divisor,hn]
  · simp

theorem monomialOrder (hx : IsNormal X.S) (hw : IsNormal W.S)
    (a : Modification W X) (E : Prime W)
    (K R D : Divisor X) (hk : IsCanonical K) (δ v : ℝ)
    (hd : LogDiscrepancy a K R E δ) (hv : PullbackCoeff a D E v)
    (x : X.S) (hspec : a.f E.val ⤳ x) {m : ℕ} (u : Fin m → X.S.presheaf.stalk x)
    (hm : ringKrullDim (X.S.presheaf.stalk x) = m)
    (hu : Ideal.span (Set.range u) = IsLocalRing.maximalIdeal _) (e b : ℕ)
    (y z : X.S.presheaf.stalk x)
    (hy : LocalEquation R x (Graphs.germ X x y)) (hz : LocalEquation D x (Graphs.germ X x z))
    (h : y^(p^e-1) * z^b ∉ Ideal.span (Set.range fun i => u i ^ (p^e))) :
    (b:ℝ) * v ≤ ((p^e-1 : ℕ) : ℝ) * δ := by
  obtain ⟨V,hV,hyeq⟩ := hy
  obtain ⟨U,hU,hzeq⟩ := hz
  have hy' := hyeq.pullCoeff a E (hspec.mem_open V.isOpen hV)
  have hz' := hzeq.pullCoeff a E (hspec.mem_open U.isOpen hU)
  have hl := liftedOrder hx hw a E K R hk δ _ hd hy' x hspec u hm hu e _ h
  have h0 := (map_ne_zero_iff _ a.pull.injective).mpr hyeq.1
  have h1 := (map_ne_zero_iff _ a.pull.injective).mpr hzeq.1
  rw [hv.unique hz' hx]
  unfold Graphs.germ at hl h0 h1 ⊢
  rw [map_mul,map_pow,map_pow,map_mul,map_pow,map_pow,ord,
    Scheme.ord_mul (pow_ne_zero _ h0) (pow_ne_zero _ h1), Scheme.ord_pow,Scheme.ord_pow,
    Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hl
  unfold ord at hl ⊢
  linarith only [hl]

end BCHM.Dilution
end
