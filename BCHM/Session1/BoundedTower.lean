module

public import BCHM.Session1.BoundedSelection
import BCHM.Session1.BoundedDegree
import BCHM.Session1.BoundedHilbert
import BCHM.Session1.BoundedLoss
import BCHM.Session1.JetLength
import BCHM.Session2.DilutionRegular
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dimension loss from subtracting a divisor

If z/w has sufficiently high order along an effective divisor E, its powers
shift the sections of A into successive layers of the E-adic filtration.
No assumptions on those powers away from the support of E are needed.
-/
@[expose] public noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory Stacks.HProjective Submodule Module
universe u
namespace BCHM.Bounded.Assembly
open Invariant
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {A E : Divisor X}
  {t n N : ℕ} {z w : X.F}

lemma member (hx : IsNormal X.S) (x : X.F) (h : x ∈ span k (complete A 1))
    (hn : x ≠ 0) (P : Prime X) : 0 ≤ (ord P x : ℝ) + A P := by
  simpa using (unroundedSectionTest _ _ _ _ hn).mp
    (Session1.section_span_mem hx A _ h) P trivial

lemma series_power (S : Series k X.F) (hz : z ∈ S.V n) (i : ℕ) :
    z^i ∈ S.V (n*i) := by
  induction i with
  | zero => rw [pow_zero,mul_zero];exact S.one
  | succ i ih => rw [pow_succ,Nat.mul_succ];exact S.mul _ _ _ ih _ hz

set_option maxHeartbeats 650000 in
lemma tower_rank (hx : IsNormal X.S)
    (ha : Module.Finite k (span k (complete A 1)))
    (hab : Module.Finite k (span k (complete (A-E) 1))) (he : 0 ≤ E)
    (S : Series k X.F) (ht : ∀ x ∈ complete A 1, x ∈ S.V t)
    (hz : z ∈ S.V n) (hz' : z ≠ 0) (hw : w ∈ S.V n) (hw' : w ≠ 0)
    (hord : ∀ P : Prime X, E P ≠ 0 → E P ≤ (ord P (z/w) : ℝ))
    (l : ℕ) (hl : t+n*l ≤ N) (hN : Module.Finite k (S.V N)) :
    l*hZero A ≤ finrank k (S.V N) + l*hZero (A-E) := by
  let U := span k (complete A 1)
  let B := span k (complete (A-E) 1)
  let T := GrowthBound.shift k (z/w) (div_ne_zero hz' hw')
  have hs : U ≤ S.V t := span_le.mpr ht
  have add (P : Prime X) (x y : X.F) (h : x+y ≠ 0)
      (h₁ : x ≠ 0 → 0 ≤ (ord P x : ℝ) + A P)
      (h₂ : y ≠ 0 → 0 ≤ (ord P y : ℝ) + A P) :
      0 ≤ (ord P (x+y) : ℝ) + A P := by
    by_cases ha : x = 0
    · rw [ha,zero_add] at h ⊢;exact h₂ h
    by_cases hb : y = 0
    · rw [hb,add_zero] at h ⊢;exact h₁ h
    have := primeStalkDVR hx P
    have hmin : min (ord P x : ℝ) (ord P y : ℝ) ≤ ord P (x+y) := by
      exact_mod_cast Scheme.ord_add (x := P.val) h
    rcases min_choice (ord P x:ℝ) (ord P y:ℝ) with h'|h'
    · rw [h'] at hmin
      exact (h₁ ha).trans (add_le_add_left hmin _)
    rw [h'] at hmin
    exact (h₂ hb).trans (add_le_add_left hmin _)

  have layers (i : ℕ) : ∃ V : Submodule k X.F, Module.Finite k V ∧
      i * finrank k U ≤ finrank k V + i * finrank k B ∧
      (∀ x ∈ V, w^i*x ∈ S.V (t+n*i)) ∧
      (∀ x ∈ V, x ≠ 0 → ∀ P : Prime X, E P ≠ 0 → 0 ≤ (ord P x : ℝ) + A P) := by
    induction i with
    | zero =>
      exact ⟨⊥,inferInstance,by simp,fun x hx => by simp [(Submodule.mem_bot k).mp hx],
        fun x hx hn => (hn ((Submodule.mem_bot k).mp hx)).elim⟩
    | succ i ih =>
      obtain ⟨V,hV,hf,hmem,hord'⟩ := ih
      let L := V.map T.toLinearMap
      have hL (x) (hx' : x ∈ L) (hn : x ≠ 0) (P : Prime X) (hP : E P ≠ 0) :
          E P ≤ (ord P x : ℝ) + A P := by
        obtain ⟨y,hy,rfl⟩ := hx'
        change (z/w)*y ≠ 0 at hn
        have hy' := (mul_ne_zero_iff.mp hn).2
        change E P ≤ (ord P ((z/w)*y) : ℝ) + A P
        rw [ord,Scheme.ord_mul (div_ne_zero hz' hw') hy',Int.cast_add,add_assoc]
        exact (hord P hP).trans (le_add_of_nonneg_right (hord' y hy hy' P hP))
      have hin : U ⊓ L ≤ B := by
        rintro x ⟨hu,hl⟩
        apply subset_span
        by_cases hn : x = 0
        · exact Or.inl hn
        apply (unroundedSectionTest _ _ _ _ hn).mpr
        intro P _
        rw [Finsupp.sub_apply,Nat.cast_one,one_mul,← add_sub_assoc,sub_nonneg]
        by_cases hp : E P = 0
        · rw [hp];exact member hx x hu hn P
        exact hL x hl hn P hp
      have : Module.Finite k L := by unfold L;infer_instance
      refine ⟨U ⊔ L,inferInstance,?_,?_,?_⟩
      · have hi := Submodule.finrank_mono hin
        have hh := Submodule.finrank_sup_add_finrank_inf_eq U L
        have h' : finrank k L = finrank k V := T.finrank_map_eq V
        rw [Nat.succ_mul,Nat.succ_mul]
        omega
      · intro x hx'
        obtain ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx'
        rw [mul_add _ a]
        apply add_mem
        · rw [add_comm]
          exact S.mul _ _ _ (series_power S hw _) _ (hs ha)
        change w^(i+1)*(z/w*b) ∈ _
        rw [show w^(i+1)*(z/w*b) = w^i*b*z by rw [pow_succ];field_simp,
          Nat.mul_succ,← add_assoc]
        exact S.mul _ _ _ (hmem b hb) _ hz
      · intro x hx' hn P hP
        obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx'
        exact add P a b hn (fun hn => member hx a ha hn P)
          (fun hn => (he P).trans (hL b hb hn P hP))
  obtain ⟨V,hV,hf,hmem,_⟩ := layers l
  let T' := GrowthBound.shift k (w^l) (pow_ne_zero _ hw')
  have h : V.map T'.toLinearMap ≤ S.V N := by
    rintro _ ⟨x,hx,rfl⟩
    exact S.mono hl (hmem x hx)
  have h' := Submodule.finrank_mono h
  rw [T'.finrank_map_eq] at h'
  exact hf.trans (Nat.add_le_add_right h' _)

end BCHM.Bounded.Assembly
end

/-! # Uniform mixed degree bound without a common graph -/
@[expose] public noncomputable section
open scoped Classical Topology Pointwise
open AlgebraicGeometry CategoryTheory Filter Stacks.HProjective Submodule Module
universe u
namespace BCHM.Bounded.Assembly
open Invariant
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {H E : Divisor X}
  {n c m D f : ℕ} {z w : X.F} {s : Fin m → X.F}

lemma grow_along {g : ℕ → ℕ} {L M : ℕ} {v : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hg : Growth g f ((L:ℝ)^f*v)) :
    Tendsto (fun i => (f.factorial : ℝ)*g (i*M)/((i*L : ℕ):ℝ)^f)
      atTop (𝓝 ((M:ℝ)^f*v)) := by
  have h := Loss.growth_scale hg M hM
  have a := (show Tendsto _ atTop _ from h).div_const ((L:ℝ)^f)
  rw [show (M:ℝ)^f*((L:ℝ)^f*v)/(L:ℝ)^f = (M:ℝ)^f*v by field_simp] at a
  apply a.congr
  intro i
  rw [div_div,Nat.cast_mul,mul_pow]

lemma block_sections (hx : IsNormal X.S) (S : Series k X.F)
    (hh : Embedding H s) (hs : ∀ i, s i ∈ S.V c) :
    ∀ᶠ i in atTop, ∀ x ∈ complete (i • H) 1, x ∈ S.V (i*c) := by
  filter_upwards [Moving.eventually_products hx hh] with i hi
  rw [GrowthBound.nsmul_complete]
  apply Set.Subset.trans hi
  change span k (Set.range s ^ i) ≤ S.V (i*c)
  apply span_le.mpr
  clear hi
  induction i with
  | zero =>
    rw [pow_zero,zero_mul]
    rintro x hx
    rw [show x = 1 from hx]
    exact S.one
  | succ i ih =>
    rw [pow_succ,Nat.succ_mul]
    rintro _ ⟨x,hx,_,⟨i,rfl⟩,rfl⟩
    exact S.mul _ _ _ (ih hx) _ (hs i)

private lemma compare_factor {l u v h : ℕ} {a b : ℝ}
    (h0 : 0 ≤ a) (h1 : 0 ≤ b) (hr : l*u ≤ h + l*v) :
    l*(a*u/b) ≤ a*h/b + l*(a*v/b) := by
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ h1
  have he : (l:ℝ)*u ≤ h + l*v := by exact_mod_cast hr
  linarith only [mul_le_mul_of_nonneg_left he h0]

set_option maxHeartbeats 800000 in
theorem tower_diagonal (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (f+1)) (hh : Embedding H s)
    (S : Series k X.F) (hs : ∀ i, s i ∈ S.V c) (hb : GradedBound S.V (f+1) D)
    (he : 0 ≤ E) (hz : z ∈ S.V n) (hz' : z ≠ 0) (hw : w ∈ S.V n) (hw' : w ≠ 0)
    (hord : ∀ P : Prime X, E P ≠ 0 → E P ≤ (ord P (z/w) : ℝ))
    (M l : ℕ) (hM : 0 < M) (hl : n*l ≤ 2*M)
    (ha : CanEmbed (complete (M • H + -E) 1) (M • H + -E)) :
    (l:ℝ) * ((M:ℝ)^(f+1)*I.value (fun _ => H) - I.value (fun _ => M • H + -E)) ≤
        ((M:ℝ)*(c+2))^(f+1)*D := by
  obtain ⟨L,v,g,hL,hv,hg,h⟩ := hb
  let R := M*(c+2)
  have hR : 0 < R := by unfold R; positivity
  have h₀ : Tendsto (fun i : ℕ => i*L) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right i hL) tendsto_id
  have h₁ : Tendsto (fun i : ℕ => i*L*M) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right (i*L) hM) h₀
  obtain ⟨_,_,hJ,_⟩ := ha
  have hu := (show Tendsto _ atTop _ from Loss.growth_scale
    (show Growth (fun j => hZero (j • H)) (f+1) _ from
      I.normalized H hh.1 (GrowthBound.ample hp hh)) M hM).comp h₀
  have hv' := (I.normalized _ hJ.1 (GrowthBound.ample hp hJ)).comp h₀
  have hgg := grow_along hL hR hg
  have hh' : (l:ℝ) * ((M:ℝ)^(f+1)*I.value (fun _ => H) - I.value (fun _ => M • H + -E)) ≤
      (R:ℝ)^(f+1)*v := by
    rw [mul_sub,sub_le_iff_le_add]
    apply le_of_tendsto_of_tendsto (hu.const_mul (l:ℝ)) (hgg.add (hv'.const_mul (l:ℝ)))
    filter_upwards [h₁.eventually (block_sections hx S hh hs)] with i hi
    let j := i*L
    have ho (P : Prime X) (hP : (j • E) P ≠ 0) : (j • E) P ≤ (ord P (z^j/w^j) : ℝ) := by
      have hE : E P ≠ 0 := fun he => hP (by simp [he])
      rw [← div_pow,ord,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast,Finsupp.smul_apply,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hord _ hE) (Nat.cast_nonneg _)
    have hdep : j*M*c + n*j*l ≤ i*R*L := by
      calc
        _ = j*(M*c+n*l) := by ring
        _ ≤ j*(M*c+2*M) := Nat.mul_le_mul_left j (Nat.add_le_add_left hl _)
        _ = _ := by unfold j R;ring
    have ht := tower_rank hx (GrowthBound.finite_all hx hp hh _) (GrowthBound.finite_all hx hp hh _)
      (nsmul_nonneg he j) S hi (series_power S hz j) (pow_ne_zero _ hz')
      (series_power S hw j) (pow_ne_zero _ hw') ho l hdep (h _).1
    have heq : (j*M) • H - j • E = j • (M • H + -E) := by
      rw [smul_add,smul_neg,← mul_smul,sub_eq_add_neg]
    rw [heq] at ht
    exact compare_factor (Nat.cast_nonneg _) (by positivity)
      (ht.trans (Nat.add_le_add_right (h _).2 _))
  refine hh'.trans ?_
  simp only [R,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

private lemma factor_bound {n M f : ℕ} (hn : n ≤ M) (hM : 0 < M) (x b : ℝ)
    (hb : 0 ≤ b) (h : ∀ l : ℕ, n*l ≤ 2*M → (l:ℝ) * x ≤ M^(f+1)*b) :
    x ≤ (n:ℝ) * b * M^f := by
  by_cases hx : x ≤ 0
  · exact hx.trans (by positivity)
  have hx' := lt_of_not_ge hx
  by_cases hn' : n = 0
  · obtain ⟨l,hl⟩ := exists_nat_gt ((M:ℝ)^(f+1)*b/x)
    exact ((h l (by simp [hn'])).not_gt ((div_lt_iff₀ hx').mp hl)).elim
  let l := M/n+1
  have hl : n*l ≤ 2*M := by
    have := Nat.mul_div_le M n
    unfold l
    rw [Nat.mul_succ]
    omega
  have hl' : (M:ℝ) ≤ n*l := by
    exact_mod_cast (Nat.lt_mul_div_succ M (Nat.pos_of_ne_zero hn')).le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (M:ℝ))
  exact (mul_le_mul_of_nonneg_right hl' hx'.le).trans (by
    rw [mul_assoc]
    have h' := mul_le_mul_of_nonneg_left (h l hl) (Nat.cast_nonneg n)
    rw [pow_succ] at h'
    linarith only [h'])

theorem tower_degree (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hr : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x))
    (I : IntersectionForm X (f+1)) (hh : Embedding H s)
    (S : Series k X.F) (hs : ∀ i, s i ∈ S.V c) (hb : GradedBound S.V (f+1) D)
    (he : 0 ≤ E) (hE : Cartier E)
    (hz : z ∈ S.V n) (hz' : z ≠ 0) (hw : w ∈ S.V n) (hw' : w ≠ 0)
    (hord : ∀ P : Prime X, E P ≠ 0 → E P ≤ (ord P (z/w) : ℝ)) :
    I.value (Fin.cons E (fun _ => H)) ≤ (n:ℝ) * ((c+2)^(f+1)*D) := by
  obtain ⟨d,_,hd⟩ := Cost.monotone_degree hx hp hr I H
    ⟨_,_,hh,by rintro _ ⟨i,rfl⟩;exact (hh.2.1 i).2⟩
  rw [← hd,← neg_le_neg_iff,← map_neg,hd]
  apply GrowthBound.mixed_lower I (Dilution.realCartierOnRegular hx hr)
  filter_upwards [eventually_ge_atTop n,eventually_gt_atTop 0,
    GrowthBound.eventuallyEmbedded hx hh (Session1.cartier_neg hE)] with M hn hm ha
  have h := factor_bound (f := f) hn hm
    ((M:ℝ)^(f+1)*I.value (fun _ => H)-I.value (fun _ => M • H + -E))
    (((c:ℝ)+2)^(f+1)*D) (by positivity) (fun l hl => by
      rw [← mul_assoc,← mul_pow]
      exact tower_diagonal hx hp I hh S hs hb he hz hz' hw hw' hord M l hm hl ha)
  have hn' : 0 ≤ (f:ℝ)*n*((c+2)^(f+1)*D)*M^f := by positivity
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [h,hn']

end BCHM.Bounded.Assembly
end
