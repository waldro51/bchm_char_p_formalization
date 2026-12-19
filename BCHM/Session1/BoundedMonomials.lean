module

public import BCHM.Types.Bounded
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Monomial ideals in a regular system of parameters. -/

@[expose] public section
noncomputable section
open IsLocalRing
open scoped Classical
universe u
namespace BCHM.Bounded.Parameters
variable {A : Type u} [CommRing A] {b : ℕ}

def wt (d a : Fin b → ℕ) : ℕ := ∑ i, d i * a i

def heavier (w : Fin b → A) (d : Fin b → ℕ) (n : ℕ) : Ideal A :=
  Ideal.span {x | ∃ a, n ≤ wt d a ∧ x = monomial w a}

private theorem testPrime [IsRegularLocalRing A] (w : Fin b → A)
    (hw : Ideal.span (Set.range w) = maximalIdeal A) (hdim : ringKrullDim A = b)
    (d : Fin b → ℕ) (hd : ∀ i, 0 < d i) (i : Fin b) :
    ∃ P : Ideal A, P.IsPrime ∧ w i ∉ P ∧
      ∀ j, w j ^ d i - w i ^ d j ∈ P := by
  let S := (Finset.univ.erase i).image fun j => w j ^ d i - w i ^ d j
  have h (j) : w j ∈ maximalIdeal A := hw ▸ Ideal.subset_span (Set.mem_range_self j)
  have hS : Ideal.span (S : Set A) ≤ maximalIdeal A := by
    refine Ideal.span_le.mpr fun x hx => ?_
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact (maximalIdeal A).sub_mem (Ideal.pow_mem_of_mem _ (h j) _ (hd i))
      (Ideal.pow_mem_of_mem _ (h i) _ (hd j))
  obtain ⟨P,hP,hPm⟩ := Ideal.exists_minimalPrimes_le hS
  have hrel (j) : w j ^ d i - w i ^ d j ∈ P := by
    by_cases hji : j = i
    · simp [hji]
    exact hP.le (Ideal.subset_span (Finset.mem_image_of_mem _
      (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩)))
  refine ⟨P,hP.isPrime,fun hi => ?_,hrel⟩
  have he : P = maximalIdeal A := by
    refine le_antisymm hPm ?_
    rw [← hw]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    apply hP.isPrime.mem_of_pow_mem (d i)
    simpa using P.add_mem (hrel j) (Ideal.pow_mem_of_mem P hi _ (hd j))
  have hc : S.card < b := by
    refine (Finset.card_image_le).trans_lt ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    exact Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) one_pos
  have hlt := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP
  rw [he] at hlt
  have hb : (maximalIdeal A).height = b := by
    have hh := (maximalIdeal_height_eq_ringKrullDim (R := A)).trans hdim
    exact_mod_cast hh
  rw [hb] at hlt
  exact hc.not_ge (by exact_mod_cast hlt)

/-- A weighted order test. The b−1 binomial relations cut out a prime
strictly below the closed point by Krull height. A valuation centered on
this local domain assigns the prescribed relative weights to the parameters. -/
theorem not_heavier [IsRegularLocalRing A] (w : Fin b → A)
    (hw : Ideal.span (Set.range w) = maximalIdeal A) (hdim : ringKrullDim A = b)
    (d : Fin b → ℕ) (hd : ∀ i, 0 < d i) (a : Fin b → ℕ) :
    monomial w a ∉ heavier w d (wt d a + 1) := by
  by_cases hb : b = 0
  · subst b
    have he : {x : A | ∃ c : Fin 0 → ℕ, wt d a + 1 ≤ wt d c ∧ x = monomial w c} = ∅ := by
      ext
      simp [wt]
    rw [heavier,he]
    simp [monomial]
  let i : Fin b := ⟨0,Nat.pos_of_ne_zero hb⟩
  obtain ⟨P,hP,hi,hrel⟩ := testPrime w hw hdim d hd i
  let K := FractionRing (A ⧸ P)
  let f : A →+* K := (algebraMap _ K).comp (Ideal.Quotient.mk P)
  obtain ⟨V,hV,hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  let v := V.valuation
  have hpos : 0 < v (f (w i)) := by
    apply (Valuation.pos_iff _).mpr
    exact ((map_ne_zero_iff _ (IsFractionRing.injective (A ⧸ P) K)).mpr
      (Ideal.Quotient.eq_zero_iff_mem.not.mpr hi))
  have hsmall : v (f (w i)) < 1 := by
    apply (V.valuation_lt_one_iff (f.codRestrict V.toSubring hV (w i))).mp
    exact fun h => (show w i ∈ maximalIdeal A from
      hw ▸ Ideal.subset_span (Set.mem_range_self i)) (hloc.map_nonunit _ h)
  have hpow (j) : f (w j) ^ d i = f (w i) ^ d j := by
    have he := Ideal.Quotient.eq_zero_iff_mem.mpr (hrel j)
    rw [map_sub,sub_eq_zero] at he
    rw [← map_pow, ← map_pow]
    exact congrArg (algebraMap (A ⧸ P) K) he
  have hv (c : Fin b → ℕ) : v (f (monomial w c)) ^ d i = v (f (w i)) ^ wt d c := by
    rw [← map_pow]
    unfold monomial wt
    rw [map_prod, ← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum, map_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [map_pow f, ← pow_mul, Nat.mul_comm, pow_mul, hpow, map_pow, map_pow, pow_mul]
  have hlt (x : A) (hx : x ∈ heavier w d (wt d a + 1)) :
      v (f x) < v (f (monomial w a)) := by
    have h0 : 0 < v (f (monomial w a)) := by
      refine lt_of_le_of_ne zero_le fun h => ?_
      have h' := hv a
      rw [← h,zero_pow (hd i).ne'] at h'
      exact (pow_pos hpos _).ne h' 
    unfold heavier Ideal.span at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c,hc,rfl⟩ := hy
      by_contra! hn
      have h := pow_le_pow_left₀ zero_le hn (d i)
      rw [hv,hv] at h
      exact (pow_lt_pow_right_of_lt_one₀ hpos hsmall hc).not_ge h
    | zero => simpa using h0
    | add x y _ _ hx hy =>
      rw [map_add]
      exact (v.map_add _ _).trans_lt (max_lt hx hy)
    | smul c x _ hx =>
      rw [smul_eq_mul,map_mul,map_mul]
      exact (mul_le_of_le_one_left zero_le (V.valuation_le_one ⟨_,hV c⟩)).trans_lt hx
  exact fun h => (hlt _ h).false


private lemma digit_expand {B : ℕ} (a : Fin (b+1) → ℕ) :
    wt (fun i => B^i.val) a =
      a 0 + B * wt (fun i => B^i.val) (fun i : Fin b => a i.succ) := by
  unfold wt
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc]

private lemma digit_injective {B : ℕ} (hB : 0 < B) (a c : Fin b → ℕ)
    (ha : ∀ i, a i < B) (hc : ∀ i, c i < B)
    (he : wt (fun i => B^i.val) a = wt (fun i => B^i.val) c) : a = c := by
  induction b with
  | zero => exact funext (fun i => i.elim0)
  | succ n ih =>
    rw [digit_expand,digit_expand] at he
    have hz := congrArg (· % B) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha _),Nat.mod_eq_of_lt (hc _)] at hz
    rw [hz] at he
    have h' := ih (fun i => a i.succ) (fun i => c i.succ) (fun _ => ha _) (fun _ => hc _)
      (Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel he))
    exact funext (Fin.cases hz (fun i => congrFun h' i))

structure Weights (b N : ℕ) where
  d : Fin b → ℕ
  pos : ∀ i, 0 < d i
  strict : ∀ a c, (∑ i, a i) ≤ N → (∑ i, a i) < ∑ i, c i → wt d a < wt d c
  separate : ∀ a c, (∑ i, a i) ≤ N → wt d a = wt d c → a = c

theorem weightsExist (b N : ℕ) : Nonempty (Weights b N) := by
  let B := N+1
  let C := B^b * N + 1
  let d (i : Fin b) := C + B^i.val
  have he (a : Fin b → ℕ) : wt d a = C * ∑ i, a i + wt (fun i => B^i.val) a := by
    simp [wt,d,add_mul,Finset.sum_add_distrib,Finset.mul_sum]
  have hsmall (a : Fin b → ℕ) (ha : (∑ i, a i) ≤ N) :
      wt (fun i => B^i.val) a < C := by
    refine Nat.lt_succ_of_le ((Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right (a i)
      (Nat.pow_le_pow_right (show 0 < B from Nat.succ_pos _) (i.isLt.le))).trans ?_)
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ ha
  have hlt (a c : Fin b → ℕ) (ha : (∑ i, a i) ≤ N) (hac : (∑ i, a i) < ∑ i, c i) :
      wt d a < wt d c := by
    rw [he,he]
    have h := Nat.mul_le_mul_left C hac
    rw [Nat.mul_succ] at h
    have := hsmall a ha
    omega
  refine ⟨d,fun i => Nat.add_pos_left (Nat.succ_pos _) _,hlt,fun a c ha hac => ?_⟩
  have heq : ∑ i, a i = ∑ i, c i := by
    rcases lt_trichotomy (∑ i, a i) (∑ i, c i) with h|h|h
    · exact ((hlt a c ha h).ne hac).elim
    · exact h
    · exact ((hlt c a (h.le.trans ha) h).ne hac.symm).elim
  rw [he,he,heq] at hac
  have hbounded (a : Fin b → ℕ) (ha : (∑ i, a i) ≤ N) (i) : a i < B :=
    Nat.lt_succ_of_le ((Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans ha)
  exact digit_injective (Nat.succ_pos _) a c (hbounded a ha) (hbounded c (heq ▸ ha))
    (Nat.add_left_cancel hac)

theorem monomial_mul (w : Fin b → A) (a c : Fin b → ℕ) :
    monomial w a * monomial w c = monomial w (a+c) := by
  simp only [monomial,← Finset.prod_mul_distrib, Pi.add_apply,pow_add]

theorem wt_add (d a c : Fin b → ℕ) : wt d (a+c) = wt d a + wt d c := by
  simp only [wt,Pi.add_apply,mul_add,Finset.sum_add_distrib]

private theorem wt_succ (d a : Fin b → ℕ) (i : Fin b) :
    wt d (a + Pi.single i 1) = wt d a + d i := by
  simp [wt_add,show wt d (Pi.single i 1) = d i by
    simp [wt,Pi.single_apply,mul_ite]]

private theorem mon_succ (w : Fin b → A) (a : Fin b → ℕ) (i : Fin b) :
    monomial w (a + Pi.single i 1) = monomial w a * w i := by
  rw [← monomial_mul]
  simp [monomial,Pi.single_apply]


def terms (w : Fin b → A) (d : Fin b → ℕ) (P : (Fin b → ℕ) → Prop) (n : ℕ) : Ideal A :=
  Ideal.span {x | ∃ a, P a ∧ n ≤ wt d a ∧ x = monomial w a}

lemma terms_mono (w : Fin b → A) (d : Fin b → ℕ) {P Q : (Fin b → ℕ) → Prop}
    {m n : ℕ} (hp : ∀ a, P a → Q a) (hm : m ≤ n) :
    terms w d P n ≤ terms w d Q m := by
  apply Ideal.span_mono
  rintro _ ⟨a,h,ha,rfl⟩
  exact ⟨a,hp _ h,hm.trans ha,rfl⟩

private theorem step_nonunit [IsLocalRing A] (w : Fin b → A)
    (hw : Ideal.span (Set.range w) = maximalIdeal A) (d : Fin b → ℕ)
    (hd : ∀ i, 0 < d i) {P : (Fin b → ℕ) → Prop}
    (hP : ∀ a e, P a → P (a+e)) {a : Fin b → ℕ} (ha : P a) {u : A} (hu : ¬ IsUnit u) :
    u * monomial w a ∈ terms w d P (wt d a + 1) := by
  have hm : u ∈ maximalIdeal A := hu
  clear hu
  rw [← hw] at hm
  unfold Ideal.span at hm
  induction hm using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    apply Ideal.subset_span
    exact ⟨_, hP a (Pi.single i 1) ha, by rw [wt_succ]; exact Nat.add_le_add_left (hd i) _,
      by rw [mon_succ,mul_comm]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Ideal.add_mem _ hx hy
  | smul c x _ hx => rw [smul_eq_mul,mul_assoc]; exact Ideal.mul_mem_left _ _ hx

/-- A nontrivial step in the weight filtration has one monomial with
unit coefficient as its initial term. -/
private theorem initial [IsLocalRing A] (w : Fin b → A)
    (hw : Ideal.span (Set.range w) = maximalIdeal A) {N : ℕ} (W : Weights b N)
    (P : (Fin b → ℕ) → Prop) (hP : ∀ a e, P a → P (a+e))
    {c : Fin b → ℕ} (hc : (∑ i, c i) ≤ N) {n : ℕ} (hn : n ≤ wt W.d c)
    {x : A} (hx : x ∈ terms w W.d P n) (hx' : x ∉ terms w W.d P (n+1)) :
    ∃ (a : Fin b → ℕ) (u : A), wt W.d a = n ∧ P a ∧ IsUnit u ∧
      x - u * monomial w a ∈ terms w W.d P (n+1) := by
  have hex : ∃ a, P a ∧ wt W.d a = n := by
    by_contra h
    apply hx'
    refine (show terms w W.d P n ≤ terms w W.d P (n+1) from Ideal.span_mono ?_) hx
    rintro _ ⟨a,hp,ha,rfl⟩
    exact ⟨a,hp,lt_of_le_of_ne ha (fun he => h ⟨a,hp,he.symm⟩),rfl⟩
  obtain ⟨a,hpa,ha⟩ := hex
  have hsmall : ∑ i, a i ≤ N := by
    by_contra! h
    exact ((W.strict c a hc (hc.trans_lt h)).not_ge (ha ▸ hn))
  have hex' : ∃ u : A, x - u * monomial w a ∈ terms w W.d P (n+1) := by
    clear hx'
    unfold terms Ideal.span at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨e,hpe,he,rfl⟩ := hy
      rcases he.eq_or_lt with h|h
      · obtain rfl := W.separate a e hsmall (ha.trans h)
        exact ⟨1,by simp⟩
      · exact ⟨0,by rw [zero_mul,sub_zero]; exact Ideal.subset_span ⟨_,hpe,h,rfl⟩⟩
    | zero => exact ⟨0,by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨u,hu⟩ := hy
      obtain ⟨v,hv⟩ := hz
      exact ⟨u+v,by rw [add_mul,add_sub_add_comm]; exact Ideal.add_mem _ hu hv⟩
    | smul r y _ hy =>
      obtain ⟨u,hu⟩ := hy
      exact ⟨r*u,by rw [smul_eq_mul,mul_assoc,← mul_sub]; exact Ideal.mul_mem_left _ _ hu⟩
  obtain ⟨u,hu⟩ := hex'
  refine ⟨a,u,ha,hpa,?_,hu⟩
  by_contra hn
  have hm := step_nonunit w hw W.d W.pos hP hpa hn
  rw [ha] at hm
  exact hx' (by simpa using (terms w W.d P (n+1)).add_mem hu hm)


lemma box_top_nonzero [IsRegularLocalRing A] (w : Fin b → A)
    (hw : Ideal.span (Set.range w) = maximalIdeal A) (hdim : ringKrullDim A = b)
    {q : ℕ} (hq : 0 < q) : topMonomial w q ∉ frobeniusIdeal w q := by
  let c : Fin b → ℕ := fun _ => q-1
  let P (a : Fin b → ℕ) := ∃ i, q ≤ a i
  have hP (a e) (ha : P a) : P (a+e) := by
    obtain ⟨i,hi⟩ := ha
    exact ⟨i,hi.trans (Nat.le_add_right _ _)⟩
  obtain ⟨W⟩ := weightsExist b (∑ i, c i)
  let I := terms w W.d P
  have hle (n : ℕ) : I n ≤ heavier w W.d n := by
    apply Ideal.span_mono
    rintro _ ⟨e,_,he,rfl⟩
    exact ⟨e,he,rfl⟩
  intro h
  have h₀ : monomial w c ∈ I 0 := by
    refine (show frobeniusIdeal w q ≤ I 0 from Ideal.span_le.mpr ?_) h
    rintro _ ⟨i,rfl⟩
    exact Ideal.subset_span ⟨Pi.single i q, ⟨i,by simp⟩,Nat.zero_le _,by
      simp [monomial,Pi.single_apply]⟩
  have hmem (n) (hn : n ≤ wt W.d c + 1) : monomial w c ∈ I n := by
    induction n with
    | zero => exact h₀
    | succ n ih =>
      have hn' := Nat.le_of_succ_le_succ hn
      by_contra hx
      obtain ⟨a,u,ha,hpa,hu,h'⟩ :=
        initial w hw W P hP (c := c) le_rfl hn' (ih (by omega)) hx
      have hlt : n < wt W.d c := by
        by_contra! hle
        have he := W.separate c a le_rfl ((le_antisymm hle hn').trans ha.symm)
        obtain ⟨j,hj⟩ := hpa
        rw [← he] at hj
        exact (Nat.sub_lt hq one_pos).not_ge hj
      have hm : monomial w c ∈ heavier w W.d (n+1) := Ideal.subset_span ⟨_,hlt,rfl⟩
      have hm' := (heavier w W.d (n+1)).sub_mem hm (hle _ h')
      rw [sub_sub_cancel] at hm'
      obtain ⟨v,hv⟩ := hu.exists_left_inv
      apply not_heavier w hw hdim W.d W.pos a
      rw [ha]
      simpa only [← mul_assoc,hv,one_mul] using (heavier w W.d (n+1)).mul_mem_left v hm'
  exact not_heavier w hw hdim W.d W.pos c (hle _ (hmem _ le_rfl))

lemma monomial_bad (w : Fin b → A) {q : ℕ} {a : Fin b → ℕ}
    (h : ∃ i, q ≤ a i) : monomial w a ∈ frobeniusIdeal w q := by
  obtain ⟨i,hi⟩ := h
  have h₀ : w i ^ q ∣ monomial w a :=
    (pow_dvd_pow _ hi).trans (Finset.dvd_prod_of_mem (fun j => w j ^ a j) (Finset.mem_univ i))
  obtain ⟨z,hz⟩ := h₀
  rw [hz]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self i))

private lemma monomial_le_top (w : Fin b → A) {q : ℕ} {a : Fin b → ℕ}
    (h : monomial w a ∉ frobeniusIdeal w q) : ∀ i, a i ≤ q-1 := by
  intro i
  have := not_le.mp (fun hi => h (monomial_bad w ⟨i,hi⟩))
  omega


theorem monomial_mem (w : Fin b → A) (a : Fin b → ℕ) :
    monomial w a ∈ Ideal.span (Set.range w) ^ (∑ i, a i) := by
  rw [monomial, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod (fun i _ => Ideal.pow_mem_pow
    (Ideal.subset_span (Set.mem_range_self i)) _)

theorem power_le_frobenius (w : Fin b → A) (n q : ℕ) (hn : b*(q-1) < n) :
    Ideal.span (Set.range w) ^ n ≤ frobeniusIdeal w q := by
  let S (k : ℕ) := {x : A | ∃ a : Fin b → ℕ, (∑ i, a i) = k ∧ x = monomial w a}
  have h (k) : Ideal.span (Set.range w) ^ k ≤ Ideal.span (S k) := by
    induction k with
    | zero =>
      rw [pow_zero,Ideal.one_eq_top,top_le_iff,Ideal.eq_top_iff_one]
      exact Ideal.subset_span ⟨0,by simp,by simp [monomial]⟩
    | succ k ih =>
      rw [pow_succ]
      refine (Ideal.mul_mono_left ih).trans ?_
      rw [Ideal.span_mul_span]
      apply Ideal.span_mono
      rintro _ ⟨_,⟨a,ha,rfl⟩,_,⟨i,rfl⟩,rfl⟩
      exact ⟨a + Pi.single i 1,by simp [Pi.add_apply,Finset.sum_add_distrib,ha,Pi.single_apply],
        (mon_succ _ _ _).symm⟩
  refine (h _).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨a,ha,rfl⟩
  by_contra hx
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => monomial_le_top w hx i)
  simp only [ha,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hle
  exact hn.not_ge hle

private theorem heavier_mul (w : Fin b → A) (d c : Fin b → ℕ) {n : ℕ}
    {x : A} (hx : x ∈ heavier w d n) :
    x * monomial w c ∈ heavier w d (n + wt d c) := by
  unfold heavier Ideal.span at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,ha,rfl⟩ := hz
    exact Ideal.subset_span ⟨a+c,by rw [wt_add]; exact Nat.add_le_add_right ha _,monomial_mul _ _ _⟩
  | zero => simp
  | add y z _ _ hy hz => rw [add_mul]; exact Ideal.add_mem _ hy hz
  | smul r y _ hy => rw [smul_eq_mul,mul_assoc]; exact Ideal.mul_mem_left _ _ hy

private theorem past_top (w : Fin b → A) (d : Fin b → ℕ) (q : ℕ) :
    heavier w d (wt d (fun _ => q-1) + 1) ≤ frobeniusIdeal w q := by
  apply Ideal.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  by_contra h
  exact (show wt d (fun _ => q-1) < wt d a from ha).not_ge
    (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (monomial_le_top w h i))

/-- Starting with a nonzero class, select the greatest weight filtration
containing it modulo the Frobenius ideal. Multiplication by the complementary
monomial kills the strictly heavier terms. -/
theorem socle [IsLocalRing A] (w : Fin b → A)
    (hw : Ideal.span (Set.range w) = maximalIdeal A) {q : ℕ}
    {x : A} (hx : x ∉ frobeniusIdeal w q) :
    ∃ (a : Fin b → ℕ) (u : A), IsUnit u ∧
      (∀ i, a i ≤ q-1) ∧ x ∈ maximalIdeal A ^ min q (∑ i, a i) ∧
      x * monomial w (fun i => q-1-a i) - u * topMonomial w q ∈ frobeniusIdeal w q := by
  let c : Fin b → ℕ := fun _ => q-1
  obtain ⟨W⟩ := weightsExist b (∑ i, c i)
  let J := frobeniusIdeal w q
  let I (n : ℕ) := heavier w W.d n ⊔ J
  have h₀ : x ∈ I 0 := by
    apply Submodule.mem_sup_left
    have ht : heavier w W.d 0 = ⊤ := (Ideal.eq_top_iff_one _).mpr
      (Ideal.subset_span ⟨0,Nat.zero_le _,by simp [monomial]⟩)
    rw [ht]; exact Submodule.mem_top
  have hmax : ∃ n ≤ wt W.d c, x ∈ I n ∧ x ∉ I (n+1) := by
    let S : Set ℕ := {n | n ≤ wt W.d c ∧ x ∈ I n}
    have hne : S.Nonempty := ⟨0,Nat.zero_le _,h₀⟩
    have hbd : BddAbove S := ⟨wt W.d c,fun _ h => h.1⟩
    have hm := Nat.sSup_mem hne hbd
    refine ⟨sSup S,hm.1,hm.2,fun h => ?_⟩
    rcases hm.1.eq_or_lt with he|he
    · rw [he] at h
      exact hx ((show I (wt W.d c + 1) ≤ J from sup_le (past_top w _ q) le_rfl) h)
    · exact Nat.not_succ_le_self _ (le_csSup hbd (show sSup S + 1 ∈ S from ⟨he,h⟩))
  obtain ⟨n,hn,h,h'⟩ := hmax
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
  have hy' : y ∉ heavier w W.d (n+1) := fun hy => h' (Submodule.add_mem_sup hy hz)
  have he (n) : heavier w W.d n = terms w W.d (fun _ => True) n := by
    simp [heavier,terms]
  rw [he] at hy hy'
  obtain ⟨a,u,ha,_,hu,hr⟩ :=
    initial w hw W _ (fun _ _ _ => trivial) (c := c) le_rfl hn hy hy'
  rw [← he] at hr
  have hgood : monomial w a ∉ J := by
    intro hm
    have h₁ := J.add_mem (J.mul_mem_left u hm) hz
    apply h'
    have h₃ : (y-u*monomial w a)+(u*monomial w a+z) ∈ I (n+1) :=
      Submodule.add_mem_sup hr h₁
    rwa [← add_assoc,sub_add_cancel] at h₃
  have hbox := monomial_le_top w hgood
  refine ⟨a,u,hu,hbox,?_,?_⟩
  · rw [← hw]
    apply (Ideal.add_mem _ ?_ ?_)
    · apply (show heavier w W.d n ≤ Ideal.span (Set.range w) ^ min q (∑ i, a i) from ?_)
      · rwa [he]
      apply Ideal.span_le.mpr
      rintro _ ⟨e,he',rfl⟩
      have hsum : ∑ i,a i ≤ ∑ i,e i := by
        by_contra! hlo
        have hbound : ∑ i,a i ≤ ∑ i,c i := Finset.sum_le_sum fun i _ => hbox i
        have hlt := W.strict e a (hlo.le.trans hbound) hlo
        exact hlt.not_ge (ha ▸ he')
      exact Ideal.pow_le_pow_right ((min_le_right q _).trans hsum) (monomial_mem w e)
    · refine (show J ≤ Ideal.span (Set.range w) ^ min q (∑ i, a i) from ?_) hz
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Ideal.pow_le_pow_right (min_le_left _ _)
        (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _)
  · let e := fun i => q-1-a i
    have hsum : a+e = c := funext fun i => Nat.add_sub_of_le (hbox i)
    have hwt : n+1+wt W.d e = wt W.d c + 1 := by
      have hh := congrArg (wt W.d) hsum
      rw [wt_add,ha] at hh
      omega
    have hmul := heavier_mul w W.d e hr
    rw [hwt] at hmul
    have h₁ := past_top w W.d q hmul
    rw [sub_mul,mul_assoc,monomial_mul,hsum] at h₁
    rw [add_mul, add_sub_right_comm]
    exact J.add_mem h₁ (J.mul_mem_right _ hz)


theorem socle_survives_of_top [IsLocalRing A] (w : Fin b → A)
    {q : ℕ} (hne : topMonomial w q ∉ frobeniusIdeal w q) {x u z : A} (hu : IsUnit u)
    (h : x*z-u*topMonomial w q ∈ frobeniusIdeal w q) : x*z ∉ frobeniusIdeal w q := by
  intro hmem
  have h' := (frobeniusIdeal w q).sub_mem hmem h
  rw [sub_sub_cancel] at h'
  obtain ⟨v,hv⟩ := hu.exists_left_inv
  apply hne
  simpa only [← mul_assoc,hv,one_mul] using (frobeniusIdeal w q).mul_mem_left v h'

theorem socle_survives [IsRegularLocalRing A] (w : Fin b → A)
    (hw : Ideal.span (Set.range w) = maximalIdeal A) (hdim : ringKrullDim A = b)
    {q : ℕ} (hq : 0 < q) {x u z : A} (hu : IsUnit u)
    (h : x*z-u*topMonomial w q ∈ frobeniusIdeal w q) : x*z ∉ frobeniusIdeal w q :=
  socle_survives_of_top w (box_top_nonzero w hw hdim hq) hu h

theorem survival_of_top [IsLocalRing A] (w : Fin b → A)
    (hw : Ideal.span (Set.range w) = maximalIdeal A)
    {q n : ℕ} (hne : topMonomial w q ∉ frobeniusIdeal w q) (hn : n < q) (S : Finset (Fin b)) (z : A)
    (hz : z ∉ maximalIdeal A ^ (q-n)) :
    z * (∏ i ∈ S, w i ^ n) ∉ frobeniusIdeal w q := by
  have hz' : z ∉ frobeniusIdeal w q := by
    intro h
    apply hz
    refine Ideal.pow_le_pow_right (Nat.sub_le q n) ?_
    refine (show frobeniusIdeal w q ≤ maximalIdeal A ^ q from Ideal.span_le.mpr ?_) h
    rintro _ ⟨i,rfl⟩
    exact Ideal.pow_mem_pow (hw ▸ Ideal.subset_span (Set.mem_range_self i)) _
  obtain ⟨a,u,hu,hbox,hmem,h⟩ := socle w hw hz'
  have ht : ∑ i,a i < q-n := by
    by_contra! h'
    exact hz (Ideal.pow_le_pow_right (le_min (Nat.sub_le _ _) h') hmem)
  have hdvd : (∏ i ∈ S, w i ^ n) ∣ monomial w (fun i => q-1-a i) := by
    refine dvd_trans (b := ∏ i ∈ S, w i ^ (q-1-a i)) (Finset.prod_dvd_prod_of_dvd _ _ ?_)
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _))
    intro i _
    apply pow_dvd_pow
    have hi := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  intro h'
  obtain ⟨t,ht'⟩ := hdvd
  apply socle_survives_of_top w hne hu h
  rw [ht',← mul_assoc]
  exact (frobeniusIdeal w q).mul_mem_right _ h'

theorem survival [IsRegularLocalRing A] (w : Fin b → A)
    (hw : Ideal.span (Set.range w) = maximalIdeal A) (hdim : ringKrullDim A = b)
    {q n : ℕ} (hn : n < q) (S : Finset (Fin b)) (z : A)
    (hz : z ∉ maximalIdeal A ^ (q-n)) :
    z * (∏ i ∈ S, w i ^ n) ∉ frobeniusIdeal w q :=
  survival_of_top w hw (box_top_nonzero w hw hdim (Nat.zero_lt_of_lt hn)) hn S z hz

end BCHM.Bounded.Parameters
end
end
