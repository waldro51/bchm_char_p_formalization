module

public import BCHM.Session1.SystemsACC
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.SystemsCurve
import BCHM.Session4.FibreDimensions
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Bounding all horizontal denominators by applying the coefficient
theorem only to the first few completed rows. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Marked
variable {k : Type u} [Field k] {X Z : Variety k} {π : X.S ⟶ Z.S}
  {p d h m : ℕ} {ls : ℕ → ℚ} {e : ℕ → ℕ → ℚ}
  {K B : Divisor X} {R : Fin m → Divisor X}

def coeffs (e : ℕ → ℕ → ℚ) (i j : Fin m) : ℚ :=
  if j ≤ i then e i.val j.val else 0

theorem coeff_nonneg (ht : Triangular ls e) (i j : Fin m) : 0 ≤ coeffs e i j := by
  unfold coeffs
  split
  · exact ht.1 _ _
  exact le_rfl

private theorem coeff_cast (i j : Fin m) : (coeffs e i j : ℝ) = rowWeights e i j := by
  by_cases h : j ≤ i <;> simp [rowWeights,coeffs,h]

theorem sumNormalized (ht : Triangular ls e) (i : Fin m) :
    ∑ j, (coeffs e i j : ℝ)*(ls j.val : ℝ) = 1 := by
  have hr : ∑ j ∈ Finset.range (i.val + 1), (e i.val j : ℝ) * (ls j : ℝ) = 1 := by
    exact_mod_cast ht.2.2 i.val
  rw [← hr]
  simp only [coeff_cast,rowWeights,ite_mul,zero_mul,← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ (fun _ _ => rfl)
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
  · intro j hj
    have hji := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    refine ⟨⟨j, lt_of_le_of_lt hji i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact hji

theorem row_eq (i : Fin m) : row e i R = ∑ j, (coeffs e i j : ℝ) • R j := by
  exact Finset.sum_congr rfl fun j _ => by by_cases h : j ≤ i <;> simp [coeffs,h]

theorem completion (ht : Triangular ls e) (hb : RationalDiv B)
    (hr : ∀ j, QCartier (R j) ∧ QRel π (R j) ((ls j.val : ℝ) • (-(K+B))))
    (i : Fin m) (hl : LC K (B + row e i R)) : Completion π K (B + row e i R) := by
  refine ⟨?_,hl,?_⟩
  · intro P
    obtain ⟨b,hb'⟩ := hb P
    choose r hr' using fun j => rationalOfQCartier (hr j).1 P
    refine ⟨b + ∑ j, coeffs e i j * r j,?_⟩
    simp only [row_eq,Finsupp.add_apply,Finset.sum_apply',Finsupp.smul_apply,smul_eq_mul,hb',hr',
      Rat.cast_add,Rat.cast_sum,Rat.cast_mul]
  have h : (∑ j, (coeffs e i j : ℝ) • (R j - (ls j.val : ℝ) • (-(K+B)))) ∈ rationalTwists π :=
    (rationalTwists π).sum_mem fun j _ => rationalScale (hr j).2
  simp only [smul_sub,smul_smul,Finset.sum_sub_distrib,← Finset.sum_smul,
    sumNormalized ht i,one_smul,sub_neg_eq_add] at h
  change K+(B+row e i R)-0 ∈ rationalTwists π
  rw [sub_zero,row_eq,← add_assoc,add_comm]
  exact h

theorem shortRow (hm : h < m) (i : Fin (h+1)) :
    row e (Fin.castLE hm i) R = row e i (R ∘ Fin.castLE hm) := by
  rw [row_eq,row_eq]
  symm
  refine Fintype.sum_of_injective (Fin.castLE hm) (Fin.castLE_injective _) _ _ ?_ ?_
  · intro j hj
    have hh : ¬ j ≤ Fin.castLE hm i := by
      intro he
      apply hj
      exact ⟨⟨j.val,lt_of_le_of_lt (show j.val ≤ i.val from he) i.isLt⟩,rfl⟩
    simp [coeffs,hh]
  intro j
  rfl

def rowSet (e : ℕ → ℕ → ℚ) (i : Fin (h+1)) : Set ℚ := codes (fun _ => coeffs e i)

theorem rowDCC (ht : Triangular ls e) (i : Fin (h+1)) : DCC (rowSet e i) :=
  codesDCC (fun _ => coeff_nonneg ht i) monotone_const


section Coefficients

variable (ht : Triangular ls e) (hl : LC K B) (hb : RationalDiv B)
    (hR : ∀ j, 0 ≤ R j ∧ QCartier (R j) ∧ QRel π (R j) ((ls j.val : ℝ) • (-(K+B))) ∧
       LC K (B + row e j R))
    (hf : Fractions B (-(K+B)) R)

theorem rowNonneg (ht : Triangular ls e) (hR : ∀ j, 0 ≤ R j) (i : Fin m) :
    0 ≤ row e i R := by
  rw [row_eq]
  exact Finset.sum_nonneg (fun j _ => smul_nonneg (Rat.cast_nonneg.mpr (coeff_nonneg ht i j)) (hR j))

include hl hb hR hf in
private theorem coeffAt (P : Prime X) (hP : B P < 1) :
    ∃ r : ℕ, 0 < r ∧ B P = 1 - 1/(r : ℝ) ∧
      ∀ i, ∃ t : ℕ, R i P = (t : ℝ)/r := by
  apply cyclicFractions K B (integralCanonical hl.2.1.2.1) hb R
    (fun j => ⟨(hR j).2.1,(hR j).1⟩) _ P hP
  intro m z P
  simpa only [neg_smul,smul_neg,neg_neg] using hf (-m) z P

private theorem evalRow {R : Fin (h+1) → Divisor X} {r : ℕ} (P : Prime X) (hp : B P = 1 - 1/(r : ℝ))
    {v : Fin (h+1) → ℕ} (hv : ∀ i, R i P = (v i : ℝ)/r) (i : Fin (h+1)) :
    (B + row e i R) P = (code (coeffs e i) r v : ℝ) := by
  rw [row_eq]
  simp only [Finsupp.add_apply,Finset.sum_apply',Finsupp.smul_apply,smul_eq_mul,hp,hv,
    ← mul_div_assoc,← Finset.sum_div,code,rowTotal,Rat.cast_sub,Rat.cast_sum,
    Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  ring

include ht hl hb hR hf in
theorem rowCoefs (hm : h < m) (i : Fin (h+1)) :
    Coefficients (B + row e (Fin.castLE hm i) R) (rowSet e i) := by
  intro P _
  have hu := (hR (Fin.castLE hm i)).2.2.2.2.bound P
  rcases (hl.2.bound P).eq_or_lt with hP|hP
  · refine ⟨1,Or.inl rfl,?_⟩
    rw [Rat.cast_one]
    exact le_antisymm hu (by
      rw [Finsupp.add_apply,hP]
      exact le_add_of_nonneg_right (rowNonneg ht (fun j => (hR j).1) _ P))
  obtain ⟨r,hr,hp,hv⟩ := coeffAt hl hb hR hf P hP
  choose v hv using hv
  let u := v ∘ Fin.castLE hm
  have he : (B + row e (Fin.castLE hm i) R) P = (code (coeffs e i) r u : ℝ) := by
    rw [shortRow hm i]
    exact evalRow (R := R ∘ Fin.castLE hm) P hp (v := u) (fun j => hv (Fin.castLE hm j)) i
  refine ⟨_,Or.inr ⟨0,r,u,hr,?_,rfl⟩,he⟩
  rw [he] at hu
  have hle : code (coeffs e i) r u ≤ 1 := by exact_mod_cast hu
  have hd : 0 ≤ (1 - rowTotal (coeffs e i) u)/(r : ℚ) := by unfold code at hle; linarith
  exact sub_nonneg.mp (by simpa using (le_div_iff₀ (by positivity : (0 : ℚ) < r)).mp hd)

include ht hR in
private theorem rowMisses (hN : ¬∃ z : ℤ, ls h = z) (hm : h < m)
    (P : Prime X) {r : ℕ} (hr : 0 < r) (hp : B P = 1 - 1/(r : ℝ))
    {v : Fin m → ℕ} (hv : ∀ i, R i P = (v i : ℝ)/r) :
    ∃ i : Fin (h+1), (B + row e (Fin.castLE hm i) R) P < 1 := by
  by_contra! hh
  let u := v ∘ Fin.castLE hm
  have he (i : Fin (h+1)) : ∑ j, rowWeights e i j * (u j : ℝ) = 1 := by
    have h1 := le_antisymm ((hR (Fin.castLE hm i)).2.2.2.2.bound P) (hh i)
    rw [shortRow hm i] at h1
    rw [evalRow (R := R ∘ Fin.castLE hm) P hp (v := u) (fun j => hv (Fin.castLE hm j)) i] at h1
    simp only [code,rowTotal,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_sum,
      Rat.cast_mul,Rat.cast_natCast,coeff_cast] at h1
    have hz : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
    field_simp at h1
    linarith
  have hlast := triangularUnique ls e ht (fun j => (u j : ℝ)) he (Fin.last h)
  exact hN ⟨(u (Fin.last h) : ℤ),by exact_mod_cast hlast.symm⟩
end Coefficients


/-- A single integer clears all horizontal coefficients of every long
prefix if one of the prescribed relative degrees is nonintegral. -/
theorem horizontalDenominator (ht : Triangular ls e)
    (hN : ¬∃ z : ℤ, ls h = z)
    (hfin : ∀ J, DCC J → Set.Finite {v | HorizontalValue.{u} p d J v}) :
    ∃ M : ℕ, 0 < M ∧
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X Z : Variety k)
        (π : X.S ⟶ Z.S) (K B : Divisor X) (m : ℕ) (R : Fin m → Divisor X), h < m →
        topologicalKrullDim X.S ≤ d → Contraction π → LC K B → RationalDiv B →
        (∀ j, 0 ≤ R j ∧ QCartier (R j) ∧ QRel π (R j) ((ls j.val : ℝ) • (-(K+B))) ∧
          LC K (B + row e j R)) → Fractions B (-(K+B)) R →
        ∀ P : Prime X, Horizontal π P →
          (∃ z : ℤ, (M : ℝ) * B P = z) ∧ ∀ j, ∃ z : ℤ, (M : ℝ) * R j P = z := by
  let V := ⋃ i : Fin (h+1), {v | HorizontalValue.{u} p d (rowSet e i) v}
  have hfV : V.Finite := Set.finite_iUnion fun i => hfin _ (rowDCC ht i)
  let f := fun q : ℚ => 1/(1-(q : ℝ))
  obtain ⟨b,hb⟩ := ((hfV.insert 0).image f).bddAbove
  obtain ⟨N,hbN⟩ := exists_nat_gt b
  refine ⟨N.factorial,Nat.factorial_pos _,?_⟩
  intro k hk ha hp X Z π K B m R hm hd hπ hl hrat hR hf P hhor
  rcases (hl.2.bound P).eq_or_lt with hP|hP
  · refine ⟨⟨N.factorial,by simp [hP]⟩,fun j => ⟨0,?_⟩⟩
    have h0 : 0 ≤ R j P := (hR j).1 P
    have he : R j P = 0 := by
      by_contra hn
      have hpos : 0 < (row e j R) P := by
        rw [row_eq,Finset.sum_apply']
        simp only [Finsupp.smul_apply,smul_eq_mul]
        refine Finset.sum_pos' (fun i _ => mul_nonneg (Rat.cast_nonneg.mpr (coeff_nonneg ht j i))
          ((hR i).1 P)) ⟨j,Finset.mem_univ _,mul_pos ?_ (lt_of_le_of_ne h0 (Ne.symm hn))⟩
        simpa [coeffs] using ht.2.1 j.val
      have hu := (hR j).2.2.2.2.bound P
      rw [Finsupp.add_apply,hP] at hu
      linarith
    simp [he]
  obtain ⟨r,hr,hB,hv⟩ := coeffAt hl hrat hR hf P hP
  choose v hv using hv
  obtain ⟨i,hi⟩ := rowMisses ht hR hN hm P hr hB hv
  let j := Fin.castLE hm i
  let C := B + row e j R
  have hc : Completion π K C :=
    completion ht hrat (fun j => ⟨(hR j).2.1,(hR j).2.2.1⟩) j (hR j).2.2.2
  have hC : ∃ q ∈ insert (0 : ℚ) V, C P = (q : ℝ) := by
    by_cases hn : C P = 0
    · exact ⟨0,Set.mem_insert _ _,by simpa⟩
    have hco : Coefficients C (rowSet e i) := rowCoefs ht hl hrat hR hf hm i
    obtain ⟨q,hq,he⟩ := hco P hn
    have hpos : 0 < q := Rat.cast_pos.mp (he ▸ lt_of_le_of_ne (hc.2.1.1 P) (Ne.symm hn))
    exact ⟨q,Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i,k,hk,ha,hp,X,Z,π,K,C,P,hd,hπ,hc,
      hco,hhor,hpos,he⟩),he⟩
  obtain ⟨q,hq,he⟩ := hC
  have hq1 : (q : ℝ) < 1 := he ▸ (show C P < 1 from hi)
  have hq2 : 1 - 1/(r : ℝ) ≤ q := by
    rw [← he,← hB]
    exact le_add_of_nonneg_right (rowNonneg ht (fun j => (hR j).1) j P)
  have hr' : (r : ℝ) ≤ f q := by
    apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
    rw [mul_comm]
    exact (le_div_iff₀ (Nat.cast_pos.mpr hr)).mp (sub_le_comm.mp hq2)
  have hrN : r ≤ N := by
    exact_mod_cast (hr'.trans ((hb (Set.mem_image_of_mem f hq)).trans hbN.le))
  obtain ⟨a,ha⟩ := Nat.dvd_factorial hr hrN
  have hr0 : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  refine ⟨⟨(N.factorial : ℤ)-a,?_⟩,fun j => ⟨(a : ℤ)*v j,?_⟩⟩
  · rw [hB,ha]
    push_cast
    field_simp
  rw [hv,ha]
  push_cast
  field_simp

end BCHM.Bounded.Marked
end


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Marked
variable {p d h m : ℕ} {ls : ℕ → ℚ} {e : ℕ → ℕ → ℚ}

/-- The generic curve case of marked divisibility. In dimension one
the relative dimension assumption in the prefix data forces this case. -/
theorem curveDenominator (ht : Triangular ls e)
    (hfin : ∀ J, DCC J → Set.Finite {v | HorizontalValue.{u} p 1 J v})
    (h : ∀ n, ∃ m ≥ n, DivisorRows.{u} p 1 m ls e) : CommonDenominator ls := by
  by_cases hall : ∀ i, ∃ z : ℤ, ls i = z
  · exact ⟨1,one_pos,fun i => by simpa using hall i⟩
  push Not at hall
  obtain ⟨h',hn⟩ := hall
  obtain ⟨M,hM,hm⟩ := horizontalDenominator ht (h := h') (by simpa using hn) hfin
  refine ⟨(2*M).factorial,Nat.factorial_pos _,fun i => ?_⟩
  obtain ⟨m,hlen,k,hk,ha,hp,X,Z,π,K,B,L,R,hd,hrel,hπ,hl,hb,rfl,
    ⟨A,_,hA,hrA,P,hhor,hP⟩,hr,hf⟩ := h (max h' i + 1)
  obtain ⟨u,hu⟩ := Session4.dimensionNatural X
  obtain ⟨v,hv⟩ := Session4.dimensionNatural Z
  rw [hu,hv] at hrel
  rw [hu] at hd
  have huv : u = v+1 := by
    have h₁ : v < u := by exact_mod_cast hrel
    have h₂ : u ≤ 1 := by exact_mod_cast hd
    omega
  have hdim : topologicalKrullDim X.S = topologicalKrullDim Z.S + 1 := by
    rw [hu,hv,huv,Nat.cast_add,Nat.cast_one]
  obtain ⟨w,hw,hq,h0,hpos,hint⟩ := horizontalDegree π hπ hdim hl.2.1.1 hl.2.1.2.1
  have hwpos : 0 < w (-(K+B)) := (hq _ _ hrA).symm ▸ hpos _ hA P hhor hP
  have hwle : w (-(K+B)) ≤ 2 := by rw [map_neg,map_add]; linarith [h0 _ hl.1]
  have hhor := hm k X Z π K B m R (by omega) (by rwa [hu]) hπ hl hb hr hf
  let j : Fin m := ⟨i,by omega⟩
  obtain ⟨q,hq'⟩ := hint (M • (-(K+B))) (fun P hP => by
    obtain ⟨z,hz⟩ := integralCanonical hl.2.1.2.1 P
    obtain ⟨b,hb⟩ := (hhor P hP).1
    refine ⟨-((M:ℤ)*z+b),?_⟩
    rw [Finsupp.nsmul_apply,nsmul_eq_mul,Finsupp.neg_apply,Finsupp.add_apply,hz,
      Int.cast_neg,Int.cast_add,Int.cast_mul,Int.cast_natCast,← hb]
    ring)
  rw [map_nsmul,nsmul_eq_mul] at hq'
  have hqpos : 0 < q := by
    exact_mod_cast (show 0 < (q : ℝ) by rw [← hq']; exact mul_pos (Nat.cast_pos.mpr hM) hwpos)
  have hqle : q.toNat ≤ 2*M := by
    have hv : (q : ℝ) ≤ 2*M := by rw [← hq',mul_comm]; exact mul_le_mul_of_nonneg_right hwle (Nat.cast_nonneg _)
    have h' : q ≤ 2*(M : ℤ) := by exact_mod_cast hv
    omega
  obtain ⟨a,ha⟩ := Nat.dvd_factorial (show 0 < q.toNat by omega) hqle
  obtain ⟨z,hz⟩ := hint (M • R j) (fun P hP => by
    rw [Finsupp.nsmul_apply,nsmul_eq_mul]; exact (hhor P hP).2 j)
  rw [map_nsmul,nsmul_eq_mul,hq _ _ (hr j).2.2.1,map_smul,smul_eq_mul,mul_left_comm,hq'] at hz
  refine ⟨a*z,?_⟩
  have eq : ls i * (q : ℚ) = z := by
    apply Rat.cast_injective (α := ℝ)
    simpa [j] using hz
  rw [ha,Int.cast_mul,Int.cast_natCast,← eq,Nat.cast_mul,
    show (q.toNat : ℚ) = q by exact_mod_cast Int.toNat_of_nonneg hqpos.le]
  ring

end BCHM.Bounded.Marked
end
