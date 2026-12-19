module

public import BCHM.Bridge
public import BCHM.Session5.DesOrderBound
public import BCHM.Session5.DesHorizontalField
public import BCHM.Session5.DesFreePull
public import BCHM.Session5.DesMargin
public import BCHM.Session1.ProjectiveAmple
public import BCHM.Session5.DesProper
public import BCHM.Session1.RealDegree
import Mathlib.Tactic.Linarith
import BCHM.Session4.DirAmple
import BCHM.Session2.DilutionRegular
import BCHM.Session3.Rational

/-! On an affine chart of the base, eventual multiplication controls all
sections of a generated system by products of linearly bounded length. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}

private lemma productSpans (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (V : U.S.affineOpens) [Nonempty (π ⁻¹ᵁ V.val)] {G : Divisor X} (hg : Generated π G)
    (L : Type u) [Field L] [Algebra L X.F]
    (hc : ∀ s : Γ(U.S,V.val), X.S.germToFunctionField (π ⁻¹ᵁ V.val) (π.app V.val s) ∈
      Set.range (algebraMap L X.F)) :
    ∃ S : Set X.F, S.Finite ∧ 1 ∈ S ∧ ∀ (m : ℕ) (s : X.F), IsSection G (π ⁻¹ᵁ V.val) m s →
      s ∈ (Submodule.span L S)^(m+1) := by
  obtain ⟨N,hN⟩ := eventualMultiplication hπ hx G 1 Nat.one_pos (by simpa using hg) V 0
  simp only [Fin.val_zero, mul_one, add_zero] at hN
  choose n g _ he using fun m => finiteFixedDegree hπ hx G m V
  let S := insert 1 (⋃ m ∈ Set.Iic (N+1), Set.range (g m))
  have hs : S.Finite :=
    ((Set.finite_Iic (N+1)).biUnion fun m _ => Set.finite_range (g m)).insert _
  let P := Submodule.span L S
  have h₁ : 1 ∈ P := Submodule.subset_span (Set.mem_insert _ _)
  have hb (m : ℕ) (hm : m ≤ N+1) (s : X.F) (h : IsSection G (π ⁻¹ᵁ V.val) m s) : s ∈ P := by
    obtain ⟨a,rfl⟩ := he m s h
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨c,hc'⟩ := hc (a i)
    rw [← hc',← Algebra.smul_def]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_insert_of_mem _
      (Set.mem_iUnion₂.mpr ⟨m,hm,Set.mem_range_self _⟩)))
  refine ⟨S,hs,Set.mem_insert _ _,fun m => ?_⟩
  induction m with
  | zero =>
    intro s hs
    rw [zero_add,pow_one]
    exact hb _ (Nat.zero_le _) s hs
  | succ m ih =>
    intro s hs
    by_cases hm : m+1 ≤ N+1
    · exact powersMono P h₁ (show 1 ≤ m+1+1 by omega) (by rw [pow_one]; exact hb _ hm s hs)
    obtain ⟨r,f,g,hfg,rfl⟩ := hN m (by omega) s hs
    rw [pow_succ']
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.mul_mem_mul (hb 1 (by omega) _ (hfg i).1) (ih _ (hfg i).2)

lemma horizontalOrder (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (Q : Prime X) (hQ : π Q.val = genericPoint U.S)
    (V : U.S.affineOpens) (hv : π Q.val ∈ V.val) {G : Divisor X} (hg : Generated π G) :
    ∃ C : ℕ, ∀ m : ℕ, 0 < m → ∀ s : X.F, s ≠ 0 → IsSection G (π ⁻¹ᵁ V.val) m s →
      ord Q s ≤ (C : ℤ) * m := by
  have : Nonempty (π ⁻¹ᵁ V.val) := ⟨⟨_,hv⟩⟩
  obtain ⟨L,_,_,hd,hl,hc⟩ := horizontalField hπ Q hQ V.val hv
  obtain ⟨S,hS,h₁,h⟩ := productSpans hπ hx V hg L hc
  obtain ⟨C,hC⟩ := boundedPolynomialOrder hx Q hl hd hS h₁
  refine ⟨3*C,fun m hm s hs hsec => (hC _ s hs (h m s hsec)).trans ?_⟩
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,mul_comm (3:ℤ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg _)

end BCHM.NV
end

/-! Replacing trace systems by actual sections on one affine chart of the base. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X W Y U Z : Variety k} {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

lemma generatedDominates [IsAlgClosed k] (hπ : ProjectiveOver π) (hx : Regular X)
    (D : Divisor X) (V : U.S.affineOpens) (x : X.S) (hv : π x ∈ V.val) :
    ∃ G B : Divisor X, Generated π G ∧ RLinEq B 0 ∧
      ∀ P : Prime X, π P.val ∈ V.val → D P ≤ G P + B P := by
  have hn := normalOfRegular hx
  obtain ⟨A,ha,he⟩ := Session1.effectiveAmple hn hπ
  obtain ⟨ε,hε,h⟩ := ampleOpen π hπ hn A D (Session1.ampleOfCartier ha)
    (Dilution.realCartierOnRegular hn hx D)
  let t := ε/2
  have ht : 0 < t := half_pos hε
  have h' := scalePositive (h t (by rw [abs_of_pos ht]; exact half_lt_self hε)) (inv_pos.mpr ht)
  rw [smul_add,inv_smul_smul₀ ht.ne'] at h'
  obtain ⟨n,c,L,hc,hL⟩ := generatedPresentation hn (Directed.semiample_of_ample hn _ h')
  choose s hs hs' using fun i => (hc i).2.2 V x hv
  choose E hE _ using fun i => principalExists (s i) (hs' i).1
  refine ⟨∑ i, ⌈c i⌉₊ • L i,∑ i, ((⌈c i⌉₊ : ℝ)-c i) • E i,
    generatedSum (fun i => generatedNat (hc i).2 _) _,
    ⟨n,fun i => (⌈c i⌉₊ : ℝ)-c i,E,fun i => ⟨s i,hE i⟩,sub_zero _⟩,fun P hp => ?_⟩
  have hle : D P ≤ (∑ i, c i • L i) P := by
    rw [← hL,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    exact le_add_of_nonneg_left (mul_nonneg (inv_pos.mpr ht).le (he P))
  refine hle.trans ?_
  rw [Finsupp.finsetSum_apply,Finsupp.finsetSum_apply,Finsupp.finsetSum_apply,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h0 := (unroundedSectionTest _ _ _ _ (hs' i).1).mp (hs i) P hp
  rw [Nat.cast_one,one_mul,← (hE i).2] at h0
  simp only [Finsupp.smul_apply,smul_eq_mul,nsmul_eq_mul]
  linarith only [mul_nonneg (sub_nonneg.mpr (Nat.le_ceil (c i))) h0]

private lemma lowerFromGenerated (hx : IsNormal X.S) (a : Modification Y X)
    (V : U.S.affineOpens) (x : X.S) (hv : π x ∈ V.val)
    {n : ℕ} (c : Fin n → ℝ) (L : Fin n → Divisor Y)
    (h : ∀ i, 0 ≤ c i ∧ Generated (a.f ≫ π) (L i))
    {T : Divisor X} (ht : PushesTo a (∑ i, c i • L i) T) :
    ∃ B, RLinEq B 0 ∧ ∀ P : Prime X, π P.val ∈ V.val → 0 ≤ T P + B P := by
  obtain ⟨y,rfl⟩ := Resolution.surjective a x
  choose s hs hs' using fun i => (h i).2.2 V y hv
  choose E hE _ using fun i => principalExists (a.pull.symm (s i))
    ((map_ne_zero a.pull.symm).mpr (hs' i).1)
  refine ⟨∑ i, c i • E i,⟨n,c,E,fun i => ⟨_,hE i⟩,sub_zero _⟩,fun P hp => ?_⟩
  obtain ⟨F,hF⟩ := liftPrime a hx P
  rw [← ht P F hF,Finsupp.finsetSum_apply,Finsupp.finsetSum_apply,← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  have h0 := (unroundedSectionTest _ _ _ _ (hs' i).1).mp (hs i) F (by
    change π (a.f F.val) ∈ V.val
    rwa [hF])
  have he : E i P = ord F (s i) := by
    have h' := Resolution.ord_pull a hx F.val (by rw [hF,P.property]) (a.pull.symm (s i))
    rw [hF,a.pull.apply_symm_apply] at h'
    rw [(hE i).2,ord,← h']
    rfl
  rw [Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,← mul_add,he]
  rw [Nat.cast_one,one_mul,add_comm] at h0
  exact mul_nonneg (h i).1 h0

lemma lowerMovingTrace {P : LimitProblem π ζ} {S : MovingSequence P} {i : ℕ}
    (a : Modification W X) (hw : IsNormal W.S)
    (V : U.S.affineOpens) (x : W.S) (hv : π (a.f x) ∈ V.val)
    {T : Divisor W} (ht : MovingTrace S i a T) :
    ∃ B, RLinEq B 0 ∧ ∀ Q : Prime W, π (a.f Q.val) ∈ V.val → 0 ≤ T Q + B Q := by
  obtain ⟨Y,b,c,H,hy,hb,hc,hH⟩ := ht
  let q := chainMod c (S.T i).φ.b
  have hp := properPull q hc
  obtain ⟨n,r,A,hr,hA⟩ := generatedPresentation (S.T i).φ.normal (S.T i).free
  choose L hL _ _ using fun j =>
    pullbackExists (S.T i).φ.normal hy q (A j) (Session1.realCartier (hr j).2.1)
  rw [hA] at hp
  have hd : RCartier (∑ j, r j • A j) := ⟨n,r,A,fun j => (hr j).2.1,rfl⟩
  rw [equalPulls (S.T i).φ.normal hy hd hp (pullsSum q hL r Finset.univ)] at hH
  refine lowerFromGenerated (π := a.f ≫ π) hw b V x hv r L (fun j => ⟨(hr j).1,?_⟩) hH
  have he : b.f ≫ a.f ≫ π = q.f ≫ (S.T i).φ.ρ := by
    change _ = (c.f ≫ (S.T i).φ.b.f) ≫ (S.T i).φ.ρ
    rw [← Category.assoc,hb,Category.assoc,Category.assoc,(S.T i).φ.overBase]
  rw [he]
  exact generatedPull q (S.T i).φ.normal hy (hr j).2 (hL j)

end BCHM.NV
end

/-! An order bound for integral sections implies the corresponding bound
for finite real combinations of principal divisors. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

lemma principalAdd {B E : Divisor X} (hb : RLinEq B 0) (he : RLinEq E 0) :
    RLinEq (B+E) 0 := by
  obtain ⟨m,c,A,ha,hA⟩ := hb
  obtain ⟨n,d,G,hg,hG⟩ := he
  refine ⟨m+n,Fin.append c d,Fin.append A G,?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left j => simpa using ha j
    | right j => simpa using hg j
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,← hA,← hG,sub_zero]

private lemma preserveOrder {G B : Divisor X} (hg : Cartier G) (hb : RLinEq B 0)
    (V : X.S.Opens) (h : ∀ P : Prime X, P.val ∈ V → 0 ≤ G P + B P)
    (Q : Prime X) (C : ℕ) (hQ : (C : ℝ) < B Q) :
    ∃ (m : ℕ) (s : X.F), 0 < m ∧ s ≠ 0 ∧ IsSection G V m s ∧ (C : ℤ)*m < ord Q s := by
  obtain ⟨r,c,A,ha,hA⟩ := hb
  choose t ht using ha
  let H := G+B
  let S := insert (1 : ℝ) (insert (B Q-C) ((H.support.image H).filter (0 < ·)))
  obtain ⟨φ,n,hφ,hn⟩ := integerFunctional (Fin.cons 1 c) S (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact one_pos
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact sub_pos.mpr hQ
    exact (Finset.mem_filter.mp hx).2)
  let m := (n 0).toNat
  have h₁ : φ 1 = n 0 := hn 0
  have hm : 0 < n 0 := by
    have hp := hφ 1 (Finset.mem_insert_self _ _)
    rw [h₁] at hp
    exact_mod_cast hp
  have hm' : φ 1 = m := by
    rw [h₁]
    exact_mod_cast (Int.toNat_of_nonneg hm.le).symm
  let s := ∏ i, t i ^ n i.succ
  have hs : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (ht i).1
  have hB (P : Prime X) : φ (B P) = (ord P s : ℚ) := by
    have hb' : B P = ∑ i, c i * (ord P (t i) : ℝ) := by
      rw [sub_zero] at hA
      rw [hA,Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finsupp.smul_apply,smul_eq_mul,(ht i).2]
    rw [hb']
    exact integerOrder c φ (fun i => n i.succ) (fun i => hn i.succ) t (fun i => (ht i).1) P
  have hc (a : ℤ) : φ (a : ℝ) = (a : ℚ) * m := by
    rw [← mul_one (a : ℝ),← zsmul_eq_mul,map_zsmul,hm',zsmul_eq_mul]
  refine ⟨m,s,by unfold m; omega,hs,(unroundedSectionTest _ _ _ _ hs).mpr ?_,?_⟩
  · intro P hp
    have hp' : 0 ≤ φ (H P) := by
      by_cases hz : H P = 0
      · simp [hz]
      exact (hφ _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem H (Finsupp.mem_support_iff.mpr hz),
          lt_of_le_of_ne (h P hp) (Ne.symm hz)⟩)))).le
    obtain ⟨a,ha⟩ := Session1.coeff_integer hg P
    rw [show H P = G P + B P from rfl,map_add,hB,ha,hc,add_comm,mul_comm (a:ℚ)] at hp'
    rw [ha]
    exact_mod_cast hp'
  have hp := hφ (B Q-C) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  rw [map_sub,hB,← Int.cast_natCast C,hc,sub_pos] at hp
  exact_mod_cast hp

lemma horizontalRealOrder [IsAlgClosed k] (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (Q : Prime X) (hQ : π Q.val = genericPoint U.S)
    (V : U.S.affineOpens) (hv : π Q.val ∈ V.val) {G : Divisor X} (hg : Generated π G) :
    ∃ C : ℝ, ∀ B : Divisor X, RLinEq B 0 →
      (∀ P : Prime X, π P.val ∈ V.val → 0 ≤ G P + B P) → B Q ≤ C := by
  obtain ⟨C,hC⟩ := horizontalOrder hπ hx Q hQ V hv hg
  refine ⟨C, fun B hb h => le_of_not_gt fun hgt => ?_⟩
  obtain ⟨m,s,hm,hs,hsec,ht⟩ := preserveOrder hg.1 hb (π ⁻¹ᵁ V.val) h Q C hgt
  exact ht.not_ge (hC m hm s hs hsec)

end BCHM.NV
end
