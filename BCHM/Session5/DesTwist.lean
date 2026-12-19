module

public import BCHM.Session5.DesProper
public import BCHM.Session1.BBAffine
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.Minimal
import Mathlib.Order.PiLex
import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic.Linarith
import BCHM.Session5.Residues
import BCHM.Session5.SectionCharts
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import BCHM.Session5.Generation
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Ring
import BCHM.Session1.ChartClearing
import BCHM.Session5.DesGenerated
import Mathlib.Tactic.Abel

/-! Standard monomials for the generic homogeneous coordinate algebra.
Dickson's lemma gives finitely many rewriting rules. The quotient map is
evaluation at the homogeneous coordinates, so we need no presentation of
the defining ideal. -/

@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.NV.Standard
variable {K F : Type u} [Field K] [Field F] [Algebra K F] {n : ℕ}

abbrev Exps (n : ℕ) := Fin n → ℕ
def deg (e : Exps n) := ∑ i, e i
def mon (s : Fin n → F) (e : Exps n) := ∏ i, s i ^ e i
lemma degAdd (e f : Exps n) : deg (e+f) = deg e + deg f :=
  by simp [deg,Finset.sum_add_distrib]
lemma monAdd (s : Fin n → F) (e f : Exps n) : mon s (e+f) = mon s e * mon s f :=
  by simp [mon,pow_add,Finset.prod_mul_distrib]

variable (K) in
def Bad (s : Fin n → F) (e : Exps n) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (t : ι → Exps n) (c : ι → K),
    (∀ i, deg (t i) = deg e ∧ toLex (t i) < toLex e) ∧
      mon s e = ∑ i, c i • mon s (t i)

variable (K) in
def Good (s : Fin n → F) (d : ℕ) := {e : Exps n // deg e = d ∧ ¬ Bad K s e}

lemma leDeg (e : Exps n) (i : Fin n) : e i ≤ deg e :=
  Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

variable (K) in
instance (s : Fin n → F) (d : ℕ) : Fintype (Good K s d) := by
  let f (e : Good K s d) (i : Fin n) : Fin (d+1) :=
    ⟨e.val i,Nat.lt_succ_of_le ((leDeg e.val i).trans_eq e.property.1)⟩
  exact Fintype.ofInjective f (fun _ _ h => Subtype.ext
    (funext fun i => congrArg Fin.val (congrFun h i)))

variable (K) in
lemma independent (s : Fin n → F) (d : ℕ) :
    LinearIndependent K (fun e : Good K s d => mon s e.val) := by
  rw [linearIndependent_iff']
  intro S c h j hj
  by_contra hn
  let T := S.filter (fun i => c i ≠ 0)
  obtain ⟨e,he,hmax⟩ := Finset.exists_max_image T (fun i => toLex i.val)
    ⟨j,Finset.mem_filter.mpr ⟨hj,hn⟩⟩
  have hc := (Finset.mem_filter.mp he).2
  have hsum : ∑ i ∈ T, c i • mon s i.val = 0 := by
    rw [← h]
    exact Finset.sum_subset (Finset.filter_subset ..) fun i hi ht => by
      have : c i = 0 := by_contra fun h' => ht (Finset.mem_filter.mpr ⟨hi,h'⟩)
      rw [this,zero_smul]
  have hu : ∑ i ∈ T.erase e, c i • mon s i.val = -(c e • mon s e.val) := by
    apply eq_neg_of_add_eq_zero_left
    rwa [Finset.sum_erase_add _ _ he]
  apply e.property.2
  refine ⟨↥(T.erase e),inferInstance,fun i => i.val.val,fun i => -(c e)⁻¹ * c i.val,
    fun i => ⟨i.val.property.1.trans e.property.1.symm,?_⟩,?_⟩
  · obtain ⟨hne,hi⟩ := Finset.mem_erase.mp i.property
    exact lt_of_le_of_ne (hmax _ hi) (fun h => hne (Subtype.ext (toLex.injective h)))
  change mon s e.val = ∑ i ∈ (T.erase e).attach, (-(c e)⁻¹ * c i.val) • mon s i.val.val
  simp only [mul_smul,← Finset.smul_sum]
  rw [Finset.sum_attach _ (fun i => c i • mon s i.val),hu,neg_smul,smul_neg,neg_neg,inv_smul_smul₀ hc]

variable (K) in
lemma coordinates (s : Fin n → F) (d : ℕ) :
    ∃ ρ : Good K s d → (F →ₗ[K] K), ∀ i j, ρ i (mon s j.val) = if i = j then 1 else 0 := by
  let m : Good K s d → F := fun e => mon s e.val
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective (Finsupp.linearCombination K m)
    (linearIndependent_iff_ker.mp (independent K s d))
  refine ⟨fun i => (Finsupp.lapply i).comp g,fun i j => ?_⟩
  have h := DFunLike.congr_fun hg (Finsupp.single j (1 : K))
  simp only [LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul,LinearMap.id_apply] at h
  change g (m j) i = _
  rw [h,Finsupp.single_apply]
  simp [eq_comm]

variable (K) in
lemma finiteBad (s : Fin n → F) : {e | Minimal (Bad K s) e}.Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro e he f hf hne hle
  exact hne (hf.eq_of_le he.1 hle)

def wt (a : ℕ) (e : Exps n) := ∑ i, e i * (a+2)^(n-1-i.val)
lemma wtAdd (a : ℕ) (e f : Exps n) : wt a (e+f) = wt a e + wt a f :=
  by simp [wt,add_mul,Finset.sum_add_distrib]

lemma wtBound (a : ℕ) (e : Exps n) : wt a e ≤ (a+2)^n * deg e := by
  unfold wt deg
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

def Weights (n : ℕ) : Prop :=
  ∀ a (e f : Exps n), (∀ i, e i ≤ a) → (∀ i, f i ≤ a) → toLex e < toLex f → wt a e < wt a f

variable (K) in
lemma rules (s : Fin n → F) (hw : Weights n) :
    ∃ (a : ℕ) (S : Set K), S.Finite ∧ ∀ e, Bad K s e →
      ∃ (ι : Type) (_ : Fintype ι) (t : ι → Exps n) (c : ι → K),
        (∀ i, deg (t i) = deg e ∧ wt a (t i) < wt a e ∧ c i ∈ S) ∧
          mon s e = ∑ i, c i • mon s (t i) := by
  let B := {e | Minimal (Bad K s) e}
  have : Fintype B := (finiteBad K s).fintype
  choose ι hι t c ht hc using fun e : B => e.property.1
  let a := Finset.univ.sup (fun e : B => deg e.val)
  let S : Set K := ⋃ e : B, Set.range (c e)
  refine ⟨a,S,Set.finite_iUnion (fun _ => Set.finite_range _),fun e he => ?_⟩
  obtain ⟨b,hb,hm⟩ := exists_minimal_le_of_wellFoundedLT _ e he
  let p : B := ⟨b,hm⟩
  obtain ⟨u,hu⟩ := exists_add_of_le hb
  have hle : deg b ≤ a := Finset.le_sup (f := fun e : B => deg e.val) (Finset.mem_univ p)
  refine ⟨ι p,hι p,fun i => t p i + u,c p,fun i => ?_,?_⟩
  · have hdeg := (ht p i).1
    have hwt := hw a (t p i) b (fun j => (leDeg _ j).trans (hdeg.le.trans hle))
      (fun j => (leDeg _ j).trans hle) (ht p i).2
    rw [hu,degAdd,degAdd,wtAdd,wtAdd]
    exact ⟨congrArg (· + deg u) hdeg,Nat.add_lt_add_right hwt _,Set.mem_iUnion.mpr
      ⟨p,Set.mem_range_self i⟩⟩
  rw [hu,monAdd,show mon s b = _ from hc p,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by rw [monAdd,smul_mul_assoc])

end BCHM.NV.Standard
end

/-! Bounded degree reduction and reconstruction by standard monomials. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.Standard
variable {k F : Type u} [Field k] [Field F] {V : Variety k} [Algebra V.F F]
    {n : ℕ} {s : Fin n → F} {G : Divisor V} {d : ℕ}

structure System (K : Type u) [Field K] [Algebra K F] (s : Fin n → F) where
  a : ℕ
  S : Set K
  finite : S.Finite
  rules : ∀ e, Bad K s e →
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → Exps n) (c : ι → K),
      (∀ i, deg (t i) = deg e ∧ wt a (t i) < wt a e ∧ c i ∈ S) ∧
        mon s e = ∑ i, c i • mon s (t i)
  ρ : ∀ d, Good K s d → (F →ₗ[K] K)
  basis : ∀ d i j, ρ d i (mon s j.val) = if i = j then 1 else 0

variable (K : Type u) [Field K] [Algebra K F] in
lemma system (s : Fin n → F) (hw : Weights n) : Nonempty (System K s) := by
  obtain ⟨a,S,hf,hr⟩ := rules K s hw
  choose ρ hρ using coordinates K s
  exact ⟨a,S,hf,hr,ρ,hρ⟩

variable (R : System V.F s)

def reconstruct (d : ℕ) : F →ₗ[V.F] F :=
  ∑ i : Good V.F s d, (R.ρ d i).smulRight (mon s i.val)

lemma reconstruct_eq (x : F) :
    reconstruct R d x = ∑ i : Good V.F s d, R.ρ d i x • mon s i.val := by
  simp [reconstruct,LinearMap.sum_apply]

lemma increase {O : V.S.Opens} (hg : 0 ≤ G) {a b : ℕ} (hab : a ≤ b)
    {x : V.F} (h : IsSection G O a x) : IsSection G O b x := by
  by_cases hx : x = 0
  · exact Or.inl hx
  refine (unroundedSectionTest _ _ _ _ hx).mpr fun P hp => ?_
  exact ((unroundedSectionTest _ _ _ _ hx).mp h P hp).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (hg P)) _)

lemma reduce (hv : IsNormal V.S) (hg : 0 ≤ G) (hs : ∀ c ∈ R.S, IsSection G ⊤ 1 c)
    (e : Exps n) (h : deg e = d) :
    reconstruct R d (mon s e) = mon s e ∧
      ∀ i, IsSection G ⊤ (wt R.a e) (R.ρ d i (mon s e)) := by
  induction e using WellFounded.induction (measure (wt R.a)).wf with
  | h e ih =>
    by_cases hb : Bad V.F s e
    · obtain ⟨ι,hι,t,c,ht,he⟩ := R.rules e hb
      have hl (j : ι) := ih (t j) (ht j).2.1 ((ht j).1.trans h)
      constructor
      · rw [he,map_sum]
        exact Finset.sum_congr rfl (fun j _ => by rw [map_smul,(hl j).1])
      intro i
      rw [he,map_sum]
      apply Residues.sumSections hv
      intro j _
      rw [map_smul,smul_eq_mul,mul_comm]
      exact increase hg (Nat.succ_le_of_lt (ht j).2.1)
        (sectionMul G ⊤ _ 1 _ _ ((hl j).2 i) (hs _ (ht j).2.2))
    let j : Good V.F s d := ⟨e,h,hb⟩
    change reconstruct R d (mon s j.val) = mon s j.val ∧
      ∀ i, IsSection G ⊤ (wt R.a e) (R.ρ d i (mon s j.val))
    constructor
    · rw [reconstruct_eq,Finset.sum_eq_single j]
      · simp [R.basis]
      · intro i _ hi; simp [R.basis,hi]
      · simp
    intro i
    rw [R.basis]
    split
    · apply (unroundedSectionTest _ _ _ _ one_ne_zero).mpr
      intro P _
      simpa [ord] using mul_nonneg (Nat.cast_nonneg (wt R.a e) : (0:ℝ) ≤ _) (hg P)
    exact Or.inl rfl

def Controlled (G : Divisor V) (O : V.S.Opens) (d : ℕ) (x : F) : Prop :=
  reconstruct R d x = x ∧ ∀ i, IsSection G O (((R.a+2)^n + 1)*d) (R.ρ d i x)

lemma controlledZero (G : Divisor V) (O : V.S.Opens) (d : ℕ) :
    Controlled R G O d 0 := by
  exact ⟨map_zero _,fun i => Or.inl (map_zero _)⟩

lemma controlledAdd (hv : IsNormal V.S) {O : V.S.Opens} {x y : F}
    (hx : Controlled R G O d x) (hy : Controlled R G O d y) :
    Controlled R G O d (x+y) := by
  exact ⟨by rw [map_add,hx.1,hy.1],fun i => by
    rw [map_add]; exact Residues.addSections hv (hx.2 i) (hy.2 i)⟩

lemma controlledScalar {O : V.S.Opens} {x : F} (hx : Controlled R G O d x)
    (t : V.F) (ht : IsSection G O 0 t) : Controlled R G O d (t • x) := by
  refine ⟨by rw [map_smul,hx.1],fun i => ?_⟩
  rw [map_smul,smul_eq_mul]
  simpa only [zero_add] using sectionMul G O 0 _ _ _ ht (hx.2 i)

lemma controlledMon (hv : IsNormal V.S) (hg : 0 ≤ G)
    (hs : ∀ c ∈ R.S, IsSection G ⊤ 1 c) (e : Exps n) (h : deg e = d) (hd : 0 < d)
    {c : V.F} (hc : IsSection G ⊤ 1 c) (O : V.S.Opens) :
    Controlled R G O d (c • mon s e) := by
  obtain ⟨hr,hρ⟩ := reduce R hv hg hs e h
  refine ⟨by rw [map_smul,hr],fun i => ?_⟩
  rw [map_smul,smul_eq_mul]
  have hl : 1 + wt R.a e ≤ ((R.a+2)^n+1)*d := by
    rw [add_mul,one_mul]
    have hh := wtBound R.a e
    rw [h] at hh
    omega
  have h' := increase hg hl (sectionMul G ⊤ 1 _ _ _ hc (hρ i))
  exact h'.imp_right fun h' P _ => h' P trivial

end BCHM.NV.Standard

namespace BCHM.NV.Standard
variable {K F : Type u} [Field K] [Field F] [Algebra K F] {n : ℕ} {s : Fin n → F}
    {d a : ℕ} {x y : F} {S T : Set K}

/-- A homogeneous polynomial expression with coefficients taken from a prescribed set. -/
inductive Expr (s : Fin n → F) (d : ℕ) (S : Set K) : F → Prop where
  | term (e : Exps n) (h : deg e = d) (c : K) (hc : c ∈ S) : Expr s d S (c • mon s e)
  | add {u v : F} (hx : Expr s d S u) (hy : Expr s d S v) : Expr s d S (u+v)

lemma Expr.mono (hx : Expr s d S x) (h : S ⊆ T) : Expr s d T x := by
  induction hx with
  | term e he c hc => exact .term e he c (h hc)
  | add _ _ ih ig => exact .add ih ig

lemma Expr.shift (hx : Expr s d S x) (u : Exps n) : Expr s (d+deg u) S (x * mon s u) := by
  induction hx with
  | term e he c hc =>
    rw [smul_mul_assoc,← monAdd]
    exact .term _ (by rw [degAdd,he]) _ hc
  | add _ _ ih ig => rw [add_mul]; exact .add ih ig

lemma Expr.mul (hx : Expr s d S x) (hy : Expr s a T y) :
    Expr s (d+a) (Set.image2 (·*·) S T) (x*y) := by
  induction hx with
  | term e he c hc =>
    induction hy with
    | term f hf b hb =>
      rw [smul_mul_assoc,mul_smul_comm,smul_smul,← monAdd]
      exact .term _ (by rw [degAdd,he,hf]) _ ⟨_,hc,_,hb,rfl⟩
    | add _ _ ih ig => rw [mul_add]; exact .add ih ig
  | add _ _ ih ig => rw [add_mul]; exact .add ih ig

def pure (i : Fin n) (a : ℕ) : Exps n := Pi.single i a

lemma degPure (i : Fin n) (a : ℕ) : deg (pure i a) = a := by
  unfold deg pure
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

lemma monPure (s : Fin n → F) (i : Fin n) (a : ℕ) : mon s (pure i a) = s i ^ a := by
  unfold mon pure
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

lemma Expr.power (hx : Expr s d S x) (i : Fin n) (m : ℕ) : Expr s (d+m) S (x * s i ^ m) := by
  simpa only [degPure,monPure] using hx.shift (pure i m)

lemma chartExpr (i : Fin n) (hs : s i ≠ 0)
    (hx : x ∈ Algebra.adjoin K (Set.range fun j => s j / s i)) :
    ∃ (m : ℕ) (S : Set K), S.Finite ∧ Expr s m S (x * s i ^ m) := by
  induction hx using Algebra.adjoin_induction with
  | mem t ht =>
    obtain ⟨j,rfl⟩ := ht
    refine ⟨1,{1},Set.finite_singleton _,?_⟩
    simpa [monPure,hs] using
      (Expr.term (s := s) (pure j 1) (degPure j 1) (1:K) (Set.mem_singleton _))
  | algebraMap c =>
    refine ⟨0,{c},Set.finite_singleton _,?_⟩
    simpa [monPure,Algebra.smul_def] using
      (Expr.term (s := s) (pure i 0) (degPure i 0) c (Set.mem_singleton _))
  | add u v _ _ hu hv =>
    obtain ⟨m,S,hS,hm⟩ := hu
    obtain ⟨a,T,hT,ha⟩ := hv
    refine ⟨m+a,S ∪ T,hS.union hT,?_⟩
    rw [add_mul]
    apply Expr.add
    · rw [pow_add,← mul_assoc]
      exact (hm.power i a).mono Set.subset_union_left
    rw [Nat.add_comm,pow_add,← mul_assoc]
    exact (ha.power i m).mono Set.subset_union_right
  | mul u v _ _ hu hv =>
    obtain ⟨m,S,hS,hm⟩ := hu
    obtain ⟨a,T,hT,ha⟩ := hv
    refine ⟨m+a,_,hS.image2 (·*·) hT,?_⟩
    rw [pow_add,mul_mul_mul_comm]
    exact hm.mul ha

lemma highExpr (s : Fin n → F) (hs : ∀ i, s i ≠ 0)
    (hx : ∀ i, x / (s i)^d ∈ Algebra.adjoin K (Set.range fun j => s j / s i)) :
    ∃ (N : ℕ) (S : Set K), S.Finite ∧ ∀ u, N ≤ deg u → Expr s (d+deg u) S (x * mon s u) := by
  choose m S hS hm using fun i => chartExpr i (hs i) (hx i)
  refine ⟨1+∑ i, m i,⋃ i, S i,Set.finite_iUnion hS,fun u hu => ?_⟩
  obtain ⟨i,hi⟩ : ∃ i, m i ≤ u i := by
    by_contra! h
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).le)
    unfold deg at hu
    omega
  have hle : pure i (m i) ≤ u := by
    intro j
    by_cases he : j = i
    · simpa [he,pure] using hi
    simp [pure,he]
  obtain ⟨v,hv⟩ := exists_add_of_le hle
  have hh := (hm i).power i d
  rw [mul_right_comm,div_mul_cancel₀ _ (pow_ne_zero d (hs i)),Nat.add_comm] at hh
  rw [hv,degAdd,monAdd,degPure,monPure,← mul_assoc,← Nat.add_assoc]
  exact (hh.shift v).mono (Set.subset_iUnion S i)

end BCHM.NV.Standard
end

/-! On an affine coordinate patch, functions regular on the generic
fibre belong to the algebra generated by the patch coordinates over
the function field of the base. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.Standard
variable {k : Type u} [Field k] {W V : Variety k} {f : W.S ⟶ V.S}
    [Algebra V.F W.F]
attribute [local instance] Variety.scalars

def Compat (f : W.S ⟶ V.S) : Prop :=
  ∀ (x : W.S) (a : V.S.presheaf.stalk (f x)),
    algebraMap V.F W.F (algebraMap (V.S.presheaf.stalk (f x)) V.S.functionField a) =
      algebraMap (W.S.presheaf.stalk x) W.S.functionField (f.stalkMap x a)

lemma Compat.section (h : Compat f)
    {O : V.S.Opens} [Nonempty O] [Nonempty (f ⁻¹ᵁ O)] (a : Γ(V.S,O)) :
    algebraMap V.F W.F (V.S.germToFunctionField O a) =
      W.S.germToFunctionField (f ⁻¹ᵁ O) (f.app O a) := by
  obtain ⟨x,hx⟩ := Classical.arbitrary (f ⁻¹ᵁ O)
  rw [← V.S.algebraMap_germ_eq_germToFunctionField (x := f x) hx,
    h,f.germ_stalkMap_apply O x hx,W.S.algebraMap_germ_eq_germToFunctionField hx]

lemma Compat.scalar (h : Compat f) (hf : f ≫ V.toSpec = W.toSpec) (b : k) :
    algebraMap V.F W.F (algebraMap k V.F b) = algebraMap k W.F b := by
  let a := (Scheme.ΓSpecIso (.of k)).inv b
  have : Nonempty (f ⁻¹ᵁ (⊤ : V.S.Opens)) := by rw [Scheme.Hom.preimage_top]; infer_instance
  change algebraMap V.F W.F (V.S.germToFunctionField ⊤ (V.toSpec.appTop a)) =
    W.S.germToFunctionField ⊤ (W.toSpec.appTop a)
  rw [h.section (O := ⊤) (V.toSpec.appTop a),← hf]
  rfl

lemma affineFraction {O : W.S.Opens} [Nonempty O] (ho : IsAffineOpen O) (x : O)
    (a : W.S.presheaf.stalk x.val) :
    ∃ (u v : Γ(W.S,O)), v ∉ (ho.primeIdealOf x).asIdeal ∧
      (algebraMap (W.S.presheaf.stalk x.val) W.S.functionField a) *
        W.S.germToFunctionField O v = W.S.germToFunctionField O u ∧
      (¬ IsUnit a → u ∈ (ho.primeIdealOf x).asIdeal) := by
  let T := W.S.presheaf.stalk x.val
  let S := (ho.primeIdealOf x).asIdeal.primeCompl
  have : IsLocalization S T := ho.isLocalization_stalk x
  obtain ⟨⟨u,v⟩,he⟩ := IsLocalization.surj S a
  change a * W.S.presheaf.germ O x.val x.property v.val =
    W.S.presheaf.germ O x.val x.property u at he
  refine ⟨u,v.val,v.property,?_,fun h => ?_⟩
  · rw [← W.S.algebraMap_germ_eq_germToFunctionField x.property,
      ← W.S.algebraMap_germ_eq_germToFunctionField x.property,← map_mul,he]
  by_contra hn
  have hu := (W.S.mem_basicOpen u _ x.property).mp
    ((ho.mem_basicOpen_iff_notMem_primeIdealOf x u).mpr hn)
  rw [← he] at hu
  exact h (isUnit_of_mul_isUnit_left hu)

lemma genericAlgebra (h : Compat f) {O : W.S.Opens} [Nonempty O] (ho : IsAffineOpen O)
    (B : Subalgebra V.F W.F) (hb : ∀ u, W.S.germToFunctionField O u ∈ B)
    (z : W.F) (hz : ∀ x : O, f x.val = genericPoint V.S →
      ∃ a : W.S.presheaf.stalk x.val, algebraMap _ W.S.functionField a = z) : z ∈ B := by
  let φ : Γ(W.S,O) →+* B := (W.S.germToFunctionField O).hom.codRestrict B hb
  let I : Ideal B :=
    { carrier := {b | z * b.val ∈ B}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        change z * (x.val+y.val) ∈ B
        rw [mul_add]
        exact B.add_mem hx hy
      smul_mem' := fun r b hb => by
        change z * (r.val*b.val) ∈ B
        rw [mul_left_comm]
        exact B.mul_mem r.property hb }
  suffices I = ⊤ by
    have hm : (1:B) ∈ I := by rw [this]; exact Submodule.mem_top
    change z * (1 : W.F) ∈ B at hm
    simpa using hm
  by_contra hn
  obtain ⟨P,hp,hle⟩ := Ideal.exists_le_maximal I hn
  let p : PrimeSpectrum Γ(W.S,O) := ⟨P.comap φ,inferInstance⟩
  obtain ⟨x,hx⟩ := ho.isoSpec.hom.surjective p
  have he : (ho.primeIdealOf x).asIdeal = P.comap φ := congrArg PrimeSpectrum.asIdeal hx
  have hg : f x.val = genericPoint V.S := by
    by_contra hne
    let y := f x.val
    let A : V.S.Opens := ⟨(closure ({y} : Set V.S))ᶜ,isClosed_closure.isOpen_compl⟩
    have ha : genericPoint V.S ∈ A := fun h => hne
      ((specializes_iff_mem_closure.mpr h).antisymm (genericPoint_specializes y)).eq
    obtain ⟨U,hU,hy,_⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ (⊤:V.S.Opens) from trivial)
    obtain ⟨q,hq,hq'⟩ := hU.exists_basicOpen_le (V := A) ⟨_,ha⟩
      ((genericPoint_specializes y).mem_open U.isOpen hy)
    let a := V.S.presheaf.germ U y hy q
    have hn : ¬ IsUnit a := fun ht => hq ((V.S.mem_basicOpen q _ hy).mpr ht)
      (subset_closure (Set.mem_singleton _))
    have : Nonempty U := ⟨⟨y,hy⟩⟩
    have ht : algebraMap (V.S.presheaf.stalk y) V.S.functionField a ≠ 0 := by
      unfold a
      rw [V.S.algebraMap_germ_eq_germToFunctionField hy,
        ← V.S.algebraMap_germ_eq_germToFunctionField (V.S.basicOpen_le q hq')]
      exact Scheme.algebraMap_functionField_ne_zero
        ((V.S.mem_basicOpen q _ (V.S.basicOpen_le q hq')).mp hq').ne_zero
    obtain ⟨u,v,hv,heq,hu⟩ := affineFraction ho x (f.stalkMap x.val a)
    have hu' := hu (fun ht => hn (isUnit_of_map_unit (f.stalkMap x.val).hom _ ht))
    rw [he] at hu' hv
    let c := algebraMap (V.S.presheaf.stalk y) V.S.functionField a
    have hm : algebraMap V.F B c * φ v = φ u := by
      apply Subtype.ext
      change algebraMap V.F W.F c * W.S.germToFunctionField O v = W.S.germToFunctionField O u
      rw [show algebraMap V.F W.F c = _ from h x.val a]
      exact heq
    have hpu : φ u ∈ P := hu'
    rw [← hm] at hpu
    rcases hp.isPrime.mem_or_mem hpu with hm'|hm'
    · exact hp.ne_top (P.eq_top_of_isUnit_mem hm' ((isUnit_iff_ne_zero.mpr ht).map _))
    exact hv hm'
  obtain ⟨a,ha⟩ := hz x hg
  obtain ⟨u,v,hv,hz,_⟩ := affineFraction ho x a
  rw [he] at hv
  rw [ha] at hz
  exact hv (hle (show φ v ∈ I from by
    change z * W.S.germToFunctionField O v ∈ B
    rw [hz]
    exact hb u))

end BCHM.NV.Standard

namespace BCHM.NV.Standard
variable {k : Type u} [Field k] {W V : Variety k} {f : W.S ⟶ V.S}
    [Algebra V.F W.F] {A : Divisor W} {n : ℕ} {s : Fin n → W.F}
attribute [local instance] Variety.scalars

lemma quotientGerm (hw : IsNormal W.S) {O : W.S.Opens} {x : W.S}
    (hx : x ∈ O) {z : W.F} {d : ℕ} (hz : IsSection A O d z)
    {t : W.F} (hg : GeneratesAt A 1 t x) :
    ∃ a : W.S.presheaf.stalk x, algebraMap _ W.S.functionField a = z / t^d := by
  obtain ⟨ht,U,hx',hu⟩ := hg
  let L := O ⊓ U
  have hxL : x ∈ L := ⟨hx,hx'⟩
  have : Nonempty L := ⟨⟨_,hxL⟩⟩
  have hr (P : Prime W) (hp : P.val ∈ L) : 0 ≤ ord P (z / t^d) := by
    by_cases h0 : z = 0
    · simp [h0,ord]
    have h₁ := (unroundedSectionTest _ _ _ _ h0).mp hz P hp.1
    have h₂ := hu P hp.2
    rw [Nat.cast_one,one_mul] at h₂
    unfold ord at *
    rw [Scheme.ord_div _ h0 (pow_ne_zero _ ht),Scheme.ord_pow]
    have h : (0:ℝ) ≤ Scheme.ord z P.val - (d:ℝ)*Scheme.ord t P.val := by
      linarith only [h₁,congrArg (fun a : ℝ => (d:ℝ)*a) h₂]
    exact_mod_cast h
  obtain ⟨q,hq,_⟩ := regularInCodimensionOne hw L _ hr
  exact ⟨W.S.presheaf.germ L x hxL q,by rw [W.S.algebraMap_germ_eq_germToFunctionField hxL,hq]⟩

def Charts (A : Divisor W) (s : Fin n → W.F) : Prop :=
  (∀ i, s i ≠ 0 ∧ IsSection A ⊤ 1 (s i)) ∧
  (∀ x : W.S, ∃ i, GeneratesAt A 1 (s i) x) ∧
  ∀ i, ∃ (O : W.S.Opens) (_ : Nonempty O), IsAffineOpen O ∧
    (∀ x : W.S, x ∈ O ↔ GeneratesAt A 1 (s i) x) ∧
    Set.range (fun y : Γ(W.S, O) => W.S.germToFunctionField O y) =
      ↑(Algebra.adjoin k (Set.range fun j => s j / s i))

/-- For a proper map, chart ratios need only generate after adjoining
the function field of the base. -/
def RelativeCharts (f : W.S ⟶ V.S) (A : Divisor W) (s : Fin n → W.F) : Prop :=
  (∀ i, s i ≠ 0 ∧ IsSection A ⊤ 1 (s i)) ∧
  (∀ x : W.S, ∃ i, GeneratesAt A 1 (s i) x) ∧
  ∀ i, ∀ U : V.S.Opens, genericPoint V.S ∈ U →
    ∀ (d : ℕ) (x : W.F), IsSection A (f ⁻¹ᵁ U) d x →
      x / (s i)^d ∈ Algebra.adjoin V.F (Set.range fun j => s j / s i)

lemma Charts.relative (ha : Charts A s) (h : Compat f) (hf : f ≫ V.toSpec = W.toSpec)
    (hw : IsNormal W.S) : RelativeCharts f A s := by
  refine ⟨ha.1,ha.2.1,fun i U hu d x hx => ?_⟩
  obtain ⟨O,_,ho,hg,he⟩ := ha.2.2 i
  apply genericAlgebra h ho
  · intro a
    have hm : W.S.germToFunctionField O a ∈ Algebra.adjoin k (Set.range fun j => s j / s i) := by
      change _ ∈ (Algebra.adjoin k (Set.range fun j => s j / s i) : Set W.F)
      rw [← he]
      exact ⟨a,rfl⟩
    generalize W.S.germToFunctionField O a = u at hm ⊢
    induction hm using Algebra.adjoin_induction with
    | mem t ht => exact Algebra.subset_adjoin ht
    | algebraMap c => rw [← h.scalar hf c]; exact Subalgebra.algebraMap_mem _ _
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | mul _ _ _ _ hx hy => exact mul_mem hx hy
  intro p hp
  exact quotientGerm hw (show p.val ∈ f ⁻¹ᵁ U by change f p.val ∈ U; rwa [hp]) hx ((hg _).mp p.property)

lemma genericExpr
    (ha : RelativeCharts f A s) {U : V.S.Opens} (hu : genericPoint V.S ∈ U)
    {d : ℕ} {x : W.F} (hx : IsSection A (f ⁻¹ᵁ U) d x) :
    ∃ (N : ℕ) (S : Set V.F), S.Finite ∧ ∀ u, N ≤ deg u → Expr s (d+deg u) S (x * mon s u) := by
  apply highExpr s (fun i => (ha.1 i).1)
  exact fun i => ha.2.2 i U hu d x hx

end BCHM.NV.Standard
end

/-! Uniform coordinate bounds on a fixed affine chart of the base. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Standard
open Residues
variable {k : Type u} [Field k] {W V : Variety k} {f : W.S ⟶ V.S}
    {A : Divisor W} {n : ℕ} {s : Fin n → W.F}

lemma finiteChart (hf : ProjectiveOver f) (hw : IsNormal W.S)
    (ha : ∀ x : W.S, ∃ i, GeneratesAt A 1 (s i) x)
    (U : V.S.affineOpens) [Nonempty (f ⁻¹ᵁ U.val)] :
    letI := baseAlgebra f U
    (Submodule.span (weight Γ(V.S,U.val) (Set.range s))
      (progression (fun m => {z | IsSection A (f ⁻¹ᵁ U.val) m z}) 1 0)).FG := by
  let := baseAlgebra f U
  have := isProper_of_isProjectiveMorphism f hf.1
  have := affineNagata V U
  have : Algebra.EssFiniteType Γ(V.S,U.val) W.F := finiteField hf U
  apply finiteProgression Γ(V.S,U.val) _ 1 0 (Set.range s) {1}
    (Set.finite_range _) (Set.finite_singleton _)
  intro L _ i V' y z hc ht hb a x hx
  obtain ⟨p,hp,hr⟩ := centre f U i V' hc
  obtain ⟨j,hj⟩ := ha p
  have hx' : IsSection A (f ⁻¹ᵁ U.val) a x := by
    change IsSection A _ (a*1+0) _ at hx
    simpa using hx
  obtain ⟨b,hb'⟩ := quotientGerm hw hp hx' hj
  have he := (div_eq_iff (pow_ne_zero a hj.1)).mp hb'.symm
  have h := mul_mem (mul_mem (hr b) (pow_mem (ht (s j) (Set.mem_range_self _)) a))
    (hb _ (Set.mem_singleton _))
  rw [he,map_mul,map_pow]
  rw [mul_pow,map_one,one_mul] at h
  simpa only [mul_assoc] using h

variable [Algebra V.F W.F] (R : System V.F s)

lemma controlledExpr (hv : IsNormal V.S) {G : Divisor V} (hg : 0 ≤ G)
    (hs : ∀ c ∈ R.S, IsSection G ⊤ 1 c) {d : ℕ} (hd : 0 < d)
    {S : Set V.F} (hc : ∀ c ∈ S, IsSection G ⊤ 1 c) (O : V.S.Opens)
    {x : W.F} (h : Expr s d S x) : Controlled R G O d x := by
  induction h with
  | term e he c hc' => exact controlledMon R hv hg hs e he hd (hc c hc') O
  | add _ _ ih ig => exact controlledAdd R hv ih ig

lemma controlChart (h : Compat f) (hf : ProjectiveOver f) (hw : IsNormal W.S)
    (hv : IsNormal V.S) (ha : RelativeCharts f A s)
    (U : V.S.affineOpens) [Nonempty (f ⁻¹ᵁ U.val)] (hu : genericPoint V.S ∈ U.val) :
    ∃ (N : ℕ) (S : Set V.F), S.Finite ∧ ∀ G : Divisor V, 0 ≤ G →
      (∀ c ∈ S, IsSection G ⊤ 1 c) → ∀ d ≥ N, ∀ x, IsSection A (f ⁻¹ᵁ U.val) d x →
        Controlled R G U.val d x := by
  let := baseAlgebra f U
  have : Nonempty U.val := ⟨⟨_,hu⟩⟩
  obtain ⟨T,ht,hT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp (finiteChart hf hw ha.2.1 U)
  choose m x hx he using fun t : T => ht t.property
  have hm (t) : IsSection A (f ⁻¹ᵁ U.val) (m t) (x t) := by
    have h' : IsSection A _ (m t*1+0) _ := hx t
    simpa using h'
  choose M S hS hs using fun t => genericExpr ha hu (hm t)
  let N := 1 + Finset.univ.sup (fun t => m t + M t)
  let Z := R.S ∪ ⋃ t, S t
  refine ⟨N,Z,R.finite.union (Set.finite_iUnion hS),fun G hg hc d hd z hz => ?_⟩
  let P (p : W.F[X]) := ∀ (a : ℕ) (u : Exps n), a + deg u = d →
    Controlled R G U.val d (p.coeff a * mon s u)
  have hp : P (monomial d z) := by
    have hm' : monomial d z ∈ Submodule.span (weight Γ(V.S,U.val) (Set.range s))
        (T : Set W.F[X]) := by
      rw [← hT]
      exact Submodule.subset_span ⟨d,z,by simpa using hz,rfl⟩
    refine spanPeriodInduction (Set.range s) _ P ?_ ?_ ?_ ?_ ?_ hm'
    · intro p hp a u heq
      let t : T := ⟨p,hp⟩
      have e : monomial (m t) (x t) = p := he t
      rw [← e]
      by_cases he' : m t = a
      · subst a
        rw [coeff_monomial_same]
        have hle : m t + M t ≤ Finset.univ.sup (fun t => m t + M t) :=
          Finset.le_sup (f := fun t => m t + M t) (Finset.mem_univ t)
        have hN : M t ≤ deg u := by unfold N at hd; omega
        have hd' : 0 < d := by unfold N at hd; omega
        have hex := hs t u hN
        rw [heq] at hex
        exact controlledExpr R hv hg (fun c h' => hc c (Or.inl h')) hd'
          (fun c h' => hc c (Or.inr (Set.mem_iUnion.mpr ⟨t,h'⟩))) U.val hex
      rw [coeff_monomial,Finsupp.single_eq_of_ne (Ne.symm he'),zero_mul]
      exact controlledZero R _ _ _
    · intro a u _
      rw [coeff_zero,zero_mul]
      exact controlledZero R _ _ _
    · intro p q hp hq a u hu
      rw [coeff_add,add_mul]
      exact controlledAdd R hv (hp a u hu) (hq a u hu)
    · intro c p hp a u hu'
      rw [AddMonoidAlgebra.coeff_smul_apply,smul_mul_assoc]
      have h' := controlledScalar R (hp a u hu') _ (scalarSection (D := G) c)
      rw [Algebra.smul_def,h.section] at h'
      exact h'
    · rintro _ ⟨j,rfl⟩ p hp a u hu'
      cases a with
      | zero =>
        rw [mul_assoc,coeff_C_mul,coeff_X_mul_zero,mul_zero,zero_mul]
        exact controlledZero R _ _ _
      | succ a =>
        rw [mul_assoc,coeff_C_mul,coeff_X_mul]
        have h' := hp a (pure j 1+u) (by rw [degAdd,degPure]; omega)
        rw [monAdd,monPure,pow_one,← mul_assoc,mul_comm _ (s j)] at h'
        exact h'
  simpa [mon] using hp d 0 (by simp [deg])

end BCHM.NV.Standard
end

/-! A common multiple of the very ample class controls the poles of a
finite set of generic coefficients, even on a nonproper base. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.Standard
open Session1
variable {k : Type u} [Field k] {V : Variety k} {G H : Divisor V}

lemma chartsAffine (hh : VeryAmple H) : BB.AffineSystem H := by
  obtain ⟨hc,n,s,hs,hg,ho⟩ := hh
  refine ⟨hc,fun x => ?_⟩
  obtain ⟨i,hi⟩ := hg x
  obtain ⟨U,_,hu,hU,_⟩ := ho i
  exact ⟨s i,U,(hU _).mpr hi,(hs i).1,(hs i).2,hu,hU⟩

private lemma clearOne (hh : BB.AffineSystem H) (c : V.F) :
    ∃ (r : ℕ) (s : V.F), 0 < r ∧ s ≠ 0 ∧ IsSection H ⊤ r s ∧ IsSection H ⊤ r (s*c) := by
  obtain ⟨t,U,hi,hn,ht,hu,hU⟩ := hh.2 (genericPoint V.S)
  have : Nonempty U := ⟨⟨_,hi⟩⟩
  by_cases hc : c = 0
  · exact ⟨1,_,one_pos,hn,ht,Or.inl (by rw [hc,mul_zero])⟩
  have := functionField_isFractionRing_of_isAffineOpen V.S U hu
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective Γ(V.S,U) c
  let z (u : Γ(V.S,U)) := algebraMap Γ(V.S,U) V.S.functionField u
  change z a / z b = c at e
  have h := div_ne_zero_iff.mp (e.trans_ne hc)
  have hj (u : Γ(V.S,U)) (hu' : z u ≠ 0) :
      ∃ m, IsSection H ⊤ m (z u * t ^ m) := by
    obtain ⟨m,hm⟩ := clear_poles (V := U) (W := ⊤) 0 H (z u) t hu' hn (by
      intro P hp
      rw [Finsupp.zero_apply,add_zero]
      exact_mod_cast Scheme.ord_algebraMap_section_nonneg (U := U) ⟨P.val,hp⟩
        (show u ≠ 0 from fun h => hu' (by simp [z,h]))) (by
      intro P hp
      obtain ⟨_,_,h',ht'⟩ := (hU P.val).mp hp
      simpa using ht' P h') (by
      intro P hp hP
      simpa using generator_boundary hn ht P hp (fun h => hP ((hU _).mpr h)))
    exact ⟨m,(unroundedSectionTest _ _ _ _ (mul_ne_zero hu' (pow_ne_zero m hn))).mpr
      (fun P hp => by simpa [Finsupp.smul_apply,nsmul_eq_mul] using hm P hp)⟩
  obtain ⟨m,hm⟩ := hj a h.1
  obtain ⟨l,hl⟩ := hj b h.2
  have grow (r p : ℕ) (hr : r ≤ p) (u : V.F) (h : IsSection H ⊤ r (u*t^r)) :
      IsSection H ⊤ p (u*t^p) := by
    obtain ⟨q,rfl⟩ := exists_add_of_le hr
    rw [pow_add,← mul_assoc]
    apply sectionMul _ _ _ _ _ _ h
    clear hr
    induction q with
    | zero => exact (unroundedSectionTest _ _ _ _ (pow_ne_zero 0 hn)).mpr fun P _ => by simp [ord]
    | succ q ih => rw [pow_succ]; exact sectionMul _ _ _ _ _ _ ih ht
  let r := m+l+1
  refine ⟨r,z b*t^r,by unfold r; omega,mul_ne_zero h.2 (pow_ne_zero _ hn),
    grow l r (by unfold r; omega) _ hl,?_⟩
  rw [mul_right_comm,← e,mul_div_cancel₀ _ h.2]
  exact grow m r (by unfold r; omega) _ hm

lemma clearFinite (hh : BB.AffineSystem H) (S : Set V.F) (hs : S.Finite) :
    ∃ (r : ℕ) (s : V.F), 0 < r ∧ s ≠ 0 ∧ IsSection H ⊤ r s ∧
      ∀ c ∈ S, IsSection H ⊤ r (s*c) := by
  induction S,hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨r,s,hr,h₀,h,_⟩ := clearOne hh 0
    exact ⟨r,s,hr,h₀,h,by simp⟩
  | @insert c S _ _ ih =>
    obtain ⟨r,s,hr,hs,h₁,h₂⟩ := ih
    obtain ⟨m,t,hm,ht,h₃,h₄⟩ := clearOne hh c
    refine ⟨r+m,s*t,add_pos hr hm,mul_ne_zero hs ht,sectionMul _ _ _ _ _ _ h₁ h₃,fun x hx => ?_⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · rw [mul_assoc]; exact sectionMul _ _ _ _ _ _ h₁ h₄
    rw [mul_right_comm]
    exact sectionMul _ _ _ _ _ _ (h₂ x hx) h₃

lemma dominate (hh : BB.AffineSystem H) (S : Set V.F) (hs : S.Finite) :
    ∃ (r : ℕ) (G : Divisor V), 0 < r ∧ Cartier G ∧ 0 ≤ G ∧ LinEq G (r • H) ∧
      ∀ c ∈ S, IsSection G ⊤ 1 c := by
  obtain ⟨r,s,hr,hs₀,hs',hw⟩ := clearFinite hh S hs
  obtain ⟨E,hE,_⟩ := principalExists s hs₀
  have he : Cartier E := fun _ => ⟨⊤,s,trivial,hs₀,fun P _ => hE.2 P⟩
  refine ⟨r,E+r • H,hr,cartier_add he (cartierNat hh.1 r),?_,⟨s,by rwa [add_sub_cancel_right]⟩,
    fun t ht => ?_⟩
  · intro P
    simpa only [Finsupp.zero_apply,Finsupp.add_apply,hE.2,Finsupp.smul_apply,nsmul_eq_mul] using
      (unroundedSectionTest _ _ _ _ hs₀).mp hs' P trivial
  by_cases hn : t = 0
  · exact Or.inl hn
  apply (unroundedSectionTest _ _ _ _ hn).mpr
  intro P _
  have h := (unroundedSectionTest _ _ _ _ (mul_ne_zero hs₀ hn)).mp (hw t ht) P trivial
  rw [Finsupp.add_apply,hE.2,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul]
  unfold ord at *
  rw [Scheme.ord_mul hs₀ hn,Int.cast_add] at h
  linarith

lemma scaleDoms {r : ℕ} (hg : LinEq G (r • H)) (m : ℕ) :
    LinEq (m • G) ((m*r) • H) := by
  obtain ⟨t,ht⟩ := hg
  refine ⟨t^m,pow_ne_zero _ ht.1,fun P => ?_⟩
  rw [mul_smul,← Nat.cast_smul_eq_nsmul ℝ m,← Nat.cast_smul_eq_nsmul ℝ m,
    ← smul_sub,Finsupp.smul_apply,smul_eq_mul,ht.2,ord,ord,Scheme.ord_pow]
  simp

end BCHM.NV.Standard
end

/-! Clear a local equation over an affine open. At the chosen prime the
clearing factor is a unit, so the bound survives the change of frame. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.Standard
open Session1
variable {k : Type u} [Field k] {W V : Variety k} {f : W.S ⟶ V.S}
    [Algebra V.F W.F] {A : Divisor W} {G H : Divisor V} {n : ℕ} {s : Fin n → W.F}
    {d : ℕ}

lemma clearFrame (h : Compat f) (hφ : ∀ t b, RestrictsFunction f t b ↔ algebraMap V.F W.F t = b)
    (hs : Function.Surjective f) (hw : IsNormal W.S) (hv : IsNormal V.S)
    {L : Divisor V} {D : Divisor W} (hl : Cartier L) (hd : ProperRestriction f L D)
    {x : W.F} (hx : x ≠ 0) (hsec : IsSection (D+d • A) ⊤ 1 x)
    (U : V.S.affineOpens) (p : V.S) (hp : p ∈ U.val) :
    ∃ t : V.F, LocalEquation L p t ∧ IsSection A (f ⁻¹ᵁ U.val) d (t • x) := by
  obtain ⟨O,t,ho,ht,he⟩ := hl p
  obtain ⟨r,hr,hp'⟩ := U.property.exists_basicOpen_le (V := O) ⟨p,ho⟩ hp
  have : Nonempty U.val := ⟨⟨p,hp⟩⟩
  obtain ⟨w,hw'⟩ := hs p
  have : Nonempty (f ⁻¹ᵁ U.val) := ⟨⟨w,by change f w ∈ U.val; rwa [hw']⟩⟩
  let g := V.S.germToFunctionField U.val r
  have hg : g ≠ 0 := (map_ne_zero_iff _ (V.S.germToFunctionField_injective _)).mpr
    (fun h => by rw [h,Scheme.basicOpen_zero] at hp'; exact hp')
  let u := f.app U.val r
  let φ := algebraMap V.F W.F
  have hu : φ g = W.S.germToFunctionField (f ⁻¹ᵁ U.val) u := h.section r
  have hg' := (map_ne_zero φ).mpr hg
  have ht' := (map_ne_zero φ).mpr ht
  have hu' : u ≠ 0 := fun hz => hg' (by rw [hu,hz]; exact map_zero _)
  have hb : W.S.basicOpen u = f ⁻¹ᵁ V.S.basicOpen r := (f.preimage_basicOpen r).symm
  obtain ⟨m,hm⟩ := clear_poles (V := W.S.basicOpen u) (W := f ⁻¹ᵁ U.val)
    (d • A) 0 (φ t * x) (φ g) (mul_ne_zero ht' hx) hg' (by
      intro P hP
      have h0 : f P.val ∈ O := hr (show P.val ∈ f ⁻¹ᵁ V.S.basicOpen r from hb ▸ hP)
      obtain ⟨_,h₀,_,hD⟩ := properFrame hs hv hd φ hφ (x := P.val) ⟨O,h0,ht,he⟩
      have h' := (unroundedSectionTest _ _ _ _ hx).mp hsec P trivial
      rw [Nat.cast_one,one_mul,Finsupp.add_apply,hD P h₀] at h'
      rw [ord,Scheme.ord_mul ht' hx,Int.cast_add]
      unfold ord at h'
      change 0 ≤ (Scheme.ord (φ t) P.val : ℝ) + Scheme.ord x P.val + (d • A) P
      linarith) (by
      intro P hP
      have h' := W.S.basicOpen_le u hP
      rw [hu,ord,Finsupp.zero_apply,add_zero]
      exact_mod_cast Scheme.ord_eq_zero_of_mem_basicOpen ⟨P.val,h'⟩ hP) (by
      intro P hP hn
      have := primeStalkDVR hw P
      have h' := (Scheme.one_le_ord_iff_notMem_basicOpen ⟨P.val,hP⟩ hu').mpr hn
      rw [hu,ord,Finsupp.zero_apply,add_zero]
      exact_mod_cast lt_of_lt_of_le zero_lt_one h')
  refine ⟨t*g^m,⟨V.S.basicOpen r,hp',mul_ne_zero ht (pow_ne_zero _ hg),fun P hP => ?_⟩,?_⟩
  · have h' := V.S.basicOpen_le r hP
    rw [he P (hr hP),ord,ord,Scheme.ord_mul ht (pow_ne_zero _ hg),Scheme.ord_pow]
    have hg0 : Scheme.ord g P.val = 0 := Scheme.ord_eq_zero_of_mem_basicOpen ⟨P.val,h'⟩ hP
    simp [hg0]
  rw [Algebra.smul_def,map_mul,map_pow,mul_right_comm]
  apply (unroundedSectionTest _ _ _ _ (mul_ne_zero (mul_ne_zero ht' hx) (pow_ne_zero _ hg'))).mpr
  exact fun P hP => by simpa only [smul_zero,add_zero,Finsupp.smul_apply,nsmul_eq_mul] using hm P hP

lemma monSection (A : Divisor W) (hs : ∀ i, IsSection A ⊤ 1 (s i))
    (e : Exps n) : IsSection A ⊤ (deg e) (mon s e) := by
  have hz : IsSection A ⊤ 0 1 :=
    (unroundedSectionTest _ _ _ _ one_ne_zero).mpr fun P _ => by simp [ord]
  have hi (j : Fin n) (m : ℕ) : IsSection A ⊤ m (s j ^ m) := by
    induction m with
    | zero => simpa using hz
    | succ m ih => rw [pow_succ]; exact sectionMul _ _ _ _ _ _ ih (hs j)
  suffices h : ∀ S : Finset (Fin n), IsSection A ⊤ (∑ i ∈ S, e i) (∏ i ∈ S, s i ^ e i) from h _
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using hz
  | @insert i S hh ih =>
    rw [Finset.sum_insert hh,Finset.prod_insert hh]
    exact sectionMul _ _ _ _ _ _ (hi _ _) ih

end BCHM.NV.Standard

namespace BCHM.NV.Standard
variable {k : Type u} [Field k] {W V : Variety k} {f : W.S ⟶ V.S}
    [Algebra V.F W.F] {A : Divisor W} {G H : Divisor V} {n : ℕ} {s : Fin n → W.F}
    {d : ℕ}

lemma localBounds (h : Compat f) (hf : ProjectiveOver f) (hs : Function.Surjective f)
    (hw : IsNormal W.S) (hv : IsNormal V.S) (ha : RelativeCharts f A s)
    (hh : BB.AffineSystem H) (R : System V.F s) :
    ∃ (N r : ℕ) (G : Divisor V), 0 < r ∧ Cartier G ∧ 0 ≤ G ∧ LinEq G (r • H) ∧
      ∀ (d : ℕ), N ≤ d → ∀ p : V.S, ∃ U : V.S.affineOpens, p ∈ U.val ∧
        ∀ x, IsSection A (f ⁻¹ᵁ U.val) d x → Controlled R G U.val d x := by
  have hh' := hh
  choose t O hO hC using hh.2
  have := V.compact
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (O x : Set V.S)) (fun x => (O x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hO x⟩)
  let U (i : I) : V.S.affineOpens := ⟨O i.val,(hC i.val).2.2.1⟩
  have hn (i : I) : Nonempty (f ⁻¹ᵁ (U i).val) := by
    obtain ⟨y,hy⟩ := hs i.val
    exact ⟨⟨y,show f y ∈ O i.val from hy.symm ▸ hO i.val⟩⟩
  have hη (i : I) : genericPoint V.S ∈ (U i).val :=
    (genericPoint_specializes i.val).mem_open (O i.val).isOpen (hO i.val)
  choose N S hS hbound using fun i => controlChart R h hf hw hv ha (U i) (hη i)
  obtain ⟨r,G,hr,hc,hg',hle,hm⟩ := dominate hh' (⋃ i, S i) (Set.finite_iUnion hS)
  refine ⟨Finset.univ.sup N,r,G,hr,hc,hg',hle,fun d hd p => ?_⟩
  obtain ⟨x,hx,hp⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ p))
  let i : I := ⟨x,hx⟩
  exact ⟨U i,hp,hbound i G hg' (fun c hc =>
    hm c (Set.mem_iUnion.mpr ⟨i,hc⟩)) d ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans hd)⟩

lemma relativeTwist (h : Compat f) (hφ : ∀ t b, RestrictsFunction f t b ↔ algebraMap V.F W.F t = b)
    (hf : ProjectiveOver f) (hs : Function.Surjective f)
    (hw : IsNormal W.S) (hv : IsNormal V.S) (ha : RelativeCharts f A s)
    (hh : BB.AffineSystem H) (hwgt : Weights n) :
    ∃ (c d₀ : ℕ) (G : Divisor V), 0 < c ∧ Cartier G ∧ 0 ≤ G ∧ LinEq G (c • H) ∧
      ∀ (L : Divisor V) (D : Divisor W), Cartier L → ProperRestriction f L D →
        ∀ d ≥ d₀, ∀ z, IsSection (D+d • A) ⊤ 1 z →
          ∃ (m : ℕ) (u : Fin m → W.F) (b : Fin m → V.F) (v : Fin m → W.F),
            (∀ i, IsSection A ⊤ d (u i) ∧ IsSection (L+d • G) ⊤ 1 (b i) ∧
              RestrictsFunction f (b i) (v i)) ∧ z = ∑ i, v i * u i := by
  obtain ⟨R⟩ := system V.F s hwgt
  obtain ⟨N,r,G,hr,hc,hg,hle,hbound⟩ := localBounds h hf hs hw hv ha hh R
  let a := (R.a+2)^n+1
  have ha' : 0 < a := Nat.succ_pos _
  refine ⟨a*r,N,a • G,Nat.mul_pos ha' hr,cartierNat hc _,smul_nonneg (Nat.zero_le _) hg,
    scaleDoms hle a,fun L D hl hd d hd' z hz => ?_⟩
  by_cases h0 : z = 0
  · exact ⟨0,0,0,0,fun i => Fin.elim0 i,by simp [h0]⟩
  have ht (p : V.S) : ∃ U : V.S.affineOpens, p ∈ U.val ∧ ∃ t, LocalEquation L p t ∧
      Controlled R G U.val d (t • z) := by
    obtain ⟨U,hp,hu⟩ := hbound d hd' p
    obtain ⟨t,ht,ht'⟩ := clearFrame h hφ hs hw hv hl hd h0 hz U p hp
    exact ⟨U,hp,t,ht,hu _ ht'⟩
  have he : reconstruct R d z = z := by
    obtain ⟨_,_,t,⟨_,_,ht,_⟩,hh⟩ := ht (genericPoint V.S)
    have e := hh.1
    rw [map_smul] at e
    exact smul_right_injective _ ht e
  have hb (i) : IsSection (L+d • a • G) ⊤ 1 (R.ρ d i z) := by
    by_cases hn : R.ρ d i z = 0
    · exact Or.inl hn
    apply (unroundedSectionTest _ _ _ _ hn).mpr
    intro P _
    obtain ⟨U,hp,t,⟨_,hv',ht,ht'⟩,hh⟩ := ht P.val
    have hw' := hh.2 i
    rw [map_smul,smul_eq_mul] at hw'
    have hj := (unroundedSectionTest _ _ _ _ (mul_ne_zero ht hn)).mp hw' P hp
    rw [Nat.cast_one,one_mul,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
      nsmul_eq_mul,nsmul_eq_mul,ht' P hv']
    unfold ord at *
    rw [Scheme.ord_mul ht hn,Int.cast_add,Nat.cast_mul] at hj
    unfold a
    linarith
  let e := (Fintype.equivFin (Good V.F s d)).symm
  refine ⟨_,fun i => mon s (e i).val,fun i => R.ρ d (e i) z,
    fun i => algebraMap V.F W.F (R.ρ d (e i) z),fun i =>
      ⟨?_,hb _,(hφ _ _).mpr rfl⟩,?_⟩
  · simpa only [(e i).property.1] using monSection A (fun j => (ha.1 j).2) (e i).val
  rw [reconstruct_eq] at he
  simp_rw [Algebra.smul_def] at he
  exact he.symm.trans (e.sum_comp (fun i => algebraMap V.F W.F (R.ρ d i z) * mon s i.val)).symm

lemma twist (h : Compat f) (hφ : ∀ t b, RestrictsFunction f t b ↔ algebraMap V.F W.F t = b)
    (hf : ProjectiveOver f) (hs : Function.Surjective f)
    (hw : IsNormal W.S) (hv : IsNormal V.S) (ha : Charts A s)
    (hh : VeryAmple H) (hwgt : Weights n) :
    ∃ (c d₀ : ℕ) (G : Divisor V), 0 < c ∧ Cartier G ∧ 0 ≤ G ∧ LinEq G (c • H) ∧
      ∀ (L : Divisor V) (D : Divisor W), Cartier L → ProperRestriction f L D →
        ∀ d ≥ d₀, ∀ z, IsSection (D+d • A) ⊤ 1 z →
          ∃ (m : ℕ) (u : Fin m → W.F) (b : Fin m → V.F) (v : Fin m → W.F),
            (∀ i, IsSection A ⊤ d (u i) ∧ IsSection (L+d • G) ⊤ 1 (b i) ∧
              RestrictsFunction f (b i) (v i)) ∧ z = ∑ i, v i * u i := by
  exact relativeTwist h hφ hf hs hw hv (ha.relative h hf.2 hw) (chartsAffine hh) hwgt

end BCHM.NV.Standard
end
