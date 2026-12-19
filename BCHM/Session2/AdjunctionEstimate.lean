module
public import BCHM.Session2.AdjunctionRatio
public import BCHM.Session2.AdjunctionRelation
public import BCHM.Types.Comparison
import BCHM.Session2.Residues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Compare the pullback of an adjoint divisor with the divisor of the
residue form at an arbitrary divisorial valuation over a smooth chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Adjunction
variable {k : Type u} [Field k] [PerfectField k] {X Y : Variety k} {d : ℕ}
attribute [local instance] Variety.scalars

private abbrev Others (P : Prime X) (B : Divisor X) (x : X.S) :=
  {Q : Prime X // B Q ≠ 0 ∧ x ∈ Q.locus ∧ Q ≠ P}

private theorem normalParameters (hd : topologicalKrullDim X.S = d+1) (B : Divisor X)
    (x : X.S) (hb : SNCAt B x) (P : Prime X) (hp : B P = 1) (hx : P.val ⤳ x) :
    letI := X.stalkScalars x
    ∃ (z : X.S.presheaf.stalk x) (w : Fin d → X.S.presheaf.stalk x)
      (j : Others P B x ↪ Fin d),
      LocalEquation P.divisor x (Graphs.germ X x z) ∧
      (∀ R, LocalEquation R.val.divisor x (Graphs.germ X x (w (j R)))) ∧
      Submodule.span (X.S.presheaf.stalk x) (Set.range fun i =>
        D k (X.S.presheaf.stalk x) (Fin.cons (α := fun _ => X.S.presheaf.stalk x) z w i)) = ⊤ := by
  let := X.stalkScalars x
  obtain ⟨_,m,t,hm,ht,i,hi,hE⟩ := hb
  obtain ⟨s,r,hr,hs⟩ := X.parameters x hd t hm ht
  let p : Session3.Through B x := ⟨P,hp.trans_ne one_ne_zero,specializes_iff_mem_closure.mp hx⟩
  let q (R : Others P B x) : Session3.Through B x := ⟨R.val,R.property.1,R.property.2.1⟩
  let e := Equiv.swap 0 (r (i p))
  let v := s ∘ e
  have he : e 0 = r (i p) := Equiv.swap_apply_left _ _
  have hj (R : Others P B x) : ∃ u : Fin d, e u.succ = r (i (q R)) := by
    obtain ⟨a,ha⟩ := e.surjective (r (i (q R)))
    have hn : a ≠ 0 := by
      rintro rfl
      exact R.property.2.2 (congrArg Subtype.val (hi (r.injective (ha.symm.trans he))))
    obtain ⟨u,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hn
    exact ⟨u,ha⟩
  choose j hj using hj
  have inj : Function.Injective j := by
    intro U V huv
    have h' : q U = q V := hi (r.injective ((hj U).symm.trans (by rw [huv,hj])))
    exact Subtype.ext (show U.val = V.val from congrArg (fun R : Session3.Through B x => R.val) h')
  refine ⟨v 0,Fin.tail v,⟨j,inj⟩,?_,?_,?_⟩
  · simpa only [v,Function.comp_apply,he,hr] using hE p
  · intro R
    change LocalEquation _ x (Graphs.germ X x (s (e (j R).succ)))
    rw [hj,hr]
    exact hE (q R)
  · rw [Fin.cons_self_tail]
    have heq : Set.range (fun a => D k (X.S.presheaf.stalk x) (v a)) =
        Set.range (fun a => D k (X.S.presheaf.stalk x) (s a)) :=
      e.surjective.range_comp (fun a => D k (X.S.presheaf.stalk x) (s a))
    rw [heq]
    exact hs

private theorem equationOrder {A : Divisor X} {x : X.S} {t : X.F}
    (h : LocalEquation A x t) (Q : Prime X) (hq : Q.val ⤳ x) : (ord Q t : ℝ) = A Q := by
  obtain ⟨V,hV,_,he⟩ := h
  exact (he Q (hq.mem_open V.isOpen hV)).symm

private theorem equationNZ {A : Divisor X} {x : X.S} {t : X.F}
    (h : LocalEquation A x t) : t ≠ 0 := by
  obtain ⟨_,_,h,_⟩ := h
  exact h

private theorem residueNZ {f : Y.S ⟶ X.S} (hx : IsNormal X.S) {P : Prime X}
    (hp : f (genericPoint Y.S) = P.val) {t : X.F} {v : Y.F} (h : RestrictsFunction f t v)
    (ht : t ≠ 0) (ho : ord P t = 0) : v ≠ 0 := by
  rintro rfl
  have h' := (Comparison.restrictZeroAt hx f hp ht).mp h
  omega

private theorem parameterFrame (K : Comparison.Frame X (d+1)) (hn : IsNormal X.S)
    (x : X.S) (z : X.S.presheaf.stalk x) (w : Fin d → X.S.presheaf.stalk x)
    (hs : letI := X.stalkScalars x
      Submodule.span (X.S.presheaf.stalk x) (Set.range fun i =>
        D k (X.S.presheaf.stalk x) (Fin.cons (α := fun _ => X.S.presheaf.stalk x) z w i)) = ⊤) :
    ∃ l : X.F, l ≠ 0 ∧ LocalEquation K.K x l⁻¹ ∧
      wedge X (Fin.cons (Graphs.germ X x z) (Graphs.germ X x ∘ w)) = l • K.ω := by
  let R := X.S.presheaf.stalk x
  let := X.stalkScalars x
  have : IsScalarTower k R X.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _).symm
  let t := Fin.cons (α := fun _ => R) z w
  let ν := wedge X (Graphs.germ X x ∘ t)
  obtain ⟨l,hl⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine _ K.dim) K.nz ν
  have h0 : l ≠ 0 := by
    intro he
    have hν : ν ≠ 0 := generator_nonzero t hs (X.topLine _ K.dim)
    exact hν (by rw [← hl,he,zero_smul])
  refine ⟨l,h0,canonicalParameterEquation hn x t hs K.ω K.nz K.coeff h0 hl.symm,?_⟩
  have ht : Fin.cons (α := fun _ => X.F) (Graphs.germ X x z) (Graphs.germ X x ∘ w) =
      Graphs.germ X x ∘ t := by
    funext i
    cases i using Fin.cases <;> simp [t]
  rw [ht,hl]

private theorem changeCoefficient
    (f : Y.S ⟶ X.S) (ho : f ≫ X.toSpec = Y.toSpec)
    (hf : Function.Surjective (f.stalkMap (genericPoint Y.S))) (P : Prime X)
    (hp : f (genericPoint Y.S) = P.val) (hx : IsNormal X.S)
    (K : Comparison.Frame X (d+1)) (L : Comparison.Frame Y d)
    (e u : X.F) (v : Y.F) (t : Fin d → X.F) (s : Fin d → Y.F)
    (he : ord P e = 1) (hu : RestrictsFunction f u v) (hv : v ≠ 0)
    (ht : ∀ i, RestrictsFunction f (t i) (s i))
    (hK : K.ω = (u/e) • wedge X (Fin.cons e t)) (hL : L.ω = v • wedge Y s)
    (z l : X.F) (w : Fin d → X.F) (w' : Fin d → Y.F)
    (hz : ord P z = 1) (hl : ord P l = 1)
    (hw : ∀ i, RestrictsFunction f (w i) (w' i))
    (hw' : wedge X (Fin.cons z w) = l • K.ω) :
    ∃ b : Y.F, RestrictsFunction f (z/l) b ∧ b ≠ 0 ∧ wedge Y w' = b⁻¹ • L.ω := by
  have he0 : e ≠ 0 := by intro h; simp [ord,h] at he
  have hz0 : z ≠ 0 := by intro h; simp [ord,h] at hz
  have hl0 : l ≠ 0 := by intro h; simp [ord,h] at hl
  have hu0 : u ≠ 0 := fun h => K.nz (by rw [hK,h,zero_div,zero_smul])
  have hs : wedge Y s ≠ 0 := fun h => L.nz (by rw [hL,h,smul_zero])
  have ht0 : wedge X (Fin.cons e t) ≠ 0 := fun h => K.nz (by rw [hK,h,smul_zero])
  obtain ⟨r,y,hr,hr',hy'⟩ := changeRatio f ho hf P hp hx s L.dim hs e he t ht w' z hz w hw
  rw [hK,smul_smul] at hw'
  have hrz : r = l*u/z := by
    have h := smul_left_injective X.F ht0 (hr'.symm.trans hw')
    field_simp at h ⊢
    exact h
  have hr0 : r ≠ 0 := hrz.symm ▸ div_ne_zero (mul_ne_zero hl0 hu0) hz0
  have hrP : ord P r = 0 := by
    have huP := orderOfRestriction hx hp hu hv
    unfold ord at *
    rw [hrz,Scheme.ord_div _ (mul_ne_zero hl0 hu0) hz0,Scheme.ord_mul hl0 hu0,hl,hz,huP]
    simp
  have hy0 := residueNZ hx hp hr hr0 hrP
  have hs' : wedge Y w' = (y/v) • L.ω := by
    rw [hL,smul_smul,div_mul_cancel₀ _ hv]
    exact hy'
  refine ⟨v/y,?_,div_ne_zero hv hy0,by rw [inv_div];exact hs'⟩
  rw [show z/l = u * r⁻¹ by rw [hrz]; field_simp,div_eq_mul_inv]
  exact Session1.restrict_mul hu (Session1.restrict_inv hr hy0)

private theorem residueDeterminant
    (f : Y.S ⟶ X.S) (ho : f ≫ X.toSpec = Y.toSpec)
    (hf : Function.Surjective (f.stalkMap (genericPoint Y.S))) (P : Prime X)
    (hp : f (genericPoint Y.S) = P.val) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (E : Prime Y) (K : Comparison.Frame X (d+1)) (L : Comparison.Frame Y d)
    (e u : X.F) (v : Y.F) (t : Fin d → X.F) (s : Fin d → Y.F)
    (he : ord P e = 1) (hu : RestrictsFunction f u v) (hv : v ≠ 0)
    (ht : ∀ i, RestrictsFunction f (t i) (s i))
    (hK : K.ω = (u/e) • wedge X (Fin.cons e t)) (hL : L.ω = v • wedge Y s)
    (z l : X.F) (w : Fin d → X.F) (w' : Fin d → Y.F)
    (hz : ord P z = 1) (hl : ord P l = 1)
    (hw : ∀ i, RestrictsFunction f (w i) (w' i))
    (hw' : wedge X (Fin.cons z w) = l • K.ω) :
    ∃ b : Y.F, RestrictsFunction f (z/l) b ∧ b ≠ 0 ∧
      (ord E b : ℝ) + (∑ i, (ord E (w' i) : ℝ)) ≤ 1 + L.K E := by
  obtain ⟨b,hb,hb0,hw''⟩ := changeCoefficient f ho hf P hp hx K L e u v t s he hu hv ht hK hL
    z l w w' hz hl hw hw'
  have := primeStalkDVR hy E
  obtain ⟨m,hm,hmin⟩ := L.coeff E
  have hdet := determinant_order_bound L.dim E L.ω L.nz (-m) hmin w' _ (inv_ne_zero hb0) hw''
  rw [show ord E b⁻¹ = -ord E b from Scheme.ord_inv _ _] at hdet
  refine ⟨b,hb,hb0,?_⟩
  rw [hm,← Int.cast_sum]
  exact_mod_cast (show ord E b + ∑ i, ord E (w' i) ≤ 1 + m by linarith only [hdet])

private theorem sumOthers (P : Prime X) (B : Divisor X) (hb : B P = 1)
    (x : X.S) [Fintype (Others P B x)] (Q : Prime X) (hQ : Q.val ⤳ x) :
    B Q = P.divisor Q + ∑ R : Others P B x, B R.val * R.val.divisor Q := by
  by_cases he : Q = P
  · subst Q
    have hz (R : Others P B x) : R.val.divisor P = 0 := by simp [Prime.divisor,R.property.2.2]
    simp [hb,hz,Prime.divisor,Finsupp.single_apply,fun R : Others P B x => R.property.2.2]
  rw [show P.divisor Q = 0 by simp [Prime.divisor,Ne.symm he],zero_add]
  by_cases h0 : B Q = 0
  · rw [h0]
    exact (Finset.sum_eq_zero fun R _ => by
      have hn : R.val ≠ Q := fun h => R.property.1 (h.symm ▸ h0)
      simp [Prime.divisor,hn]).symm
  let q : Others P B x := ⟨Q,h0,specializes_iff_mem_closure.mp hQ,he⟩
  rw [Finset.sum_eq_single q]
  · simp [q,Prime.divisor]
  · intro R _ hR
    have hn : R.val ≠ Q := fun h => hR (Subtype.ext h)
    simp [Prime.divisor,hn]
  · simp

private theorem compareBoundary {f : Y.S ⟶ X.S} (P : Prime X) (B K : Divisor X)
    (hp : f (genericPoint Y.S) = P.val) (hx : IsNormal X.S)
    (hP : B P = 1) (hB : ∀ Q, B Q ≤ 1) (E : Prime Y)
    {r : ℕ} (c : Fin r → ℝ) (a : Fin r → X.F) (b : Fin r → Y.F)
    (ha : ∀ i, a i ≠ 0 ∧ RestrictsFunction f (a i) (b i) ∧ b i ≠ 0)
    (he : ∀ Q : Prime X, Q.val ⤳ f E.val → (K+B) Q = ∑ i, c i * (ord Q (a i) : ℝ))
    (z l : X.F) (w : Fin d → X.F) (w' : Fin d → Y.F)
    (hz : LocalEquation P.divisor (f E.val) z) (hl : LocalEquation K (f E.val) l⁻¹)
    (j : Others P B (f E.val) ↪ Fin d)
    (hj : ∀ R, LocalEquation R.val.divisor (f E.val) (w (j R)))
    (hw : ∀ i, RestrictsFunction f (w i) (w' i)) (hw' : ∀ i, 0 ≤ (ord E (w' i) : ℝ))
    (v : Y.F) (hv : RestrictsFunction f (z/l) v) (hv' : v ≠ 0) :
    (∑ i, c i * (ord E (b i) : ℝ)) ≤ (ord E v : ℝ) + ∑ i, (ord E (w' i) : ℝ) := by
  let x := f E.val
  let J := Others P B x
  letI : Fintype J := Fintype.ofInjective j j.injective
  let e := (Fintype.equivFin J).symm
  let n := Fintype.card J
  let t : Fin (n+1) → X.F := Fin.cons (z/l) (w ∘ j ∘ e)
  let s : Fin (n+1) → Y.F := Fin.cons v (w' ∘ j ∘ e)
  let d' : Fin (n+1) → ℝ := Fin.cons 1 (fun i => B (e i).val)
  have ht (i) : t i ≠ 0 ∧ RestrictsFunction f (t i) (s i) ∧ s i ≠ 0 := by
    cases i using Fin.cases with
    | zero =>
      simp only [t,s,Fin.cons_zero]
      exact ⟨div_ne_zero (equationNZ hz) (fun he => equationNZ hl (by rw [he,inv_zero])),hv,hv'⟩
    | succ i =>
      simp only [t,s,Fin.cons_succ,Function.comp_apply]
      have hn := equationNZ (hj (e i))
      refine ⟨hn,hw _,residueNZ hx hp (hw _) hn ?_⟩
      have hspec : P.val ⤳ f E.val := hp ▸ (genericPoint_specializes E.val).map f.continuous
      have hzero := equationOrder (hj (e i)) P hspec
      rw [show (e i).val.divisor P = 0 from by simp [Prime.divisor,(e i).property.2.2]] at hzero
      exact_mod_cast hzero
  have he' (Q : Prime X) (hq : Q.val ⤳ f E.val) :
      (∑ i, c i * (ord Q (a i) : ℝ)) = ∑ i, d' i * (ord Q (t i) : ℝ) := by
    have hsum := sumOthers P B hP x Q hq
    have hwQ (R : J) : R.val.divisor Q = (ord Q (w (j R)) : ℝ) :=
      (equationOrder (hj R) Q hq).symm
    simp only [hwQ] at hsum
    have hvQ : (ord Q (z/l) : ℝ) = K Q + P.divisor Q := by
      rw [← equationOrder hl Q hq,← equationOrder hz Q hq,div_eq_mul_inv,mul_comm z,ord,
        Scheme.ord_mul (equationNZ hl) (equationNZ hz),Int.cast_add]
      rfl
    rw [← he Q hq,Finsupp.add_apply,hsum,Fin.sum_univ_succ]
    simp only [t,d',Fin.cons_zero,Fin.cons_succ,one_mul,Function.comp_apply,hvQ]
    rw [← add_assoc]
    exact congrArg (_ + ·) (Equiv.sum_comp e
      (fun R => B R.val * (ord Q (w (j R)) : ℝ))).symm
  rw [compareOrder hx c d' E a b t s ha ht he',Fin.sum_univ_succ]
  simp only [s,d',Fin.cons_zero,Fin.cons_succ,one_mul,Function.comp_apply]
  refine add_le_add_right ?_ _
  rw [Equiv.sum_comp e (fun R => B R.val * (ord E (w' (j R)) : ℝ))]
  refine (Finset.sum_le_sum (fun R _ => mul_le_of_le_one_left (hw' (j R)) (hB R.val))).trans ?_
  let value (i : Fin d) := (ord E (w' i) : ℝ)
  change (∑ R : J, value (j R)) ≤ ∑ i, value i
  rw [← Finset.sum_image j.injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hw' i)

theorem residueBound
    (f : Y.S ⟶ X.S) (ho : f ≫ X.toSpec = Y.toSpec)
    (hf : Function.Surjective (f.stalkMap (genericPoint Y.S))) (P : Prime X)
    (hp : f (genericPoint Y.S) = P.val) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (E : Prime Y) (K : Comparison.Frame X (d+1)) (L : Comparison.Frame Y d)
    (e u : X.F) (v : Y.F) (t : Fin d → X.F) (s : Fin d → Y.F)
    (he : ord P e = 1) (hu : RestrictsFunction f u v) (hv : v ≠ 0)
    (ht : ∀ i, RestrictsFunction f (t i) (s i))
    (hK : K.ω = (u/e) • wedge X (Fin.cons e t)) (hL : L.ω = v • wedge Y s)
    (B : Divisor X) (hP : B P = 1) (hB : ∀ Q, B Q ≤ 1) (hs : SNCAt B (f E.val))
    {r : ℕ} (c : Fin r → ℝ) (a : Fin r → X.F) (b : Fin r → Y.F)
    (ha : ∀ i, a i ≠ 0 ∧ RestrictsFunction f (a i) (b i) ∧ b i ≠ 0)
    (h : ∀ Q : Prime X, Q.val ⤳ f E.val → (K.K+B) Q = ∑ i, c i * (ord Q (a i) : ℝ)) :
    (∑ i, c i * (ord E (b i) : ℝ)) ≤ 1 + L.K E := by
  have hspec : P.val ⤳ f E.val := hp ▸ (genericPoint_specializes E.val).map f.continuous
  obtain ⟨z,w,j,hz,hj,hspan⟩ := normalParameters K.dim B _ hs P hP hspec
  obtain ⟨l,hl,hk,hw⟩ := parameterFrame K hx _ z w hspan
  have hz' : ord P (Graphs.germ X (f E.val) z) = 1 := by
    have heq := equationOrder hz P hspec
    rw [show P.divisor P = 1 by simp [Prime.divisor]] at heq
    exact_mod_cast heq
  have hl' : ord P l = 1 := by
    have hm := h P hspec
    have hzero (i) : ord P (a i) = 0 := orderOfRestriction hx hp (ha i).2.1 (ha i).2.2
    simp only [Finsupp.add_apply,hP,hzero,Int.cast_zero,mul_zero,Finset.sum_const_zero] at hm
    have heq := equationOrder hk P hspec
    rw [ord,Scheme.ord_inv,Int.cast_neg] at heq
    have he' : (ord P l : ℝ) = 1 := by unfold ord; linarith only [hm,heq]
    exact_mod_cast he'
  let w' (i : Fin d) := Graphs.germ Y E.val (f.stalkMap E.val (w i))
  have hw' (i) : RestrictsFunction f (Graphs.germ X (f E.val) (w i)) (w' i) :=
    Session1.restrict_germ f E.val (w i)
  obtain ⟨y,hr,hy',hb⟩ := residueDeterminant f ho hf P hp hx hy E K L e u v t s he hu hv ht
    hK hL _ l _ w' hz' hl' hw' hw
  refine (compareBoundary P B K.K hp hx hP hB E c a b ha h _ l
    (Graphs.germ X (f E.val) ∘ w) w' hz hk j hj hw' ?_ y hr hy').trans hb
  intro i
  have := primeStalkDVR hy E
  by_cases hh : f.stalkMap E.val (w i) = 0
  · simp [w',hh,ord]
  exact_mod_cast Scheme.ord_algebraMap_nonneg hh

private theorem differentialSurjection {A C : Type u} [CommRing A] [CommRing C]
    [Algebra k A] [Algebra k C] [Algebra A C] [IsScalarTower k A C]
    (h : Function.Surjective (algebraMap A C)) (z : A) (w : Fin d → A)
    (hz : algebraMap A C z = 0)
    (hs : Submodule.span A (Set.range fun i =>
        D k A (Fin.cons (α := fun _ => A) z w i)) = ⊤) :
    Submodule.span C (Set.range fun i => D k C (algebraMap A C (w i))) = ⊤ := by
  let T := Submodule.span C (Set.range fun i => D k C (algebraMap A C (w i)))
  have hmap (x : KaehlerDifferential k A) : KaehlerDifferential.map k k A C x ∈ T := by
    have hx : x ∈ Submodule.span A (Set.range fun i =>
        D k A (Fin.cons (α := fun _ => A) z w i)) := by rw [hs]; trivial
    induction hx using Submodule.span_induction with
    | mem _ hi =>
      obtain ⟨i,rfl⟩ := hi
      rw [KaehlerDifferential.map_D]
      cases i using Fin.cases with
      | zero => simp [hz]
      | succ i => simpa using (show D k C (algebraMap A C (w i)) ∈ T from
          Submodule.subset_span (Set.mem_range_self _))
    | zero => rw [map_zero]; exact T.zero_mem
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact T.add_mem h₁ h₂
    | smul c _ _ hv =>
      rw [map_smul,← IsScalarTower.algebraMap_smul C]
      exact T.smul_mem _ hv
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation k C,Submodule.span_le]
  rintro _ ⟨b,rfl⟩
  obtain ⟨a,rfl⟩ := h b
  have hm := hmap (D k A a)
  rw [KaehlerDifferential.map_D] at hm
  exact hm

private theorem residualParameters {f : Y.S ⟶ X.S} (ho : f ≫ X.toSpec = Y.toSpec) (y : Y.S)
    (hy : Function.Surjective (f.stalkMap y))
    (z : X.S.presheaf.stalk (f y)) (w : Fin d → X.S.presheaf.stalk (f y))
    (hz : f.stalkMap y z = 0)
    (hs : letI := X.stalkScalars (f y)
      Submodule.span (X.S.presheaf.stalk (f y)) (Set.range fun i =>
        D k _ (Fin.cons (α := fun _ => X.S.presheaf.stalk (f y)) z w i)) = ⊤) :
    letI := Y.stalkScalars y
    Submodule.span (Y.S.presheaf.stalk y) (Set.range fun i =>
      D k _ (f.stalkMap y (w i))) = ⊤ := by
  let A := X.S.presheaf.stalk (f y)
  let C := Y.S.presheaf.stalk y
  let := Y.stalkScalars y
  let := X.stalkScalars (f y)
  let : Algebra A C := (f.stalkMap y).hom.toAlgebra
  have : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq fun c => by
    let t := (Scheme.ΓSpecIso (CommRingCat.of k)).inv c
    symm
    change f.stalkMap y (X.S.presheaf.germ ⊤ (f y) trivial (X.toSpec.appTop t)) = _
    erw [f.germ_stalkMap_apply]
    change Y.S.presheaf.germ ⊤ y trivial ((f ≫ X.toSpec).appTop t) = _
    rw [ho]
    rfl
  exact differentialSurjection (A := A) (C := C) hy z w hz hs

/-- In a simple crossing chart meeting a closed branch, the equation
of the ambient canonical divisor times the branch equation restricts
to an equation of the residue divisor in the prescribed frame. -/
theorem smoothResidue {P : Prime X} (ν : Comparison.Normalization P Y)
    (hx : IsNormal X.S) (K : Comparison.Frame X (d+1)) (L : Comparison.Frame Y d)
    (hr : Comparison.Residue ν K L) (y : Y.S)
    (hf : Function.Surjective (ν.ι.stalkMap y)) (hb : SNCAt P.divisor (ν.ι y)) :
    ∃ (a : X.F) (b : Y.F), LocalEquation (K.K+P.divisor) (ν.ι y) a ∧
      RestrictsFunction ν.ι a b ∧ LocalEquation L.K y b := by
  obtain ⟨hK,e,u,t,v,s,_,he,hu,ht,hform,hres⟩ := hr
  have hv : v ≠ 0 := fun h => L.nz (by rw [hres,h,zero_smul])
  have hη : Function.Surjective (ν.ι.stalkMap (genericPoint Y.S)) := by
    intro b
    obtain ⟨_,a,_,ha⟩ := ν.birational b
    exact ⟨a,ha⟩
  have hspec : P.val ⤳ ν.ι y := ν.generic ▸ (genericPoint_specializes y).map ν.ι.continuous
  obtain ⟨z,w,_,hz,_,hspan⟩ := normalParameters K.dim P.divisor _ hb P
    (by simp [Prime.divisor]) hspec
  obtain ⟨l,hl,hk,hw⟩ := parameterFrame K hx _ z w hspan
  have hz' : ord P (Graphs.germ X (ν.ι y) z) = 1 := by
    have h := equationOrder hz P hspec
    rw [show P.divisor P = 1 by simp [Prime.divisor]] at h
    exact_mod_cast h
  have hl' : ord P l = 1 := by
    have h := equationOrder hk P hspec
    rw [ord,Scheme.ord_inv,Int.cast_neg,hK] at h
    exact_mod_cast neg_inj.mp h
  let w' (i : Fin d) := ν.ι.stalkMap y (w i)
  have hzero : ν.ι.stalkMap y z = 0 := by
    by_contra hn
    exact Scheme.algebraMap_functionField_ne_zero hn
      (Session1.restrict_unique (Session1.restrict_germ ν.ι y z)
        ((Comparison.restrictZeroAt hx ν.ι ν.generic (equationNZ hz)).mpr hz'.ge))
  obtain ⟨b,hb',hb0,hω⟩ := changeCoefficient ν.ι ν.overK hη P ν.generic hx K L e u v t s
    he hu hv ht hform hres _ l (Graphs.germ X (ν.ι y) ∘ w) (Graphs.germ Y y ∘ w') hz' hl'
    (fun i => Session1.restrict_germ ν.ι y (w i)) hw
  refine ⟨_,b,?_,hb',?_⟩
  · rw [div_eq_mul_inv,mul_comm]
    exact Session1.frame_mul hk hz
  · have h := canonicalParameterEquation ν.normal y w'
      (residualParameters ν.overK y hf z w hzero hspan) L.ω L.nz L.coeff (inv_ne_zero hb0) hω
    rwa [inv_inv] at h

theorem smoothEquation {P : Prime X} (hx : IsNormal X.S) (ν : Comparison.Normalization P Y)
    (hν : IsClosedImmersion ν.ι) (K : Comparison.Frame X (d+1)) (R : Comparison.Frame Y d)
    (hr : Comparison.Residue ν K R) (y : Y.S) (hs : SNCAt P.divisor (ν.ι y)) :
    ∃ t : X.F, ∃ b : Y.F, LocalEquation (K.K + P.divisor) (ν.ι y) t ∧
      RestrictsFunction ν.ι t b ∧ b ≠ 0 ∧
      ∀ Q : Prime Y, Q.val ⤳ y → R.K Q ≤ (ord Q b : ℝ) := by
  obtain ⟨t,b,ht,h,he⟩ := smoothResidue ν hx K R hr y (ν.ι.stalkMap_surjective y) hs
  exact ⟨t,b,ht,h,equationNZ he,fun Q hQ => (equationOrder he Q hQ).ge⟩

end BCHM.Adjunction
end
