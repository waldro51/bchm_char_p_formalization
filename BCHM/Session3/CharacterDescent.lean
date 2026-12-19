module

public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Descent of characters from the fixed part of a ring of functions.

In a finite list of invariant coordinates, every invariant subspace is
spanned by invariant vectors. Apply this both to an ideal and to the
relations on the fixed ring. No choice of a basis for the ideal is needed.
-/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Session3.Descent

variable {L : Type u} [Field L] {K : Subfield L}
  {G : Set (L ≃+* L)} {ι : Type u}

def fixed (G : Set (L ≃+* L)) : Subfield L where
  carrier := {x | ∀ σ ∈ G, σ x = x}
  add_mem' := fun {x y} hx hy σ hσ => by rw [map_add, hx σ hσ, hy σ hσ]
  mul_mem' := fun {x y} hx hy σ hσ => by rw [map_mul, hx σ hσ, hy σ hσ]
  one_mem' := fun σ _ => map_one σ
  zero_mem' := fun σ _ => map_zero σ
  neg_mem' := fun {x} hx σ hσ => by rw [map_neg, hx σ hσ]
  inv_mem' := fun {x} hx σ hσ => by rw [map_inv₀, hx σ hσ]

def twist (hK : ∀ σ ∈ G, ∀ t ∈ K, σ t ∈ K) (σ : L ≃+* L) (hσ : σ ∈ G)
    (a : ι → K) (i : ι) : K :=
  ⟨σ (a i), hK σ hσ _ (a i).property⟩

theorem descend [Fintype ι] (hK : ∀ σ ∈ G, ∀ t ∈ K, σ t ∈ K)
    (P Q : Submodule K (ι → K))
    (hp : ∀ σ hσ, ∀ a ∈ P, twist hK σ hσ a ∈ P)
    (hq : ∀ a ∈ P, (∀ i, (a i).val ∈ fixed G) → a ∈ Q) :
    P ≤ Q := by
  suffices aux : ∀ s : Finset ι, ∀ a ∈ P, (∀ i, i ∉ s → a i = 0) → a ∈ Q from
    fun a ha => aux Finset.univ a ha (by simp)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro a ha hs
    by_cases h : ∀ i, a i = 0
    · rw [show a = 0 from funext h]; exact Q.zero_mem
    push Not at h
    obtain ⟨j,hj⟩ := h
    have hj' : j ∈ s := by_contra fun hn => hj (hs j hn)
    let b := (a j)⁻¹ • a
    have hb : b ∈ P := P.smul_mem _ ha
    have hbj : b j = 1 := inv_mul_cancel₀ hj
    have hb0 (i) (hi : i ∉ s) : b i = 0 := by simp [b,hs i hi]
    suffices h : b ∈ Q by
      simpa only [b,smul_smul,mul_inv_cancel₀ hj,one_smul] using Q.smul_mem (a j) h
    by_cases hf : ∀ i, (b i).val ∈ fixed G
    · exact hq b hb hf
    change ¬ ∀ i, ∀ σ ∈ G, σ (b i).val = (b i).val at hf
    push Not at hf
    obtain ⟨i,σ,hσ,hi⟩ := hf
    let c := twist hK σ hσ b - b
    have hc : c ∈ P := P.sub_mem (hp σ hσ b hb) hb
    have hci : c i ≠ 0 := sub_ne_zero.mpr fun h => hi (congrArg Subtype.val h)
    have hc0 (l) (hl : l ∉ s) : c l = 0 := by
      apply sub_eq_zero.mpr
      exact Subtype.ext (by change σ (b l).val = (b l).val; rw [hb0 l hl]; simp)
    have hi' : i ∈ s := by_contra fun hn => hci (hc0 i hn)
    have hshort (l) (hl : l ∈ s) (x : ι → K) (hx : x ∈ P)
        (hz : ∀ p, p ∉ s → x p = 0) (he : x l = 0) : x ∈ Q := by
      apply ih (s.erase l) (Finset.erase_ssubset hl) x hx
      intro p h
      by_cases hpl : p = l
      · rwa [hpl]
      · exact hz p (fun hp => h (Finset.mem_erase.mpr ⟨hpl,hp⟩))
    have hc' : c ∈ Q := hshort j hj' c hc hc0 (by
      apply sub_eq_zero.mpr
      exact Subtype.ext (by change σ (b j).val = (b j).val; rw [hbj]; simp))
    let t := b i / c i
    have hd : b - t • c ∈ Q := hshort i hi' _ (P.sub_mem hb (P.smul_mem _ hc))
      (fun l hl => by simp [hb0 l hl,hc0 l hl]) (by simp [t,hci])
    simpa only [sub_add_cancel] using Q.add_mem hd (Q.smul_mem t hc')

def lin [Fintype ι] (v : ι → L) (a : ι → K) : L := ∑ i, (a i).val * v i

theorem lin_add [Fintype ι] (v : ι → L) (a b : ι → K) :
    lin v (a+b) = lin v a + lin v b := by
  simp [lin,add_mul,Finset.sum_add_distrib]

theorem lin_smul [Fintype ι] (v : ι → L) (a : ι → K) (c : K) :
    lin v (c • a) = c.val * lin v a := by
  simp [lin,Finset.mul_sum,mul_assoc]

theorem lin_twist [Fintype ι] (hK : ∀ σ ∈ G, ∀ t ∈ K, σ t ∈ K)
    (v : ι → L) (hv : ∀ i, v i ∈ fixed G) (σ : L ≃+* L) (hσ : σ ∈ G) (a : ι → K) :
    lin v (twist hK σ hσ a) = σ (lin v a) := by
  simp only [lin,twist,map_sum,map_mul,fun i => hv i σ hσ]

/-- An additive subgroup closed under multiplication by the scalar field. -/
structure Linear (K : Subfield L) (P : L → Prop) : Prop where
  zero : P 0
  add : ∀ x y, P x → P y → P (x+y)
  mul : ∀ (c : K) x, P x → P (c.val*x)

def equations [Fintype ι] (v : ι → L) {P : L → Prop} (h : Linear K P) :
    Submodule K (ι → K) where
  carrier := {a | P (lin v a)}
  zero_mem' := by change P _; simpa [lin] using h.zero
  add_mem' := fun {a b} ha hb => by
    change P (lin v (a + b)); rw [lin_add]; exact h.add _ _ ha hb
  smul_mem' := fun c a ha => by
    change P (lin v (c • a)); rw [lin_smul]; exact h.mul _ _ ha

def Expanded (K : Subfield L) (G : Set (L ≃+* L)) (x : L) : Prop :=
  ∃ (ι : Type u) (_ : Fintype ι) (v : ι → L) (a : ι → K),
    (∀ i, v i ∈ fixed G) ∧ lin v a = x

theorem propagate (hK : ∀ σ ∈ G, ∀ t ∈ K, σ t ∈ K)
    {P Q : L → Prop} (hP : Linear K P) (hQ : Linear K Q)
    (hp : ∀ σ ∈ G, ∀ x, P x → P (σ x))
    (hq : ∀ x, P x → x ∈ fixed G → Q x)
    {x : L} (hx : P x) (hv : Expanded K G x) : Q x := by
  obtain ⟨ι,fi,v,a,hv,rfl⟩ := hv
  apply (show equations v hP ≤ equations v hQ from descend hK _ _ ?_ ?_) hx
  · intro σ hσ b hb
    change P (lin v (twist hK σ hσ b))
    rw [lin_twist hK v hv σ hσ b]
    exact hp σ hσ _ hb
  · intro b hb hf
    exact hq _ hb ((fixed G).sum_mem fun i _ => (fixed G).mul_mem (hf i) (hv i))

variable {C : Subring L} {Ω : Type u} [Field Ω]

abbrev constants (C : Subring L) (G : Set (L ≃+* L)) : Subring L :=
  C ⊓ (fixed G).toSubring

/-- The graph of the evaluation of linear combinations of fixed functions. -/
def Eval (j : K →+* Ω) (z : constants C G →+* Ω) (x : L) (y : Ω) : Prop :=
  ∃ (ι : Type u) (_ : Fintype ι) (v : ι → constants C G) (a : ι → K),
    lin (fun i => (v i).val) a = x ∧ (∑ i, j (a i) * z (v i)) = y

variable {j : K →+* Ω} {z : constants C G →+* Ω} {x y : L} {r t : Ω}

theorem Eval.sum (h : Eval j z x r) (g : Eval j z y t) : Eval j z (x+y) (r+t) := by
  obtain ⟨ι,fi,v,a,rfl,rfl⟩ := h
  obtain ⟨κ,fk,w,b,rfl,rfl⟩ := g
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim v w, Sum.elim a b, by
    simp [lin,Fintype.sum_sum_type], by simp [Fintype.sum_sum_type]⟩

theorem Eval.prod (h : Eval j z x r) (g : Eval j z y t) : Eval j z (x*y) (r*t) := by
  obtain ⟨ι,fi,v,a,rfl,rfl⟩ := h
  obtain ⟨κ,fk,w,b,rfl,rfl⟩ := g
  refine ⟨ι × κ, inferInstance, fun i => v i.1 * w i.2, fun i => a i.1 * b i.2, ?_, ?_⟩
  · simp only [lin,Fintype.sum_prod_type,Subring.coe_mul,Subfield.coe_mul,
      Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  · simp only [Fintype.sum_prod_type,map_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

theorem Eval.scalar (c : K) : Eval j z c.val (j c) :=
  ⟨PUnit, inferInstance, fun _ => 1, fun _ => c, by simp [lin], by simp⟩

theorem Eval.const (v : constants C G) : Eval j z v.val (z v) :=
  ⟨PUnit, inferInstance, fun _ => v, fun _ => 1, by simp [lin], by simp⟩

theorem Eval.vanish (hK : ∀ σ ∈ G, ∀ t ∈ K, σ t ∈ K)
    (hz : ∀ c : K, ∀ w : constants C G, c.val = w.val → j c = z w)
    (hc : ∀ c : K, c.val ∈ C) (h : Eval j z 0 r) : r = 0 := by
  obtain ⟨ι,fi,v,a,ha,rfl⟩ := h
  let M := equations (fun i => (v i).val) (P := fun x => x = 0)
    (K := K) ⟨rfl,fun x y hx hy => by rw [hx,hy,zero_add],fun c x hx => by rw [hx,mul_zero]⟩
  let N : Submodule K (ι → K) := {
    carrier := {a | ∑ i, j (a i) * z (v i) = 0}
    zero_mem' := by simp
    add_mem' := fun {a b} ha hb => by
      change ∑ i, j (a i) * z (v i) = 0 at ha
      change ∑ i, j (b i) * z (v i) = 0 at hb
      simp [add_mul,Finset.sum_add_distrib,ha,hb]
    smul_mem' := fun c a ha => by
      change ∑ i, j (a i) * z (v i) = 0 at ha
      simp [mul_assoc, ← Finset.mul_sum,ha] }
  suffices aux : M ≤ N from aux (show a ∈ M from ha)
  apply descend hK
  · intro σ hσ b hb
    change lin (fun i => (v i).val) b = 0 at hb
    change lin (fun i => (v i).val) (twist hK σ hσ b) = 0
    rw [lin_twist hK _ (fun i => (v i).property.2) σ hσ b,hb,map_zero]
  · intro b hb hf
    let w (i : ι) : constants C G := ⟨_,hc (b i),hf i⟩
    have he : ∑ i, w i * v i = 0 := by
      apply Subtype.ext
      change (constants C G).subtype (∑ i, w i * v i) = (constants C G).subtype 0
      rw [map_sum,map_zero]
      exact hb
    change ∑ i, j (b i) * z (v i) = 0
    simpa only [map_sum,map_mul,map_zero,fun i => hz (b i) (w i) rfl] using congrArg z he

theorem Eval.unique (hK : ∀ σ ∈ G, ∀ t ∈ K, σ t ∈ K)
    (hz : ∀ c : K, ∀ w : constants C G, c.val = w.val → j c = z w)
    (hc : ∀ c : K, c.val ∈ C) (h : Eval j z x r) (g : Eval j z x t) : r = t := by
  have he := h.sum ((Eval.scalar (-1 : K)).prod g)
  simp only [Subfield.coe_neg, Subfield.coe_one, map_neg,map_one,neg_one_mul,
    add_neg_cancel, ← sub_eq_add_neg] at he
  exact sub_eq_zero.mp (Eval.vanish hK hz hc he)

/-- Extend the character by linearity. The ideal of elements with
finite-type principal open is preserved by all automorphisms in G. -/
theorem extend (hK : ∀ σ ∈ G, ∀ t ∈ K, σ t ∈ K)
    (hz : ∀ c : K, ∀ w : constants C G, c.val = w.val → j c = z w)
    (hc : ∀ c : K, c.val ∈ C) (hs : ∀ σ ∈ G, ∀ x ∈ C, σ x ∈ C)
    (he : ∀ x ∈ C, Expanded K G x)
    (I : L → Prop) (li : Linear K I) (hi : ∀ σ ∈ G, ∀ x, I x → I (σ x))
    (hic : ∀ x, I x → x ∈ C) (hiz : ∀ w : constants C G, I w.val → z w = 0) :
    ∃ χ : L → Ω, (∀ c : K, χ c.val = j c) ∧
      (∀ x ∈ C, ∀ y ∈ C, χ (x+y) = χ x + χ y ∧ χ (x*y) = χ x * χ y) ∧
      ∀ x, I x → χ x = 0 := by
  have h0 : Eval j z 0 0 := by simpa using (Eval.scalar (j := j) (z := z) (0 : K))
  have hP : Linear K (fun x => x ∈ C) :=
    ⟨C.zero_mem,fun _ _ => C.add_mem,fun c _ => C.mul_mem (hc c)⟩
  have hQ : Linear K (fun x => ∃ y, Eval j z x y) := by
    refine ⟨⟨0,h0⟩,?_,?_⟩
    · rintro _ _ ⟨r,hr⟩ ⟨t,ht⟩
      exact ⟨_,hr.sum ht⟩
    · rintro c _ ⟨r,hr⟩
      exact ⟨_,(Eval.scalar c).prod hr⟩
  have hall (x : L) : ∃ y, x ∈ C → Eval j z x y := by
    by_cases hx : x ∈ C
    · obtain ⟨y,hy⟩ := propagate hK hP hQ hs
        (fun x hx hf => ⟨_,Eval.const ⟨x,hx,hf⟩⟩) hx (he x hx)
      exact ⟨y,fun _ => hy⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose χ hχ using hall
  refine ⟨χ,fun c => Eval.unique hK hz hc (hχ _ (hc c)) (Eval.scalar c),
    fun x hx y hy =>
      ⟨Eval.unique hK hz hc (hχ _ (C.add_mem hx hy)) ((hχ x hx).sum (hχ y hy)),
       Eval.unique hK hz hc (hχ _ (C.mul_mem hx hy)) ((hχ x hx).prod (hχ y hy))⟩,
    fun x hx => Eval.unique hK hz hc (hχ _ (hic x hx)) ?_⟩
  have hZ : Linear K (fun x => Eval j z x 0) :=
    ⟨h0,fun _ _ h g => by simpa using h.sum g,
        fun c _ h => by simpa using (Eval.scalar c).prod h⟩
  apply propagate hK li hZ hi _ hx (he x (hic x hx))
  intro a ha hf
  let w : constants C G := ⟨a,hic a ha,hf⟩
  simpa only [hiz w ha] using (Eval.const (j := j) (z := z) w)


/-- Arbitrarily large orbits still occur after fixing finitely many scalars. -/
def Moves (K : Subfield L) (G : Set (L ≃+* L)) : Prop :=
  ∀ S : Finset K, ∃ y : K, ∀ B : Finset L,
    ∃ σ ∈ G, (∀ a ∈ S, σ a.val = a.val) ∧ σ y.val ∉ B

open Polynomial in
theorem infinite_basis {H : Type u} [Field H] [Algebra H K]
    (hH : ∀ r : H, (algebraMap H K r).val ∈ fixed G)
    (hm : Moves K G) (s : Set K) (hs : IsTranscendenceBasis H ((↑) : s → K)) :
    Infinite s := by
  refine ⟨fun hf => ?_⟩
  letI := Fintype.ofFinite s
  obtain ⟨y,hy⟩ := hm (Finset.univ.image (fun t : s => t.val))
  let R := Algebra.adjoin H (Set.range ((↑) : s → K))
  have halg : IsAlgebraic R y := hs.isAlgebraic.1 y
  obtain ⟨p,hp,hpy⟩ := halg
  let f := K.subtype.comp R.val.toRingHom
  have hfi : Function.Injective f := K.subtype_injective.comp (fun _ _ => Subtype.ext)
  have hp' : p.map f ≠ 0 := fun e => hp (Polynomial.map_injective f hfi (e.trans (Polynomial.map_zero f).symm))
  obtain ⟨σ,hσ,hfix,havoid⟩ := hy (p.map f).roots.toFinset
  have he (a : R) : σ a.val.val = a.val.val := by
    obtain ⟨a,hmem⟩ := a
    change σ a.val = a.val
    change a ∈ Algebra.adjoin H (Set.range ((↑) : s → K)) at hmem
    induction hmem using Algebra.adjoin_induction with
    | mem b hb =>
      obtain ⟨b,rfl⟩ := hb
      exact hfix _ (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩)
    | algebraMap r => exact hH r σ hσ
    | add x y _ _ hx hy => rw [Subfield.coe_add,map_add,hx,hy]
    | mul x y _ _ hx hy => rw [Subfield.coe_mul,map_mul,hx,hy]
  have heq : σ.toRingHom.comp f = f := RingHom.ext he
  have h0 : p.eval₂ f y.val = 0 := by
    have h := congrArg K.subtype hpy
    rw [aeval_def,Polynomial.hom_eval₂,map_zero] at h
    exact h
  apply havoid
  rw [Multiset.mem_toFinset,Polynomial.mem_roots hp',IsRoot,Polynomial.eval_map,← heq]
  exact (Polynomial.hom_eval₂ _ _ σ.toRingHom _).symm.trans (by rw [h0,map_zero])

theorem embed_countable {H E : Type u} [Field H] [Field E] [Countable E]
    [Algebra H E] [Algebra H K] [IsAlgClosed Ω] (j : K →+* Ω)
    (hH : ∀ r : H, (algebraMap H K r).val ∈ fixed G)
    (hm : Moves K G) :
    ∃ f : E →+* Ω, ∀ h : H, f (algebraMap H E h) = j (algebraMap H K h) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis H K
  haveI := infinite_basis hH hm s hs
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis H E
  letI := Encodable.ofCountable t
  let e := (⟨Encodable.encode,Encodable.encode_injective⟩ : t ↪ ℕ).trans (Infinite.natEmbedding s)
  let u : t → K := (↑) ∘ e
  have hu : AlgebraicIndependent H u := hs.1.comp e e.injective
  let R := Algebra.adjoin H (Set.range ((↑) : t → E))
  let g : R →ₐ[H] K :=
    (Algebra.adjoin H (Set.range u)).val.comp
      (ht.1.aevalEquiv.symm.trans hu.aevalEquiv).toAlgHom
  have hg : Function.Injective g :=
    (show Function.Injective (Algebra.adjoin H (Set.range u)).val from
      fun _ _ => Subtype.ext).comp (ht.1.aevalEquiv.symm.trans hu.aevalEquiv).injective
  letI := (j.comp g.toRingHom).toAlgebra
  haveI : Module.IsTorsionFree R Ω :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (j.injective.comp hg)
  haveI : Algebra.IsAlgebraic R E := ht.isAlgebraic
  let f : E →ₐ[R] Ω := IsAlgClosed.lift
  refine ⟨f.toRingHom, fun h => ?_⟩
  have he : algebraMap H E h = algebraMap R E (algebraMap H R h) := rfl
  rw [he]
  exact (f.commutes (algebraMap H R h)).trans (congrArg j (g.commutes h))

end BCHM.Session3.Descent
end

/-! A character at the non-finite-type locus over a large field. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Session3.Descent
variable {L : Type u} [Field L] {K : Subfield L} {G : Set (L ≃+* L)}
  {C : Subring L} {Ω : Type u} [Field Ω]

def FiniteOver (B D : Set L) : Prop :=
  ∃ E : Finset L, D = (Subring.closure (B ∪ (E : Set L)) : Set L)

def PrincipalOpen (C : Set L) (s : L) : Set L := {x | ∃ n : ℕ, s^n*x ∈ C}

private theorem clearDenominators {K : Type u} [Field K] (R : Subring K) {s : K}
    (hs : s ∈ R) {E : Set K} (h : ∀ g ∈ E, ∃ n : ℕ, s^n*g ∈ R)
    {x : K} (hx : x ∈ Subring.closure E) : ∃ n : ℕ, s^n*x ∈ R := by
  induction hx using Subring.closure_induction with
  | mem y hy => exact h y hy
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨0, by simp⟩
  | neg y _ hy =>
    obtain ⟨m, hm⟩ := hy
    exact ⟨m, by rw [mul_neg]; exact R.neg_mem hm⟩
  | add y z _ _ hy hz =>
    obtain ⟨m, hm⟩ := hy
    obtain ⟨n, hn⟩ := hz
    refine ⟨m+n, ?_⟩
    rw [pow_add, mul_add, mul_assoc _ _ z, mul_right_comm (s^m) (s^n) y]
    exact R.add_mem (R.mul_mem hm (R.pow_mem hs _)) (R.mul_mem (R.pow_mem hs _) hn)
  | mul y z _ _ hy hz =>
    obtain ⟨m, hm⟩ := hy
    obtain ⟨n, hn⟩ := hz
    refine ⟨m+n, ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    exact R.mul_mem hm hn

/-- Each generator on the principal open has a numerator in the given ring. -/
private theorem localNumerators (B : Set L) (C : Subring L) (s : C) (hc : FiniteOver B (PrincipalOpen C s.val)) :
    ∃ E : Finset L, (E : Set L) ⊆ C ∧
      ∀ R : Subring L, B ⊆ R → s.val ∈ R → (E : Set L) ⊆ R →
        ∀ x ∈ C, ∃ n : ℕ, s.val^n*x ∈ R := by
  obtain ⟨G, hg⟩ := hc
  have hG (g : G) : ∃ n : ℕ, s.val^n*g.val ∈ C := by
    change g.val ∈ PrincipalOpen C s.val
    rw [hg]
    exact Subring.subset_closure (.inr g.property)
  choose n hn using hG
  let num (g : G) := s.val ^ n g * g.val
  refine ⟨Finset.univ.image num, ?_, ?_⟩
  · intro x hx
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
    exact hn g
  intro R hr hs he x hx
  have hx' : x ∈ PrincipalOpen C s.val := ⟨0, by simpa using hx⟩
  rw [hg] at hx'
  refine clearDenominators R hs ?_ hx'
  rintro g (hg' | hg')
  · exact ⟨0, by simpa using hr hg'⟩
  · let t : G := ⟨g, hg'⟩
    exact ⟨n t, he (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)⟩

theorem cover (B : Set L) (C : Subring L) (h : B ⊆ (C : Set L))
    {r : ℕ} (f b : Fin r → C) (he : ∑ i, b i * f i = 1)
    (hz : ∀ i, f i ≠ 0) (hc : ∀ i, FiniteOver B (PrincipalOpen C (f i).val)) :
    FiniteOver B C := by
  choose E hE hloc using fun i => localNumerators B C (f i) (hc i)
  let G := Finset.univ.biUnion fun i => insert (f i).val (insert (b i).val (E i))
  let R := Subring.closure (B ∪ (G : Set L))
  have hg (i : Fin r) : (↑(insert (f i).val (insert (b i).val (E i))) : Set L) ⊆ R :=
    fun _ hx => Subring.subset_closure (.inr
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩))
  let u (i : Fin r) : R := ⟨(f i).val, hg i (Finset.mem_insert_self ..)⟩
  let v (i : Fin r) : R := ⟨(b i).val,
    hg i (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))⟩
  have huv : ∑ i, v i * u i = 1 := by
    apply Subtype.ext
    have he' := congrArg C.subtype he
    change R.subtype (∑ i, v i * u i) = R.subtype 1
    simp only [map_sum, map_mul, map_one] at he' ⊢
    exact he'
  refine ⟨G, Set.Subset.antisymm ?_ (show R ≤ C from Subring.closure_le.mpr ?_)⟩
  · intro x hx
    -- The ideal of denominators contains a power of every cover element.
    let I : Ideal R := {
      carrier := {d : R | d.val*x ∈ R}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change (a.val + b.val)*x ∈ R
        rw [add_mul]
        exact R.add_mem ha hb
      smul_mem' := fun a b hb => by
        change a.val * b.val * x ∈ R
        rw [mul_assoc]
        exact R.mul_mem a.property hb }
    have hu (i : Fin r) : u i ∈ I.radical := by
      obtain ⟨m, hm⟩ := hloc i R (fun _ ha => Subring.subset_closure (.inl ha)) (u i).property
        (fun _ ht => hg i (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))) x hx
      exact ⟨m, hm⟩
    have h1 : (1 : R) ∈ I.radical := by
      rw [← huv]
      exact I.radical.sum_mem fun i _ => I.radical.mul_mem_left _ (hu i)
    obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp h1
    rw [one_pow] at hm
    change (1 : L)*x ∈ R at hm
    rwa [one_mul] at hm
  · rintro x (hx | hx)
    · exact h hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    simp only [Finset.mem_insert] at hi
    rcases hi with rfl | rfl | hi
    · exact (f i).property
    · exact (b i).property
    · exact hE i hi

set_option maxHeartbeats 800000 in
theorem goodIdeal (K : Subfield L) (C : Subring L) (hc : ∀ c : K, c.val ∈ C)
    (hn : ¬FiniteOver (K : Set L) (C : Set L)) :
    Ideal.span {x : C | x ≠ 0 ∧ FiniteOver K (PrincipalOpen C x.val)} ≠ ⊤ := by
  intro htop
  rw [Ideal.eq_top_iff_one, Ideal.span, Finsupp.mem_span_iff_linearCombination] at htop
  obtain ⟨b, he⟩ := htop
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at he
  let e := Fintype.equivFin b.support
  apply hn
  refine cover (K : Set L) C (fun x hx => hc ⟨x,hx⟩)
    (fun i => (e.symm i).val.val) (fun i => b (e.symm i).val)
    ?_ (fun i => (e.symm i).val.property.1) (fun i => (e.symm i).val.property.2)
  rw [← he, ← Finset.sum_attach b.support]
  exact Fintype.sum_equiv e.symm (fun i => b (e.symm i).val * (e.symm i).val.val)
    (fun i => b i.val * i.val.val) fun i => rfl

private theorem transport (K : Subfield L) (C : Subring L) (σ : L ≃+* L)
    (hk : ∀ x : L, σ x ∈ K ↔ x ∈ K) (hc : ∀ x : L, σ x ∈ C ↔ x ∈ C)
    (s : L) (h : FiniteOver K (PrincipalOpen C s)) :
    FiniteOver K (PrincipalOpen C (σ s)) := by
  obtain ⟨E,hE⟩ := h
  have he : σ.toRingHom '' ((K : Set L) ∪ (E : Set L)) =
      (K : Set L) ∪ (E.image σ : Set L) := by
    ext x
    obtain ⟨x,rfl⟩ := σ.surjective x
    change σ x ∈ σ '' _ ↔ _
    simp [Set.mem_image,σ.injective.eq_iff,hk]
  refine ⟨E.image σ,?_⟩
  rw [← he,← RingHom.map_closure]
  ext x
  obtain ⟨x,rfl⟩ := σ.surjective x
  change (∃ n : ℕ, σ s ^ n * σ x ∈ C) ↔ σ x ∈ σ '' _
  simp only [Set.mem_image,σ.injective.eq_iff,exists_eq_right]
  change _ ↔ x ∈ (Subring.closure ((K : Set L) ∪ (E : Set L)) : Set L)
  rw [← hE]
  exact exists_congr fun n => by rw [← map_pow,← map_mul,hc]; rfl

set_option maxHeartbeats 800000 in
theorem largeCharacter [Countable L] [IsAlgClosed Ω] (j : K →+* Ω)
    (hK : ∀ σ ∈ G, ∀ t : L, σ t ∈ K ↔ t ∈ K)
    (hc : ∀ c : K, c.val ∈ C) (hs : ∀ σ ∈ G, ∀ x : L, σ x ∈ C ↔ x ∈ C)
    (he : ∀ x ∈ C, Expanded K G x)
    (hm : Moves K G) (hn : ¬FiniteOver (K : Set L) (C : Set L)) :
    ∃ χ : L → Ω, (∀ c : K, χ c.val = j c) ∧
      (∀ x ∈ C, ∀ y ∈ C, χ (x+y) = χ x + χ y ∧ χ (x*y) = χ x * χ y) ∧
      ∀ s ∈ C, χ s ≠ 0 → ¬FiniteOver K (PrincipalOpen C s) := by
  let S := {x : C | x ≠ 0 ∧ FiniteOver K (PrincipalOpen C x.val)}
  let J := Ideal.span S
  obtain ⟨P,hP,hJP⟩ := Ideal.exists_le_maximal J (goodIdeal K C hc hn)
  let H := K ⊓ fixed G
  let hk : H →+* K := Subfield.inclusion inf_le_left
  let toC : K →+* C := K.subtype.codRestrict C hc
  letI := hk.toAlgebra
  letI := Ideal.Quotient.field P
  let q := Ideal.Quotient.mk P
  have : Countable (C ⧸ P) := (Ideal.Quotient.mk_surjective (I := P)).countable
  letI := ((q.comp toC).comp hk).toAlgebra
  obtain ⟨f,hf⟩ := embed_countable (H := H) (E := C ⧸ P) j
    (fun r => r.property.2) hm
  let inc : constants C G →+* C := Subring.inclusion inf_le_left
  let z : constants C G →+* Ω := (f.comp q).comp inc
  have hz (c : K) (w : constants C G) (h : c.val = w.val) : j c = z w := by
    let t : H := ⟨c.val,c.property,h.symm ▸ w.property.2⟩
    have heq : toC (hk t) = inc w := Subtype.ext h
    exact (hf t).symm.trans (congrArg (f.comp q) heq)
  let I (x : L) := ∃ h : x ∈ C, (⟨x,h⟩ : C) ∈ J
  have hi : Linear K I := by
    refine ⟨⟨C.zero_mem,J.zero_mem⟩,?_,?_⟩
    · rintro x y ⟨hx,h⟩ ⟨hy,g⟩
      exact ⟨C.add_mem hx hy,J.add_mem h g⟩
    · rintro c x ⟨hx,h⟩
      exact ⟨C.mul_mem (hc c) hx,J.mul_mem_left (toC c) h⟩
  have hiσ (σ) (hσ : σ ∈ G) (x) (hx : I x) : I (σ x) := by
    obtain ⟨hx,h⟩ := hx
    let g := (σ.toRingHom.comp C.subtype).codRestrict C
      (fun t => (hs σ hσ t).mpr t.property)
    have hle : J ≤ Ideal.comap g J := by
      apply Ideal.span_le.mpr
      intro t ht
      change g t ∈ Ideal.span S
      apply Ideal.subset_span
      refine ⟨?_,transport K C σ (hK σ hσ) (hs σ hσ) t.val ht.2⟩
      intro ht'
      exact ht.1 (Subtype.ext (σ.injective ((congrArg Subtype.val ht').trans (map_zero σ).symm)))
    exact ⟨(hs σ hσ x).mpr hx,hle h⟩
  have hz0 (w : constants C G) (h : I w.val) : z w = 0 := by
    have heq : q (inc w) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hJP h.choose_spec)
    exact (congrArg f heq).trans (map_zero f)
  obtain ⟨χ,hχ,hop,hzero⟩ := extend (fun σ hσ t => (hK σ hσ t).mpr)
    hz hc (fun σ hσ t => (hs σ hσ t).mpr) he I hi hiσ (fun _ hx => hx.choose) hz0
  refine ⟨χ,hχ,hop,fun s h hs hloc => hs (hzero s ⟨h,Ideal.subset_span ⟨?_,hloc⟩⟩)⟩
  intro h0
  have heq : s = 0 := congrArg Subtype.val h0
  apply hs
  rw [heq]
  exact (hχ 0).trans (map_zero j)

end BCHM.Session3.Descent
end
