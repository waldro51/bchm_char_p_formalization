module

public import BCHM.Session5.Vertical
public import BCHM.Session1.Restriction
import BCHM.Session1.ChartClearing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Relatively generated divisors acquire global generators after twisting
by a sufficiently large power of a common base twist. The product of
generators has the intersection of their nonvanishing opens.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session5
variable {k : Type u} [Field k] {X U : Variety k}
variable {D E : Divisor X}

structure GlobalFrame (D : Divisor X) where
  f : X.F
  ne : f ≠ 0
  nn : ∀ P : Prime X, 0 ≤ (ord P f : ℝ) + D P
  live : GeneratesAt D 1 f (genericPoint X.S)

namespace GlobalFrame

def nv (s : GlobalFrame D) : X.S.Opens :=
  ⟨{x | GeneratesAt D 1 s.f x}, isOpen_iff_forall_mem_open.mpr fun _ h => by
    obtain ⟨hn,V,hv,he⟩ := h
    exact ⟨V,fun _ hu => ⟨hn,V,hu,he⟩,V.isOpen,hv⟩⟩

instance (s : GlobalFrame D) : Nonempty s.nv := ⟨⟨_,s.live⟩⟩

theorem eq (s : GlobalFrame D) (P : Prime X) (hp : P.val ∈ s.nv) :
    (ord P s.f : ℝ) + D P = 0 := by
  obtain ⟨_,_,hm,he⟩ := hp
  simpa only [Nat.cast_one,one_mul] using he P hm

theorem ofMem {x : X.S} {f : X.F} (hn : ∀ P : Prime X, 0 ≤ (ord P f : ℝ)+D P)
    (h : GeneratesAt D 1 f x) : ∃ s : GlobalFrame D, x ∈ s.nv := by
  obtain ⟨hf,V,hv,he⟩ := h
  have hη := ((genericPoint_spec X.S).specializes trivial).mem_open V.isOpen hv
  exact ⟨⟨f,hf,hn,hf,V,hη,he⟩, hf,V,hv,he⟩

def one (X : Variety k) : GlobalFrame (0 : Divisor X) where
  f := 1
  ne := one_ne_zero
  nn _ := by simp [ord]
  live := ⟨one_ne_zero,⊤,trivial,fun _ _ => by simp [ord]⟩

theorem product (s : GlobalFrame D) (t : GlobalFrame E) :
    ∃ u : GlobalFrame (D+E), u.nv = s.nv ⊓ t.nv := by
  have hn := mul_ne_zero s.ne t.ne
  have he (P : Prime X) :
      (ord P (s.f*t.f) : ℝ) + (D+E) P = ((ord P s.f : ℝ)+D P) + ((ord P t.f : ℝ)+E P) := by
    simp only [ord,Scheme.ord_mul s.ne t.ne,Int.cast_add,Finsupp.add_apply]
    ring
  have hm (x : X.S) : GeneratesAt (D+E) 1 (s.f*t.f) x ↔ x ∈ s.nv ⊓ t.nv := by
    constructor
    · rintro ⟨_,V,hv,hg⟩
      have hz (P : Prime X) (hp : P.val ∈ V) :
          (ord P s.f : ℝ)+D P = 0 ∧ (ord P t.f : ℝ)+E P = 0 := by
        have h := hg P hp
        rw [Nat.cast_one,one_mul,he] at h
        constructor <;> linarith only [h,s.nn P,t.nn P]
      exact ⟨⟨s.ne,V,hv,fun P hp => by simpa only [Nat.cast_one,one_mul] using (hz P hp).1⟩,
        t.ne,V,hv,fun P hp => by simpa only [Nat.cast_one,one_mul] using (hz P hp).2⟩
    · intro h
      refine ⟨hn,_,h,fun P hp => ?_⟩
      rw [Nat.cast_one,one_mul,he,s.eq P hp.1,t.eq P hp.2,add_zero]
  exact ⟨⟨_,hn,fun P => by rw [he]; exact add_nonneg (s.nn P) (t.nn P),
    (hm _).mpr ⟨s.live,t.live⟩⟩,Opens.ext (Set.ext hm)⟩

theorem power (s : GlobalFrame D) (n : ℕ) :
    ∃ u : GlobalFrame (n • D), s.nv ≤ u.nv := by
  induction n with
  | zero =>
    rw [zero_smul]
    exact ⟨one X,fun _ _ => ⟨one_ne_zero,⊤,trivial,fun _ _ => by simp [one,ord]⟩⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨u,hu⟩ := t.product s
    rw [succ_nsmul]
    exact ⟨u,hu.symm ▸ le_inf ht le_rfl⟩

theorem family {ι : Type*} (I : Finset ι) (D : ι → Divisor X) (s : ∀ i, GlobalFrame (D i)) :
    ∃ u : GlobalFrame (∑ i ∈ I, D i), ∀ x : X.S, x ∈ u.nv ↔ ∀ i ∈ I, x ∈ (s i).nv := by
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨one X, fun _ => iff_of_true
      ⟨one_ne_zero,⊤,trivial,fun _ _ => by simp [one,ord]⟩ (by simp)⟩
  | @insert i I hi ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨u,hu⟩ := (s i).product t
    rw [Finset.sum_insert hi]
    refine ⟨u,fun x => ?_⟩
    rw [hu,Opens.mem_inf,ht,Finset.forall_mem_insert]

end GlobalFrame

def Spanned (D : Divisor X) : Prop := ∀ x : X.S, ∃ s : GlobalFrame D, x ∈ s.nv

theorem generatedTwist (hx : IsNormal X.S) {π : X.S ⟶ U.S} (hd : Generated π D) :
    ∃ (M : Divisor X) (N : ℕ), BaseTwist π M ∧ Spanned (D + N • M) := by
  obtain ⟨M,hM,hcov⟩ := affineBaseTwist hx π
  have hloc (x : X.S) : ∃ (n : ℕ) (s : GlobalFrame (D + n • M)), x ∈ s.nv := by
    obtain ⟨V,t,hv,ht,hz,hp⟩ := hcov x
    obtain ⟨f,hf,hf0,O,ho,he⟩ := hd.2 V x hv
    have hs (P : Prime X) (h : P.val ∈ π ⁻¹ᵁ V.val) : 0 ≤ (ord P f : ℝ)+D P := by
      simpa only [Nat.cast_one,one_mul] using (unroundedSectionTest _ _ _ _ hf0).mp hf P h
    obtain ⟨n,hn⟩ := Session1.clear_poles (W := ⊤) D M f t hf0 ht hs hz
      (fun P _ h => zero_lt_one.trans_le (hp P h))
    refine ⟨n,GlobalFrame.ofMem (fun P => hn P trivial) ⟨mul_ne_zero hf0 (pow_ne_zero n ht),
      O ⊓ π ⁻¹ᵁ V.val,⟨ho,hv⟩,fun P h => ?_⟩⟩
    have e := he P h.1
    have e' := hz P h.2
    simp only [Nat.cast_one,one_mul,ord,Scheme.ord_mul hf0 (pow_ne_zero _ ht),Scheme.ord_pow,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,Finsupp.add_apply,Finsupp.smul_apply,
      nsmul_eq_mul] at e e' ⊢
    linarith only [e,congrArg (fun v : ℝ => (n : ℝ)*v) e']
  choose n s hs using hloc
  have := X.compact
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun x => ((s x).nv : Set X.S))
    (fun x => (s x).nv.isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hs x⟩)
  let N := I.sup n
  refine ⟨M,N,hM,fun x => ?_⟩
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ x))
  obtain ⟨V,t,hv,ht,hz,hp⟩ := hcov x
  have hnn (P : Prime X) : 0 ≤ (ord P t : ℝ)+M P := by
    by_cases h : π P.val ∈ V.val
    · exact (hz P h).ge
    · exact zero_le_one.trans (hp P h)
  obtain ⟨v,hv'⟩ := GlobalFrame.ofMem hnn (x := x)
    ⟨ht,π ⁻¹ᵁ V.val,hv,fun P h => by simpa only [Nat.cast_one,one_mul] using hz P h⟩
  obtain ⟨w,hw⟩ := v.power (N - n y)
  obtain ⟨u,hu⟩ := (s y).product w
  have hle : n y ≤ N := Finset.le_sup hy
  have he : D + N • M = D + n y • M + (N - n y) • M := by
    rw [add_assoc,← add_smul,Nat.add_sub_of_le hle]
  rw [he]
  exact ⟨u,by rw [hu]; exact ⟨hxy,hw hv'⟩⟩

end BCHM.Session5
