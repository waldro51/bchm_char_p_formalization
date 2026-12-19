module

public import BCHM.Types.Comparison
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Subdivide a regular cone near a specified primitive ray. The integral
height det(t, -) increases the edge product by at least one on each child
of a deficient edge strictly to the right of t. -/

@[expose] public section
namespace BCHM.Comparison.Subdivision
open List

private theorem invariants {L : List Ray} (h : Subdivision L) :
    L.head? = some (1,0) ∧ L.getLast? = some (0,1) ∧
      L.IsChain (fun u v => det u v = 1) := by
  induction h with
  | endpoints => simp [det]
  | insert l r v w _ ih =>
    obtain ⟨hh, ht, hs⟩ := ih
    obtain ⟨hl, he, hr⟩ := isChain_append_cons_cons.mp hs
    refine ⟨?_, ?_, isChain_append_cons_cons.mpr ⟨hl, ?_, isChain_cons_cons.mpr ⟨?_, hr⟩⟩⟩
    · cases l <;> exact hh
    · simpa only [getLast?_append, getLast?_cons_cons] using ht
    · simp [det, Prod.fst_add, Prod.snd_add] at he ⊢
      linarith
    · simp [det, Prod.fst_add, Prod.snd_add] at he ⊢
      linarith

private def score (t x y : Ray) : ℤ := ((x.1 : ℤ) + x.2) * det t y

private theorem heightAdd (t x y : Ray) : det t (x+y) = det t x + det t y := by
  simp [det]
  ring

private theorem positiveSize (t x : Ray) (hx : 0 < det t x) :
    0 < (x.1 : ℤ) + x.2 := by
  by_contra! h
  have ha : x.1 = 0 := by omega
  have hb : x.2 = 0 := by omega
  simp [det, ha, hb] at hx

/-- A block of new rays can be inserted independently of its context. -/
private def Patch (x y : Ray) (M : List Ray) : Prop :=
  ∀ l r : List Ray, Subdivision (l ++ x :: y :: r) →
    Subdivision (l ++ x :: (M ++ y :: r))

private theorem refineEdge (t : Ray) (B : ℤ) (n : ℕ) (x y : Ray)
    (hx : 0 < det t x) (hy : 0 < det t y) (h : B < score t x y + n) :
    ∃ M : List Ray, Patch x y M ∧
      IsChain (fun a b => B < score t a b) (x :: (M ++ [y])) := by
  induction n generalizing x y with
  | zero => exact ⟨[], fun _ _ h => h, by simpa using h⟩
  | succ n ih =>
    have hz : 0 < det t (x+y) := by rw [heightAdd]; omega
    have h1 : B < score t x (x+y) + n := by
      unfold score at h ⊢
      rw [heightAdd]
      push_cast at h
      nlinarith [mul_pos (positiveSize t x hx) hx]
    have h2 : B < score t (x+y) y + n := by
      simp only [score, Prod.fst_add, Prod.snd_add, Nat.cast_add, Nat.cast_succ] at h ⊢
      nlinarith [mul_pos (positiveSize t y hy) hy]
    obtain ⟨L, hL, hl⟩ := ih x (x+y) hx hz h1
    obtain ⟨R, hR, hr⟩ := ih (x+y) y hz hy h2
    refine ⟨L ++ (x+y) :: R, fun l r hs => ?_, ?_⟩
    · have h' := hR (l ++ [x]) r (by simpa using Subdivision.insert l r x y hs)
      simp only [append_assoc, cons_append, nil_append] at h' ⊢
      exact hL l (R ++ y :: r) h'
    · rw [append_assoc, cons_append]
      exact isChain_cons_split.mpr ⟨hl, hr⟩

/-- The suffix already has positive height. Subdivide all its edges. -/
private theorem refineTail (t : Ray) (B : ℕ) (r : List Ray) (x : Ray)
    (hx : 0 < det t x) (hr : ∀ y ∈ r, 0 < det t y) :
    ∃ r' : List Ray, (∀ l, Subdivision (l ++ x :: r) → Subdivision (l ++ x :: r')) ∧
      IsChain (fun a b => (B : ℤ) < score t a b) (x :: r') := by
  induction r generalizing x with
  | nil => exact ⟨[], fun _ h => h, .singleton _⟩
  | cons y r ih =>
    have hy := hr y (by simp)
    obtain ⟨s, hs, hcs⟩ := ih y hy (fun _ h => hr _ (mem_cons_of_mem _ h))
    obtain ⟨M, hm, hcm⟩ := refineEdge t B B x y hx hy
      (lt_add_of_pos_left _ (mul_pos (positiveSize t x hx) hy))
    refine ⟨M ++ y :: s, fun l h => hm l s ?_, isChain_cons_split.mpr ⟨hcm, hcs⟩⟩
    simpa using hs (l ++ [x]) (by simpa using h)

private theorem detTrans (x y z : Ray) (h : 0 < det x y) (h' : 0 < det y z) :
    0 < det x z := by
  have hp : 0 < (y.1 : ℤ) := by
    by_contra! hy
    have hy' : y.1 = 0 := by omega
    simp [det, hy'] at h'
    exact (not_lt_of_ge (by positivity)) h'
  apply pos_of_mul_pos_right _ hp.le
  have he : (y.1 : ℤ) * det x z = x.1 * det y z + z.1 * det x y := by
    unfold det; ring
  have hx : 0 < (x.1 : ℤ) := by
    by_contra! hx
    have hx' : x.1 = 0 := by omega
    simp [det, hx'] at h
    exact (not_lt_of_ge (by positivity)) h
  rw [he]
  exact add_pos_of_pos_of_nonneg (mul_pos hx h') (mul_nonneg (by positivity) h.le)

private theorem positiveTail (t x : Ray) (r : List Ray) (h : 0 < det t x)
    (hs : IsChain (fun a b => det a b = 1) (x :: r)) :
    ∀ y ∈ r, 0 < det t y := by
  induction r generalizing x with
  | nil => simp
  | cons z r ih =>
    obtain ⟨he, hr⟩ := isChain_cons_cons.mp hs
    have hz := detTrans t x z h (by rw [he]; decide)
    exact forall_mem_cons.mpr ⟨hz, ih z hz hr⟩


private theorem locate (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (l r : List Ray) (v w : Ray) (hs : Subdivision (l ++ v :: w :: r)) :
    ∃ (l' : List Ray) (x : Ray) (r' : List Ray),
      Subdivision (l' ++ (a • v + b • w) :: x :: r') := by
  have hs' := Subdivision.insert l r v w hs
  rcases lt_trichotomy a b with h | h | h
  · have hrec := locate a (b-a) ha (by omega) ((Nat.coprime_sub_self_right h.le).mpr hc)
      (l ++ [v]) r (v+w) w (by simpa using hs')
    have he : a • (v+w) + (b-a) • w = a • v + b • w := by
      rw [smul_add, add_assoc, ← add_smul, Nat.add_sub_of_le h.le]
    rwa [he] at hrec
  · subst b
    have he : a = 1 := by simpa [Nat.Coprime] using hc
    subst a
    exact ⟨l ++ [v], w, r, by simpa using hs'⟩
  · have hrec := locate (a-b) b (by omega) hb ((Nat.coprime_sub_self_left h.le).mpr hc)
      l (w :: r) v (v+w) hs'
    have he : (a-b) • v + b • (v+w) = a • v + b • w := by
      rw [smul_add, ← add_assoc, ← add_smul, Nat.sub_add_cancel h.le]
    rwa [he] at hrec
termination_by a + b

private theorem distant (l r : List Ray) (v w : Ray)
    (hs : Subdivision (l ++ v :: w :: r)) (n : ℕ) :
    ∃ s : List Ray, Subdivision (l ++ v :: (n • v + w) :: s) := by
  induction n with
  | zero => exact ⟨r, by simpa using hs⟩
  | succ n ih =>
    obtain ⟨s, hs'⟩ := ih
    exact ⟨(n • v + w) :: s, by
      simpa only [succ_nsmul', add_assoc] using Subdivision.insert l s v (n • v + w) hs'⟩

private theorem pack (B : ℕ) (l r : List Ray) (t x : Ray)
    (hs : Subdivision (l ++ t :: x :: r)) (hsize : l ≠ [] ∨ x.1 ≠ 0) :
    ∃ (m : ℕ) (F : Fan m) (j : Fin m), j.val = l.length ∧ F.v j.castSucc = t ∧
      F.v j.succ = x ∧ (∀ (i : Fin m) (h : i.val < l.length), F.v i.castSucc = l[i.val]) ∧
      ∀ i : Fin m, j < i → (B : ℤ) < score t (F.v i.castSucc) (F.v i.succ) := by
  obtain ⟨_, he, hc⟩ := isChain_append_cons_cons.mp (invariants hs).2.2
  have hx : 0 < det t x := by rw [he]; decide
  obtain ⟨s, hs', hsc⟩ := refineTail t B r x hx (positiveTail t x r hx hc)
  have hsub : Subdivision (l ++ t :: x :: s) := by
    simpa using hs' (l ++ [t]) (by simpa using hs)
  obtain ⟨hfirst, hlast, hreg⟩ := invariants hsub
  have hlen : 0 < l.length + s.length := by
    by_contra! h
    have hl : l = [] := length_eq_zero_iff.mp (by omega)
    have hr : s = [] := length_eq_zero_iff.mp (by omega)
    have hx' : x = (0,1) := by simpa [hl, hr] using hlast
    simp [hl, hx'] at hsize
  have repr : ∃ n, ∃ f : Fin n → Ray, ofFn f = l ++ t :: x :: s :=
    ⟨_, _, ofFn_get _⟩
  obtain ⟨_|m, f, hf⟩ := repr
  · simp at hf
  have hm := congrArg List.length hf
  simp only [length_ofFn, length_append, length_cons] at hm
  rw [← hf] at hfirst hlast hreg hsub
  have hf0 : f 0 = (1,0) := by simpa [ofFn_succ] using hfirst
  have hfm : f (Fin.last m) = (0,1) := by
    rw [getLast?_eq_some_getLast (by simp), getLast_ofFn_succ] at hlast
    exact Option.some.inj hlast
  let F : Fan m := ⟨f, by omega, hsub, hf0, hfm,
    fun i => isChain_ofFn.mp hreg i.val (by omega)⟩
  let j : Fin m := ⟨l.length, by omega⟩
  have val (i : Fin (m+1)) : F.v i = (l ++ t :: x :: s)[i.val]'(by
      simp only [length_append, length_cons]; omega) := by
    change f i = _
    simp only [← hf, List.getElem_ofFn, Fin.eta]
  refine ⟨m, F, j, rfl, ?_, ?_, ?_, ?_⟩
  · rw [val, getElem_append_right (by simp [j])]
    simp [j]
  · rw [val, getElem_append_right (by simp [j])]
    simp [j]
  · intro i hi
    rw [val, getElem_append_left (show i.castSucc.val < l.length from hi)]
    rfl
  · intro i hi
    have hi' : l.length < i.val := hi
    obtain ⟨k, hk⟩ : ∃ k, i.val = l.length + 1 + k := ⟨i.val - l.length - 1, by omega⟩
    have hscore := isChain_iff_getElem.mp hsc k (by simp only [length_cons]; omega)
    rw [val, val, getElem_append_right (by simp; omega), getElem_append_right (by simp; omega)]
    simp only [Fin.val_castSucc, Fin.val_succ, show i.val - l.length = k+1 by omega,
      show i.val+1-l.length = k+1+1 by omega, getElem_cons_succ]
    exact hscore

theorem interior (ρ : ℚ) (h : 0 ≤ ρ) (B N : ℕ) (hn : 0 < N) :
    ∃ (m : ℕ) (F : Fan m) (j : Fin (m+1)), j.val = 1 ∧ F.v j = (N,1) ∧
      ∀ i : Fin m, 0 < i.val →
        (B : ℚ) < ((F.v i.castSucc).1 + (F.v i.castSucc).2 : ℚ) * slope ρ (F.v i.succ) := by
  obtain ⟨s, hs⟩ := distant [] [] (1,0) (0,1) .endpoints N
  have hN : N • ((1,0) : Ray) + (0,1) = (N,1) := by ext <;> simp
  rw [hN] at hs
  obtain ⟨m, F, j, hj, _, hx, _, hr⟩ := pack B [] s (1,0) (N,1) hs (.inr hn.ne')
  refine ⟨m, F, j.succ, by simp [hj], hx, fun i hi => ?_⟩
  have hbound := hr i (Fin.lt_def.mpr (by simpa [hj] using hi))
  simp [score, det] at hbound
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg h (Nat.cast_nonneg _))) (by positivity))
  exact_mod_cast hbound

private theorem leftDistant (l r : List Ray) (v w : Ray)
    (hs : Subdivision (l ++ v :: w :: r)) (n : ℕ) :
    ∃ s : List Ray, Subdivision (s ++ (v + n • w) :: w :: r) := by
  induction n with
  | zero => exact ⟨l, by simpa using hs⟩
  | succ n ih =>
    obtain ⟨s, hs'⟩ := ih
    exact ⟨s ++ [v + n • w], by
      simpa only [succ_nsmul, add_assoc, append_assoc, cons_append, nil_append] using
        Subdivision.insert s r (v + n • w) w hs'⟩

/-- Refine on both sides of a primitive interior ray. The later edge bounds
can be imposed without moving either of the two nearest rays. -/
theorem sectorBoth (a b N M : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    ∃ (m : ℕ) (F : Fan m) (j i : Fin m), i.succ = j.castSucc ∧
      F.v j.castSucc = (a,b) ∧ N < (F.v j.succ).1 ∧ N ≤ (F.v i.castSucc).2 ∧
      ∀ i : Fin m, j < i →
        (M : ℚ) < ((F.v i.castSucc).1 + (F.v i.castSucc).2 : ℚ) *
          slope (-(b : ℚ)/a) (F.v i.succ) := by
  obtain ⟨l, w, r, hs⟩ := locate a b ha hb hc [] [] (1,0) (0,1) .endpoints
  have hab : a • ((1,0) : Ray) + b • ((0,1) : Ray) = (a,b) := by
    ext <;> simp
  rw [hab] at hs
  obtain ⟨s, hs'⟩ := distant l r (a,b) w hs (N+1)
  have hbig : N < ((N+1) • ((a,b) : Ray) + w).1 := by
    change N < (N+1) • a + w.1
    rw [nsmul_eq_mul]
    nlinarith
  have hl : l ≠ [] := by
    intro he
    have h := (invariants hs).1
    simp [he] at h
    omega
  obtain ⟨p,v,he⟩ : ∃ (p : List Ray) (v : Ray), l = p ++ [v] :=
    ⟨l.dropLast,l.getLast hl,(dropLast_append_getLast hl).symm⟩
  rw [he,append_assoc,cons_append,nil_append] at hs'
  obtain ⟨u,hu⟩ := leftDistant p _ v (a,b) hs' N
  let y := v + N • ((a,b) : Ray)
  have hy : N ≤ y.2 := by
    change N ≤ v.2 + N • b
    rw [nsmul_eq_mul]
    nlinarith
  obtain ⟨m,F,j,hj',hj,hx,hl',hr⟩ :=
    pack (a*M) (u ++ [y]) s (a,b) ((N+1) • ((a,b) : Ray) + w)
      (by simpa only [append_assoc,cons_append,nil_append] using hu) (.inr (by omega))
  simp only [length_append,length_singleton] at hj'
  let i : Fin m := ⟨u.length, by omega⟩
  have hi : F.v i.castSucc = y := by
    rw [hl' i (by simp [i]), getElem_append_right (by simp [i])]
    simp [i]
  refine ⟨m,F,j,i,Fin.ext hj'.symm,hj,hx.symm ▸ hbig,hi.symm ▸ hy,fun i hi => ?_⟩
  have hbound := hr i hi
  have hq : (a : ℚ) * M < ((F.v i.castSucc).1 + (F.v i.castSucc).2 : ℚ) *
      ((a : ℚ) * (F.v i.succ).2 - (b : ℚ) * (F.v i.succ).1) := by
    unfold score det at hbound
    push_cast at hbound
    exact_mod_cast hbound
  unfold slope
  field_simp
  linarith

theorem sector (a b N M : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    ∃ (m : ℕ) (F : Fan m) (j : Fin m),
      F.v j.castSucc = (a,b) ∧ N < (F.v j.succ).1 ∧
      ∀ i : Fin m, j < i →
        (M : ℚ) < ((F.v i.castSucc).1 + (F.v i.castSucc).2 : ℚ) *
          slope (-(b : ℚ)/a) (F.v i.succ) := by
  obtain ⟨m,F,j,_,_,hj,hx,_,hr⟩ := sectorBoth a b N M ha hb hc
  exact ⟨m,F,j,hj,hx,hr⟩

end BCHM.Comparison.Subdivision
end
