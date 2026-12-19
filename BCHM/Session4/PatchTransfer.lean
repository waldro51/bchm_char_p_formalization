module

public import BCHM.Session4.PatchTwist
public import BCHM.Session4.PatchJets

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {k : Type u} [Field k] {X Y W : Variety k}

/-- The two comparisons are on the neighbourhoods of the special fibres.
The forward comparison permits lifting, and the reverse comparison makes
the error vanish on the new fibre. -/
structure Transfers (e : Y.F ≃+* W.F) (q : W.F) (O : W.S.Opens) (N : Y.S.Opens)
    (G E : Divisor W) (D S : Divisor Y) : Prop where
  nonzero : q ≠ 0
  forward : ∀ d : ℕ, ∀ t : Y.F, IsSection (d • D) ⊤ 1 t →
    IsSection (d • G) O 1 (e t/q^d)
  reverse : ∀ d : ℕ, ∀ s : W.F, IsSection (d • (G-E)) O 1 s →
    IsSection (d • (D-S)) N 1 (e.symm (s*q^d))

variable {e : Y.F ≃+* W.F} {q : W.F} {O : W.S.Opens} {N : Y.S.Opens}
  {G E : Divisor W} {D S : Divisor Y}

theorem transferOfTwist {F : Divisor W} (hq : q ≠ 0)
    (h : ∀ P : Prime W, P.val ∈ O → G P = F P + (ord P q : ℝ))
    (h₁ : ∀ d : ℕ, ∀ t : Y.F, IsSection (d • D) ⊤ 1 t → IsSection (d • F) O 1 (e t))
    (h₂ : ∀ d : ℕ, ∀ s : W.F, IsSection (d • (F-E)) O 1 s →
      IsSection (d • (D-S)) N 1 (e.symm s)) :
    Transfers e q O N G E D S :=
  ⟨hq,fun d t ht => untwistSection hq h d (h₁ d t ht),
    fun d _ hs => h₂ d _ (twistError hq h d hs)⟩

theorem restrictSection {d : ℕ} {s : W.F} (h : IsSection (d • G) ⊤ 1 s) :
    IsSection (d • G) O 1 s :=
  h.imp_right fun hh P _ => hh P trivial

theorem Transfers.zero (h : Transfers e q O N G E D S) (hy : IsNormal Y.S)
    (hc : Cartier S) (he : 0 ≤ S) (hn : support S ⊆ N)
    {d : ℕ} (hd : 0 < d) {s : W.F} (hs : IsSection (d • (G-E)) O 1 s)
    {y : Y.S} (hyS : y ∈ support S) {a : Y.F} (ha : LocalEquation D y a) :
    Value y (e.symm s * (e.symm q * a)^d) False := by
  have hv := residueZero hy hc he (hn hyS) hyS ha hd (h.reverse d s hs)
  rw [map_mul,map_pow,mul_assoc,← mul_pow] at hv
  exact hv

theorem Transfers.agree (h : Transfers e q O N G E D S) (hy : IsNormal Y.S)
    (hc : Cartier S) (he : 0 ≤ S) (hn : support S ⊆ N)
    {d : ℕ} (hd : 0 < d) {t : Y.F} {s : W.F}
    (hs : IsSection (d • (G-E)) O 1 (e t/q^d - s))
    {y : Y.S} (hyS : y ∈ support S) {a : Y.F} (ha : LocalEquation D y a)
    {p : Prop} (ht : Value y (t*a^d) p) : Value y (e.symm s * (e.symm q * a)^d) p := by
  have hv := residueZero hy hc he (hn hyS) hyS ha hd (h.reverse d _ hs)
  rw [sub_mul,div_mul_cancel₀ _ (pow_ne_zero _ h.nonzero),map_sub,
    RingEquiv.symm_apply_apply,map_mul,map_pow,sub_mul,mul_assoc,← mul_pow] at hv
  have hr := residueSubtract ht hv
  rwa [sub_sub_cancel] at hr

/-- It suffices to lift on the old model with the prescribed exceptional
order. There is no need to extend the new polarization to the glued space. -/
theorem Transfers.newCharts (h : Transfers e q O N G E D S) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (r : Modification W X) (i : X.F ≃+* Y.F)
    (hi : ∀ s, e.symm (r.pull s) = i s)
    {B : Divisor X} (hg : PushesTo r G B) (hc : Cartier S) (he : 0 ≤ S)
    (hn : support S ⊆ N) (u : X.S → X.F) (a : Y.S → Y.F)
    (hu : ∀ x, LocalEquation B x (u x)) (ha : ∀ y, LocalEquation D y (a y))
    (hlift : ∃ n₀ : ℕ, ∀ d ≥ n₀, ∀ t : W.F, IsSection (d • G) O 1 t →
      ∃ s : W.F, IsSection (d • G) ⊤ 1 s ∧ IsSection (d • (G-E)) O 1 (t-s))
    (hchart : ∀ y : Y.S, ∀ n : ℕ, ∃ (d : ℕ) (t : Y.F) (V : Y.S.Opens),
      n ≤ d ∧ 0 < d ∧ y ∈ V ∧ IsAffineOpen V ∧ IsSection (d • D) ⊤ 1 t ∧
      ∀ z : Y.S, Value z (t*(a z)^d) (z ∈ V)) :
    ∀ y ∈ support S, ∃ (V : Y.S.Opens) (d : ℕ) (s : X.F),
      y ∈ V ∧ IsAffineOpen V ∧ 0 < d ∧ s ≠ 0 ∧
      (∀ x : X.S, ∃ b : X.S.presheaf.stalk x, algebraMap _ X.F b = s*(u x)^d) ∧
      ∀ z ∈ support S, Value z (i s * (e.symm q * a z)^d) (z ∈ V) := by
  obtain ⟨n,hl⟩ := hlift
  intro y hyS
  obtain ⟨d,t,V,hd,hd',hyV,hV,ht,hv⟩ := hchart y n
  obtain ⟨w,hw,hw'⟩ := hl d hd _ (h.forward d t ht)
  let s := r.pull.symm w
  have hsw : r.pull s = w := r.pull.apply_symm_apply w
  have hs : IsSection (d • B) ⊤ 1 s := pushSection hx r hg (by rwa [hsw])
  have hh (z : Y.S) (hz : z ∈ support S) :
      Value z (i s * (e.symm q * a z)^d) (z ∈ V) := by
    rw [← hi,hsw]
    exact h.agree hy hc he hn hd' hw' hz (ha z) (hv z)
  exact ⟨V,d,s,hyV,hV,hd',(map_ne_zero i).mp (nonzeroFromValue hyV (hh y hyS)),
    fun x => germSection hx (Opens.mem_top x) (framePower (hu x) d) hs,hh⟩

end BCHM.BPF.Patch
end
