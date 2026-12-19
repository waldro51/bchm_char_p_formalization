module
public import BCHM.Session3.PencilWindow
import Mathlib.Tactic.Abel

/-! Lowering all but two components for comparison while retaining the
full boundary and all its slope equations. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Reduction
open Session3 Session3.Glue Session3.Zero Comparison Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {p : ℕ}
  {a : Modification X W} {K B : Divisor X}

/-- The principal relations are for the full boundary. Only the
auxiliary two-floor datum has lowered coefficients. -/
structure Prepared (p : ℕ) (D : TwoFloors X W) (B : Divisor X) : Prop where
  data : Data p D.f D.K B
  fail : ¬FlipExists D.f D.K B
  one : B D.S = 1
  two : B D.A = 1
  below : D.S.divisor + D.A.divisor + D.B ≤ B
  sign : D.ρ < 0
  anti : ∀ P : Prime X, B P = 1 → Ample D.f.f (-P.divisor)
  adj : ∃ q : ℚ, 0 < q ∧ QPrincipal (D.K+B-(q:ℝ) • D.S.divisor)
  mult : ∀ P : Prime X, B P = 1 → ∃ q : ℚ, 0 < q ∧ QPrincipal (P.divisor-(q:ℝ) • D.S.divisor)

theorem Prepared.noFlip {D : TwoFloors X W} (h : Prepared p D B) : ¬HasFlip D := by
  obtain ⟨q,hq,he⟩ := h.adj
  have hw := D.contr.2.1
  obtain ⟨F,_,hF⟩ := push_prime D.f hw D.small D.S
  have hr := ratAdd (ratOfCanonical D.dlt.1.2.1.2.1)
    (ratAdd (ratAdd (rat_prime D.S) (rat_prime D.A)) D.rational)
  have ht : QPrincipal (D.K+(D.S.divisor+D.A.divisor+D.B)-(D.κ:ℝ) • D.S.divisor) := by
    simpa only [add_assoc] using D.adjoint
  exact fun hflip => missing h.data h.fail D.S hq he F hF
    (floor_model D.f D.dlt.1.2.1.1 hw D.factorial hF hr (Rat.cast_pos.mpr D.pos) ht hflip)

theorem all_slopes (d : Data p a K B)
    (S : Prime X) (hs : Ample a.f (-S.divisor))
    (hn : ∀ P : Prime X, B P = 1 → Ample a.f (-P.divisor))
    (hd : ∀ A, QCartier A → NumEq a.f A 0 → Descends a.f A) (x : W.S) :
    ∃ U : W.S.Opens, x ∈ U ∧ ∀ J : Window a K B, Set.range J.j ⊆ (U : Set W.S) →
      ∀ R : Prime J.Y, Open.prime J.i R = S →
        ∀ P : Prime J.Y, Open.divisor J.i B P = 1 →
          ∃ q : ℚ, 0 < q ∧ QPrincipal (P.divisor-(q:ℝ) • R.divisor) := by
  have hx := d.dlt.1.2.1.1
  obtain ⟨C,_,hneg,hzero⟩ := negative_test a hx d.fac d.rank
  let A := B.support.filter (fun P => B P = 1)
  have props (i : {P // P ∈ A}) : ∃ (q : ℚ) (U : W.S.Opens), 0 < q ∧ x ∈ U ∧
      ∀ (Y : Variety k) (j : Y.S ⟶ X.S) [IsOpenImmersion j],
        Set.range j ⊆ a.f ⁻¹' (U : Set W.S) →
        QPrincipal (Open.divisor j (i.val.divisor-(q:ℝ) • S.divisor)) := by
    obtain ⟨q,hq,hc,ht⟩ := slope a hx d.fac C hzero S (hneg _ hs) _ (rat_prime i.val)
      (hneg _ (hn _ (Finset.mem_filter.mp i.property).2))
    obtain ⟨U,hU,hu⟩ := principal_open x (hd _ hc ht)
    exact ⟨q,U,hq,hU,hu⟩
  choose q V hq hv he using props
  let U : W.S.Opens := ⟨⋂ i ∈ A.attach, (V i : Set W.S),
    isOpen_biInter_finset fun i _ => (V i).isOpen⟩
  refine ⟨U,Set.mem_iInter₂.mpr (fun i _ => hv i),?_⟩
  intro J hj R hr P hp
  have hb : B (Open.prime J.i P) = 1 := hp
  let i : {P // P ∈ A} := ⟨Open.prime J.i P,Finset.mem_filter.mpr
    ⟨Finsupp.mem_support_iff.mpr (by rw [hb];exact one_ne_zero),hb⟩⟩
  have hl : Set.range J.i ⊆ a.f ⁻¹' (V i : Set W.S) := by
    rw [J.image]
    exact Set.preimage_mono (fun _ h => Set.mem_iInter₂.mp (hj h) i (Finset.mem_attach _ _))
  have e := he i J.Y J.i hl
  rw [← hr] at e
  refine ⟨q i,hq i,?_⟩
  rw [← prime_eq J.i P,← prime_eq J.i R]
  convert e using 1
  ext; rfl

set_option maxHeartbeats 600000 in
theorem prepare_at (d : Data p a K B)
    (S P : Prime X) (hs : B S = 1) (hp : B P = 1) (hne : S ≠ P)
    (hn : ∀ Q : Prime X, B Q = 1 → Ample a.f (-Q.divisor))
    (hd : ∀ A, QCartier A → NumEq a.f A 0 → Descends a.f A)
    (x : W.S) (hx : FailsAt a K B x) (U : W.S.Opens) (hu : x ∈ U) :
    ∃ J : Window a K B, Set.range J.j ⊆ (U : Set W.S) ∧ J.j J.x = x ∧
      ∃ D : TwoFloors J.Y J.T, D.f = J.b ∧ D.K = Open.divisor J.i K ∧ Open.prime J.i D.S = S ∧
        Open.prime J.i D.A = P ∧ Prepared p D (Open.divisor J.i B) := by
  have hX := d.dlt.1.2.1.1
  have hK := ratOfCanonical d.dlt.1.2.1.2.1
  obtain ⟨C,_,hneg,hzero⟩ := negative_test a hX d.fac d.rank
  have hS := hneg _ (hn S hs)
  have hD := hneg _ d.neg
  obtain ⟨G,hg,hG,hgs,hgp,hlt,hl,he,hda⟩ := lower K B d.dlt d.fac d.rat C hD S P hne hs hp
  have hr := ratAdd hK (ratAdd (ratAdd (rat_prime S) (rat_prime P)) hg)
  obtain ⟨q,hq,hqc,hqz⟩ := slope a hX d.fac C hzero S hS _ (ratAdd hK d.rat) hD
  obtain ⟨r,hr',hrc,hrz⟩ := slope a hX d.fac C hzero S hS _ hr hda
  obtain ⟨L,hL,hq'⟩ := principal_open x (hd _ hqc hqz)
  obtain ⟨M,hM,hr''⟩ := principal_open x (hd _ hrc hrz)
  obtain ⟨N,hN,hall⟩ := all_slopes d S (hn S hs) hn hd x
  obtain ⟨J,hjx,hj⟩ := window d.contraction x hx (U ⊓ L ⊓ M ⊓ N) ⟨⟨⟨hu,hL⟩,hM⟩,hN⟩
  obtain ⟨R,hR⟩ := J.survives d S (hn S hs)
  obtain ⟨A,hA⟩ := J.survives d P (hn P hp)
  have hmult := hall J (fun _ h => (hj h).2) R hR
  subst S P
  obtain ⟨v,hv,hv'⟩ := hmult A hp
  have hρ : QPrincipal (A.divisor + ((-v : ℚ):ℝ) • R.divisor) := by
    simpa only [Rat.cast_neg,neg_smul,sub_eq_add_neg] using hv'
  have h1 := hq' J.Y J.i (by rw [J.image];exact Set.preimage_mono (fun _ h => (hj h).1.1.2))
  have h2 := hr'' J.Y J.i (by rw [J.image];exact Set.preimage_mono (fun _ h => (hj h).1.2))
  have hrel : QPrincipal (Open.divisor J.i K+Open.divisor J.i B-(q:ℝ) • R.divisor) := by
    rw [← prime_eq J.i R]
    convert h1 using 1
    ext; rfl
  have eq : Open.divisor J.i ((Open.prime J.i R).divisor+(Open.prime J.i A).divisor+G) =
      R.divisor + A.divisor + Open.divisor J.i G := by
    rw [← prime_eq J.i R,← prime_eq J.i A]
    ext; rfl
  have d' := J.restrict d
  have hdlt := Open.dlt J.i J.hi d'.dlt.1.2.1.1 d.fac d'.fac d.dlt hl he
  rw [eq] at hdlt
  have hrel' : QPrincipal (Open.divisor J.i K+(R.divisor+A.divisor+Open.divisor J.i G)-
      (r:ℝ) • R.divisor) := by
    rw [← eq,← prime_eq J.i R]
    convert h2 using 1
    ext; rfl
  let D : TwoFloors J.Y J.T := ⟨J.b,J.hc,J.affine,d'.small,d'.fac,R,A,
    fun h => hne (congrArg _ h),Open.divisor J.i K,Open.divisor J.i G,hdlt,
    fun Q => hg (Open.prime J.i Q),⟨fun Q => hG (Open.prime J.i Q),hgs,hgp,
      fun Q => hlt (Open.prime J.i Q)⟩,J.anti R (hn _ hs),-v,r,hr',hρ,
      by simpa only [add_assoc] using hrel'⟩
  have hbelow : R.divisor + A.divisor + Open.divisor J.i G ≤ Open.divisor J.i B := by
    rw [← eq]
    exact fun Q => he (Open.prime J.i Q)
  exact ⟨J,fun _ h => (hj h).1.1.1,hjx,D,rfl,rfl,rfl,rfl,d',J.noFlip d.fac,hs,hp,hbelow,
    neg_neg_of_pos hv,fun Q h => J.anti Q (hn _ h),⟨q,hq,hrel⟩,hmult⟩

theorem prepare (d : Data p a K B)
    (S P : Prime X) (hs : B S = 1) (hp : B P = 1) (hne : S ≠ P)
    (hn : ∀ Q : Prime X, B Q = 1 → Ample a.f (-Q.divisor))
    (hd : ∀ A, QCartier A → NumEq a.f A 0 → Descends a.f A)
    (x : W.S) (hx : FailsAt a K B x) (U : W.S.Opens) (hu : x ∈ U) :
    ∃ J : Window a K B, Set.range J.j ⊆ (U : Set W.S) ∧ J.j J.x = x ∧
      ∃ D : TwoFloors J.Y J.T, D.f = J.b ∧ Open.prime J.i D.S = S ∧
        Open.prime J.i D.A = P ∧ Prepared p D (Open.divisor J.i B) := by
  obtain ⟨J,hj,hx',D,he,_,hS,hP,h⟩ := prepare_at d S P hs hp hne hn hd x hx U hu
  exact ⟨J,hj,hx',D,he,hS,hP,h⟩

end BCHM.Graphs.Reduction
end
