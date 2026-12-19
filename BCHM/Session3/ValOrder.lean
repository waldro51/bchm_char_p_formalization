module

public import BCHM.Session3.ValShift
public import BCHM.Session3.ValDiscrete
public import BCHM.Session3.ValCanonical

/-! Bounding a fixed rational function by the discrepancy of a sub-klt pair. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k} {v : X.F → ℝ}

lemma Value.of_finite {D : Divisor X} {x : X.S} (hc : Center X v x)
    {ι : Type*} [Fintype ι] (V : X.S.Opens) (hx : x ∈ V)
    (c : ι → ℝ) (f : ι → X.F) (hf : ∀ i, f i ≠ 0)
    (he : ∀ P : Prime X, P.val ∈ V → D P = ∑ i, c i * (ord P (f i) : ℝ)) :
    Value v D (∑ i, c i * v (f i)) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨x,V,_,c ∘ e,f ∘ e,hc,hx,fun i => hf _,?_,?_⟩
  · intro P hP
    exact (he P hP).trans (Equiv.sum_comp e (fun i => c i * (ord P (f i) : ℝ))).symm
  · exact (Equiv.sum_comp e (fun i => c i * v (f i))).symm

structure CrossingChart (X : Variety k) (S : Divisor X) (x : X.S) where
  n : ℕ
  t : Fin n → X.S.presheaf.stalk x
  dim : ringKrullDim (X.S.presheaf.stalk x) = n
  span : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _
  j : {P : Prime X // S P ≠ 0 ∧ x ∈ P.locus} → Fin n
  inj : Function.Injective j
  eqn : ∀ P, LocalEquation P.val.divisor x (germ X x (t (j P)))

namespace CrossingChart

variable {S : Divisor X} {x : X.S}

lemma of_snc (h : SNCAt S x) : Nonempty (CrossingChart X S x) := by
  obtain ⟨_,n,t,hd,hs,j,hj,he⟩ := h
  exact ⟨⟨n,t,hd,hs,j,hj,he⟩⟩

abbrev Indices (S : Divisor X) (x : X.S) := {P : Prime X // S P ≠ 0 ∧ x ∈ P.locus}
abbrev indices (S : Divisor X) (x : X.S) : Fintype (Indices S x) :=
  (S.support.finite_toSet.subset
    (show {P : Prime X | S P ≠ 0 ∧ x ∈ P.locus} ⊆ (S.support : Set (Prime X)) from
      fun P hP => Finsupp.mem_support_iff.mpr hP.1)).fintype

variable (C : CrossingChart X S x)

def evaluation (D : Divisor X) (u : Fin C.n → ℝ) : ℝ :=
  let := indices S x
  ∑ P : Indices S x, D P.val * u (C.j P)

lemma continuous_eval (D : Divisor X) : Continuous (C.evaluation D) := by
  let := indices S x
  unfold evaluation
  exact continuous_finsetSum _ (fun P _ => continuous_const.mul (continuous_apply (C.j P)))

def parameters (v : X.F → ℝ) : Fin C.n → ℝ := fun i => v (germ X x (C.t i))

lemma value (D : Divisor X) (hd : ∀ P, S P = 0 → D P = 0) (hc : Center X v x) :
    Value v D (C.evaluation D (C.parameters v)) := by
  let := indices S x
  let f (i : Fin C.n) := germ X x (C.t i)
  choose V hx hv' using C.eqn
  let s := S.support.filter (fun P => x ∉ P.locus)
  let U : X.S.Opens := ⟨(⋂ P : Indices S x, (V P : Set X.S)) ∩ (⋂ P ∈ s, P.locusᶜ),
    (isOpen_iInter_of_finite (fun P => (V P).isOpen)).inter
      (isOpen_biInter_finset fun P _ => isClosed_closure.isOpen_compl)⟩
  have hU : x ∈ U := ⟨Set.mem_iInter.mpr hx,
    Set.mem_iInter₂.mpr (fun _ hP => (Finset.mem_filter.mp hP).2)⟩
  apply Value.of_finite (D := D) hc U hU (fun P : Indices S x => D P.val) (fun P => f (C.j P))
    (fun P => (hv' P).1)
  intro Q hQ
  have hterm (P : Indices S x) : (ord Q (f (C.j P)) : ℝ) = P.val.divisor Q :=
    ((hv' P).2 Q (Set.mem_iInter.mp hQ.1 P)).symm
  simp only [hterm]
  by_cases h0 : S Q = 0
  · rw [hd _ h0]
    exact (Finset.sum_eq_zero fun P _ => by
      have hn : P.val ≠ Q := fun heq => P.property.1 (heq.symm ▸ h0)
      simp [Prime.divisor,hn]).symm
  have hqx : x ∈ Q.locus := by
    by_contra hq'
    have hm : Q ∈ s := Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h0,hq'⟩
    exact Set.mem_iInter₂.mp hQ.2 Q hm (subset_closure (Set.mem_singleton _))
  let q : Indices S x := ⟨Q,h0,hqx⟩
  rw [Finset.sum_eq_single q]
  · simp [q,Prime.divisor]
  · intro P _ hp
    have hne : P.val ≠ Q := fun h => hp (Subtype.ext h)
    simp [Prime.divisor,hne]
  · simp

lemma upper_at (hb : ∀ P, x ∈ P.locus → S P ≤ 1) (hv : Weight X v) (hc : Center X v x) :
    C.evaluation S (C.parameters v) ≤ ∑ i, C.parameters v i := by
  let := indices S x
  have hge (i : Fin C.n) : 0 ≤ C.parameters v i := hc.nonneg hv _
  calc
    (∑ P : Indices S x, S P.val * C.parameters v (C.j P)) ≤
        ∑ P : Indices S x, C.parameters v (C.j P) := Finset.sum_le_sum fun P _ =>
      mul_le_of_le_one_left (hge (C.j P)) (hb P.val P.property.2)
    _ = ∑ i ∈ Finset.univ.image C.j, C.parameters v i := (Finset.sum_image C.inj.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hge i)

lemma upper (hb : ∀ P, S P ≤ 1) (hv : Weight X v) (hc : Center X v x) :
    C.evaluation S (C.parameters v) ≤ ∑ i, C.parameters v i :=
  C.upper_at (fun P _ => hb P) hv hc

end CrossingChart

lemma snc_value_le {D : Divisor X} {x : X.S} (h : SNCAt D x)
    (hb : ∀ P, D P ≤ 1) (hv : Weight X v) (hc : Center X v x) :
    ∃ (n : ℕ) (t : Fin n → X.S.presheaf.stalk x) (b : ℝ),
      ringKrullDim (X.S.presheaf.stalk x) = n ∧
      Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _ ∧
      Value v D b ∧ b ≤ ∑ i, v (germ X x (t i)) := by
  obtain ⟨C⟩ := CrossingChart.of_snc h
  exact ⟨C.n,C.t,_,C.dim,C.span,C.value D (fun _ h => h) hc,C.upper hb hv hc⟩

lemma principal_real_cartier {D : Divisor X} {f : X.F} (hD : Principal D f) :
    RCartier D := by
  refine ⟨1,fun _ => 1, fun _ => D,fun i x => ⟨⊤,f,trivial,hD.1,fun P _ => hD.2 P⟩,?_⟩
  simp

lemma principal_pull_value {D : Divisor X} {f : X.F} (hD : Principal D f)
    (hn : IsNormal X.S) (a : Modification W X) {H : Divisor W}
    (hH : PullsTo a D H) (r : ℝ) (hv : Centered X v) :
    Value (v ∘ a.pull.symm) (r • H) (r * v f) := by
  obtain ⟨x,hx⟩ := (hv.pull a).2
  have he (Q : Prime W) : H Q = (ord Q (a.pull f) : ℝ) :=
    (hH Q).unique ⟨⊤,1,fun _ => 1,fun _ => f,trivial,fun _ => hD.1,
      fun P _ => by simpa using hD.2 P,by simp⟩ hn
  refine ⟨x,⊤,1,fun _ => r,fun _ => a.pull f,hx,trivial,
    fun _ => (map_ne_zero _).mpr hD.1,?_,by simp⟩
  intro P _
  simp [he]

lemma bound_on_resolution {K B D : Divisor X} {f : X.F} (hD : Principal D f)
    (a : Modification W X) (L G H : Divisor W)
    (hL : IsCanonical L) (hp : PushesTo a L K)
    (hG : PullsTo a (K+B) (L+G)) (hH : PullsTo a D H)
    (r : ℝ) (hs : ∀ x, SNCAt (G+r • H) x)
    (hb : ∀ P, G P + r * H P < 1)
    {d : ℝ} (hd : PairDiscrepancy K B v d) : r * v f ≤ d := by
  have hw : Regular W := fun x => (hs x).1
  obtain ⟨hv,x,hx⟩ := hd.2.1.pull a
  have hP : ∀ P, (G+r • H) P ≤ 1 := fun P => (hb P).le
  obtain ⟨n,t,b,hdim,hspan,hval,hle⟩ := snc_value_le (hs x) hP hv hx
  have hval' : Value (v ∘ a.pull.symm) (L-(L+G)) (r*v f-b) := by
    simpa using (principal_pull_value hD hd.1.1 a hH r hd.2.1).sub hv hval
  apply le_trans _ (hd.2.2.1 (show Test K B v (r*v f-b + ∑ i, (v ∘ a.pull.symm)
    (germ W x (t i))) from ⟨W,hw,a,L,L+G,hL,hp,hG,x,n,t,r*v f-b,hx,hdim,hspan,hval',rfl⟩))
  linarith

/-- The upper bound needs only the nonvanishing of the rational function. -/
theorem rational_order_bound [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (K B : Divisor X) (hs : SubPair K B) (hk : Klt K B) (f : X.F) (hf : f ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v d, PairDiscrepancy K B v d → v f ≤ C*d := by
  obtain ⟨D,hD,_⟩ := principalExists f hf
  obtain ⟨W,a,L,G,H,hw,hl,hk',hg,hh,h⟩ :=
    Session3.resolvePencil hp hs D (principal_real_cartier hD)
  obtain ⟨r,hr,hr'⟩ := Session3.upperPerturbation G H
  refine ⟨r⁻¹, (inv_pos.mpr hr).le, fun v d hd => ?_⟩
  rw [le_inv_mul_iff₀ hr]
  exact bound_on_resolution hD a L G H hl hk' hg hh r (h r)
    (fun P => hr' P (Klt.bound hs hk a hw L G hl hk' hg P)) hd

/-- Global sections have nonnegative order even over a non-normal base. -/
theorem global_order_bound [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (a : Modification X W) (K B : Divisor X) (hs : SubPair K B) (hk : Klt K B)
    (f : Γ(W.S,⊤)) [Nonempty (⊤ : W.S.Opens)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v d, PairDiscrepancy K B v d →
      0 ≤ v (a.pull (algebraMap Γ(W.S,⊤) W.S.functionField f)) ∧
      v (a.pull (algebraMap Γ(W.S,⊤) W.S.functionField f)) ≤ C*d := by
  let z := a.pull (algebraMap Γ(W.S,⊤) W.S.functionField f)
  by_cases hz : z = 0
  · exact ⟨0,le_rfl,fun v d hd => by
      change 0 ≤ v z ∧ v z ≤ 0*d
      simp [hz,hd.2.1.1.1]⟩
  obtain ⟨C,hC,hC'⟩ := rational_order_bound hp K B hs hk z hz
  refine ⟨C,hC,fun v d hd => ⟨?_,hC' v d hd⟩⟩
  obtain ⟨x,hx⟩ := hd.2.1.2
  let u := W.S.presheaf.germ ⊤ (a.f x) (Opens.mem_top _) f
  have he : germ X x (a.f.stalkMap x u) = z := by
    unfold germ z u
    rw [a.pull_stalk,W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _)]
    rfl
  change 0 ≤ v z
  rw [← he]
  exact hx.nonneg hd.2.1.1 _

/-- On a normal base, the Weil-order section condition suffices. -/
theorem normal_order_bound [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (a : Modification X W) (hW : IsNormal W.S) (K B : Divisor X)
    (hs : SubPair K B) (hk : Klt K B) (f : W.F)
    (hf : IsSection (0 : Divisor W) ⊤ 1 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v d, PairDiscrepancy K B v d →
      0 ≤ v (a.pull f) ∧ v (a.pull f) ≤ C*d := by
  by_cases hz : f = 0
  · exact ⟨0,le_rfl,fun v d hd => by simp [hz,hd.2.1.1.1]⟩
  obtain ⟨C,hC,hC'⟩ := rational_order_bound hp K B hs hk _ ((map_ne_zero a.pull).mpr hz)
  refine ⟨C,hC,fun v d hd => ⟨?_,hC' v d hd⟩⟩
  obtain ⟨x,hx⟩ := hd.2.1.2
  obtain ⟨u,hu⟩ := pullRegularGerm a hW ⊤ x trivial f
    (fun P hP => by simpa using hf.resolve_left hz P hP)
  rw [← hu]
  exact hx.nonneg hd.2.1.1 _

end BCHM.Graphs
end
end

/-! Pullback of Cartier values and the local clipping of boundary coefficients. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W Y T : Variety k} {v : X.F → ℝ}

lemma Centered.downstairs (a : Modification W X) (h : Centered W (v ∘ a.pull.symm)) :
    Centered X v := by
  obtain ⟨hv,x,hx⟩ := h
  let := X.scalars
  let := W.scalars
  refine ⟨⟨?_,?_,?_,?_⟩,_,hx.downstairs a⟩
  · simpa using hv.1
  · intro c
    simpa only [Function.comp_apply,← a.pull_constants,RingEquiv.symm_apply_apply] using hv.2.1 c
  · intro f g hf hg
    simpa using hv.2.2.1 _ _ ((map_ne_zero a.pull).mpr hf) ((map_ne_zero a.pull).mpr hg)
  · intro f g hf hg hfg
    simpa using hv.2.2.2 _ _ ((map_ne_zero a.pull).mpr hf) ((map_ne_zero a.pull).mpr hg)
      (by rw [← map_add]; exact (map_ne_zero _).mpr hfg)

lemma Value.pull {D : Divisor X} {r : ℝ} (h : Value v D r) (hv : Weight X v)
    (hn : IsNormal X.S) (a : Modification W X) {G : Divisor W} (hg : PullsTo a D G) :
    Value (v ∘ a.pull.symm) G r := by
  obtain ⟨x,V,n,c,f,hx,hV,hf,hD,hr⟩ := h
  obtain ⟨y,hy⟩ := (Centered.pull ⟨hv,x,hx⟩ a).2
  rw [hv.center_unique hx (hy.downstairs a)] at hV
  refine ⟨y,a.f ⁻¹ᵁ V,n,c,fun i => a.pull (f i),hy,hV,fun i => (map_ne_zero _).mpr (hf i),?_,?_⟩
  · intro Q hQ
    exact (hg Q).unique ⟨V,n,c,f,hQ,hf,hD,rfl⟩ hn
  · simpa using hr

lemma Value.add {D E : Divisor X} {r s : ℝ} (h : Value v D r) (hv : Weight X v)
    (he : Value v E s) : Value v (D+E) (r+s) := by
  obtain ⟨x,hx⟩ : ∃ x, Center X v x := by obtain ⟨x,_,_,_,_,hx,_⟩ := h; exact ⟨x,hx⟩
  have hz : Value v (0 : Divisor X) 0 :=
    ⟨x,⊤,0,Fin.elim0,Fin.elim0,hx,trivial,fun i => Fin.elim0 i,by simp,by simp⟩
  simpa using h.sub hv (hz.sub hv he)

lemma Value.replace {D E : Divisor X} {r : ℝ} (h : Value v D r) (hv : Weight X v)
    {x : X.S} (hx : Center X v x) (he : ∀ P : Prime X, x ∈ P.locus → D P = E P) :
    Value v E r := by
  obtain ⟨y,V,n,c,f,hy,hV,hf,hD,hr⟩ := h
  rw [hv.center_unique hy hx] at hV
  let U : X.S.Opens := ⟨⋂ P ∈ (D-E).support, P.locusᶜ,
    isOpen_biInter_finset (fun P _ => isClosed_closure.isOpen_compl)⟩
  have hU : x ∈ U := Set.mem_iInter₂.mpr fun P hP hxp =>
    Finsupp.mem_support_iff.mp hP (by rw [Finsupp.sub_apply,he _ hxp,sub_self])
  refine ⟨x,V ⊓ U,n,c,f,hx,⟨hV,hU⟩,hf,?_,hr⟩
  intro P hP
  rw [← hD P hP.1]
  by_contra hn
  exact Set.mem_iInter₂.mp hP.2 P
    (Finsupp.mem_support_iff.mpr (by rw [Finsupp.sub_apply];exact sub_ne_zero.mpr (Ne.symm hn)))
      (subset_closure (Set.mem_singleton _))

def clip (D : Divisor X) : Divisor X :=
  D.mapRange (fun x => min x 1) (min_eq_left zero_le_one)

lemma clip_snc {D : Divisor X} {x : X.S} (h : SNCAt D x) : SNCAt (clip D) x := by
  obtain ⟨hr,n,t,hd,hs,j,hj,he⟩ := h
  let i : {P : Prime X // clip D P ≠ 0 ∧ x ∈ P.locus} →
      {P : Prime X // D P ≠ 0 ∧ x ∈ P.locus} :=
    fun P => ⟨P.val,fun h => P.property.1 (by simp [clip,h]),P.property.2⟩
  have hi : Function.Injective i := fun a b he => Subtype.ext (show (i a).val = (i b).val from congrArg Subtype.val he)
  exact ⟨hr,n,t,hd,hs,j ∘ i,hj.comp hi,fun P => he (i P)⟩

lemma principal_parameters {n : ℕ} (t : Fin n → X.F) :
    ∃ f : X.F, f ≠ 0 ∧
      (∀ w, Weight X w → w f = ∑ i, w (t i)) ∧
      ∀ (W : Variety k) (a : Modification W X) (P : Prime W),
        (ord P (a.pull f) : ℝ) = ∑ i, (ord P (a.pull (t i)) : ℝ) := by
  let g := fun i => if t i = 0 then 1 else t i
  have hg (i) : g i ≠ 0 := by unfold g; split <;> simp_all
  refine ⟨∏ i, g i,Finset.prod_ne_zero_iff.mpr (fun i _ => hg i),?_,?_⟩
  · intro w hw
    rw [hw.prod _ _ (fun i _ => hg i)]
    apply Finset.sum_congr rfl
    intro i _
    unfold g
    split <;> simp_all [hw.1,hw.one]
  · intro W a P
    unfold ord
    rw [map_prod, Scheme.ord_prod _ _ _ (fun i _ => (map_ne_zero a.pull).mpr (hg i)), Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold g
    split <;> simp_all

lemma snc_test_lower {K B : Divisor X} {W : Variety k} (a : Modification W X)
    (hW : Regular W) (L G S : Divisor W) (hL : IsCanonical L) (hk : PushesTo a L K)
    (hg : PullsTo a (K+B) G) (hs : ∀ x, SNCAt S x) (hb : ∀ P, S P ≤ 1)
    (hv : Centered X v) {r : ℝ} (h : Value (v ∘ a.pull.symm) (L + S - G) r) :
    ∃ s, Test K B v s ∧ r ≤ s := by
  obtain ⟨hw,x,hx⟩ := hv.pull a
  obtain ⟨n,t,b,hdim,hspan,hval,hle⟩ := snc_value_le (hs x) hb hw hx
  have hval' : Value (v ∘ a.pull.symm) (L-G) (r-b) := by
    rw [show L-G = (L+S-G)-S by abel]
    exact h.sub hw hval
  refine ⟨r-b+ ∑ i, (v ∘ a.pull.symm) (germ W x (t i)),
    ⟨W,hW,a,L,G,hL,hk,hg,x,n,t,r-b,hx,hdim,hspan,hval',rfl⟩,by linarith⟩

end BCHM.Graphs
end
end

/-! Simultaneous approximation of a finite test list in a single crossing chart. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k} {v : X.F → ℝ}

lemma rational_positive_open {n : ℕ} {u : Fin n → ℝ} (h : ∀ i, 0 ≤ u i)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hu : u ∈ U) :
    ∃ q : Fin n → ℚ, (∀ i, 0 < q i) ∧ (fun i => (q i : ℝ)) ∈ U := by
  have ht : Continuous (fun t : ℝ => fun i => u i + t) :=
    continuous_pi (fun _ => continuous_const.add continuous_id)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, (fun i => u i + t) ∈ U :=
    (ht.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
      (hU.mem_nhds (by simpa using hu))
  obtain ⟨t,ht',htu⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and he).exists
  let V := ⋂ i : Fin n, {x : Fin n → ℝ | 0 < x i}
  have hv : IsOpen V := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_apply _)
  have hd : DenseRange (Pi.map (fun _ : Fin n => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q,hq,hq'⟩ := hd.exists_mem_open (hv.inter hU)
    ⟨_,Set.mem_iInter.mpr (fun i => add_pos_of_nonneg_of_pos (h i) ht'),htu⟩
  exact ⟨q,fun i => by exact_mod_cast (show (0:ℝ) < (q i : ℝ) from Set.mem_iInter.mp hq i),hq'⟩

lemma supports_pencil (G H : Divisor W) :
    ∃ r : ℝ, ∀ P, (G+r • H) P = 0 → G P = 0 ∧ H P = 0 := by
  obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset
    (H.support.image fun P => -G P / H P)
  refine ⟨r,fun P hp => ?_⟩
  change G P + r * H P = 0 at hp
  by_cases he : H P = 0
  · exact ⟨by simpa [he] using hp,he⟩
  exact (hr (Finset.mem_image.mpr ⟨P,Finsupp.mem_support_iff.mpr he,
    (div_eq_iff he).mpr (by linarith)⟩)).elim

lemma principal_list_bound (F : Finset X.F) :
    ∃ A : Divisor X, ∀ f ∈ F, ∀ P : Prime X, |(ord P f : ℝ)| ≤ A P := by
  have h (f : X.F) : ∃ D : Divisor X, ∀ P, D P = (ord P f : ℝ) := by
    by_cases hf : f = 0
    · exact ⟨0,by simp [hf,ord]⟩
    obtain ⟨D,hD,_⟩ := principalExists f hf
    exact ⟨D,hD.2⟩
  choose D hD using h
  refine ⟨∑ f ∈ F, (D f).mapRange abs (abs_zero),fun f hf P => ?_⟩
  rw [Finset.sum_apply']
  simp only [Finsupp.mapRange_apply,hD]
  exact Finset.single_le_sum (f := fun g => |(ord P g : ℝ)|) (fun g _ => abs_nonneg _) hf

lemma order_list_pull {F : Finset X.F} {A : Divisor X}
    (hx : IsNormal X.S) (a : Modification W X) {T : Divisor W}
    (hA : PullsTo a A T) (hb : ∀ f ∈ F, ∀ P : Prime X, |(ord P f : ℝ)| ≤ A P)
    (E : Prime W) (hE : T E = 0) (f : X.F) (hf : f ∈ F) :
    ord E (a.pull f) = 0 := by
  by_cases hz : f = 0
  · simp [hz,ord]
  obtain ⟨D,hD,_⟩ := principalExists f hz
  have hp : PullbackCoeff a D E (ord E (a.pull f) : ℝ) :=
    ⟨⊤,1,fun _ => 1,fun _ => f,trivial,fun _ => hz,fun P _ => by simpa using hD.2 P,by simp⟩
  have hplus : 0 ≤ A + (1:ℝ) • D := by
    intro P
    change 0 ≤ A P + 1 * D P
    rw [hD.2]
    linarith [(abs_le.mp (hb _ hf P)).1]
  have hminus : 0 ≤ A + (-1:ℝ) • D := by
    intro P
    change 0 ≤ A P + -1 * D P
    rw [hD.2]
    linarith [(abs_le.mp (hb _ hf P)).2]
  have hp' := ((hA E).add_smul hp 1).nonneg hx hplus
  have hm' := ((hA E).add_smul hp (-1)).nonneg hx hminus
  have heq : (ord E (a.pull f) : ℝ) = 0 := by linarith
  exact_mod_cast heq

lemma resolve_list [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : Regular X) {K : Divisor X} (hs : SubPair K 0) (F : Finset X.F) :
    ∃ (W : Variety k) (a : Modification W X) (L G S : Divisor W),
      Regular W ∧ IsCanonical L ∧ PushesTo a L K ∧ PullsTo a (K+0) (L+G) ∧
      (∀ x, SNCAt S x) ∧
      ∀ P, S P = 0 → G P = 0 ∧ ∀ f ∈ F, ord P (a.pull f) = 0 := by
  obtain ⟨A,hA⟩ := principal_list_bound F
  obtain ⟨W,a,L,G,H,hw,hl,hk,hg,hh,h⟩ := Session3.resolvePencil hp hs A (hx.realCartier A)
  obtain ⟨r,hr⟩ := supports_pencil G H
  refine ⟨W,a,L,G,G+r • H,fun x => (h r x).1,hl,hk,hg,h r,fun P hP => ?_⟩
  exact ⟨(hr P hP).1,order_list_pull hx.normal a hh hA P (hr P hP).2⟩

namespace CrossingChart

variable {S : Divisor W} {x : W.S}
variable (C : CrossingChart W S x)

lemma linearization (hw : Regular W) (f : W.F) (hf : ∀ E, S E = 0 → ord E f = 0) :
    ∃ g : (Fin C.n → ℝ) → ℝ, Continuous g ∧ g 0 = 0 ∧
      ∀ w, Weight W w → Center W w x → g (C.parameters w) = w f := by
  by_cases hz : f = 0
  · exact ⟨fun _ => 0,continuous_const,rfl,fun w h _ => by rw [hz,h.1]⟩
  obtain ⟨D,hD,_⟩ := principalExists f hz
  have hs : ∀ E, S E = 0 → D E = 0 := fun E hE => by rw [hD.2,hf _ hE,Int.cast_zero]
  refine ⟨C.evaluation D,C.continuous_eval D,?_,fun w h hc => ?_⟩
  · simp [evaluation]
  · exact Value.unique h hw.normal (C.value D hs hc)
      ⟨x,⊤,1,fun _ => 1,fun _ => f,hc,trivial,fun _ => hz,
        fun P _ => by simpa using hD.2 P,by simp⟩

lemma discrepancy_lower {K : Divisor X} {d : ℝ} (hd : PairDiscrepancy K 0 v d)
    (a : Modification W X) (hw : Regular W) (L G : Divisor W) (hL : IsCanonical L)
    (hk : PushesTo a L K) (hG : PullsTo a (K+0) (L+G)) (hs : ∀ E, S E = 0 → G E = 0)
    (hc : Center W (v ∘ a.pull.symm) x) :
    (∑ i, C.parameters (v ∘ a.pull.symm) i) - C.evaluation G (C.parameters (v ∘ a.pull.symm)) ≤ d := by
  let b := C.evaluation G (C.parameters (v ∘ a.pull.symm))
  have hz : Value (v ∘ a.pull.symm) (0 : Divisor W) 0 :=
    ⟨x,⊤,0,Fin.elim0,Fin.elim0,hc,trivial,fun i => Fin.elim0 i,by simp,by simp⟩
  have he : Value (v ∘ a.pull.symm) (L-(L+G)) (-b) := by
    simpa using hz.sub (hd.2.1.1.pull a) (C.value G hs hc)
  rw [sub_eq_neg_add]
  exact hd.2.2.1 (show Test K 0 v _ from
    ⟨W,hw,a,L,L+G,hL,hk,hG,x,C.n,C.t,-b,hc,C.dim,C.span,he,rfl⟩)

lemma approximate {K : Divisor X} {d : ℝ} (hd : PairDiscrepancy K 0 v d)
    (a : Modification W X) (hw : Regular W) (L G : Divisor W) (hL : IsCanonical L)
    (hk : PushesTo a L K) (hG : PullsTo a (K+0) (L+G)) (F : Finset X.F)
    (hs : ∀ E, S E = 0 → G E = 0 ∧ ∀ f ∈ F, ord E (a.pull f) = 0)
    (hc : Center W (v ∘ a.pull.symm) x) (ht : ∃ f ∈ F, v f ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    0 < C.n ∧ ∃ q : Fin C.n → ℚ, (∀ i, 0 < q i) ∧
      (∑ i, (q i : ℝ)) - C.evaluation G (fun i => (q i : ℝ)) < d+ε ∧
      ∀ w, Weight W w → Center W w x → (∀ i, C.parameters w i = (q i : ℝ)) →
        ∀ f ∈ F, |w (a.pull f) - v f| < ε := by
  let u := C.parameters (v ∘ a.pull.symm)
  have hu (i) : 0 ≤ u i := hc.nonneg (hd.2.1.1.pull a) _
  choose g hg h0 he using fun f : F => C.linearization hw (a.pull f.val)
    (fun E hE => (hs E hE).2 _ f.property)
  have hgu (f : F) : g f u = v f.val := by
    unfold u
    rw [he f _ (hd.2.1.1.pull a) hc]
    simp
  have hn : 0 < C.n := by
    by_contra! hle
    obtain ⟨f,hf,h⟩ := ht
    have hz : u = 0 := funext fun i => by have := i.isLt; omega
    exact h ((hgu ⟨f,hf⟩).symm.trans (by rw [hz]; exact h0 ⟨f,hf⟩))
  let U := {z : Fin C.n → ℝ | (∑ i, z i) - C.evaluation G z < d+ε} ∩
    ⋂ f : F, {z | |g f z - v f.val| < ε}
  have hopen : IsOpen U := by
    unfold U
    refine IsOpen.inter (isOpen_lt ?_ continuous_const) (isOpen_iInter_of_finite ?_)
    · exact (continuous_finsetSum _ (fun i _ => continuous_apply i)).sub (C.continuous_eval G)
    · intro f
      exact isOpen_lt ((hg f).sub continuous_const).abs continuous_const
  have hu' : u ∈ U := by
    refine ⟨lt_of_le_of_lt (C.discrepancy_lower hd a hw L G hL hk hG
      (fun E hE => (hs E hE).1) hc) (lt_add_of_pos_right _ hε),Set.mem_iInter.mpr ?_⟩
    intro f
    change |g f u - v f.val| < ε
    simpa [hgu] using hε
  obtain ⟨q,hq,hsum,hclose⟩ := rational_positive_open hu hopen hu'
  refine ⟨hn,q,hq,hsum,fun w h hw' heq f hf => ?_⟩
  rw [← he ⟨f,hf⟩ w h hw',funext heq]
  exact Set.mem_iInter.mp hclose ⟨f,hf⟩

end CrossingChart

end BCHM.Graphs
end
end
