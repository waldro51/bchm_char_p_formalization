module

public import BCHM.Adjunction
public import BCHM.Cone
public import BCHM.Session1.FrameRelations
public import BCHM.Session4.LiftLength
import BCHM.Session1.BBRestriction
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] {X Y U : Variety k} {D : Divisor X} {G : Divisor Y}
    {g : Y.S ⟶ X.S} {π : X.S ⟶ U.S} {α : CurveClass X} {β : CurveClass Y}

/-- A nonzero restriction of a local defining equation fixes a rational
trivialization on the source. The bundle restriction in this trivialization
has the prescribed orders at all prime divisors. -/
theorem framedRestriction (hx : IsNormal X.S) (hd : Cartier D)
    (a : Prime Y → X.F) (b : Prime Y → Y.F)
    (h : ∀ Q, LocalEquation D (g Q.val) (a Q) ∧ RestrictsFunction g (a Q) (b Q) ∧ b Q ≠ 0) :
    ∃ G, RestrictsCartier g D G ∧ ∀ Q, G Q = (ord Q (b Q) : ℝ) := by
  obtain ⟨G,hG⟩ := restrictCartier_exists hx g hd
  rcases isEmpty_or_nonempty (Prime Y) with he|hP
  · exact ⟨G,hG,fun Q => isEmptyElim Q⟩
  let P := Classical.choice hP
  obtain ⟨_,hc,t,s,ht,hs,hG⟩ := hG
  obtain ⟨V,hV,hV'⟩ := (h P).1
  have hη : g (genericPoint Y.S) ∈ V :=
    ((genericPoint_specializes P.val).map g.continuous).mem_open V.isOpen hV
  obtain ⟨u,hu,hu'⟩ := restrict_ratio (f := g) hx ht ⟨V,hη,hV'⟩
  have hr := restrict_mul hu (h P).2.1
  rw [div_mul_cancel₀ _ hV'.1] at hr
  let r := u * b P
  have hr' : r ≠ 0 := mul_ne_zero hu' (h P).2.2
  obtain ⟨F,hF,_⟩ := principalExists (r/s) (div_ne_zero hr' hs)
  have hf : Cartier F := fun _ => ⟨⊤,_,trivial,hF.1,fun Q _ => hF.2 Q⟩
  have hlocal (Q : Prime Y) : ∃ c d, LocalEquation D (g Q.val) c ∧
      RestrictsFunction g (c/t) d ∧ d ≠ 0 ∧ (G+F) Q = (ord Q (r*d) : ℝ) ∧
      ord Q (r*d) = ord Q (b Q) := by
    obtain ⟨c,d,hc',hd',hne,he⟩ := hG Q
    refine ⟨c,d,hc',hd',hne,?_,?_⟩
    · rw [Finsupp.add_apply,he,hF.2,← Int.cast_add,add_comm]
      simp only [ord,← Scheme.ord_mul (div_ne_zero hr' hs) (mul_ne_zero hs hne),
        ← mul_assoc,div_mul_cancel₀ _ hs]
    have hcd := restrict_mul hr hd'
    rw [mul_comm t,div_mul_cancel₀ _ ht.choose_spec.2.1] at hcd
    obtain ⟨O,ho,ho'⟩ := (h Q).1
    exact order_agreement (t := 1) hx Q hc' ⟨O,ho,ho'⟩ ho'.1
      (by simpa only [div_one] using hcd) (by simpa only [div_one] using (h Q).2.1) (h Q).2.2
  refine ⟨G+F,⟨hd,cartier_add hc hf,t,r,ht,hr',fun Q => ?_⟩,fun Q => ?_⟩
  · obtain ⟨c,d,h1,h2,h3,h4,_⟩ := hlocal Q
    exact ⟨c,d,h1,h2,h3,h4⟩
  · obtain ⟨c,d,_,_,_,h1,h2⟩ := hlocal Q
    rw [h1,h2]

theorem restrictProper (hx : IsNormal X.S) (h : ProperRestriction g D G) :
    Restricts g D G := by
  obtain ⟨n,c,A,hA,hD,h⟩ := h
  choose a b hab he using h
  choose R hR hr using fun i => framedRestriction hx (hA i)
    (fun Q => a Q i) (fun Q => b Q i) (fun Q => hab Q i)
  refine ⟨n,c,A,R,hR,hD,Finsupp.ext fun Q => ?_⟩
  rw [he,Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.smul_apply,hr,smul_eq_mul]

private theorem addOn {Z : Set X.S} {α β : CurveClass X}
    (ha : α ∈ ConeOn π Z) (hb : β ∈ ConeOn π Z) : α + β ∈ ConeOn π Z := by
  unfold ConeOn at *
  refine closure_minimal ?_ (isClosed_closure.preimage (show Continuous
    (fun x : CurveClass X => x + β) from continuous_id.add continuous_const)) ha
  rintro _ ⟨n,C,r,hc,rfl⟩
  let a := ∑ i, r i • (C i).cls
  change a + β ∈ ConeOn π Z
  unfold ConeOn
  refine Set.MapsTo.closure (f := fun x : CurveClass X => a + x) ?_
    (continuous_const.add continuous_id) hb
  rintro _ ⟨m,E,s,he,rfl⟩
  refine ⟨n+m,Fin.append C E,Fin.append r s,?_,?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; rw [Fin.append_left,Fin.append_left]; exact hc j
    · intro j; rw [Fin.append_right,Fin.append_right]; exact he j
  · simp [a,Fin.sum_univ_add]

private theorem zeroOn (Z : Set X.S) : (0 : CurveClass X) ∈ ConeOn π Z :=
  subset_closure ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simp⟩

variable [IsAlgClosed k]
private theorem pushCurveOn {Z : Set Y.S} (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {π : X.S ⟶ U.S} {g : Y.S ⟶ X.S} (hg : ProjectiveOver g)
    (C : Curve Y) (hv : C.Vertical (g ≫ π)) (hz : Set.range C.f ⊆ Z) :
    ∃ α ∈ ConeOn π (g '' Z), PushesClass g C.cls α ∧
      (α = 0 ∨ ∃ E : Curve X, E.Vertical π ∧ (C.Rational → E.Rational) ∧ E.cls = α) := by
  by_cases h : ∃ a b, g (C.f a) ≠ g (C.f b)
  · let E : Curve X := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ g,
      by rw [Category.assoc,hg.2,C.overK],h⟩
    refine ⟨E.cls, subset_closure ⟨1, fun _ => E, fun _ => 1, fun _ =>
      ⟨hv,by rintro _ ⟨x,rfl⟩; exact ⟨_,hz ⟨x,rfl⟩,rfl⟩,zero_le_one⟩,by simp⟩, ?_,Or.inr ⟨E,hv,fun h => h,rfl⟩⟩
    rintro D G ⟨n,c,A,L,hr,hd,hg'⟩
    choose B hB using fun i => restrictCartier_exists hx E.f (hr i).1
    have h1 : Restricts E.f D (∑ i, c i • B i) := ⟨n,c,A,B,hB,hd,rfl⟩
    have h2 : Restricts C.f G (∑ i, c i • B i) :=
      ⟨n,c,L,B,fun i => restrictCartierThrough hx (hr i) (hB i),hg',rfl⟩
    have hD : RCartier D := ⟨n,c,A,fun i => (hr i).1,hd⟩
    have hG : RCartier G := ⟨n,c,L,fun i => (hr i).2.1,hg'⟩
    rw [Curve.cls,Curve.cls,ite_eq_left hG,ite_eq_left hD,degree_value hy C h2,
      degree_value hx E h1]
  · push Not at h
    refine ⟨0,zeroOn _,?_,Or.inl rfl⟩
    rintro D G ⟨n,c,A,L,hr,hd,hg'⟩
    have hG : RCartier G := ⟨n,c,L,fun i => (hr i).2.1,hg'⟩
    have hB (i : Fin n) : RestrictsCartier (C.f ≫ g) (A i) 0 := by
      obtain ⟨W,t,hw,ht,he⟩ := (hr i).1 (g (C.f (genericPoint C.T.S)))
      have heq (x : C.T.S) : LocalEquation (A i) ((C.f ≫ g) x) t :=
        ⟨W, by rw [Scheme.Hom.comp_apply, h x (genericPoint C.T.S)]; exact hw,ht,he⟩
      refine ⟨(hr i).1,(restrict_zero C.f).2.1,t,1,heq _,one_ne_zero,fun Q =>
        ⟨t,1,heq _,⟨1,?_,?_⟩,one_ne_zero,?_⟩⟩
      · rw [map_one,div_self ht]
      · exact map_one ((C.f ≫ g).stalkMap _).hom
      · simp [ord]
    have h2 : Restricts C.f G 0 :=
      ⟨n,c,L,fun _ => 0,fun i => restrictCartierThrough hx (hr i) (hB i),hg',by simp⟩
    rw [Curve.cls,ite_eq_left hG,degree_value hy C h2,map_zero]
    rfl

private theorem pushOnExists {Z : Set Y.S} (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {π : X.S ⟶ U.S} {g : Y.S ⟶ X.S} (hg : ProjectiveOver g)
    {β : CurveClass Y} (hβ : β ∈ ConeOn (g ≫ π) Z) :
    ∃ α ∈ ConeOn π (g '' Z), PushesClass g β α := by
  obtain ⟨p,hp⟩ := choose_restriction hx g
  let F (v : CurveClass Y) (D : Divisor X) := if RCartier D then v (p D) else 0
  have hf : Continuous F := by
    refine continuous_pi fun D => ?_
    by_cases hd : RCartier D
    · simp only [F,ite_eq_left hd]
      exact continuous_apply _
    simp only [F,ite_eq_right hd]
    exact continuous_const
  have hclosed : IsClosed {v | PushesClass g v (F v)} := by
    simp only [PushesClass,Set.ofPred_forall]
    exact isClosed_iInter fun D => isClosed_iInter fun G => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply G) ((continuous_apply D).comp hf)
  have htotal : F β ∈ ConeOn π (g '' Z) ∧ PushesClass g β (F β) := by
    refine closure_minimal ?_ ((isClosed_closure.preimage hf).inter hclosed) hβ
    rintro _ ⟨n,C,c,h,rfl⟩
    choose α ha hpush _ using fun i => pushCurveOn hx hy hg (C i) (h i).1 (h i).2.1
    have heq : F (∑ i, c i • (C i).cls) = ∑ i, c i • α i := by
      ext D
      simp only [F, Finset.sum_apply, Pi.smul_apply]
      by_cases hd : RCartier D
      · simp only [ite_eq_left hd]
        exact Finset.sum_congr rfl fun i _ => congrArg (c i • ·) (hpush i D _ (hp D hd))
      · simp [hd, fun i => vanishes_off_cartier (cone_on_mono (Set.subset_univ _) (ha i)) hd]
    change F (∑ i, c i • (C i).cls) ∈ ConeOn π (g '' Z) ∧ PushesClass g (∑ i, c i • (C i).cls) (F (∑ i, c i • (C i).cls))
    rw [heq]
    constructor
    · suffices hs : ∀ S : Finset (Fin n), (∑ i ∈ S, c i • α i) ∈ ConeOn π (g '' Z) from hs _
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using (zeroOn (π := π) (g '' Z))
      | @insert i S hi ih =>
        rw [Finset.sum_insert hi]
        exact addOn (cone_on_scale (ha i) (h i).2.2) ih
    · intro D G hr
      rw [Finset.sum_apply,Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => congrArg (c i • ·) (hpush i _ _ hr)
  exact ⟨F β, htotal⟩

/-- Pushing preserves the condition that a class is carried by a closed set. -/
theorem pushOn (hx : IsNormal X.S) (hy : IsNormal Y.S) (hg : ProjectiveOver g)
    {Z : Set Y.S} (hβ : β ∈ ConeOn (g ≫ π) Z) (hα : α ∈ Cone π)
    (hp : PushesClass g β α) : α ∈ ConeOn π (g '' Z) := by
  obtain ⟨δ,hd,he⟩ := pushOnExists hx hy hg hβ
  rw [pushes_unique hx hα (cone_on_mono (Set.subset_univ _) hd) hp he]
  exact hd

theorem pushLength (hx : IsNormal X.S) (hy : IsNormal Y.S) (hg : ProjectiveOver g)
    (hd : RCartier D) (hG : RCartier G) (hα : α ∈ Cone π) (hp : PushesClass g β α)
    (hn : α D < 0) (hle : β G ≤ α D) {n : ℕ} (h : RationalGenerator (g ≫ π) G n β) :
    RationalGenerator π D n α := by
  obtain ⟨C,hv,hr,⟨t,ht,he⟩,hpos,hlen⟩ := h
  have hdeg : degree C G = t * β G := by
    simpa only [Curve.cls,ite_eq_left hG,Pi.smul_apply,smul_eq_mul] using congrFun he G
  have ht' : 0 < t := ht.lt_of_ne fun hz => by simp [hdeg,← hz] at hpos
  obtain ⟨δ,hδ,hpush,hcurve⟩ := pushCurveOn hx hy hg C hv (Set.subset_univ _)
  rw [he] at hpush
  have heq := pushes_unique hx (cone_on_mono (Set.subset_univ _) hδ)
    (cone_on_scale hα ht) hpush (pushes_smul hp t)
  have hneg : t * α D < 0 := mul_neg_of_pos_of_neg ht' hn
  rcases hcurve with hz|⟨E,hE,hR,hcls⟩
  · have hz' := congrFun (hz.symm.trans heq) D
    exact (hneg.ne' hz').elim
  have hcls' := hcls.trans heq
  have hdeg' : degree E D = t * α D := by
    simpa only [Curve.cls,ite_eq_left hd,Pi.smul_apply,smul_eq_mul] using congrFun hcls' D
  rw [hdeg] at hlen
  exact ⟨E,hE,hR hr,⟨t,ht,hcls'⟩,by rw [hdeg']; exact neg_pos.mpr hneg,by
    rw [hdeg']; exact (neg_le_neg (mul_le_mul_of_nonneg_left hle ht)).trans hlen⟩

omit [IsAlgClosed k] in
theorem pushThrough {W : Variety k} {f : W.S ⟶ Y.S} {γ : CurveClass W}
    (hx : IsNormal X.S) (hh : PushesClass (f ≫ g) γ α)
    (hf : PushesClass f γ β) : PushesClass g β α := by
  rintro D M ⟨n,c,A,L,hr,hd,hm⟩
  choose B hB using fun i => restrictCartier_exists hx (f ≫ g) (hr i).1
  have h1 : Restricts (f ≫ g) D (∑ i, c i • B i) := ⟨n,c,A,B,hB,hd,rfl⟩
  have h2 : Restricts f M (∑ i, c i • B i) :=
    ⟨n,c,L,B,fun i => restrictCartierThrough hx (hr i) (hB i),hm,rfl⟩
  exact (hf _ _ h2).symm.trans (hh _ _ h1)

end BCHM.Session4
end
end
